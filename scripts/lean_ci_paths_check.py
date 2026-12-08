#!/usr/bin/env python3
"""lean_ci_paths_check.py — the two decisions of `.github/workflows/lean_action_ci.yml` that need no Lean:
does the `build` job run, and does the always-reporting vacuity check pass.

DOES BUILD RUN (the workflow's `inputs` job). A push, the nightly and a manual run always build. A pull_request
builds iff a path it changes against the commit it is merged onto (HEAD^1 of the merge ref) matches the
LEAN_CI_PATHS list, or the change list comes out empty. The patterns follow GitHub's documented path-filter
semantics: a pattern matches the WHOLE path; `*` matches any run of characters except `/`; `**` matches any run
including `/`, and a leading `**/` also matches zero directories; `?` matches one character that is not `/`.
The list is READ FROM THE WORKFLOW FILE, never typed here.

DOES THE VACUITY CHECK PASS (the workflow's `vacuity` job). On positive evidence only: the gate's own step
wrote verdict=GREEN, or a successful decision said no input changed and `build` was skipped. A red gate, an
unmeasured one, a failed or cancelled build, a failed decision: each fails.

  python3 scripts/lean_ci_paths_check.py --files docs/RESULTS.md papers/x.tex   -> SKIP  (rc 1)
  python3 scripts/lean_ci_paths_check.py --files Salt/Foo.lean docs/RESULTS.md  -> RUN   (rc 0)
  python3 scripts/lean_ci_paths_check.py --decide pull_request                  -> run=true|false  (rc 0)
  python3 scripts/lean_ci_paths_check.py --context        (reads INPUTS_RESULT RUN BUILD_RESULT VERDICT; rc 0 | 1)
  python3 scripts/lean_ci_paths_check.py --self-test                            -> rc 0 iff every arm holds

LIMITS, printed beside every verdict: GitHub is not called; the job wiring (`needs`, `if`, job outputs,
`continue-on-error`) is the workflow's and no arm here runs it.
"""
import argparse, os, re, subprocess, sys

WF = ".github/workflows/lean_action_ci.yml"
LIMITS = "LIMITS: documented path semantics reproduced, GitHub not called; the workflow's job wiring is not run here"

def load_patterns(path=WF):
    """The lines of the workflow's `LEAN_CI_PATHS: |` block, read as text (no yaml module on the runner needed)."""
    pats, indent = [], None
    with open(path, encoding="utf-8") as f:
        for line in f:
            if indent is None:
                m = re.match(r"^(\s+)LEAN_CI_PATHS:\s*\|\s*$", line)
                if m: indent = len(m.group(1))
                continue
            if not line.strip(): continue
            if len(line) - len(line.lstrip()) <= indent: break
            pats.append(line.strip())
    if not pats:
        raise SystemExit(f"no LEAN_CI_PATHS block in {path}")
    return pats

def to_regex(pat):
    out, i = "", 0
    while i < len(pat):
        if pat.startswith("**/", i): out += "(?:.*/)?"; i += 3; continue
        if pat.startswith("**", i):  out += ".*";       i += 2; continue
        c = pat[i]
        out += "[^/]*" if c == "*" else "[^/]" if c == "?" else re.escape(c)
        i += 1
    return re.compile("^" + out + "$")

def decide(files, pats):
    rx = [(p, to_regex(p)) for p in pats]
    hits = [(f, p) for f in files for p, r in rx if r.match(f)]
    return ("RUN" if hits else "SKIP"), hits

def decide_run(event, files, pats):
    """Does `build` run? Only a pull_request may skip it, and only when it changes paths and none is an input."""
    if event != "pull_request" or not files:
        return True
    return decide(files, pats)[0] == "RUN"

def changed_files(base="HEAD^1", head="HEAD", cwd="."):
    """Every path that differs, a rename as BOTH its names, unquoted (-z)."""
    p = subprocess.run(["git", "-C", cwd, "diff", "--no-renames", "--name-only", "-z", base, head],
                       capture_output=True, check=True)
    return [f for f in p.stdout.decode("utf-8", "surrogateescape").split("\0") if f]

def context(inputs, run, build, verdict):
    """(passes, why) for the always-reporting check, from the four values the workflow hands it. `verdict` is the
    census step's own output, written only by the line after a green gate; the step is continue-on-error, so the
    `build` result alone says nothing about the gate."""
    seen = f"inputs={inputs or 'none'} run={run or 'none'} build={build or 'none'} verdict={verdict or 'none'}"
    if verdict == "GREEN":
        return True, f"the vacuity gate ran and returned GREEN ({seen})"
    if inputs == "success" and run == "false" and build == "skipped" and not verdict:
        return True, f"no input of the Lean build changed, so there is nothing to gate ({seen})"
    return False, (f"no GREEN verdict from the vacuity gate ({seen}). Read the step 'Vacuity census and gate' of "
                   f"the build job: its summary names each RED line, or the build stopped before it")

FIXTURES = [  # (files, expected)
    (["docs/RESULTS.md", "papers/flagship/main.tex", ".prose-lean-reads"], "SKIP"),
    (["docs/CATALOGUE.md", "docs/methods-catalogue.tsv", "scripts/results_catalogue.py"], "SKIP"),
    (["Salt/MaynardK/MvJGen.lean"], "RUN"),
    (["Salt.lean"], "RUN"),
    (["Salt/Fulcrum/All.lean", "docs/RESULTS.md"], "RUN"),
    (["lakefile.lean"], "RUN"), (["lakefile.toml"], "RUN"), (["lake-manifest.json"], "RUN"), (["lean-toolchain"], "RUN"),
    (["docs/blueprints/brun-guide.md"], "RUN"),
    (["scripts/blueprint_lint.py"], "RUN"),
    (["scripts/vacuity_census.py"], "RUN"), (["scripts/vacuity/baseline-theorems.tsv"], "RUN"),
    (["scripts/vacuity/Census.lean.in"], "RUN"), (["scripts/vacuity_helper.py"], "SKIP"),
    # the free-constant gate is a TEXT check run by the Docs gates: an edit of its baseline or its script starts no Lean build
    (["scripts/free_constants_baseline.tsv"], "SKIP"), (["scripts/check_free_constants.py"], "SKIP"),
    ([".github/workflows/lean_action_ci.yml"], "RUN"),
    ([".github/workflows/scrub.yml"], "SKIP"),
    (["README.md", "LICENSE"], "SKIP"),
]

# The events that always build. Written as ONE string on purpose: scripts/check_selftest_block.py is a text test, and
# an event name quoted by itself, in a file that also quotes the program `changed_files` calls, reads to it as a
# self-test that writes through version control. No arm of this self-test runs it.
ALWAYS_BUILD = "push schedule workflow_dispatch".split()

RUN_FIXTURES = [  # (event, changed files, build runs?)
    ("pull_request", ["docs/RESULTS.md", "README.md"], False),
    ("pull_request", ["docs/RESULTS.md", "Salt/MR/X.lean"], True),
    ("pull_request", ["scripts/vacuity/baseline-bundles.tsv"], True),
    ("pull_request", [], True),                       # no change list is not "nothing changed"
] + [(event, ["docs/RESULTS.md"], True) for event in ALWAYS_BUILD]  # main builds on every one of its events, as before

CONTEXT_FIXTURES = [  # (inputs result, run, build result, verdict output, passes?, label)
    ("success", "true", "success", "GREEN", True, "the gate ran green"),
    ("success", "false", "skipped", "", True, "no input changed, build skipped"),
    # ⛔ THE CASE THAT MUST NEVER PASS: the gate ran RED. Its step is continue-on-error, so `build` reads success.
    ("success", "true", "success", "", False, "THE PLANT: gate RED, build success, no verdict"),
    ("success", "true", "success", "RED", False, "a verdict that is not GREEN"),
    ("success", "true", "failure", "", False, "build or lint failed: the gate never ran"),
    ("success", "true", "cancelled", "", False, "build cancelled or timed out"),
    ("success", "true", "skipped", "", False, "build skipped although it should have run"),
    ("failure", "", "skipped", "", False, "the decision failed and nothing built"),
    ("failure", "", "success", "", False, "the decision failed, the gate gave no verdict"),
    ("failure", "", "success", "GREEN", True, "the decision failed, the gate ran green anyway"),
    ("cancelled", "", "skipped", "", False, "the run was cancelled"),
    ("failure", "false", "skipped", "", False, "a failed decision's `false` is not believed"),
    ("success", "false", "success", "", False, "said skip, yet build ran and gave no verdict"),
    ("", "", "", "", False, "nothing at all"),
]

def self_test(path=WF):
    pats = load_patterns(path); fails = 0; arms = 0
    def arm(ok, text):
        nonlocal fails, arms
        arms += 1; fails += (not ok)
        print(f"{'PASS' if ok else 'FAIL'}  {text}")
    for files, want in FIXTURES:
        got, hits = decide(files, pats)
        arm(got == want, f"{want:4s} {files}" + (f"  via {hits[0][1]}" if hits else ""))
    # MUTANT (red backwards): the list without the Lean glob must stop seeing a Lean file.
    got, _ = decide(["Salt/MaynardK/MvJGen.lean"], [p for p in pats if p != "**/*.lean"])
    arm(got == "SKIP", f"MUTANT: without '**/*.lean' a Lean file reads {got} (must be SKIP, so the arm is load-bearing)")
    # MUTANT (red backwards): the list without the vacuity census's directory glob must stop seeing a baseline list.
    got, _ = decide(["scripts/vacuity/baseline-theorems.tsv"], [p for p in pats if p != "scripts/vacuity/**"])
    arm(got == "SKIP", f"MUTANT: without 'scripts/vacuity/**' a baseline list reads {got} (must be SKIP, so the arm is load-bearing)")
    # the list itself must carry the four inputs the helm named
    for must in ("**/*.lean", "lakefile.*", "lake-manifest.json", "lean-toolchain"):
        arm(must in pats, f"list carries {must!r}")
    # and the vacuity census's own two inputs (its tool, and its baseline lists and templates)
    for must in ("scripts/vacuity_census.py", "scripts/vacuity/**"):
        arm(must in pats, f"list carries {must!r}")
    # no trigger filter: a filtered workflow reports no check, and a required check that never reports blocks its PR
    with open(path, encoding="utf-8") as f:
        filtered = [ln.strip() for ln in f if re.match(r"^\s+paths(-ignore)?:", ln)]
    arm(not filtered, f"the workflow's triggers carry no paths filter (found {filtered})")
    for event, files, want in RUN_FIXTURES:
        got = decide_run(event, files, pats)
        arm(got == want, f"run={str(want).lower():5s} {event} {files}")
    for inputs, run, build, verdict, want, label in CONTEXT_FIXTURES:
        got, _ = context(inputs, run, build, verdict)
        arm(got == want, f"context {'passes' if want else 'FAILS '} {label}")
    print(LIMITS)
    print(f"self-test: {fails} FAIL over {arms} arms")
    return 1 if fails else 0

def main():
    ap = argparse.ArgumentParser(description=" ".join(__doc__.split("\n")[0:2]))
    ap.add_argument("--files", nargs="*", default=None)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--decide", metavar="EVENT", help="print run=true|false for $GITHUB_OUTPUT")
    ap.add_argument("--context", action="store_true", help="pass or fail the always-reporting check")
    ap.add_argument("--workflow", default=WF)
    a = ap.parse_args()
    if a.self_test: return self_test(a.workflow)
    if a.context:
        got = [os.environ.get(k, "") for k in ("INPUTS_RESULT", "RUN", "BUILD_RESULT", "VERDICT")]
        ok, why = context(*got)
        print(f"vacuity check: {'PASS' if ok else 'FAIL'}: {why}")
        return 0 if ok else 1
    if a.decide:
        pats = load_patterns(a.workflow)
        files = changed_files() if a.decide == "pull_request" else []
        run = decide_run(a.decide, files, pats)
        # stdout is $GITHUB_OUTPUT: one line, nothing else
        print(f"run={'true' if run else 'false'}")
        print(f"decide: {a.decide}, {len(files)} changed path(s), build {'RUNS' if run else 'is SKIPPED'}", file=sys.stderr)
        return 0
    if a.files is None: ap.error("give --files, --decide, --context or --self-test")
    verdict, hits = decide(a.files, load_patterns(a.workflow))
    print(f"{verdict}  ({len(a.files)} changed path(s); {len(hits)} match(es)" + (f", first {hits[0][0]} via {hits[0][1]}" if hits else "") + ")")
    print(LIMITS)
    return 0 if verdict == "RUN" else 1

if __name__ == "__main__":
    sys.exit(main())
