#!/usr/bin/env python3
"""lean_ci_paths_check.py — the two decisions of `.github/workflows/lean_action_ci.yml` that need no Lean:
does the `build` job run, and does the always-reporting vacuity check pass.

DOES BUILD RUN (the workflow's `inputs` job). A push, the nightly and a manual run always build. A pull_request
builds iff a path it changes against the commit it is merged onto (HEAD^1 of the merge ref) matches the
LEAN_CI_PATHS list, or the change list comes out empty. The patterns follow GitHub's documented path-filter
semantics: a pattern matches the WHOLE path; `*` matches any run of characters except `/`; `**` matches any run
including `/`, and a leading `**/` also matches zero directories; `?` matches one character that is not `/`.
The list is READ FROM THE WORKFLOW FILE, never typed here.

DOES THE REACH CENSUS WALK WHAT THIS RUN BUILT (the workflow's `census` job). On a pull_request, iff `build` runs and a
changed path matches the `paths:` list of `.github/workflows/reach_census.yml`, which is read from that file. The run that
file's own trigger starts asks the same `--decide`, and stops when it reads run=true: one census a pull request.

DOES THE VACUITY CHECK PASS (the workflow's `vacuity` job). On positive evidence only: the gate's own step
wrote verdict=GREEN, or a successful decision said no input changed and `build` was skipped. A red gate, an
unmeasured one, a failed or cancelled build, a failed decision: each fails.

  python3 scripts/lean_ci_paths_check.py --files docs/RESULTS.md papers/x.tex   -> SKIP  (rc 1)
  python3 scripts/lean_ci_paths_check.py --files Salt/Foo.lean docs/RESULTS.md  -> RUN   (rc 0)
  python3 scripts/lean_ci_paths_check.py --decide pull_request                  -> run=true|false, census=true|false  (rc 0)
  python3 scripts/lean_ci_paths_check.py --context        (reads INPUTS_RESULT RUN BUILD_RESULT VERDICT; rc 0 | 1)
      on a FAIL it also prints `::error title=no census verdict: <step> failed::<why>` and appends the same words to
      $GITHUB_STEP_SUMMARY; <step> is the first step of the `build` job that stopped, read from $JOBS_JSON
  python3 scripts/lean_ci_paths_check.py --self-test                            -> rc 0 iff every arm holds

WHY A RED SAYS SO. The job's name is one literal, never an expression: a required context is matched by name, and a
name that moved with the outcome would leave the required context unreported on a red. The reason travels as a
workflow ERROR ANNOTATION on the no-verdict path and in the step summary. The step is read from the jobs of THIS run
(the workflow fetches them into $JOBS_JSON); unset, unreadable or without a failed step it reads "an earlier step (not
readable)", unless `build` succeeded (then it is the census step: that step is `continue-on-error`, and the REST jobs
API reports a failed one as conclusion `success`, so it is named by deduction; measured on run 48524784845, whose step
"Vacuity census and gate" read completed/success while its log ended `Process completed with exit code 1`), and the
verdict never depends on it. The title has a colon in it, so the property is escaped as the actions toolkit's
escapeProperty does (% \\r \\n : ,), the data as escapeData does (% \\r \\n).

LIMITS, printed beside every verdict: GitHub is not called; the job wiring (`needs`, `if`, job outputs,
`continue-on-error`) is the workflow's and no arm here runs it, but the lines that make a red bind are pinned as LIVE
TEXT (job_shape reads the workflow's structure: a whole-line or trailing comment does not satisfy an arm, and a key
counts only at its own depth), which is not the shell's semantics (a gate line inside a dead branch would read as
present). The KEY SETS of the census step, the verdict step, the vacuity job, the build job and the workflow's top
level are pinned exactly, as written, so a key ADDED beside a pinned value (`shell:`, `continue-on-error:`, `if:`,
`env:`, `defaults:`, in any spelling) fails an arm; keys inside the other steps and jobs, and the CONTENTS of the
workflow's own `env:`, are not read; the annotation is checked against the toolkit's escaping rules as written down here, not read back from the
check run.
"""
import argparse, contextlib, io, json, os, re, subprocess, sys, tempfile

WF = ".github/workflows/lean_action_ci.yml"
REACH_WF = ".github/workflows/reach_census.yml"
LIMITS = ("LIMITS: documented path semantics reproduced, GitHub not called; the workflow's job wiring is not run here, only "
          "its binding lines are pinned as live text (a comment does not count; the shell's semantics are not read), and the "
          "key sets of the census step, the verdict step, the vacuity job, the build job and the workflow's top level are "
          "pinned exactly, so an added key fails in any spelling; keys inside the other steps and jobs, and the contents "
          "of the workflow's own `env:` (a `BASH_ENV` there passes), are not read; "
          "the annotation is pinned to the toolkit's escaping rules as documented, not read back from a check run")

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

def load_reach_paths(path=REACH_WF):
    """The `paths:` list of the reach census's `pull_request:` trigger, read as text: one single-quoted pattern a line.
    A line inside the list in any other form that YAML takes (double quotes, no quotes, a comment behind the item) is
    refused by name: a list cut short there would send a change of the paths behind it to neither road."""
    pats, at = [], None
    with open(path, encoding="utf-8") as f:
        for line in f:
            text = line.strip()
            if at is None:
                if line.rstrip() == "  pull_request:": at = "trigger"
            elif at == "trigger":
                if line.rstrip() == "    paths:": at = "paths"
                elif text and not text.startswith("#"): break
            else:
                if not text or text.startswith("#"): continue
                m = re.match(r"^      - '([^']+)'$", line.rstrip())
                if m: pats.append(m.group(1)); continue
                if text.startswith("-") or len(line) - len(line.lstrip()) > 4:
                    raise SystemExit(f"{path}: a line of the pull_request paths that this reader cannot read: {text!r} "
                                     "(write each as `      - 'pattern'`, a comment on a line of its own)")
                break
    if not pats:
        raise SystemExit(f"no pull_request paths in {path}")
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

def decide_census(event, files, pats, reach_pats):
    """Does this run's `census` job walk the build? A pull_request's does when `build` runs and a changed path is one
    of the census's own. Any other event answers False here: a dispatch asks by its input, and main has its nightly."""
    if event != "pull_request" or not decide_run(event, files, pats):
        return False
    return not files or decide(files, reach_pats)[0] == "RUN"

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

UNKNOWN_STEP = "an earlier step (not readable)"
CENSUS_STEP = "Vacuity census and gate"              # the one step that writes the verdict; the workflow arm pins this name
BUILD_JOB = "build"                                   # the job whose steps are read; it has no `name:`, so its name is its key
STOP_CONCLUSIONS = ("failure", "timed_out", "cancelled")  # in this order of preference

def failed_build_step(jobs):
    """The name of the step of the job `build` that stopped it, from the body of
    GET /repos/{owner}/{repo}/actions/runs/{run_id}/jobs (a parsed dict): the lowest-numbered step whose conclusion is
    `failure`, else `timed_out`, else `cancelled`; None when there is none, when there is no `build` job, when the
    step has no name, and on any input that is not that document. Pure and never raises: it runs on the path of a red check."""
    if not isinstance(jobs, dict) or not isinstance(jobs.get("jobs"), list):
        return None
    def number(step):
        n = step.get("number")
        return n if isinstance(n, int) and not isinstance(n, bool) else float("inf")
    for job in jobs["jobs"]:
        if not isinstance(job, dict) or job.get("name") != BUILD_JOB or not isinstance(job.get("steps"), list):
            continue
        steps = sorted((s for s in job["steps"] if isinstance(s, dict)), key=number)
        for want in STOP_CONCLUSIONS:
            for step in steps:
                if step.get("conclusion") == want:
                    name = step.get("name")
                    return name if isinstance(name, str) and name else None
    return None

def escape_data(s):
    """The data part of a workflow command, as the actions toolkit's escapeData writes it: % \\r \\n."""
    return str(s).replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")

def escape_property(s):
    """A property value (the `title=`), as escapeProperty writes it: the data escapes and also `:` and `,`.
    A title with a colon in it, unescaped, ends the command early; a comma starts a second property."""
    return escape_data(s).replace(":", "%3A").replace(",", "%2C")

def no_verdict_texts(step, detail):
    """(annotation, summary) for a check that has no verdict. The annotation is the workflow command
    `::error title=no census verdict: <step> failed::<detail>`, escaped; the summary is the same words in one
    plain line. A step that is None or empty reads as UNKNOWN_STEP, so the title keeps its literal form."""
    name = step if isinstance(step, str) and step else UNKNOWN_STEP
    words = f"no census verdict: {name} failed"
    annotation = f"::error title={escape_property(words)}::{escape_data(detail)}"
    return annotation, re.sub(r"[\r\n]+", " ", f"{words}: {detail}")

def read_jobs_json(path):
    """The parsed jobs document at `path`, or None when it cannot be read or is not JSON."""
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError, RecursionError):
        return None

def announce_no_verdict(why):
    """On a FAIL: the annotation to stdout (the runner reads workflow commands there) and the same words to the step
    summary. The step is named from $JOBS_JSON (the workflow writes the API's answer there); unset or unreadable, it is
    UNKNOWN_STEP, EXCEPT when `build` succeeded: the census step is `continue-on-error`, and Actions' expression
    contexts and the REST jobs API both report such a step's conclusion as success though its outcome is failure
    (measured on run 48524784845: the step "Vacuity census and gate" read completed/success while its log ended
    `Process completed with exit code 1`). So on a census red the lookup finds no failed step and this deduction is
    the path that names it: the census step alone writes the verdict, so a succeeded `build` with no GREEN verdict
    stopped THERE and the step is CENSUS_STEP. Nothing here decides the verdict."""
    path = os.environ.get("JOBS_JSON", "")
    step = failed_build_step(read_jobs_json(path)) if path else None
    if step is None and os.environ.get("BUILD_RESULT") == "success":
        step = CENSUS_STEP
    annotation, summary = no_verdict_texts(step, why)
    sys.stdout.flush()
    sys.stdout.buffer.write((annotation + "\n").encode("utf-8", "replace"))  # UTF-8 whatever the console's encoding is
    sys.stdout.buffer.flush()
    target = os.environ.get("GITHUB_STEP_SUMMARY", "")
    if target:
        try:
            with open(target, "a", encoding="utf-8", errors="replace") as f:
                f.write(summary + "\n")
        except OSError as e:
            print(f"vacuity check: the step summary could not be written ({type(e).__name__})", file=sys.stderr)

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
    # the script that decides whether `build` runs and passes the check is itself an input: a PR that edits only it must
    # build, or its GREEN path runs live only at the next Lean PR
    (["scripts/lean_ci_paths_check.py"], "RUN"),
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

CENSUS_FIXTURES = [  # (event, changed files, the census job walks this run's build?)
    ("pull_request", ["Salt/MR/X.lean"], True),
    ("pull_request", ["docs/RESULTS.md", "SaltC1/MaynardK/X.lean"], True),
    ("pull_request", ["docs/RESULTS.md"], False),                      # no build here: the census file's own run walks
    ("pull_request", ["scripts/vacuity/baseline-bundles.tsv"], False),  # a build, and nothing that the census reads
    ("pull_request", ["scripts/vacuity_census.py", "docs/RESULTS.md"], True),
    ("pull_request", [], True),                                        # no change list is not "nothing changed"
] + [(event, ["Salt/MR/X.lean"], False) for event in ALWAYS_BUILD]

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

def _step(name, number, conclusion):
    return {"name": name, "status": "completed", "conclusion": conclusion, "number": number}

def _jobs(*jobs):  # the body of GET /repos/{owner}/{repo}/actions/runs/{run_id}/jobs, cut to the fields this reads
    return {"total_count": len(jobs), "jobs": [{"name": n, "status": "completed", "steps": s} for n, s in jobs]}

# A `build` job as the API lists it: every step has a `number`, and the list is in that order unless a fixture says not.
_LINT = "Blueprint lint (docs↔code + axiom audit)"
_CENSUS = CENSUS_STEP
_UPTO_LINT = [_step("Set up job", 1, "success"), _step("Free runner disk space", 2, "success"),
              _step("Run actions/checkout@v5", 3, "success"), _step("Restore salt build cache", 4, "success"),
              _step("Run leanprover/lean-action@v1", 5, "success")]
_CENSUS_RED = _UPTO_LINT + [_step(_LINT, 6, "success"), _step("Save salt build cache (default branch only)", 7, "skipped"),
                            _step(_CENSUS, 8, "failure"), _step("Upload the vacuity census tables", 9, "success")]
_LINT_RED = _UPTO_LINT + [_step(_LINT, 6, "failure"), _step("Save salt build cache (default branch only)", 7, "skipped"),
                          _step(_CENSUS, 8, "skipped"), _step("Upload the vacuity census tables", 9, "success")]
_ALL_GREEN = _UPTO_LINT + [_step(_LINT, 6, "success"), _step(_CENSUS, 8, "success")]
_INPUTS = ("which build inputs changed", [_step("Set up job", 1, "success"), _step("Decide whether the build runs", 3, "failure")])

STEP_FIXTURES = [  # (label, the jobs document, the step named or None)
    ("the census step stopped", _jobs(_INPUTS, ("build", _CENSUS_RED)), _CENSUS),
    ("the lint step stopped, an earlier step than the census", _jobs(("build", _LINT_RED)), _LINT),
    ("a step name is returned whole, spaces and parentheses kept", _jobs(("build", [_step("Run a (b) c", 1, "failure")])), "Run a (b) c"),
    ("the lowest NUMBER wins, not the first listed", _jobs(("build", [_step("later", 7, "failure"), _step("earlier", 2, "failure"), _step("ok", 1, "success")])), "earlier"),
    ("a failure beats a lower-numbered cancelled and timed_out step",
     _jobs(("build", [_step("c", 1, "cancelled"), _step("t", 2, "timed_out"), _step("f", 9, "failure")])), "f"),
    ("timed_out beats a lower-numbered cancelled step", _jobs(("build", [_step("c", 1, "cancelled"), _step("t", 5, "timed_out")])), "t"),
    ("timed_out alone", _jobs(("build", [_step("ok", 1, "success"), _step("slow", 2, "timed_out")])), "slow"),
    ("cancelled alone", _jobs(("build", [_step("ok", 1, "success"), _step("stopped", 2, "cancelled"), _step("after", 3, "skipped")])), "stopped"),
    ("no step failed", _jobs(("build", _ALL_GREEN)), None),
    ("skipped and in-progress steps are not failures", _jobs(("build", [_step("a", 1, "skipped"), {"name": "b", "status": "in_progress", "conclusion": None, "number": 2}])), None),
    ("no build job at all", _jobs(_INPUTS, ("the vacuity gate is green, or no Lean input changed", [_step("x", 1, "failure")])), None),
    ("another job's failed step is not the build's", _jobs(_INPUTS, ("build", _ALL_GREEN)), None),
    ("a job whose name only contains build is not build", _jobs(("rebuild", [_step("x", 1, "failure")]), ("build (x)", [_step("y", 1, "failure")])), None),
    ("a step with no number sorts after the numbered ones", _jobs(("build", [{"name": "nonum", "conclusion": "failure"}, _step("num", 4, "failure")])), "num"),
    ("a step with no number is still found when it is the only one", _jobs(("build", [{"name": "nonum", "conclusion": "failure"}])), "nonum"),
]

MALFORMED_JOBS = [  # (label, a document that is not the API's)
    ("None", None), ("an empty string", ""), ("a string", "not json"), ("a list", []), ("a number", 7), ("an empty object", {}),
    ("jobs is null", {"jobs": None}), ("jobs is a string", {"jobs": "x"}), ("jobs holds non-objects", {"jobs": [1, None, "build"]}),
    ("the build job has no steps key", {"jobs": [{"name": "build"}]}), ("steps is null", {"jobs": [{"name": "build", "steps": None}]}),
    ("steps holds non-objects", {"jobs": [{"name": "build", "steps": [None, 3, "x"]}]}),
    ("the failed step has no name", {"jobs": [{"name": "build", "steps": [{"conclusion": "failure", "number": 1}]}]}),
    ("the failed step's name is a number", {"jobs": [{"name": "build", "steps": [{"name": 5, "conclusion": "failure", "number": 1}]}]}),
    ("the failed step's name is empty", {"jobs": [{"name": "build", "steps": [{"name": "", "conclusion": "failure", "number": 1}]}]}),
    ("numbers are strings and bools", {"jobs": [{"name": "build", "steps": [{"name": "a", "conclusion": "success", "number": "1"}, {"name": "b", "conclusion": "success", "number": True}]}]}),
]

# Step names the escaping must survive: each is a way to end the title early, add a property or break the line.
NASTY_STEPS = ["Vacuity census and gate", "a%b", "a,b", "a:b", "a::b", "a\nb", "a\r\nb", "%0A", "%3A%2C%25", "x,title=y", "x::error::y",
               "tail%", "Blueprint lint (docs↔code + axiom audit)"]
NASTY_DETAIL = "no GREEN verdict (inputs=success run=true): 50% of it,\nsecond::line\r\nthird %0A"

def parse_command(line):
    """A workflow command as the runner reads it: (command, {property: value}, data), or None when the line is not one.
    The runner splits at the first `::` after the opening one, the properties at `,` and then at the first `=`, and
    unescapes `%25` LAST. Written here from the actions toolkit's rules, so the builders are read by a second hand."""
    if not line.startswith("::") or "\n" in line or "\r" in line:
        return None
    head, sep, data = line[2:].partition("::")
    if not sep:
        return None
    cmd, _, rest = head.partition(" ")
    def un(s, props):
        for a, b in [("%0D", "\r"), ("%0A", "\n")] + ([("%3A", ":"), ("%2C", ",")] if props else []) + [("%25", "%")]:
            s = s.replace(a, b)
        return s
    props = {}
    for kv in (rest.split(",") if rest else []):
        k, eq, v = kv.partition("=")
        if not eq:
            return None
        props[k] = un(v, True)
    return cmd, props, un(data, False)

CONTEXT_ENV = ("INPUTS_RESULT", "RUN", "BUILD_RESULT", "VERDICT", "JOBS_JSON", "GITHUB_STEP_SUMMARY")
RED_ENV = {"INPUTS_RESULT": "success", "RUN": "true", "BUILD_RESULT": "success", "VERDICT": ""}  # THE PLANT: gate RED, no verdict

def run_context(extra):
    """`--context` in a subprocess with ONLY the named variables set (the runner's own VERDICT, GITHUB_STEP_SUMMARY and
    the rest are dropped, or a self-test run inside the vacuity job would write to that job's own summary)."""
    env = {k: v for k, v in os.environ.items() if k not in CONTEXT_ENV}
    env.update(extra)
    p = subprocess.run([sys.executable, os.path.abspath(__file__), "--context"], env=env, capture_output=True)
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")

def job_lines(path, job):
    """One job of the workflow read as text: the lines under `  <job>:` up to the next two-space key, comments dropped."""
    out, inside = [], False
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not inside:
                inside = line == f"  {job}:"
                continue
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            if len(line) - len(line.lstrip()) <= 2:
                break
            out.append(line)
    return out

def job_name(path, job):
    """The job's `name:` as written (one pair of quotes removed), or None when the job has none or does not exist."""
    for line in job_lines(path, job):
        m = re.match(r"^    name:\s*(.*?)\s*$", line)
        if m:
            v = m.group(1)
            return v[1:-1] if len(v) > 1 and v[0] == v[-1] and v[0] in "'\"" else v
    return None

def cut_comment(s):
    """`s` without a trailing ` # comment`. A `#` inside a quoted string is cut too: an arm that reads such a line then
    fails to match (the safe direction); it never matches wrongly."""
    return re.sub(r"\s+#.*$", "", s).rstrip()

def job_shape(path, job):
    """One job of the workflow read as STRUCTURE, so that a pinned line has to be LIVE: a whole-line comment is gone
    (job_lines), a trailing one is cut (cut_comment), and a key counts only at its own depth. Returns
    {"keys": {job-level key: scalar}, "maps": {job-level key: {child: scalar}},
     "steps": [{"keys": {key: scalar}, "maps": {key: {child: scalar}}, "run": [command lines of a `run: |` block]}]}.
    A reader for THIS file's shapes (scalars, one level of mapping, `run:` blocks), not a YAML parser: a shape it does not
    know reads as absent, and an arm that pins that shape then fails."""
    shape = {"keys": {}, "maps": {}, "steps": []}
    section = step = mapkey = None
    run_open = False
    for raw in job_lines(path, job):
        ind, text = len(raw) - len(raw.lstrip()), cut_comment(raw.strip())
        if not text:
            continue
        if ind == 4:                                   # a key of the job itself
            key, _, val = text.partition(":")
            section, step, mapkey, run_open = key, None, None, False
            if val.strip():
                shape["keys"][key] = val.strip()
            elif key != "steps":
                shape["maps"][key] = {}
            continue
        if section == "steps":
            if ind == 6 and text.startswith("- "):     # a step: its first key shares the dash's line
                step = {"keys": {}, "maps": {}, "run": []}
                shape["steps"].append(step)
                mapkey, run_open = None, False
                text, ind = text[2:], 8
            if step is None:
                continue
            if ind == 8:                               # a key of the step
                key, _, val = text.partition(":")
                val = val.strip()
                mapkey, run_open = None, False
                if key == "run" and val[:1] in ("|", ">"):
                    run_open = True
                elif not val:
                    step["maps"][key] = {}
                    mapkey = key
                else:
                    step["keys"][key] = val
            elif ind > 8 and run_open:                 # a command line of `run: |`
                step["run"].append(text)
            elif ind == 10 and mapkey:                 # a child of `with:` or `env:`
                key, _, val = text.partition(":")
                step["maps"][mapkey][key.strip()] = val.strip()
        elif ind == 6 and section in shape["maps"]:    # a child of `outputs:` or `permissions:`
            key, _, val = text.partition(":")
            shape["maps"][section][key.strip()] = val.strip()
    return shape

HANDED = "salt-build-${{ github.sha }}"        # the artifact's name, on both sides of the hand-over
WANTS_CENSUS = "${{ github.event_name == 'pull_request' || inputs.census }}"
VACUITY_JOB = "vacuity"
VACUITY_CONTEXT = "the vacuity gate is green, or no Lean input changed"   # a required context is matched by this name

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
    # and the script that reads this list and decides the check, so an edit of it is built before it is trusted
    arm("scripts/lean_ci_paths_check.py" in pats, "list carries 'scripts/lean_ci_paths_check.py' (the decider is an input of what it decides)")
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
    # --- the no-verdict annotation: WHICH build step stopped, and the line that carries it -----------------------
    for label, doc, want in STEP_FIXTURES:
        arm(failed_build_step(doc) == want, f"step finder: {label} -> {want!r}")
    for label, doc in MALFORMED_JOBS:
        try:
            got = failed_build_step(doc)
        except Exception as e:  # the finder must never raise: it runs on the path of a red check
            got = f"raised {type(e).__name__}"
        arm(got is None, f"step finder: malformed input ({label}) reads as no step and does not raise (got {got!r})")
    arm(escape_data("%,:\r\n") == "%25,:%0D%0A", "escape_data: % \\r \\n only; a colon and a comma stay as they are")
    arm(escape_property("%,:\r\n") == "%25%2C%3A%0D%0A", "escape_property: % \\r \\n and also : and ,")
    arm(escape_property("%3A") == "%253A", "escape_property: % is escaped FIRST, so a literal %3A does not read back as a colon")
    ann, summ = no_verdict_texts("Vacuity census and gate", "no GREEN verdict (inputs=success)")
    arm(ann == "::error title=no census verdict%3A Vacuity census and gate failed::no GREEN verdict (inputs=success)",
        f"annotation for a plain step name is exactly the pinned line (got {ann!r})")
    arm(summ == "no census verdict: Vacuity census and gate failed: no GREEN verdict (inputs=success)",
        f"summary line for a plain step name is exactly the same words, unescaped (got {summ!r})")
    for unknown in (None, ""):
        ann, summ = no_verdict_texts(unknown, "why")
        arm(ann == f"::error title=no census verdict%3A {UNKNOWN_STEP} failed::why" and summ == f"no census verdict: {UNKNOWN_STEP} failed: why",
            f"an unknown step ({unknown!r}) still gives the literal title with {UNKNOWN_STEP!r}")
    ann, summ = no_verdict_texts("a%b,c:d\ne", "100% sure: a, b\nnext")
    arm(ann == "::error title=no census verdict%3A a%25b%2Cc%3Ad%0Ae failed::100%25 sure: a, b%0Anext",
        f"a step name with % , : and a newline is escaped in the title and the detail in the data (got {ann!r})")
    arm(summ.startswith("no census verdict: a%b,c:d") and summ.endswith("next") and "\n" not in summ and "\r" not in summ,
        f"the summary stays ONE line when the step name or the detail holds a newline (got {summ!r})")
    for step in NASTY_STEPS:
        ann, _ = no_verdict_texts(step, NASTY_DETAIL)
        got = parse_command(ann)
        want = ("error", {"title": f"no census verdict: {step} failed"}, NASTY_DETAIL)
        arm(got == want, f"annotation round-trips through the runner's parse: one command, one property, the same title and data (step {step!r})")
    # --- `--context` end to end: the annotation reaches stdout and the step summary, the verdict stays the same ------
    with tempfile.TemporaryDirectory() as tmp:
        def put(name, text):
            p = os.path.join(tmp, name)
            with open(p, "w", encoding="utf-8") as f:
                f.write(text)
            return p
        census, lint = put("census.json", json.dumps(_jobs(_INPUTS, ("build", _CENSUS_RED)))), put("lint.json", json.dumps(_jobs(("build", _LINT_RED))))
        green, junk = put("green.json", json.dumps(_jobs(("build", _ALL_GREEN)))), put("junk.json", "{not json")
        _, why = context(*(RED_ENV[k] for k in ("INPUTS_RESULT", "RUN", "BUILD_RESULT", "VERDICT")))
        def drive(jobs_json, summary="new"):
            extra = dict(RED_ENV)
            if jobs_json is not None:
                extra["JOBS_JSON"] = jobs_json
            if summary == "new":
                summary = put(f"summary-{len(os.listdir(tmp))}.md", "")
            if summary is not None:
                extra["GITHUB_STEP_SUMMARY"] = summary
            rc, out, err = run_context(extra)
            lines = [ln for ln in out.split("\n") if ln.startswith("::error")]
            text = open(summary, encoding="utf-8").read() if summary and os.path.isfile(summary) else None
            return rc, out, lines, text
        rc, out, lines, text = drive(census)
        arm(rc == 1 and out.split("\n")[0] == f"vacuity check: FAIL: {why}", f"--context FAIL: rc 1 and the existing FAIL line, byte for byte (rc {rc})")
        arm(lines == [f"::error title=no census verdict%3A {_CENSUS} failed::{escape_data(why)}"] and
            lines[0].startswith("::error title=no census verdict%3A Vacuity census and gate failed::"),
            f"--context FAIL: ONE annotation line on stdout, titled with the census step {lines!r}")
        arm(text == f"no census verdict: {_CENSUS} failed: {why}\n", f"--context FAIL: the same words are appended to GITHUB_STEP_SUMMARY (got {text!r})")
        rc, out, lines, text = drive(lint)
        arm(rc == 1 and len(lines) == 1 and lines[0].startswith("::error title=no census verdict%3A " + _LINT + " failed::"),
            f"--context FAIL: the lint step is named when it stopped first, and its non-ASCII name survives to stdout (rc {rc}, {lines!r})")
        env_ascii = dict(RED_ENV, JOBS_JSON=lint, GITHUB_STEP_SUMMARY=put("summary-ascii.md", ""), PYTHONIOENCODING="ascii", LC_ALL="C")
        rc, out, err = run_context(env_ascii)
        arm(rc == 1 and ("::error title=no census verdict%3A " + _LINT + " failed::") in out,
            f"--context FAIL: the annotation is written as UTF-8 whatever the console encoding (rc {rc}, err {err[-80:]!r})")
        for label, jobs_json in (("an unreadable JOBS_JSON", os.path.join(tmp, "absent.json")), ("an unset JOBS_JSON", None),
                                 ("a JOBS_JSON that is not JSON", junk), ("a jobs list with no failed build step", green),
                                 ("a JOBS_JSON that is a directory", tmp)):
            rc, out, lines, text = drive(jobs_json)
            arm(rc == 1 and lines == [f"::error title=no census verdict%3A {_CENSUS} failed::{escape_data(why)}"] and text == f"no census verdict: {_CENSUS} failed: {why}\n",
                f"--context FAIL with {label}: rc 1 and the CENSUS-step title (a succeeded build with no verdict stopped at the census step) on stdout and in the summary (rc {rc}, {lines!r})")
        for build in ("failure", "cancelled", "skipped"):
            _, why_b = context(RED_ENV["INPUTS_RESULT"], RED_ENV["RUN"], build, "")
            for label, jj in (("an unreadable JOBS_JSON", os.path.join(tmp, "absent.json")), ("no JOBS_JSON", None),
                              ("a jobs list with no stopped build step", green)):
                env_b = dict(RED_ENV, BUILD_RESULT=build)
                if jj is not None:
                    env_b["JOBS_JSON"] = jj
                rc, out, err = run_context(env_b)
                ann = [ln for ln in out.split("\n") if ln.startswith("::error")]
                arm(rc == 1 and ann == [f"::error title=no census verdict%3A {UNKNOWN_STEP} failed::{escape_data(why_b)}"],
                    f"--context FAIL, build {build}, {label}: the title stays UNKNOWN_STEP, the census step is NOT guessed (rc {rc}, {ann!r})")
        rc, out, err = run_context(dict(RED_ENV, BUILD_RESULT="failure", JOBS_JSON=lint))
        arm(rc == 1 and ("::error title=no census verdict%3A " + _LINT + " failed::") in out,
            f"--context FAIL, build failure with a stopped step in the jobs: that step is named, not the census step (rc {rc})")
        rc, out, lines, text = drive(census, summary=tmp)
        arm(rc == 1 and len(lines) == 1, f"--context FAIL with a GITHUB_STEP_SUMMARY that cannot be written: rc stays 1, the annotation still prints (rc {rc})")
        rc, out, lines, text = drive(census, summary=None)
        arm(rc == 1 and len(lines) == 1, f"--context FAIL with no GITHUB_STEP_SUMMARY: rc 1 and the annotation (rc {rc})")
        for label, env in (("the gate ran green", {"INPUTS_RESULT": "success", "RUN": "true", "BUILD_RESULT": "success", "VERDICT": "GREEN"}),
                           ("no input changed, build skipped", {"INPUTS_RESULT": "success", "RUN": "false", "BUILD_RESULT": "skipped", "VERDICT": ""})):
            summary = put(f"summary-pass-{len(os.listdir(tmp))}.md", "")
            rc, out, err = run_context(dict(env, JOBS_JSON=census, GITHUB_STEP_SUMMARY=summary))
            arm(rc == 0 and out.startswith("vacuity check: PASS: ") and "::error" not in out and "no census verdict" not in out
                and open(summary, encoding="utf-8").read() == "",
                f"--context PASS ({label}): rc 0, no ::error on stdout, nothing written to the summary (rc {rc})")
    # --- the context name: a required check is matched by it, so it is one literal on green and on red -----------
    name = job_name(path, VACUITY_JOB)
    arm(name == VACUITY_CONTEXT, f"the {VACUITY_JOB} job's name is exactly {VACUITY_CONTEXT!r} (got {name!r})")
    arm(name is not None and "${{" not in name, f"the {VACUITY_JOB} job's name carries no expression, so it cannot move with the outcome (got {name!r})")
    arm(any(l.strip() == "- name: " + CENSUS_STEP for l in job_lines(path, BUILD_JOB)),
        "the build job has a step named exactly CENSUS_STEP (the name a red check falls back to when the API hides the failure)")
    vac = job_lines(path, VACUITY_JOB)
    perm, in_perm = [], False
    for ln in vac:
        if ln == "    permissions:":
            in_perm = True
        elif in_perm and len(ln) - len(ln.lstrip()) <= 4:
            in_perm = False
        elif in_perm:
            perm.append(re.sub(r"\s+#.*$", "", ln.strip()))  # a trailing comment is not part of the grant
    arm(sorted(perm) == ["actions: read", "contents: read"], f"the {VACUITY_JOB} job reads actions and contents and writes nothing (got {perm})")
    fetch = [i for i, ln in enumerate(vac) if "actions/runs/${GITHUB_RUN_ID}/jobs" in ln]
    verdict = [i for i, ln in enumerate(vac) if "- name: Read the gate's verdict" in ln]
    arm(len(fetch) == 1 and len(verdict) == 1 and fetch[0] < verdict[0] and vac[fetch[0]].rstrip().endswith("|| true"),
        "the jobs of this run are fetched BEFORE the verdict step, and a failed fetch is tolerated (|| true)")
    arm("          JOBS_JSON: ${{ runner.temp }}/jobs.json" in vac and any('> "$RUNNER_TEMP/jobs.json"' in ln for ln in vac),
        "the fetch writes $RUNNER_TEMP/jobs.json and the verdict step is handed the same file as JOBS_JSON")
    # --- the wiring that makes a red BIND, pinned as LIVE text (job_shape: a comment does not satisfy an arm). Each arm
    #     names what a silent revert of its line would do; the self-test cannot run the workflow (see LIMITS). ------------
    inp, bld, vsh = job_shape(path, "inputs"), job_shape(path, BUILD_JOB), job_shape(path, VACUITY_JOB)
    def step_of(shape, name):
        found = [s for s in shape["steps"] if s["keys"].get("name") == name]
        return found[0] if len(found) == 1 else {"keys": {}, "maps": {}, "run": []}
    def checkout_depths(shape):
        return [s["maps"].get("with", {}).get("fetch-depth") for s in shape["steps"] if s["keys"].get("uses", "").startswith("actions/checkout@")]
    cen, rdv, dec = step_of(bld, CENSUS_STEP), step_of(vsh, "Read the gate's verdict"), step_of(inp, "Decide whether the build runs")
    cmds = cen["run"]
    GATE = 'python3 scripts/vacuity_census.py gate --head "$P/head" --base-ref HEAD^1 | tee -a "$GITHUB_STEP_SUMMARY"'
    GREEN_LINE = 'echo "verdict=GREEN" >> "$GITHUB_OUTPUT"'
    gate_at = [i for i, c in enumerate(cmds) if c.startswith("python3 scripts/vacuity_census.py gate")]
    green_at = [i for i, c in enumerate(cmds) if "verdict=GREEN" in c]
    set_o = [(i, re.match(r"^set\s+((?:-[A-Za-z]+\s+)*-[A-Za-z]*o)\s+pipefail$", c)) for i, c in enumerate(cmds)]
    pipefail_at = [i for i, m in set_o if m]
    errexit_at = [i for i, m in set_o if m and "e" in "".join(re.findall(r"-([A-Za-z]+)", m.group(1)))]
    arm(len(gate_at) == 1 and cmds[gate_at[0]] == GATE,
        f"the census step has ONE gate command and it is exactly {GATE!r}: no --report-only (a report-only gate exits 0 on a red), the ratchet's base HEAD^1, the output into the summary (got {[cmds[i] for i in gate_at]})")
    arm(len(green_at) == 1 and cmds[green_at[0]] == GREEN_LINE and green_at[0] == len(cmds) - 1 and bool(gate_at) and gate_at[0] < green_at[0],
        f"the verdict is written ONCE, by the census step's LAST command and after the gate (a verdict written before the gate is GREEN on a red) (got {[cmds[i] for i in green_at]} at {green_at} of {len(cmds)})")
    arm(len(pipefail_at) == 1 and bool(gate_at) and pipefail_at[0] < gate_at[0] and not any(re.match(r"^set\s+\+", c) for c in cmds),
        f"the census step sets pipefail before the gate and never unsets it (without it `| tee` returns tee's 0 and a red gate reaches the verdict line) (at {pipefail_at})")
    arm(errexit_at == pipefail_at and len(errexit_at) == 1,
        f"the census step's own `set` line carries -e beside pipefail: the runner's default shell gives -e, a `shell: bash {{0}}` on the step, its job or the workflow does not, and without -e the step runs on past a red gate to the verdict line (at {errexit_at}, pipefail at {pipefail_at})")
    # KEY SETS of the binding objects. The arms above pin VALUES; a KEY added beside them (`shell:`, `env:`,
    # `continue-on-error:`, `if:`) changes how a pinned line runs or whether its failure counts, and no value arm reads it.
    # job_shape puts a scalar key in `keys` and a mapping key (`env:`, `with:`, `defaults:`) in `maps`, so each set is
    # read over BOTH; a step's `run: |` block lands in neither.
    def key_set(obj):
        return sorted(set(obj["keys"]) | set(obj["maps"]))
    arm(key_set(cen) == ["continue-on-error", "id", "name", "timeout-minutes"],
        f"the census step carries exactly name, id, continue-on-error and timeout-minutes beside its `run: |` (a `shell:` drops -e or the bash it is written for, an `env:` or `if:` changes what runs) (got {key_set(cen)})")
    arm(key_set(rdv) == ["env", "name"],
        f"the verdict step carries exactly name and env beside its `run: |` (a `continue-on-error: true` or `if: ${{{{ false }}}}` there makes the {VACUITY_JOB} job green on every red) (got {key_set(rdv)})")
    arm(key_set(vsh) == ["if", "name", "needs", "permissions", "runs-on"],
        f"the {VACUITY_JOB} job carries exactly name, needs, if, runs-on and permissions beside its steps (a job-level `continue-on-error`, `defaults:` or `env:` is read by no value arm) (got {key_set(vsh)})")
    # The two places a shell for the census step can be set from above it are the workflow's top level and the build job,
    # each by a `defaults:` key. Both key sets are pinned EXACTLY, as written (quotes kept), so every spelling of an added
    # key fails: `defaults:`, `"defaults":`, `'defaults':`, a `? defaults` complex key, a `<<:` merge key.
    with open(path, encoding="utf-8") as f:
        top = sorted((ln.split(":", 1)[0] if ":" in ln else ln).strip() for ln in f
                     if ln.strip() and not ln[0].isspace() and not ln.startswith("#"))
    arm(top == ["concurrency", "env", "jobs", "name", "on", "permissions"],
        f"the workflow's top level carries exactly name, on, env, concurrency, permissions and jobs, so no `defaults:` (in any spelling) sets a shell for the census step from above (got {top})")
    arm(key_set(bld) == ["if", "needs", "outputs", "runs-on", "timeout-minutes"],
        f"the build job carries exactly needs, if, outputs, runs-on and timeout-minutes beside its steps, so no `defaults:` (in any spelling) sets a shell for the census step (got {key_set(bld)})")
    arm(bld["maps"].get("outputs", {}).get("vacuity") == "${{ steps.vacuity.outputs.verdict }}" and cen["keys"].get("id") == "vacuity",
        f"build's output `vacuity` reads the verdict of the census step, whose id is vacuity (a hard-wired value is GREEN on a red) (got {bld['maps'].get('outputs')}, id {cen['keys'].get('id')!r})")
    arm(cen["keys"].get("continue-on-error") == "true",
        f"the census step is continue-on-error (a red gate then leaves build, the cache save and cache retention as they were) (got {cen['keys'].get('continue-on-error')!r})")
    arm(vsh["keys"].get("if") == "${{ always() }}",
        f"the {VACUITY_JOB} job runs under `if: ${{{{ always() }}}}`: a skipped job satisfies a required check, and !cancelled() skips it on a cancel (got {vsh['keys'].get('if')!r})")
    arm(vsh["keys"].get("needs") == "[inputs, build]",
        f"the {VACUITY_JOB} job needs [inputs, build]: without build it reads a result that is not there (got {vsh['keys'].get('needs')!r})")
    arm(bld["keys"].get("if") == "${{ !cancelled() && needs.inputs.outputs.run != 'false' }}" and bld["keys"].get("needs") == "inputs",
        f"build needs inputs and is skipped only on an explicit `false` (a failed decision still builds) (got {bld['keys'].get('if')!r}, needs {bld['keys'].get('needs')!r})")
    arm(checkout_depths(bld) == ["2"] and checkout_depths(inp) == ["2"],
        f"build and inputs each check out ONE tree at depth 2: HEAD^1 is the ratchet's base and the changed-path list's base (got build {checkout_depths(bld)}, inputs {checkout_depths(inp)})")
    VERDICT_ENV = {"INPUTS_RESULT": "${{ needs.inputs.result }}", "RUN": "${{ needs.inputs.outputs.run }}", "BUILD_RESULT": "${{ needs.build.result }}",
                   "VERDICT": "${{ needs.build.outputs.vacuity }}", "JOBS_JSON": "${{ runner.temp }}/jobs.json"}
    arm(rdv["maps"].get("env") == VERDICT_ENV,
        f"the verdict step is handed exactly the five values --context reads, each from the job it names (got {rdv['maps'].get('env')})")
    arm(rdv["run"] == ["set -euo pipefail", "python3 scripts/lean_ci_paths_check.py --self-test", "python3 scripts/lean_ci_paths_check.py --context"],
        f"the verdict step runs the self-test and then --context, under set -euo pipefail, and nothing else (got {rdv['run']})")
    arm(inp["maps"].get("outputs", {}).get("run") == "${{ steps.decide.outputs.run }}" and dec["keys"].get("id") == "decide"
        and dec["run"] == ["set -euo pipefail", "python3 scripts/lean_ci_paths_check.py --self-test",
                           'python3 scripts/lean_ci_paths_check.py --decide "$GITHUB_EVENT_NAME" >> "$GITHUB_OUTPUT"'],
        f"inputs' output `run` is the decide step's, and that step runs the self-test and then --decide into $GITHUB_OUTPUT (got {inp['maps'].get('outputs')}, {dec['run']})")
    # --- the reach census on this run's build ------------------------------------------------------------------------
    try:
        reach_pats, unread = load_reach_paths(REACH_WF), ""
    except (SystemExit, OSError, ValueError) as e:
        reach_pats, unread = [], str(e)
    arm(not unread, f"the reach census's own path list is read whole (got {unread!r})")
    with open(REACH_WF, encoding="utf-8") as f:
        reach_text = f.read()
    with tempfile.TemporaryDirectory() as d:
        probe = os.path.join(d, "reach.yml")
        for form, item in (("double quotes", '      - "Salt.lean"\n'), ("no quotes", "      - Salt.lean\n"),
                           ("a comment behind the item", "      - 'Salt.lean' # the root\n"), ("an item at the key's own depth", "    - 'Salt.lean'\n")):
            with open(probe, "w", encoding="utf-8") as f:
                f.write(reach_text.replace("      - 'Salt.lean'\n", item))
            try:
                got = f"{len(load_reach_paths(probe))} paths"
            except SystemExit as e:
                got = str(e)
            arm(reach_text.count("      - 'Salt.lean'\n") == 1 and repr(item.strip()) in got,
                f"an item of that list in another form ({form}) is refused by name, never the end of the list (got {got!r})")
    # main() with a list that cannot be read: the Lean run's own answer stands, and the census walks what is built.
    def unreadable(path=REACH_WF):
        raise SystemExit("the list cannot be read")
    kept = {k: globals()[k] for k in ("load_reach_paths", "changed_files")}
    for event, files, want in (("pull_request", ["Salt.lean"], "run=true\ncensus=true\n"), ("pull_request", ["papers/x.tex"], "run=false\ncensus=false\n"),
                               ("schedule", [], "run=true\ncensus=false\n")):
        out, argv = io.StringIO(), sys.argv
        globals().update(load_reach_paths=unreadable, changed_files=lambda files=files: files)
        sys.argv = [argv[0], "--decide", event, "--workflow", path]
        try:
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
                main()
        except SystemExit as e:
            out.write(f"died: {e}")
        finally:
            sys.argv = argv; globals().update(kept)
        arm(out.getvalue() == want, f"--decide {event} on {files} with an unreadable census list prints {want!r} (got {out.getvalue()!r})")
    for must in ("Salt/**/*.lean", "SaltC1/**/*.lean", "docs/RESULTS.md", "scripts/o13_census.py", REACH_WF):
        arm(must in reach_pats, f"the reach census's own path list holds {must!r}")
    for event, files, want in CENSUS_FIXTURES:
        got = decide_census(event, files, load_patterns(path), reach_pats)
        arm(got is want, f"census on {event} {files}: want {want}, got {got}")
    cns = job_shape(path, "census")
    arm(key_set(cns) == ["if", "name", "needs", "permissions", "uses", "with"] and cns["keys"].get("uses") == "./" + REACH_WF
        and cns["keys"].get("needs") == "[inputs, build]" and cns["maps"].get("permissions") == {"contents": "read"},
        f"the census job calls {REACH_WF} after inputs and build, reads contents and nothing more (got {cns['keys']}, {cns['maps'].get('permissions')})")
    arm(cns["keys"].get("if") == "${{ !cancelled() && needs.build.result == 'success' && ((github.event_name == 'pull_request' && "
        "needs.inputs.outputs.census != 'false') || inputs.census) }}",
        f"the census job runs on a build that succeeded, on a pull_request unless the decision said false, or when a dispatch asks (got {cns['keys'].get('if')!r})")
    pack, hand = step_of(bld, "Pack the build for the reach census"), step_of(bld, "Hand the build over to the reach census")
    up = hand["maps"].get("with", {})
    arm(up.get("name") == HANDED and cns["maps"].get("with") == {"handed": HANDED},
        f"the artifact is uploaded and asked for under ONE name, which carries the commit (got {up.get('name')!r}, {cns['maps'].get('with')})")
    arm(up.get("retention-days") == "1" and up.get("if-no-files-found") == "error" and up.get("path") == "${{ runner.temp }}/salt-build.tar.zst",
        f"the artifact is the packed build, kept for one day, and an empty one is an error (got {up})")
    arm(all(x["keys"].get("if") == WANTS_CENSUS and x["keys"].get("continue-on-error") == "true" for x in (pack, hand)),
        "the two hand-over steps run where the census will, and a failed one does not fail build")
    names = [x["keys"].get("name") for x in bld["steps"]]
    arm(pack["keys"].get("name") in names and names.index(pack["keys"]["name"]) < names.index(hand["keys"].get("name")) < names.index(CENSUS_STEP),
        f"the build is packed, then handed over, before the vacuity census (a runner lost there costs the census nothing it had) (got {names})")
    arm(inp["maps"].get("outputs", {}).get("census") == "${{ steps.decide.outputs.census }}", "inputs' output `census` is the decide step's")
    road, walk = job_shape(REACH_WF, "road"), job_shape(REACH_WF, "census")
    ask = step_of(road, "Does the Lean workflow hand its build to a census of its own")
    arm(road["maps"].get("outputs") == {"walk": "${{ steps.road.outputs.walk }}"} and ask["keys"].get("id") == "road"
        and 'python3 scripts/lean_ci_paths_check.py --decide "$GITHUB_EVENT_NAME" > road.txt' in ask["run"]
        and "if grep -qx 'run=true' road.txt; then" in ask["run"] and checkout_depths(road) == ["2"],
        "the census file's first job asks this script whether the Lean workflow builds, at depth 2")
    arm(walk["keys"].get("needs") == "road" and walk["keys"].get("if") == "${{ !cancelled() && needs.road.outputs.walk != 'false' }}",
        f"the walk is left out only on an explicit `false` (a failed decision still walks) (got {walk['keys'].get('if')!r})")
    take, fall = step_of(walk, "Take the build that this run hands over"), step_of(walk, "Restore salt build cache (prefix, read only)")
    arm(take["keys"].get("continue-on-error") == "true" and take["maps"].get("with", {}).get("name") == "${{ inputs.handed }}"
        and fall["keys"].get("if") == "${{ steps.handed.outputs.ok != 'true' }}",
        "a hand-over that fails falls back to main's cache, and one that works does not restore over it")
    with open(REACH_WF, encoding="utf-8") as f:
        groups = [cut_comment(ln.strip()) for ln in f if ln.startswith("  group:")]
    arm(groups == ["group: reach-census-${{ inputs.handed && 'handed-' || '' }}${{ github.ref }}"],
        f"the two roads of one pull request are in two concurrency groups, or they would cancel each other (got {groups})")
    # changed_files' argv: without --no-renames a PR that renames its only Lean input to a non-input path lists one name, the new one, and reads SKIP.
    # The program is replaced by a recorder, so nothing here touches a repository.
    asked, real_run = [], subprocess.run
    subprocess.run = lambda argv, **kw: (asked.append(list(argv)), subprocess.CompletedProcess(argv, 0, stdout=b"a.lean\0b c.md\0"))[1]
    try:
        listed = changed_files("BASE", "TIP", cwd="WHERE")
    finally:
        subprocess.run = real_run
    arm(asked == [["git", "-C", "WHERE", "diff", "--no-renames", "--name-only", "-z", "BASE", "TIP"]] and listed == ["a.lean", "b c.md"],
        f"changed_files asks for the diff with --no-renames (a rename lists BOTH names), --name-only and -z (NUL-separated, unquoted) and splits the answer at NUL (got {asked}, {listed})")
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
        if not ok:
            try:
                announce_no_verdict(why)
            except Exception as e:  # nothing here may change the verdict: the rc below comes from context() alone
                print(f"vacuity check: no annotation written ({type(e).__name__})", file=sys.stderr)
        return 0 if ok else 1
    if a.decide:
        pats = load_patterns(a.workflow)
        files = changed_files() if a.decide == "pull_request" else []
        run = decide_run(a.decide, files, pats)
        # stdout is $GITHUB_OUTPUT: two lines, nothing else. `run` goes first and alone: a census list that cannot be
        # read is the census's trouble, and the census then walks every build that runs.
        print(f"run={'true' if run else 'false'}")
        try:
            census = decide_census(a.decide, files, pats, load_reach_paths() if a.decide == "pull_request" else [])
        except (SystemExit, OSError, ValueError) as e:
            census = run
            print(f"decide: the reach census's path list was not read, so it walks if the build runs: {e}", file=sys.stderr)
        print(f"census={'true' if census else 'false'}")
        print(f"decide: {a.decide}, {len(files)} changed path(s), build {'RUNS' if run else 'is SKIPPED'}, "
              f"the reach census {'walks this build' if census else 'does not walk this build by itself'}", file=sys.stderr)
        return 0
    if a.files is None: ap.error("give --files, --decide, --context or --self-test")
    verdict, hits = decide(a.files, load_patterns(a.workflow))
    print(f"{verdict}  ({len(a.files)} changed path(s); {len(hits)} match(es)" + (f", first {hits[0][0]} via {hits[0][1]}" if hits else "") + ")")
    print(LIMITS)
    return 0 if verdict == "RUN" else 1

if __name__ == "__main__":
    sys.exit(main())
