#!/usr/bin/env python3
"""The self-test git-environment block: every copy equal, every writer covered.

A script's `--self-test` that builds a scratch repository (git init, add, commit, config, clone)
with the caller's environment acts on the repository `GIT_DIR` names, or the index
`GIT_INDEX_FILE` names, whenever a caller exports one (git does, to commit hooks). The scripts
here therefore run such a self-test through one block, `_git_free_self_test`, and the shell
provers through `drop_git_env`. The scripts are copied between repositories one file at a time,
so the block is DUPLICATED, and two things can go wrong with nobody noticing:

  DRIFT      one copy of the block is edited and the others are not;
  UNCOVERED  a script whose self-test writes through git is added, or gains such a call, and
             does not run its self-test through the block.

This gate reads the scripts as TEXT (it runs no git and imports nothing it scans):

  python3 scripts/check_selftest_block.py              the tree; rc 1 on a finding, rc 2 on an empty scan
  python3 scripts/check_selftest_block.py --self-test  every arm driven red on a planted defect

WHAT IT CHECKS
  python  every .py under scripts/ or .githooks/ that defines `_git_free_self_test` carries the
          block byte-equal to every other copy (BLOCK-DRIFT), can be cut at its two markers
          (BLOCK-UNREADABLE), and routes `self_test` through it (BLOCK-UNWIRED): read from the
          syntax tree, the file has exactly one module-level `self_test`, its body is exactly
          the wire, the inner body is named nowhere else, and neither name is bound a second
          time (an assignment, a nested def, an import). Every such file that has a
          self-test, or is itself a test by its name (*_test.py), AND passes a writing verb to
          git carries the block (UNCOVERED).
  shell   every .sh under scripts/ or .githooks/, and every file there with no suffix whose first
          line is a shell `#!` (a hook), that runs `git init` or `git clone` defines
          `drop_git_env`, calls it at least twice with no line that runs git before the first
          call, and takes and compares both `victim_sum` (the proof of the second drop) and
          `outer_sum` (the proof of the first) (UNCOVERED-SH).

LIMITS, printed beside every verdict
  - "Writes through git" is a TEXT test: a quoted writing verb in a file that also quotes the
    program name.
    A verb built at run time, a call made by a helper in another file, or a command written
    as ONE string ("<program> init -q x") is not seen.
  - The wiring is read by name: a use or a rebinding through a computed name (`getattr`,
    `setattr`, `globals()`), or a renamed copy of the body, is not seen.
  - Equality is of the block's bytes between its markers, not of what the block does.
  - The shell test counts the uses of the two sums; a comparison that is present and can never
    fail (`if false`) is not seen, and the shell files' blocks are not compared with each other.
  - The shell test counts the drop's CALLS and their place relative to the first git line. It
    does not read the drop's body, and a call inside a branch that never runs still counts. The
    two hook provers catch both at run time, in the job that runs this gate;
    `scripts/audit_gate_test.sh` is run by no workflow, so for it this text test is all CI has.
  - A file with no suffix that is not shell by its first line is read by neither walk.
  - A file named in EXEMPT is skipped; each is printed with its reason.
  - The victim arm inside the block is the proof that a self-test's drop works; this gate only
    proves the arm is the same arm everywhere and that a writer has one.
"""
from __future__ import annotations

import ast
import hashlib
import os
import re
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PY_DIRS = ("scripts", ".githooks")
SH_DIRS = ("scripts", ".githooks")
_SHEBANG_SH = re.compile(r"#![^\n]*sh\b")           # a hook has no suffix (.githooks/pre-push): it is shell by its first line

BEGIN = "# ---------------------------------------------------------------- the self-test's git environment\n"
END = "        shutil.rmtree(tmp, ignore_errors=True)\n"
DEF = "def _git_free_" + "self_test("                # split: this file must not read as a carrier to itself
WIRE = "return _git_free_" + "self_test(_self_test_inner)"
INNER = "def _self_test_" + "inner("
INNER_NAME = "_self_test_" + "inner"
WIRE_STMT = WIRE                                    # the one statement self_test may hold, as ast.unparse prints it

# A file here is skipped, and printed with its reason at every verdict. path -> reason.
EXEMPT = {
    "scripts/replay_openai_seven_eighths.sh":
        "not a test: it clones a public repository into its own scratch directory",
    "scripts/push_range_test.py":
        "saltbench's copy, kept byte-equal: it drops every GIT_* name before its first case and proves it itself, on a "
        "repository planted under GIT_DIR and GIT_INDEX_FILE",
    "scripts/push_shapes_test.py":
        "one file in every repository with the three gates, kept byte-equal: it drops every GIT_* name before its first case and "
        "proves it itself (alone_names_of_the_caller), on a repository planted under GIT_DIR and GIT_INDEX_FILE",
}

_G = "gi" + "t"                                     # this file must not read as a writer to itself
_WRITE_VERBS = ("init", "add", "commit", "clone", "config", "merge", "reset", "checkout", "switch", "push",
                "tag", "rm", "mv", "branch", "worktree", "update-ref", "symbolic-ref", "update-index",
                "write-tree", "commit-tree", "unpack-objects", "am", "apply", "stash", "rebase",
                "cherry-pick", "remote", "fetch", "pull", "gc", "repack")
_QUOTED_GIT = re.compile(r"""["']""" + _G + r"""["']""")
_QUOTED_VERB = re.compile(r"""["'](""" + "|".join(re.escape(v) for v in _WRITE_VERBS) + r""")["']""")
# Both spellings in use here: `--self-test` / `def self_test` (the checkers) and `selftest` / `def cmd_selftest` (a subcommand).
_HAS_SELF_TEST = re.compile(r"--self-?test|def (_|cmd_)?self_?test")
# The program as a word of a command line: bare, behind a path (/usr/bin/…) or inside quotes.
_SH_WORD = r"""(^|[\s;&|(`$/"'])""" + _G + r"""["']?"""
_SH_MAKES_REPO = re.compile(_SH_WORD + r"(?=[\s])[^\n#;&|]*\s(init|clone)(\s|$)")
_SH_RUNS_GIT = re.compile(_SH_WORD + r"(\s|$)")


def _walk(root: str, dirs, keep):
    for d in dirs:
        top = os.path.join(root, d)
        for cur, sub, files in os.walk(top):
            sub[:] = sorted(x for x in sub if x != "__pycache__")
            for f in sorted(files):
                if keep(f):
                    yield os.path.relpath(os.path.join(cur, f), root).replace(os.sep, "/")


def _read(root: str, rel: str) -> str:
    with open(os.path.join(root, rel), encoding="utf-8", errors="surrogateescape", newline="") as fh:
        return fh.read()


def cut_block(text: str):
    """The block's text between its markers (inclusive), or None when it cannot be cut exactly once."""
    if text.count(BEGIN) != 1:
        return None
    a = text.index(BEGIN)
    b = text.find(END, a)
    return None if b < 0 else text[a:b + len(END)]


def writes_through_git(text: str, rel: str = "") -> bool:
    """A file with a self-test, or one that is itself a test (its name ends in _test.py), that passes a writing verb to git."""
    is_test = rel.endswith("_test.py") or _HAS_SELF_TEST.search(text)
    return bool(is_test and _QUOTED_GIT.search(text) and _QUOTED_VERB.search(text))


def sh_makes_repo(text: str) -> bool:
    return any(_SH_MAKES_REPO.search(line) for line in text.split("\n") if not line.lstrip().startswith("#"))


def sh_git_before_first_drop(text: str) -> int:
    """How many lines run git before the first call of the drop (every such line when there is no call)."""
    lines = text.split("\n")
    first = next((i for i, line in enumerate(lines) if re.match(r"^drop_git_env\s*$", line)), len(lines))
    return sum(1 for line in lines[:first] if not line.lstrip().startswith("#") and _SH_RUNS_GIT.search(line))


def unwired_reason(text: str):
    """None when the file runs its self-test through the block and nothing else can run the body; else why not.
    Read from the syntax tree, so a wire that stands in a comment or in a function nobody calls is not a wire."""
    try:
        mod = ast.parse(text)
    except (SyntaxError, ValueError) as e:
        return f"does not parse ({type(e).__name__}), so its wiring cannot be read"
    tops = [n for n in mod.body if isinstance(n, ast.FunctionDef) and n.name == "self_test"]
    if len(tops) != 1:
        return f"has {len(tops)} module-level self_test definition(s), want 1"
    body = tops[0].body
    if (body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant)
            and isinstance(body[0].value.value, str)):
        body = body[1:]                               # a docstring is not a statement of the body
    if len(body) != 1 or ast.unparse(body[0]) != WIRE_STMT:
        return "self_test's body is not exactly the wire"
    if not any(isinstance(n, ast.FunctionDef) and n.name == INNER_NAME for n in mod.body):
        return "defines no module-level " + INNER_NAME
    names = ("self_test", INNER_NAME)
    binds = 0                                         # every place either name is bound, at any depth
    for n in ast.walk(mod):
        if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and n.name in names:
            binds += 1
        elif isinstance(n, ast.Name) and n.id in names and isinstance(n.ctx, (ast.Store, ast.Del)):
            binds += 1
        elif isinstance(n, ast.alias) and (n.asname or n.name.split(".")[0]) in names:
            binds += 1
        elif isinstance(n, (ast.Global, ast.Nonlocal)) and any(x in names for x in n.names):
            binds += 1
    if binds != 2:
        return f"binds self_test or {INNER_NAME} {binds} times, want 2 (the two defs): a rebound name runs something else"
    uses = sum(1 for n in ast.walk(mod) if isinstance(n, ast.Name) and n.id == INNER_NAME)
    if uses != 1:
        return f"names {INNER_NAME} {uses} times outside its definition, want 1 (the wire): something else can run the body"
    return None


def scan(root: str, exempt=None):
    """(findings, facts). findings: [(kind, path, detail)]. facts: what was scanned, for the verdict line."""
    exempt = EXEMPT if exempt is None else exempt
    findings, blocks, carriers, writers, py_n, sh_n, sh_cov = [], {}, [], [], 0, 0, []
    for rel in _walk(root, PY_DIRS, lambda f: f.endswith(".py")):
        py_n += 1
        if rel in exempt:
            continue
        text = _read(root, rel)
        has = DEF in text
        w = writes_through_git(text, rel)
        if w:
            writers.append(rel)
        if has:
            carriers.append(rel)
            blk = cut_block(text)
            if blk is None:
                findings.append(("BLOCK-UNREADABLE", rel, "defines the block but its two markers do not cut it exactly once"))
            else:
                blocks[rel] = hashlib.sha256(blk.encode("utf-8", "surrogateescape")).hexdigest()[:16]
            why = unwired_reason(text)
            if why is not None:
                findings.append(("BLOCK-UNWIRED", rel, "carries the block but self_test does not run _self_test_inner through it: " + why))
        elif w:
            findings.append(("UNCOVERED", rel, "its self-test passes a writing verb to git and the file has no _git_free_self_test"))
    if blocks:
        by = {}
        for rel, h in blocks.items():
            by.setdefault(h, []).append(rel)
        if len(by) > 1:
            major = max(by, key=lambda h: (len(by[h]), h))
            for h, rels in sorted(by.items()):
                if h != major:
                    for rel in rels:
                        findings.append(("BLOCK-DRIFT", rel, f"block sha256/16 {h}, while {len(by[major])} cop(ies) read {major}"))
    for rel in _walk(root, SH_DIRS, lambda f: f.endswith(".sh") or "." not in f):
        text = _read(root, rel)
        if not rel.endswith(".sh") and not _SHEBANG_SH.match(text):
            continue                                  # a file with no suffix and no shell first line is not a script
        sh_n += 1
        if rel in exempt:
            continue
        if not sh_makes_repo(text):
            continue
        calls = len(re.findall(r"^drop_git_env\s*$", text, flags=re.M))
        victim = text.count("$(victim_sum)")              # taken once before the body and compared once at the verdict
        outer = text.count("$(outer_sum)")                # the same two uses, for the repository planted before the FIRST drop
        early = sh_git_before_first_drop(text)            # a repository made before the first drop is outside both proofs
        if "drop_git_env() {" in text and calls >= 2 and victim >= 2 and outer >= 2 and early == 0:
            sh_cov.append(rel)
        else:
            findings.append(("UNCOVERED-SH", rel, f"runs {_G} init or clone without the drop and its two proofs "
                             f"(drop_git_env calls: {calls}, want 2; victim_sum uses: {victim}, want 2; outer_sum uses: {outer}, want 2; "
                             f"lines running {_G} before the first drop: {early}, want 0)"))
    facts = {"py": py_n, "sh": sh_n, "carriers": carriers, "writers": writers, "sh_covered": sh_cov,
             "block_shas": sorted(set(blocks.values())), "exempt": sorted(exempt)}
    return findings, facts


def report(root: str) -> int:
    findings, facts = scan(root)
    if facts["py"] + facts["sh"] == 0:
        print("check_selftest_block: FAIL — scanned ZERO files; an empty scan is never a pass")
        return 2
    if findings:
        k0, r0, d0 = findings[0]
        print(f"FAIL {k0} {r0}: {d0} ({len(findings)} finding(s) total)")
        print("Next step: copy `_git_free_self_test` verbatim from `scripts/check_private_paths.py` and route `self_test()` "
              "through it (or add `drop_git_env` with victim/outer checks for shell tests).")
        for kind, rel, detail in findings[1:]:
            print(f"FAIL {kind} {rel}: {detail}")
    for rel, why in sorted(EXEMPT.items()):
        print(f"  EXEMPT {rel}: {why}")
    print("  LIMITS: a TEXT test (a quoted writing verb beside a quoted git; a verb built at run time, a call in another "
          "file or a command written as one string is not seen); the wiring is read by name (a use or a rebinding through a computed name, or a renamed "
          "copy of the body is not seen); block equality is of bytes between the markers, not of behaviour; the shell test "
          "counts the drop's calls, their place before the first git line and the uses of the two sums: it does not read "
          "the drop's body, a call in a branch that never runs or a comparison that can never fail, and "
          "scripts/audit_gate_test.sh is run by no workflow; exempt files are skipped.")
    verdict = "FAIL" if findings else "OK"
    print(f"check_selftest_block: {verdict} ({facts['py']} python and {facts['sh']} shell files read; "
          f"{len(facts['carriers'])} carry the block, sha256/16 {facts['block_shas']}; "
          f"{len(facts['writers'])} python self-tests write through git; "
          f"{len(facts['sh_covered'])} shell files make a repository under the drop; {len(findings)} finding(s))")
    return 1 if findings else 0


# ---------------------------------------------------------------- self-test
# This self-test runs no git: its fixtures are text files in a temporary directory.

def self_test() -> int:
    failures = []

    def expect(what, got, want):
        if got != want:
            failures.append(f"{what}: got {got!r}, want {want!r}")

    block = BEGIN + "_X = 1\n\n\n" + DEF + "body):\n    try:\n        return body()\n    finally:\n" + END
    wired = block + "\n\ndef self_test():\n    " + WIRE + "\n\n\n" + INNER + "):\n    return 0\n"
    call = "import subprocess\nsubprocess.run([\"" + _G + "\", \"in" + "it\", \"-q\"])\n"
    reader = "import subprocess\nsubprocess.run([\"" + _G + "\", \"log\"])\nimport sys\nif \"--self-test\" in sys.argv: pass\n"
    flag = "import sys\nif \"--self-test\" in sys.argv: pass\n"

    def tree(files):
        d = tempfile.mkdtemp(prefix="selftest-block-")
        for rel, text in files.items():
            p = os.path.join(d, rel)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            with open(p, "w", encoding="utf-8", newline="") as fh:
                fh.write(text)
        return d

    def kinds(files):
        d = tree(files)
        try:
            f, facts = scan(d, exempt={})
            return sorted((k, rel) for k, rel, _ in f), facts
        finally:
            import shutil
            shutil.rmtree(d, ignore_errors=True)

    # 1. THE EMPTY SCAN IS FATAL, first.
    d = tree({})
    try:
        expect("an empty tree is rc 2", report(d), 2)
    finally:
        import shutil
        shutil.rmtree(d, ignore_errors=True)
    # 2. green: two equal carriers that write, one reader without the block, one covered shell file.
    sh_ok = ("drop_git_env() {\n  :\n}\nvictim_sum() { :; }\nouter_sum() { :; }\nOUTER_BEFORE=$(outer_sum)\n"
             "drop_git_env\nVICTIM_BEFORE=$(victim_sum)\ndrop_git_env\n"
             + _G + " init -q \"$W\"\n"
             "[ \"$(victim_sum)\" = \"$VICTIM_BEFORE\" ] || exit 1\n[ \"$(outer_sum)\" = \"$OUTER_BEFORE\" ] || exit 1\n")
    k, facts = kinds({"scripts/a.py": call + flag + wired, "scripts/b.py": call + flag + wired,
                      "scripts/r.py": reader, ".githooks/p.sh": sh_ok})
    expect("green tree", k, [])
    expect("green tree carriers", facts["carriers"], ["scripts/a.py", "scripts/b.py"])
    expect("green tree writers", facts["writers"], ["scripts/a.py", "scripts/b.py"])
    expect("the reader is not a writer", "scripts/r.py" in facts["writers"], False)
    # 3. DRIFT: one byte in one copy of three.
    drift = wired.replace("_X = 1", "_X = 2")
    k, _ = kinds({"scripts/a.py": call + flag + wired, "scripts/b.py": call + flag + wired, "scripts/c.py": call + flag + drift})
    expect("one drifted copy of three", k, [("BLOCK-DRIFT", "scripts/c.py")])
    # 4. UNCOVERED: a writer with a self-test and no block; and the same call with NO self-test is not a finding.
    k, _ = kinds({"scripts/a.py": call + flag})
    expect("a writer without the block", k, [("UNCOVERED", "scripts/a.py")])
    k, _ = kinds({"scripts/a.py": call})
    expect("a writing call in a file with no self-test", k, [])
    k, _ = kinds({"scripts/a.py": call + "def cmd_selftest(_a):\n    return 0\n"})
    expect("a writer whose test is spelled selftest", k, [("UNCOVERED", "scripts/a.py")])
    # 4b. a file that IS a test (its name ends in _test.py) names no self-test, and writes all the same.
    k, _ = kinds({"scripts/x_test.py": call})
    expect("a writer named _test.py, with no self-test spelled in it", k, [("UNCOVERED", "scripts/x_test.py")])
    k, _ = kinds({"scripts/x_test.py": reader.replace("--self-test", "--verbose")})
    expect("a _test.py that only reads", k, [])
    k, _ = kinds({"scripts/x_test_data.py": call})
    expect("a name that holds _test and does not end in it", k, [])
    # 5. UNWIRED: the block is there and self_test does not go through it.
    k, _ = kinds({"scripts/a.py": call + flag + block + "\n\ndef self_test():\n    return 0\n"})
    expect("the block unwired", k, [("BLOCK-UNWIRED", "scripts/a.py")])
    # 5b. UNWIRED, the three shapes a string test let through (the reader's FINDING-1), and a file that does not parse.
    direct = block + "\n\ndef self_test():\n    return " + INNER_NAME + "()\n\n\n" + INNER + "):\n    return 0\n"
    k, _ = kinds({"scripts/a.py": call + flag + direct + "# " + WIRE + "\n"})
    expect("the wire kept as a comment", k, [("BLOCK-UNWIRED", "scripts/a.py")])
    k, _ = kinds({"scripts/a.py": call + flag + direct + "\n\ndef _unused():\n    " + WIRE + "\n"})
    expect("the wire inside a function nobody calls", k, [("BLOCK-UNWIRED", "scripts/a.py")])
    k, _ = kinds({"scripts/a.py": call + flag + wired + "\n\ndef main():\n    return " + INNER_NAME + "()\n"})
    expect("main calls the inner body beside a wired self_test", k, [("BLOCK-UNWIRED", "scripts/a.py")])
    k, _ = kinds({"scripts/a.py": call + flag + wired + "\n\ndef self_test():\n    return 0\n"})
    expect("a second module-level self_test", k, [("BLOCK-UNWIRED", "scripts/a.py")])
    k, _ = kinds({"scripts/a.py": call + flag + wired + "\n\nself_test = (lambda: 0)\n"})
    expect("self_test rebound by an assignment after its def", k, [("BLOCK-UNWIRED", "scripts/a.py")])
    k, _ = kinds({"scripts/a.py": call + flag + wired + "\n\ndef main():\n    def self_test():\n        return 0\n    return self_test()\n"})
    expect("a nested def of self_test", k, [("BLOCK-UNWIRED", "scripts/a.py")])
    nested = block + "\n\nclass K:\n    def self_test():\n        " + WIRE + "\n\n\n" + INNER + "):\n    return 0\n"
    k, _ = kinds({"scripts/a.py": call + flag + nested})
    expect("self_test defined only inside a class", k, [("BLOCK-UNWIRED", "scripts/a.py")])
    k, _ = kinds({"scripts/a.py": call + flag + wired + "\ndef broken(:\n"})
    expect("a carrier that does not parse", k, [("BLOCK-UNWIRED", "scripts/a.py")])
    k, _ = kinds({"scripts/a.py": call + flag + wired.replace("def self_test():\n", "def self_test():\n    \"\"\"doc\"\"\"\n")})
    expect("a docstring in self_test is not a second statement", k, [])
    # 6. UNREADABLE: the def without its end marker.
    k, _ = kinds({"scripts/a.py": call + flag + wired.replace(END, "        pass\n")})
    expect("the block without its end marker", k, [("BLOCK-UNREADABLE", "scripts/a.py")])
    # 7. shell: a repository made without the drop; with ONE call only; in a comment (not a finding).
    k, _ = kinds({"scripts/t.sh": _G + " -C \"$FIX\" init -q .\n"})
    expect("a shell file without the drop", k, [("UNCOVERED-SH", "scripts/t.sh")])
    k, _ = kinds({"scripts/t.sh": sh_ok.replace("drop_git_env\nVICTIM_BEFORE", "VICTIM_BEFORE")})
    expect("a shell file with one drop call", k, [("UNCOVERED-SH", "scripts/t.sh")])
    k, _ = kinds({"scripts/t.sh": sh_ok.replace("[ \"$(outer_sum)\" = \"$OUTER_BEFORE\" ] || exit 1\n", "")})
    expect("a shell file whose outer sum is taken and never compared", k, [("UNCOVERED-SH", "scripts/t.sh")])
    k, _ = kinds({"scripts/t.sh": sh_ok.replace("OUTER_BEFORE=$(outer_sum)\n", "").replace(
        "[ \"$(outer_sum)\" = \"$OUTER_BEFORE\" ] || exit 1\n", "")})
    expect("a shell file with the victim and no outer repository", k, [("UNCOVERED-SH", "scripts/t.sh")])
    k, _ = kinds({"scripts/t.sh": sh_ok.replace("[ \"$(victim_sum)\" = \"$VICTIM_BEFORE\" ] || exit 1\n", "")})
    expect("a shell file whose victim sum is taken and never compared", k, [("UNCOVERED-SH", "scripts/t.sh")])
    k, _ = kinds({"scripts/t.sh": "# " + _G + " init -q \"$W\"\necho hello\n"})
    expect("a shell comment is not a call", k, [])
    # 7a. ORDER (the reader's FINDING-2): a repository made BEFORE the first drop, with both calls and both sums present.
    early = sh_ok.replace("OUTER_BEFORE=$(outer_sum)\n", _G + " init -q \"$EARLY\"\nOUTER_BEFORE=$(outer_sum)\n")
    k, _ = kinds({"scripts/t.sh": early})
    expect("a repository made before the first drop", k, [("UNCOVERED-SH", "scripts/t.sh")])
    for spelt in ("/usr/bin/" + _G + " init -q \"$EARLY\"\n", "\"" + _G + "\" init -q \"$EARLY\"\n", "command " + _G + " commit -q -m x\n"):
        k, _ = kinds({"scripts/t.sh": sh_ok.replace("OUTER_BEFORE=$(outer_sum)\n", spelt + "OUTER_BEFORE=$(outer_sum)\n")})
        expect("a git line before the first drop, spelt " + spelt.split()[0].replace(_G, "<program>"), k, [("UNCOVERED-SH", "scripts/t.sh")])
    k, _ = kinds({"scripts/t.sh": "/usr/bin/" + _G + " init -q \"$W\"\n"})
    expect("a repository made through a path to the program, with no drop", k, [("UNCOVERED-SH", "scripts/t.sh")])
    k, _ = kinds({"scripts/t.sh": sh_ok.replace("OUTER_BEFORE=$(outer_sum)\n", "# " + _G + " init -q x\nGIT_DIR=\"$O/." + _G + "\"\nOUTER_BEFORE=$(outer_sum)\n")})
    expect("a comment and a .git path before the first drop are not git lines", k, [])
    # 7b. the hooks directory: a python writer there, a hook with no suffix, and a suffixless file that is not a script.
    k, _ = kinds({".githooks/w.py": call + flag})
    expect("a python writer under .githooks", k, [("UNCOVERED", ".githooks/w.py")])
    k, facts = kinds({".githooks/pre-thing": "#!/bin/sh\n" + _G + " init -q \"$W\"\n"})
    expect("a hook with no suffix that makes a repository", k, [("UNCOVERED-SH", ".githooks/pre-thing")])
    k, facts = kinds({".githooks/NOTES": "run " + _G + " init -q \"$W\" by hand\n", "scripts/ok.sh": "echo hello\n"})
    expect("a suffixless file with no shell first line is not a script", k, [])
    expect("and it is not counted as read", facts["sh"], 1)
    # 8. an exemption skips the file, and only that file.
    d = tree({"scripts/t.sh": _G + " clone x y\n", "scripts/u.sh": _G + " clone x y\n"})
    try:
        f, _ = scan(d, exempt={"scripts/t.sh": "a reason"})
        expect("an exempt file is skipped and its neighbour is not", sorted((a, b) for a, b, _ in f), [("UNCOVERED-SH", "scripts/u.sh")])
    finally:
        import shutil
        shutil.rmtree(d, ignore_errors=True)
    # 9. THIS REPOSITORY: clean, and not vacuously: at least one carrier, every writer a carrier, this file not a writer.
    f, facts = scan(ROOT)
    expect("this repository's findings", sorted((a, b) for a, b, _ in f), [])
    if not facts["carriers"]:
        failures.append("this repository has NO file carrying the block: the tree arm would pass vacuously")
    expect("every writer in this repository is a carrier", sorted(set(facts["writers"]) - set(facts["carriers"])), [])
    expect("this file reads as a writer to itself", "scripts/check_selftest_block.py" in facts["writers"], False)
    import shutil, subprocess
    d = tree({"scripts/check_selftest_block.py": _read(ROOT, "scripts/check_selftest_block.py"),
              "scripts/a.py": call + flag + wired})
    try:
        cli = os.path.join(d, "scripts", "check_selftest_block.py")
        c_ok = subprocess.run([sys.executable, cli], capture_output=True, text=True).returncode
        with open(os.path.join(d, "scripts", "u.sh"), "w", encoding="utf-8") as fh:
            fh.write("#!/bin/sh\n" + _G + " clone x y\n")
        c_bad = subprocess.run([sys.executable, cli], capture_output=True, text=True).returncode
        expect("CLI verdict: clean -> rc 0, uncovered writer -> rc 1", (c_ok, c_bad), (0, 1))
    finally:
        shutil.rmtree(d, ignore_errors=True)

    if failures:
        for x in failures:
            print("SELF-TEST FAIL:", x)
        return 1
    print(f"check_selftest_block SELF-TEST: OK (empty scan fatal proven FIRST; drift, an uncovered writer, an unwired "
          f"block in nine shapes, an unreadable block, eleven shell shapes, a hook with no suffix and a python writer "
          f"under .githooks each caught; this repository clean with "
          f"{len(facts['carriers'])} carrier(s) and {len(facts['sh_covered'])} covered shell file(s))")
    return 0


def main() -> int:
    args = sys.argv[1:]
    if args == ["--self-test"]:
        return self_test()
    if args:
        print("usage: check_selftest_block.py [--self-test]")
        return 2
    return report(ROOT)


if __name__ == "__main__":
    sys.exit(main())
