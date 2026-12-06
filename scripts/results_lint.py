#!/usr/bin/env python3
"""Results lint (see docs/RESULTS.md — THE LAW OF THIS DOCUMENT).

The trophy room's mechanical teeth. Every row of docs/RESULTS.md claims that a
named Lean declaration exists at a named file, landed on a named date in a named
commit. This script checks the three claims a text file can check without the
kernel:

  1. file exists      — the `File:line` column resolves to a real file under the
                        repo root.
  2. decl exists      — that file actually declares the row's Lean name
                        (regex over theorem/lemma/def/abbrev/structure/instance).
  3. date well-formed — the `Date landed` column is an ISO `YYYY-MM-DD`, and the
                        `Commit` column is a hex sha (7-40 chars).
  4. commit resolves  — that sha names a commit in this repository, and the
                        commit's author date is the row's date. Added 2026-10-25:
                        65 of 87 cited shas were pre-2026-08-16 ids that resolve
                        nowhere, and arm 3 passed every one. In a shallow clone
                        or without git, arm 4 is reported NOT CHECKED beside the
                        verdict, never passed silently.

What this can NOT check: that the row's plain-English statement matches the Lean
statement's meaning, that the date is the RIGHT date, or that the declaration is
sorry-free. Green output means "not mechanically stale", never "the registry is
true". Axiom-cleanliness is certified by the `#audit_axioms` ledgers cited in the
Axioms column and by scripts/blueprint_lint.py — deliberately NOT re-run here,
because this script must stay cheap enough to run on every commit.

Usage: python3 scripts/results_lint.py [--require-commits]   (from anywhere)
       python3 scripts/results_lint.py --self-test
Exit code 0 = all rows pass; 1 on any violation; 2 when --require-commits is given
and arm 4 cannot run here (a shallow clone, no git). Without the flag that case is
rc 0 with "NOT CHECKED" inside the OK line, which a CI step cannot tell from a
full pass, so CI passes the flag (a non-author read of #873, LOW-1).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RESULTS = os.path.join(ROOT, "docs", "RESULTS.md")

# A row is a markdown table line with at least the six declared columns.
COLUMNS = ("Theorem", "Plain statement", "File:line", "Date landed", "Commit", "Axioms")

# Column 1: the Lean name, first backticked token in the cell. Namespaces
# allowed; primes allowed (`thm_a2'`); Unicode subscripts allowed (`M₂_squeeze`).
NAME_RE = re.compile(r"`([^`]+)`")
# Column 3: `Salt/Foo/Bar.lean:123`, with or without backticks.
LOC_RE = re.compile(r"([A-Za-z0-9_./\-]+\.lean):(\d+)")
DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
COMMIT_RE = re.compile(r"^[0-9a-f]{7,40}$")
# A separator row: |---|---|...
SEP_RE = re.compile(r"^\|[\s:\-|]+\|$")

DECL_KEYWORDS = (
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "structure",
    "instance",
    "inductive",
    "class",
)


def decl_regex(short_name: str) -> re.Pattern[str]:
    """Match a top-level declaration of `short_name` in a Lean source."""
    kw = "|".join(DECL_KEYWORDS)
    mods = r"(?:private\s+|protected\s+|noncomputable\s+|nonrec\s+|partial\s+|unsafe\s+)*"
    # Lean identifiers continue with letters, digits, _, ', !, ?, and subscripts.
    tail = r"(?![A-Za-z0-9_'\u2080-\u2089\u00b2\u00b3\u00b9])"
    return re.compile(
        rf"^{mods}(?:{kw})\s+{re.escape(short_name)}{tail}",
        re.MULTILINE,
    )


def git_ok() -> str | None:
    """None if arm 4 can run here, else the reason it cannot."""
    try:
        r = subprocess.run(["git", "-C", ROOT, "rev-parse", "--is-shallow-repository"],
                           capture_output=True, text=True)
    except OSError as e:
        return f"git not runnable ({e})"
    if r.returncode != 0:
        return "not a git checkout"
    if r.stdout.strip() == "true":
        return "shallow clone (old commits absent)"
    return None


def commit_date(sha: str) -> str | None:
    """The author date (YYYY-MM-DD) of `sha` if it names a commit here, else None."""
    r = subprocess.run(["git", "-C", ROOT, "log", "-1", "--format=%ad", "--date=short",
                        sha + "^{commit}", "--"], capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 and r.stdout.strip() else None


def split_row(line: str) -> list[str]:
    """Split a markdown table row into cells, honouring `\\|` escapes."""
    body = line.strip()
    if body.startswith("|"):
        body = body[1:]
    if body.endswith("|"):
        body = body[:-1]
    cells, cur, i = [], [], 0
    while i < len(body):
        ch = body[i]
        if ch == "\\" and i + 1 < len(body) and body[i + 1] == "|":
            cur.append("|")
            i += 2
            continue
        if ch == "|":
            cells.append("".join(cur).strip())
            cur = []
            i += 1
            continue
        cur.append(ch)
        i += 1
    cells.append("".join(cur).strip())
    return cells


def main(argv: list[str] | None = None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    unknown = [a for a in argv if a not in ("--require-commits", "--self-test")]
    if unknown:
        print(f"results_lint: unknown argument(s) {unknown}; see the usage in the docstring")
        return 2
    if "--self-test" in argv:
        return self_test()
    require_commits = "--require-commits" in argv
    if not os.path.isfile(RESULTS):
        print(f"FAIL  docs/RESULTS.md missing at {RESULTS}")
        return 1

    with open(RESULTS, encoding="utf-8") as fh:
        lines = fh.read().split("\n")

    violations: list[str] = []
    checked = 0
    section = "(preamble)"
    seen_names: dict[str, int] = {}
    source_cache: dict[str, str] = {}
    no_git = git_ok()

    for lineno, raw in enumerate(lines, start=1):
        if raw.startswith("## "):
            section = raw[3:].strip()
            continue
        if not raw.startswith("|"):
            continue
        if SEP_RE.match(raw.strip()):
            continue

        cells = split_row(raw)
        if len(cells) < len(COLUMNS):
            violations.append(
                f"RESULTS.md:{lineno}  row has {len(cells)} cells, need "
                f"{len(COLUMNS)} ({', '.join(COLUMNS)})"
            )
            continue
        # The header row of each table repeats the column names verbatim.
        if cells[0].startswith("Theorem") and cells[2].startswith("File"):
            continue

        name_cell, _stmt, loc_cell, date_cell, commit_cell, _axioms = cells[:6]

        name_match = NAME_RE.search(name_cell)
        if not name_match:
            violations.append(
                f"RESULTS.md:{lineno}  [{section}]  no backticked Lean name in "
                f"column 1: {name_cell!r}"
            )
            continue
        full_name = name_match.group(1).strip()
        short_name = full_name.split(".")[-1]
        checked += 1

        if full_name in seen_names:
            violations.append(
                f"RESULTS.md:{lineno}  [{section}]  `{full_name}` already has a "
                f"row at line {seen_names[full_name]} (one row per result)"
            )
        else:
            seen_names[full_name] = lineno

        # (a) the file exists
        loc_match = LOC_RE.search(loc_cell)
        if not loc_match:
            violations.append(
                f"RESULTS.md:{lineno}  [{section}]  `{full_name}`: column 3 is not "
                f"a `path.lean:line` location: {loc_cell!r}"
            )
            continue
        relpath, _decl_line = loc_match.group(1), loc_match.group(2)
        abspath = os.path.join(ROOT, relpath)
        if not os.path.isfile(abspath):
            violations.append(
                f"RESULTS.md:{lineno}  [{section}]  `{full_name}`: file not found: "
                f"{relpath}"
            )
            continue

        # (b) the file declares that name
        if abspath not in source_cache:
            with open(abspath, encoding="utf-8") as fh:
                source_cache[abspath] = fh.read()
        if not decl_regex(short_name).search(source_cache[abspath]):
            violations.append(
                f"RESULTS.md:{lineno}  [{section}]  `{full_name}`: no declaration "
                f"of `{short_name}` in {relpath}"
            )

        # (c) the row has a date (and a commit that looks like one)
        if not DATE_RE.match(date_cell):
            violations.append(
                f"RESULTS.md:{lineno}  [{section}]  `{full_name}`: date "
                f"{date_cell!r} is not ISO YYYY-MM-DD"
            )
        commit = commit_cell.strip().strip("`")
        if not COMMIT_RE.match(commit):
            violations.append(
                f"RESULTS.md:{lineno}  [{section}]  `{full_name}`: commit "
                f"{commit_cell!r} is not a 7-40 char hex sha"
            )
        elif no_git is None:
            # (d) the commit exists here and landed on the row's date
            got = commit_date(commit)
            if got is None:
                violations.append(
                    f"RESULTS.md:{lineno}  [{section}]  `{full_name}`: commit "
                    f"{commit} does not resolve in this repository"
                )
            elif DATE_RE.match(date_cell) and got != date_cell:
                violations.append(
                    f"RESULTS.md:{lineno}  [{section}]  `{full_name}`: commit "
                    f"{commit} is dated {got}, the row says {date_cell}"
                )

    if violations:
        print(f"results_lint: {len(violations)} violation(s) over {checked} row(s)\n")
        for v in violations:
            print(f"  FAIL  {v}")
        return 1

    if require_commits and no_git is not None:
        print(f"results_lint: REFUSED — arm 4 (commit resolves) cannot run here: {no_git}; "
              f"--require-commits makes that an error ({checked} rows passed arms 1-3)")
        return 2
    arm4 = ("commit resolves, dated as the row" if no_git is None
            else f"commit resolution NOT CHECKED: {no_git}")
    print(f"results_lint: OK — {checked} rows, all verified "
          f"(file exists, declaration exists, date + commit well-formed; {arm4})")
    return 0



# ---------------------------------------------------------------- the self-test's git environment
# git hands a hook GIT_* variables: every commit hook gets GIT_INDEX_FILE (an absolute path under `git commit -a` and in
# a linked worktree), and in a linked worktree GIT_DIR as well; any caller can export either. A `git init`, `add`,
# `commit` or `config` that inherits them acts on THAT repository or index, whatever directory it was pointed at. So the
# self-test runs with every GIT_* variable dropped except the identity ones, and proves the drop on a victim: a scratch
# repository is planted in GIT_DIR and GIT_INDEX_FILE before the drop and must be byte-identical after the body. The
# victim's own build is proven the same way: an OUTER repository, written by hand (no git call, so no guard of its own), is
# planted in GIT_DIR first and must be byte-identical too, so that deleting the build's guard (env=clean) writes it and reds
# the self-test, with no caller of CI's own. GIT_INDEX_FILE is planted beside it only to shadow the caller's index. The
# functions under test are not changed: outside the self-test a caller's GIT_DIR is honoured as before. LIMIT: the
# victim proves the drop for git calls that read `os.environ` while the body runs. An environment copied at import, or
# bound as a default argument, is outside it: a git call handed one acts on the caller's GIT_DIR, the victim stays
# byte-identical, and the self-test can stay green. (This block is the same text in every script that carries it.)
_GIT_IDENTITY = ("GIT_AUTHOR_NAME", "GIT_AUTHOR_EMAIL", "GIT_AUTHOR_DATE",
                 "GIT_COMMITTER_NAME", "GIT_COMMITTER_EMAIL", "GIT_COMMITTER_DATE")


def _git_free_self_test(body):
    """Run `body()` (a self-test) with no caller GIT_* variable but the identity ones; red if the planted victim changed."""
    import hashlib
    import os
    import shutil
    import subprocess
    import tempfile

    def digest(top):
        h = hashlib.sha256()
        for d, dirs, files in os.walk(top):
            dirs.sort()
            for f in sorted(files):
                p = os.path.join(d, f)
                h.update(os.path.relpath(p, top).replace(os.sep, "/").encode("utf-8", "surrogateescape") + b"\0")
                with open(p, "rb") as fh:
                    h.update(hashlib.sha256(fh.read()).digest())
        return h.hexdigest()

    clean = {k: v for k, v in os.environ.items() if not k.startswith("GIT_") or k in _GIT_IDENTITY}
    saved = {k: v for k, v in os.environ.items() if k.startswith("GIT_")}
    tmp = tempfile.mkdtemp(prefix="selftest-victim-")
    try:
        outer = os.path.join(tmp, "outer")
        os.makedirs(os.path.join(outer, ".git", "objects"))
        os.makedirs(os.path.join(outer, ".git", "refs", "heads"))
        with open(os.path.join(outer, ".git", "HEAD"), "w", encoding="utf-8") as fh:
            fh.write("ref: refs/heads/main\n")
        outer_before = digest(outer)
        os.environ["GIT_DIR"] = os.path.join(outer, ".git")
        os.environ["GIT_INDEX_FILE"] = os.path.join(outer, ".git", "index")
        victim = os.path.join(tmp, "victim")
        os.makedirs(victim)
        with open(os.path.join(victim, "precious.txt"), "w", encoding="utf-8") as fh:
            fh.write("the victim's one file\n")
        # gc.auto / maintenance.auto OFF: a commit otherwise starts `git maintenance run --auto --detach`, whose
        # objects/maintenance.lock can outlive the commit and be read by `before` (a false victim red, 2026-12-04).
        g = ["git", "-C", victim, "-c", "user.name=victim", "-c", "user.email=victim@example.invalid",
             "-c", "commit.gpgsign=false", "-c", "gc.auto=0", "-c", "maintenance.auto=false"]
        for a in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "the victim's only commit"]):
            r = subprocess.run(g + a, env=clean, capture_output=True)
            if r.returncode != 0:
                print("SELF-TEST FAIL: the victim repository could not be built (git " + a[0] + " rc "
                      + str(r.returncode) + "), so the self-test's git environment is unproven")
                return 1
        before = digest(victim)
        os.environ["GIT_DIR"] = os.path.join(victim, ".git")
        os.environ["GIT_INDEX_FILE"] = os.path.join(victim, ".git", "index")
        dropped = [k for k in os.environ if k.startswith("GIT_") and k not in _GIT_IDENTITY]
        for k in dropped:
            del os.environ[k]
        print("self-test git environment: " + str(len(dropped)) + " GIT_* variable(s) dropped, a victim's GIT_DIR and "
              "GIT_INDEX_FILE among them; the victim is compared after the body", flush=True)
        changed = True
        try:
            rc = body()
        finally:
            changed = digest(victim) != before
            wrote_outer = digest(outer) != outer_before
            for k in [k for k in os.environ if k.startswith("GIT_")]:
                del os.environ[k]
            os.environ.update(saved)
            if changed:
                print("SELF-TEST FAIL: the self-test WROTE to the repository GIT_DIR named (the planted victim is not "
                      "byte-identical after the body): a git call of the self-test inherited the caller's GIT_* variables",
                      flush=True)
            if wrote_outer:
                print("SELF-TEST FAIL: the self-test WROTE to the OUTER repository planted before the victim's build "
                      "(not byte-identical after the body): a git call of the victim's build inherited the caller's "
                      "GIT_* variables", flush=True)
        return (rc or 1) if changed or wrote_outer else rc
    finally:
        for k in [k for k in os.environ if k.startswith("GIT_")]:
            del os.environ[k]
        os.environ.update(saved)
        shutil.rmtree(tmp, ignore_errors=True)


def self_test() -> int:
    return _git_free_self_test(_self_test_inner)


def _self_test_inner() -> int:
    """Each arm is driven red on a synthetic tree, beside a control that must stay green.

    A temporary git repository holds one Lean file and a RESULTS.md with one row. The
    control row passes all four arms; each mutant breaks exactly one claim and must read
    rc 1 with one FAIL line. A depth-1 clone of the same repository cannot run arm 4: it
    must read rc 0 with NOT CHECKED by default, and rc 2 under --require-commits.
    """
    import contextlib
    import io
    import shutil
    import tempfile

    global ROOT, RESULTS
    saved = (ROOT, RESULTS)
    tmp = tempfile.mkdtemp(prefix="results_lint_selftest_")
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
               GIT_COMMITTER_EMAIL="t@t", GIT_AUTHOR_DATE="2026-01-02T12:00:00",
               GIT_COMMITTER_DATE="2026-01-02T12:00:00")
    ok = True

    def git(*args: str, cwd: str) -> str:
        return subprocess.run(["git", *args], cwd=cwd, env=env, check=True,
                              capture_output=True, text=True).stdout.strip()

    def write(root: str, rel: str, text: str) -> None:
        os.makedirs(os.path.dirname(os.path.join(root, rel)), exist_ok=True)
        with open(os.path.join(root, rel), "w", encoding="utf-8") as fh:
            fh.write(text)

    def run(root: str, row: str, argv: list[str]) -> tuple[int, str]:
        global ROOT, RESULTS
        ROOT, RESULTS = root, os.path.join(root, "docs", "RESULTS.md")
        header = ("| Theorem | Plain statement | File:line | Date landed | Commit | Axioms |\n"
                  "|---|---|---|---|---|---|\n")
        write(root, "docs/RESULTS.md", "## T\n\n" + header + row + "\n")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = main(argv)
        return rc, buf.getvalue()

    def check(name: str, got: tuple[int, str], want_rc: int, want_text: str, fails: int) -> None:
        nonlocal ok
        rc, out = got
        good = rc == want_rc and want_text in out and out.count("FAIL  ") == fails
        ok &= good
        print(f"  {'ok ' if good else 'BAD'}  {name}: rc {rc}, {out.count('FAIL  ')} FAIL line(s)")

    try:
        repo = os.path.join(tmp, "full")
        os.makedirs(repo)
        git("init", "-q", cwd=repo)
        write(repo, "Salt/T.lean", "theorem good_thm : True := trivial\n")
        git("add", "-A", cwd=repo)
        git("commit", "-q", "-m", "one", cwd=repo)
        sha = git("rev-parse", "--short=9", "HEAD", cwd=repo)
        write(repo, "Salt/U.lean", "theorem later_thm : True := trivial\n")
        git("add", "-A", cwd=repo)
        git("commit", "-q", "-m", "two", cwd=repo)

        def row(name="good_thm", loc="Salt/T.lean:1", date="2026-01-02", commit=sha):
            return f"| `{name}` | s | `{loc}` | {date} | `{commit}` | std |"

        print("results_lint --self-test:")
        check("CONTROL, all four arms pass", run(repo, row(), []), 0, "commit resolves", 0)
        check("CONTROL, --require-commits on a full clone", run(repo, row(), ["--require-commits"]),
              0, "commit resolves", 0)
        check("arm 1: no such file", run(repo, row(loc="Salt/Nope.lean:1"), []), 1, "file not found", 1)
        check("arm 2: a name the file does not declare", run(repo, row(name="other_thm"), []), 1,
              "no declaration", 1)
        check("arm 3: a date not ISO", run(repo, row(date="2026/01/02"), []), 1, "not ISO", 1)
        check("arm 3: a commit not hex", run(repo, row(commit="zzzzzzz"), []), 1, "not a 7-40", 1)
        check("arm 4: a commit that resolves nowhere", run(repo, row(commit="deadbee"), []), 1,
              "does not resolve", 1)
        check("arm 4: a commit dated another day", run(repo, row(date="2026-01-03"), []), 1,
              "is dated 2026-01-02", 1)

        shallow = os.path.join(tmp, "shallow")
        subprocess.run(["git", "clone", "-q", "--depth", "1", "file://" + repo, shallow],
                       env=env, check=True, capture_output=True)
        if git("rev-parse", "--is-shallow-repository", cwd=shallow) != "true":
            ok = False
            print("  BAD  the depth-1 clone is not shallow, so the arm below tests nothing")
        check("shallow, default: NOT CHECKED, rc 0", run(shallow, row(), []), 0, "NOT CHECKED", 0)
        check("shallow, --require-commits: REFUSED, rc 2", run(shallow, row(), ["--require-commits"]),
              2, "REFUSED", 0)
    finally:
        ROOT, RESULTS = saved
        shutil.rmtree(tmp, ignore_errors=True)
    print("results_lint --self-test: " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
