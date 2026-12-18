#!/usr/bin/env python3
"""check_root_closure.py: is every module under Salt/ in the import closure of Salt.lean?

Why it exists: a bare `lake build` builds the default target `Salt` (lakefile.toml: `defaultTargets =
["Salt"]`, no `globs`), which is Salt.lean's import closure. A file under Salt/ that no import chain reaches
is never built, so CI never kernel-checks it, and the sentences in README.md and CLAUDE.md that say a bare
build builds every module, and checks every proof, under Salt/ would go false with every other gate green.
This gate fails on such a file. Docs gates runs it on every push and pull request; it needs no build.

METHOD, text only (no Lean): for each tracked .lean file under the root's directory, read the HEADER,
the leading run of `import` commands, skipping whitespace, `--` line comments and nested `/- ... -/` block
comments (doc comments included), and accepting the optional `module` / `prelude` keywords and the
`public` / `private` / `meta` / `all` import modifiers. The header ends at the first other token: an
`import` written later in a file (or inside a comment) is not an import. The closure is taken from the
root module over in-tree modules; out-of-tree imports (Mathlib, Lean, Init, Std) end a chain.

Usage: check_root_closure.py [--repo DIR] [--root Salt] [--allow FILE]   rc 0 all reached, 1 a file unreached
       check_root_closure.py --self-test                                  rc 0 iff every arm holds
--allow FILE: one module name per line (`#` comments), each a declared exception; an allowed module that IS
reached, or that names no file, is itself a finding (a stale exception).

LIMITS (printed beside every verdict): it reads source text, not lake's resolution: a module reached only
through a `lakefile` `globs` setting or a non-default target is invisible to it, and it does not check that a
reached file builds. It sees only tracked files (git ls-files), so an untracked stray is out of scope.
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile

IDENT = re.compile(r"[A-Za-z_\u00c0-\uffff][A-Za-z0-9_'!?\u00c0-\uffff]*(?:\.[A-Za-z_\u00c0-\uffff][A-Za-z0-9_'!?\u00c0-\uffff]*)*")
MODIFIERS = {"public", "private", "meta"}
LIMITS = ("LIMITS: source text, not lake's resolution (a lakefile glob or a non-default target is invisible); "
          "reached is not built; tracked files only")


def header_imports(text: str) -> list[str]:
    """The modules named by the leading run of import commands, comments skipped."""
    i, n, out = 0, len(text), []
    first = True

    def skip_ws_comments(i: int) -> int:
        while i < n:
            if text[i].isspace():
                i += 1
            elif text.startswith("--", i):
                j = text.find("\n", i)
                i = n if j < 0 else j + 1
            elif text.startswith("/-", i):
                depth, i = 1, i + 2
                while i < n and depth:
                    if text.startswith("/-", i):
                        depth, i = depth + 1, i + 2
                    elif text.startswith("-/", i):
                        depth, i = depth - 1, i + 2
                    else:
                        i += 1
            else:
                break
        return i

    def word(i: int):
        m = IDENT.match(text, i)
        return (m.group(0), m.end()) if m else (None, i)

    while True:
        i = skip_ws_comments(i)
        w, j = word(i)
        if first and w in ("module", "prelude"):
            i, first = j, False
            continue
        first = False
        k = j
        mods = []
        while w in MODIFIERS:
            mods.append(w)
            k = skip_ws_comments(k)
            w, k = word(k)
        if w != "import":
            return out
        k = skip_ws_comments(k)
        w, k = word(k)
        if w == "all":
            k = skip_ws_comments(k)
            w, k = word(k)
        if not w:
            return out
        out.append(w)
        i = k


def tracked_lean(repo: str, rootdir: str) -> list[str]:
    r = subprocess.run(["git", "-C", repo, "ls-files", "-z", "--", f"{rootdir}/*.lean", f"{rootdir}.lean"],
                       capture_output=True)
    if r.returncode != 0:
        sys.exit(f"check_root_closure: git ls-files failed in {repo}: {r.stderr.decode(errors='replace').strip()}")
    return sorted(p for p in r.stdout.decode().split("\0") if p)


def closure(repo: str, root: str, files: list[str] | None = None):
    """Walk the closure over `files` (repo-relative .lean paths; default: the tracked ones)."""
    files = tracked_lean(repo, root) if files is None else files
    mod_of = {f: f[:-5].replace("/", ".") for f in files}
    file_of = {m: f for f, m in mod_of.items()}
    if root not in file_of:
        sys.exit(f"check_root_closure: the root module {root} ({root}.lean) is not a tracked file in {repo}")
    seen, stack, edges = set(), [root], 0
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        with open(os.path.join(repo, file_of[m]), encoding="utf-8") as fh:
            for imp in header_imports(fh.read()):
                if imp in file_of:
                    edges += 1
                    stack.append(imp)
    under = [m for f, m in mod_of.items() if f.startswith(root + "/")]
    return under, seen, file_of, edges


def run(repo: str, root: str, allow_file: str | None, files: list[str] | None = None) -> int:
    under, seen, file_of, edges = closure(repo, root, files)
    allow = set()
    if allow_file:
        for line in open(allow_file, encoding="utf-8"):
            line = line.split("#", 1)[0].strip()
            if line:
                allow.add(line)
    unreached = sorted(m for m in under if m not in seen)
    bad = [m for m in unreached if m not in allow]
    stale = sorted(m for m in allow if m in seen or m not in file_of)
    reached = sum(1 for m in under if m in seen)
    for m in bad:
        print(f"  UNREACHED  {file_of[m]}  ({m}): no import chain from {root} reaches it, so a bare build never checks it")
    for m in stale:
        print(f"  STALE-ALLOW  {m}: {'reached' if m in seen else 'names no tracked file'}")
    verdict = "OK" if not bad and not stale else "FAIL"
    print(f"check_root_closure: {verdict}: {reached} of {len(under)} files under {root}/ reached from {root}.lean "
          f"({edges} in-tree import edges walked; {len(unreached) - len(bad)} allowed unreached; {len(stale)} stale allow)")
    print("  " + LIMITS)
    return 0 if verdict == "OK" else 1


def self_test() -> int:
    ok = True

    def expect(name, cond):
        nonlocal ok
        print(f"  {'ok  ' if cond else 'FAIL'} {name}")
        ok = ok and cond

    # header parser arms
    expect("plain imports", header_imports("import A.B\nimport C\n\ntheorem t : True := trivial\n") == ["A.B", "C"])
    expect("a doc comment line starting 'import' is not an import",
           header_imports("import A\n/-! import closure (+8 modules) -/\ntheorem t : True := trivial\n") == ["A"])
    expect("a plain block comment's 'import' is not read (the false-green direction)",
           header_imports("/- import X -/\nimport A\n") == ["A"])
    expect("nested block comment in the header", header_imports("/- a /- b -/ import X -/\nimport A\n") == ["A"])
    expect("line comment in the header", header_imports("-- import X\nimport A -- import Y\nimport B\n") == ["A", "B"])
    expect("an import after the first command is not an import",
           header_imports("import A\nopen Foo\nimport B\n") == ["A"])
    expect("module system modifiers", header_imports("module\npublic import A\nmeta import B\nimport all C\nprivate import D\n")
           == ["A", "B", "C", "D"])
    expect("prelude", header_imports("prelude\nimport Init.Core\n") == ["Init.Core"])
    expect("empty file", header_imports("") == [])
    # closure arms on a planted tree. The self-test runs no git: it lists its own files, so it cannot act on a
    # repository or index that a caller's GIT_DIR or GIT_INDEX_FILE names (git exports both to hooks). The
    # tracked-files listing is exercised by every real run instead.
    with tempfile.TemporaryDirectory() as d:
        def w(p, s):
            os.makedirs(os.path.dirname(os.path.join(d, p)) or d, exist_ok=True)
            open(os.path.join(d, p), "w", encoding="utf-8").write(s)
        w("Salt.lean", "import Salt.A\nimport Mathlib.Data.Nat\n")
        w("Salt/A.lean", "import Salt.B.C\n")
        w("Salt/B/C.lean", "/- import Salt.Orphan (a plain comment, not a doc comment) -/\ntheorem t : True := trivial\n")
        w("Salt/Orphan.lean", "import Salt.A\n")
        w("Other/X.lean", "")
        files = sorted(os.path.relpath(os.path.join(r, f), d).replace(os.sep, "/")
                       for r, _, fs in os.walk(d) for f in fs if f.endswith(".lean"))
        under, seen, _, edges = closure(d, "Salt", files)
        expect("transitive reach (Salt -> A -> B.C)", "Salt.B.C" in seen and edges == 2)
        expect("the orphan is unreached (imported only from a comment)", "Salt.Orphan" not in seen)
        expect("files outside Salt/ are out of scope", all(m.startswith("Salt.") for m in under) and len(under) == 3)
        import io, contextlib
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = run(d, "Salt", None, files)
        expect("rc 1 naming the orphan's file", rc == 1 and "UNREACHED  Salt/Orphan.lean" in buf.getvalue())
        allow = os.path.join(d, "allow.txt")
        open(allow, "w").write("Salt.Orphan  # declared\n")
        with contextlib.redirect_stdout(io.StringIO()):
            rc = run(d, "Salt", allow, files)
        expect("an allowed orphan reads rc 0", rc == 0)
        open(allow, "w").write("Salt.Orphan\nSalt.A\nSalt.Gone\n")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = run(d, "Salt", allow, files)
        expect("a stale allow (reached, or no file) is a finding",
               rc == 1 and "STALE-ALLOW  Salt.A: reached" in buf.getvalue() and "STALE-ALLOW  Salt.Gone" in buf.getvalue())
    print(f"check_root_closure --self-test: {'PASS' if ok else 'FAIL'}")
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", default=".")
    ap.add_argument("--root", default="Salt")
    ap.add_argument("--allow")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args()
    return self_test() if a.self_test else run(a.repo, a.root, a.allow)


if __name__ == "__main__":
    sys.exit(main())
