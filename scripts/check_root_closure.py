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

Usage: python3 scripts/check_root_closure.py [--repo DIR] [--root Salt] [--allow FILE]   rc 0 all reached, 1 a file unreached
       python3 scripts/check_root_closure.py --self-test                                  rc 0 iff every arm holds
       (rc 1 also when the lakefile moves what a bare build builds, or the listing under the root is empty)
--allow FILE: one module name per line (`#` comments), each a declared exception; an allowed module that IS
reached, or that names no file, is itself a finding (a stale exception).

THE LAKEFILE (added 2026-12-18, from a non-author read): the closure is what a bare build builds only while the
lakefile says so, so the gate reads lakefile.toml and fails unless the root is in `defaultTargets`, exactly one
[[lean_lib]] carries its name, that library sets none of `srcDir`, `roots`, `globs`, `defaultFacets`, and the
package sets no `srcDir`. Those keys are the ones of Lake's LeanLibConfig and PackageConfig (v4.32.0-rc1) that
change which of the root's modules a bare build checks. A lakefile.lean is refused: Lake prefers it to the .toml.
An EMPTY population is a failure, never `OK: 0 of 0`.

LIMITS (printed beside every verdict): it reads source text, not lake's resolution: a module reached only
through a non-default target is invisible to it, and it does not check that a reached file builds. It sees only
tracked files (git ls-files), so an untracked stray is out of scope. Needs Python 3.11 or later (tomllib).
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile

try:
    import tomllib
except ImportError:
    sys.exit("check_root_closure: needs Python 3.11 or later (tomllib reads the lakefile)")

IDENT = re.compile(r"[A-Za-z_\u00c0-\uffff][A-Za-z0-9_'!?\u00c0-\uffff]*(?:\.[A-Za-z_\u00c0-\uffff][A-Za-z0-9_'!?\u00c0-\uffff]*)*")
MODIFIERS = {"public", "private", "meta"}
LIB_KEYS = ("srcDir", "roots", "globs", "defaultFacets")  # each changes what a bare build of the library checks
LIMITS = ("LIMITS: source text, not lake's resolution (a non-default target is invisible); "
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


def lake_findings(repo: str, root: str) -> list[str]:
    """Why a bare `lake build` would not build exactly `root`'s import closure, read from the lakefile."""
    if os.path.exists(os.path.join(repo, "lakefile.lean")):
        return ["lakefile.lean exists, and Lake prefers it to lakefile.toml: this gate reads only the .toml"]
    try:
        with open(os.path.join(repo, "lakefile.toml"), "rb") as fh:
            conf = tomllib.load(fh)
    except (OSError, tomllib.TOMLDecodeError) as e:
        return [f"lakefile.toml unreadable: {e}"]
    out = []
    if root not in conf.get("defaultTargets", []):
        out.append(f"defaultTargets is {conf.get('defaultTargets')!r}: a bare build does not build {root}")
    if "srcDir" in conf:
        out.append(f"the package sets srcDir = {conf['srcDir']!r}: modules are not read from the repository root")
    libs = [lib for lib in conf.get("lean_lib", []) if lib.get("name") == root]
    if len(libs) != 1:
        out.append(f"{len(libs)} [[lean_lib]] named {root}, expected 1")
    for lib in libs:
        out += [f"lean_lib {root} sets {k} = {lib[k]!r}: a bare build is no longer {root}.lean's import closure"
                for k in LIB_KEYS if k in lib]
    return out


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
    conf = lake_findings(repo, root)
    if not under:
        conf.append(f"no tracked .lean file under {root}/: an empty population proves nothing")
    for c in conf:
        print(f"  CONFIG  {c}")
    for m in bad:
        print(f"  UNREACHED  {file_of[m]}  ({m}): no import chain from {root} reaches it, so a bare build never checks it")
    for m in stale:
        print(f"  STALE-ALLOW  {m}: {'reached' if m in seen else 'names no tracked file'}")
    verdict = "OK" if not bad and not stale and not conf else "FAIL"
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
        lake = 'name = "x"\ndefaultTargets = ["Salt"]\n[[lean_lib]]\nname = "Salt"\n[[lean_lib]]\nname = "Other"\n'
        w("lakefile.toml", lake)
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
        # lakefile arms: the tree is clean but for the orphan, which is allowed, so only the lakefile can red them
        open(allow, "w").write("Salt.Orphan\n")

        def conf_run(text, fs=files):
            w("lakefile.toml", text)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = run(d, "Salt", allow, fs)
            return rc, buf.getvalue()
        lib = '[[lean_lib]]\nname = "Salt"\n'
        for name, text, want in (
                ("defaultTargets empty", lake.replace('["Salt"]', "[]"), "defaultTargets is []"),
                ("defaultTargets absent", lake.replace('defaultTargets = ["Salt"]\n', ""), "defaultTargets is None"),
                ("defaultTargets names another library", lake.replace('["Salt"]', '["Other"]'), "does not build Salt"),
                ("package srcDir", 'srcDir = "x"\n' + lake, "the package sets srcDir"),
                ("no library of that name", lake.replace(lib, ""), "0 [[lean_lib]] named Salt"),
                ("library srcDir", lake.replace(lib, lib + 'srcDir = "x"\n'), "sets srcDir"),
                ("library roots", lake.replace(lib, lib + 'roots = ["Salt.A"]\n'), "sets roots"),
                ("library globs", lake.replace(lib, lib + 'globs = ["Salt.A"]\n'), "sets globs"),
                ("library defaultFacets", lake.replace(lib, lib + "defaultFacets = []\n"), "sets defaultFacets"),
                ("a lakefile that does not parse", "defaultTargets = [", "lakefile.toml unreadable")):
            rc, out = conf_run(text)
            expect(f"lakefile: {name} reads rc 1", rc == 1 and out.count("  CONFIG  ") == 1 and want in out)
        rc, out = conf_run(lake.replace('["Salt"]', '["Salt", "Other"]').replace('name = "Other"', 'name = "Other"\nroots = ["O"]'))
        expect("lakefile CONTROL: a second default target, and another library's roots, read rc 0",
               rc == 0 and "CONFIG" not in out)
        w("lakefile.lean", "")
        rc, out = conf_run(lake)
        expect("lakefile: a lakefile.lean beside the .toml reads rc 1", rc == 1 and "Lake prefers it" in out)
        os.remove(os.path.join(d, "lakefile.lean"))
        open(allow, "w").write("")
        rc, out = conf_run(lake, ["Salt.lean"])
        expect("an empty population reads rc 1", rc == 1 and "an empty population proves nothing" in out)
        bin_d = os.path.join(d, "stub_bin")
        os.makedirs(bin_d, exist_ok=True)
        gstub = os.path.join(bin_d, "git")
        env = {**os.environ, "PATH": bin_d + os.pathsep + os.environ.get("PATH", "")}
        w("lakefile.toml", lake)
        w("Salt.lean", "import Salt.A\n")
        w("Salt/A.lean", "")
        w("Salt/Orphan.lean", "")
        open(gstub, "w").write("#!/bin/sh\nprintf 'Salt.lean\\0Salt/A.lean\\0'\n")
        os.chmod(gstub, 0o755)
        c_ok = subprocess.run([sys.executable, os.path.abspath(__file__), "--repo", d], env=env, capture_output=True, text=True).returncode
        open(gstub, "w").write("#!/bin/sh\nprintf 'Salt.lean\\0Salt/A.lean\\0Salt/Orphan.lean\\0'\n")
        os.chmod(gstub, 0o755)
        c_bad = subprocess.run([sys.executable, os.path.abspath(__file__), "--repo", d], env=env, capture_output=True, text=True).returncode
        expect(f"CLI verdict: clean -> rc 0, unreached orphan -> rc 1 (got {(c_ok, c_bad)})", (c_ok, c_bad) == (0, 1))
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
