#!/usr/bin/env python3
"""salt_route.py — which command runs a Lean scratch from a salt checkout: the fleet wrapper, or bare `lake`.

Every Lean invocation on a fleet box goes through `../saltbuild.sh` (the fleet rule, 2026-08-06: the atomic
cross-seat lock, the thread cap, `-M`, the audit log). The wrapper is NOT TRACKED in this repository, so it does
not travel with a clone and a CI runner has none; there the bare `lake env lean` is required and harmless (a
runner is a private box with one job). The route is chosen from the CHECKOUT the calling script lives in
(`<root>/../saltbuild.sh`), never from the working directory.

A LINKED WORKTREE (`git worktree add <anywhere>`) has no sibling wrapper of its own unless it was made beside
one, and on a fleet box most are not (measured 2026-12-08: 34 of 36 salt worktrees on one box). Such a worktree
takes its MAIN checkout's `../saltbuild.sh`, found from git's common dir (`--git-common-dir` of a linked
worktree is the main checkout's `.git`), never from a path's spelling. A plain clone with neither stays bare,
so CI and outside clones are unchanged. The shape follows x86lean's lean_route.py (its D509).

  from salt_route import lean_wrapper     lean_wrapper(root) -> the wrapper's path, or None (bare)
  from salt_route import audit_log_path   audit_log_path(root) -> where that wrapper writes its audit record, or None
  python3 scripts/salt_route.py --which [ROOT]   print the route ROOT (default: this checkout) would take
  python3 scripts/salt_route.py --self-test      every arm, on real repositories built in a scratch directory

LIMITS: only `root`'s immediate parent and, for a linked worktree, its main checkout's immediate parent are
looked at; a subdirectory of a checkout, or a directory inside some other repository, answers bare (no walk
upward). A worktree of a BARE repository has no main checkout and answers bare. The callers print the route
they took, because a gate that silently picks one of two paths reports the same green for both.
"""
from __future__ import annotations

import os
import stat
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _runnable(path: str) -> bool:
    return os.path.isfile(path) and os.access(path, os.X_OK)


def wrapper_beside(root: str) -> str:
    """`<root>/../saltbuild.sh`, normalised (it may not exist)."""
    return os.path.normpath(os.path.join(root, os.pardir, "saltbuild.sh"))


def main_checkout(root: str) -> str | None:
    """The MAIN working tree of `root`'s repository when `root` is the top of a LINKED worktree, else None."""
    def git(*a):
        try:
            r = subprocess.run(["git", "-C", root, *a], capture_output=True, text=True, timeout=20)
        except (OSError, subprocess.SubprocessError):
            return None
        return r.stdout.strip() if r.returncode == 0 else None
    top = git("rev-parse", "--show-toplevel")
    common = git("rev-parse", "--path-format=absolute", "--git-common-dir")
    if not top or not common or os.path.realpath(top) != os.path.realpath(root):
        return None
    common = common.rstrip(os.sep)
    if os.path.basename(common) != ".git":
        return None   # a bare repository's worktree has no main checkout
    main = os.path.dirname(common)
    return None if os.path.realpath(main) == os.path.realpath(root) else main


def lean_wrapper(root: str = ROOT) -> str | None:
    """The fleet wrapper `root` routes through: its sibling `../saltbuild.sh` when executable, else (a linked
    worktree with none of its own) its MAIN checkout's; None when neither exists (CI, an outside clone)."""
    w = wrapper_beside(root)
    if _runnable(w):
        return w
    main = main_checkout(root)   # asked only when the sibling is absent: the common case runs no git
    if main is not None and _runnable(wrapper_beside(main)):
        return wrapper_beside(main)
    return None


def audit_log_path(root: str = ROOT) -> str | None:
    """Where the wrapper `root` routes through writes its machine record: $SALTBUILD_AUDITLOG when set, else the
    default the wrapper itself names (`SALTBUILD_AUDITLOG-<path>}`, read from the wrapper's text, so no path is
    written here); None when `root` routes bare or the wrapper names no default. The SAME wrapper as lean_wrapper,
    so a linked worktree reads its main checkout's record, where its own runs are written."""
    import re
    if os.environ.get("SALTBUILD_AUDITLOG"):
        return os.environ["SALTBUILD_AUDITLOG"]
    w = lean_wrapper(root)
    if w is None:
        return None
    try:
        text = open(w, encoding="utf-8").read()
    except OSError:
        return None
    m = re.search(r'SALTBUILD_AUDITLOG-([^}"]+)\}', text)
    return m.group(1) if m else None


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


def _self_test_inner() -> int:
    import shutil
    import tempfile
    fails, ran = [], []

    def arm(name, ok):
        print(("ok    " if ok else "FAIL  ") + name)
        ran.append(name)
        if not ok:
            fails.append(name)

    def git_(*a):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid",
                               "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null",
                               "-c", "gc.auto=0", "-c", "maintenance.auto=false", *a],
                              capture_output=True, text=True, timeout=60).returncode == 0

    def plant(path):
        with open(path, "w", encoding="utf-8") as f:
            f.write("#!/bin/sh\nexit 0\n")
        os.chmod(path, os.stat(path).st_mode | stat.S_IXUSR)

    tmp = tempfile.mkdtemp(prefix="salt-route-selftest-")
    try:
        # A plain directory with an executable sibling wrapper: the sibling, with no git asked.
        repo = os.path.join(tmp, "plain", "salt")
        os.makedirs(repo)
        arm("no wrapper anywhere -> None (bare)", lean_wrapper(repo) is None)
        w = os.path.join(tmp, "plain", "saltbuild.sh")
        plant(w)
        arm("an executable sibling ../saltbuild.sh -> that wrapper",
            os.path.realpath(lean_wrapper(repo) or "") == os.path.realpath(w))
        os.chmod(w, os.stat(w).st_mode & ~(stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH))
        arm("a NON-executable sibling -> None (bare)", lean_wrapper(repo) is None)
        deep = os.path.join(tmp, "plain", "deeper", "salt")
        os.makedirs(deep)
        plant(os.path.join(tmp, "plain", "saltbuild.sh"))
        arm("only the IMMEDIATE parent counts: a wrapper two levels up -> None", lean_wrapper(deep) is None)

        # A real repository with a LINKED worktree made elsewhere (a session scratch directory).
        base = os.path.join(tmp, "fleet")
        main = os.path.join(base, "salt")
        os.makedirs(main)
        built = git_("init", "-q", main) and git_("-C", main, "commit", "-q", "--allow-empty", "-m", "init")
        far = os.path.join(tmp, "scratch", "wt")
        built = built and git_("-C", main, "worktree", "add", "-q", "--detach", far)
        arm("fixture: a main checkout and a linked worktree were built", built)
        arm("a linked worktree whose MAIN checkout has NO wrapper -> None (bare)", lean_wrapper(far) is None)
        mw = os.path.join(base, "saltbuild.sh")
        plant(mw)
        arm("a linked worktree with no sibling takes its MAIN checkout's wrapper",
            os.path.realpath(lean_wrapper(far) or "") == os.path.realpath(mw))
        arm("the main checkout itself takes its sibling wrapper",
            os.path.realpath(lean_wrapper(main) or "") == os.path.realpath(mw))
        own = os.path.join(tmp, "scratch", "saltbuild.sh")
        plant(own)
        arm("a linked worktree WITH its own sibling takes its own, not the main checkout's",
            os.path.realpath(lean_wrapper(far) or "") == os.path.realpath(own))
        os.unlink(own)
        # A wrapper that is a SYMLINK (the fleet's wrappers are links into a shared tool tree): it routes.
        real = os.path.join(tmp, "tools", "saltbuild.sh")
        os.makedirs(os.path.dirname(real))
        plant(real)
        os.symlink(real, own)
        arm("a SYMLINKED sibling wrapper (to an executable) -> that wrapper",
            os.path.realpath(lean_wrapper(far) or "") == os.path.realpath(real))
        os.unlink(own)
        # The audit record the wrapper names: read from the SAME wrapper lean_wrapper picks.
        with open(mw, "w", encoding="utf-8") as f:
            f.write('#!/bin/sh\nAUDITLOG="${SALTBUILD_AUDITLOG-/fleet/main-audit.log}"\nexit 0\n')
        saved_al = os.environ.pop("SALTBUILD_AUDITLOG", None)
        try:
            arm("audit_log_path: a linked worktree reads its MAIN checkout's wrapper's default",
                audit_log_path(far) == "/fleet/main-audit.log")
            os.environ["SALTBUILD_AUDITLOG"] = "/set/by/env.log"
            arm("audit_log_path: $SALTBUILD_AUDITLOG overrides the wrapper's default", audit_log_path(far) == "/set/by/env.log")
            del os.environ["SALTBUILD_AUDITLOG"]
            # `deep` has no sibling wrapper and is no repository, so lean_wrapper reads None there and the
            # `w is None` branch is the one taken (`repo`'s sibling was re-planted executable above).
            arm("audit_log_path: no wrapper anywhere -> None (the bare branch, not a wrapper naming no default)",
                lean_wrapper(deep) is None and audit_log_path(deep) is None)
        finally:
            os.environ.pop("SALTBUILD_AUDITLOG", None)
            if saved_al is not None:
                os.environ["SALTBUILD_AUDITLOG"] = saved_al
        arm("main_checkout: a linked worktree names its main checkout",
            os.path.realpath(main_checkout(far) or "") == os.path.realpath(main))
        arm("main_checkout: the main checkout itself is not a LINKED worktree -> None", main_checkout(main) is None)
        sub = os.path.join(main, "sub")
        os.makedirs(sub)
        arm("a SUBDIRECTORY of a checkout is not a worktree top -> None (no walk upward)", lean_wrapper(sub) is None)
        far_sub = os.path.join(far, "sub")
        os.makedirs(far_sub)
        arm("a subdirectory of a LINKED worktree -> None (no walk upward)", lean_wrapper(far_sub) is None)

        # A worktree of a BARE repository: no main checkout, so bare even with a wrapper beside the bare repo AND one
        # beside the bare repo's parent (where a guard-less reading of the common dir as `<main>/.git` would look).
        bare = os.path.join(tmp, "barefleet", "x", "salt.git")
        os.makedirs(os.path.dirname(bare))
        bbuilt = git_("init", "-q", "--bare", bare)
        seed = os.path.join(tmp, "seed")
        bbuilt = bbuilt and git_("clone", "-q", bare, seed) and \
            git_("-C", seed, "commit", "-q", "--allow-empty", "-m", "s") and git_("-C", seed, "push", "-q", "origin", "HEAD")
        bwt = os.path.join(tmp, "barewt", "wt")
        bbuilt = bbuilt and git_("-C", bare, "worktree", "add", "-q", "--detach", bwt)
        plant(os.path.join(tmp, "barefleet", "x", "saltbuild.sh"))
        plant(os.path.join(tmp, "barefleet", "saltbuild.sh"))
        arm("fixture: a bare repository's worktree was built", bbuilt)
        arm("a worktree of a BARE repository -> None (it has no main checkout)", lean_wrapper(bwt) is None)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print(f"salt_route self-test: {len(ran) - len(fails)} of {len(ran)} arms hold" + ("" if not fails else f"; FAILED: {fails}"))
    return 1 if fails or not ran else 0


def self_test():
    return _git_free_self_test(_self_test_inner)


def main(argv: list[str]) -> int:
    if argv[:1] == ["--self-test"] and len(argv) == 1:
        return self_test()
    if argv[:1] == ["--which"] and len(argv) <= 2:
        root = os.path.abspath(argv[1]) if len(argv) == 2 else ROOT
        w = lean_wrapper(root)
        print(f"salt_route: {root} -> " + (f"via {w}" if w else "bare lake (no ../saltbuild.sh beside it or its main checkout)"))
        return 0
    print("usage: salt_route.py --which [ROOT] | --self-test", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
