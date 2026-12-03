#!/usr/bin/env python3
"""check_plain_cites -- A PLAIN `File.lean:N` (NO NAME): DOES LINE N STILL HOLD WHAT IT HELD WHEN THE CITE WAS WRITTEN?

Two modes. The REPORT (no --base) never goes red on a cite: rc 0 unless the usage is wrong (2). The DELTA (--base REV,
run on a pull request with REV its merge-base, as the cite gate takes it) goes red, rc 1, on a NEW STALE row: one that
is STALE at HEAD and whose row at REV is not STALE or does not exist. Main's own stale rows never red a pull request.
A REV git cannot read, or a REV that cannot be checked out into a temporary worktree, is NO VERDICT, rc 3: never green.
Beside the verdict the delta prints every NAME OTHER row on a line the pull request wrote (its blame commit is in
REV..HEAD), because a wrong re-key onto a non-blank line reads HOLDS and only NAME sees it; those never red. In CI the
self-test runs in the job's self-tests step; the delta on a pull request and the report on a push run in one step.

usage:  python3 scripts/check_plain_cites.py [--root DIR] [--verbose]      (--verbose also lists HOLDS and UNRESOLVED)
        python3 scripts/check_plain_cites.py [--root DIR] --base REV      (the delta: rc 0, 1 on a NEW STALE row, 3)
        python3 scripts/check_plain_cites.py --self-test

DELTA ROWS. A row's key is (citing file, the citing line's text, locator, N, ordinal among equal keys): the key whose
false-positive count was measured (0 new STALE over the base and head of 23 merged pull requests whose diff changes a
.lean file's line count, salt, read 2026-12-03); the ordinal keeps two verbatim-equal citing lines from collapsing into one row. A citing
file git reports renamed between REV and HEAD (`git diff -M`) keys its REV rows by the new path. Rows left unpaired on
both sides are then paired in file order within (citing file, locator, N): a citing line the pull request re-worded
around an unchanged locator keeps its row at REV.

WHY: check_cite_anchor.py reads a cite that NAMES its declaration (`Name` (`File.lean:N`)). A cite that names nothing
(`see Foo.lean:120`) is read by no gate: 574 of them in salt's .lean files at 05d8cf31 (this report). Nothing about
the line says what it pointed at. Its history does: C is the commit that last wrote the citing line (`git blame` at
HEAD, so a re-key by rekey_cites.py resets C). At C, line N of the cited file held a text T inside a declaration D (the
declaration whose doc block directly above its keyword holds the line, else the last keyword at or above it).

CLASSES, at HEAD (one per cite):
  HOLDS        line N is T, inside D (when T stands several times inside D, a cite moved from one copy onto another
               also reads HOLDS: the summary counts these as HOLDS-REPEATED)
  DRIFTED      T stands on another line: the one inside D if exactly one, else the only line in the file holding T.
               Printed: the new line, and the first version of the cited file after C whose line N is not T
  RE-HOMED     line N is T, but inside another declaration (one was added or removed above it)
  AMBIGUOUS    T moved and stands on several lines
  EDITED       T stands nowhere in the file: not judged (a re-worded line, or a removed one)
  BORN-BLANK   line N was blank at C;  BORN-EOF  N was past the cited file's end at C
  UNRESOLVED   the cited path does not exist at C (a rename, or a cite written before its file), or the locator resolves
               to no one tracked file now (FOREIGN / AMBIGUOUS, as check_cite_anchor's resolver says)
STALE: DRIFTED, RE-HOMED, AMBIGUOUS, BORN-BLANK, BORN-EOF.

NAME, beside every class, a CHECK and never a class or a red: MATCH when the sentence holding the cite names (in
backticks) the declaration line N was in at C; OTHER when it names declarations of the cited file and N was in none of
them; NONE when it names none. PRECISION, measured by hand on 2026-12-03 over salt 542f14d5 and saltworks 8ce3bb47
(38 OTHER flags): 6 born off, 2 the owner's checks, 1 already held by another census, 29 deliberate (a lemma cited
beside its definition's name, a use site, a quoted spelling). An OTHER is read by hand.

⛔ HOLDS NEVER SAYS C WAS RIGHT, and DRIFTED's new line only carries C's target forward. A cite wrong when written (or
re-keyed faithfully while wrong) reads HOLDS, or DRIFTED to a line just as wrong (salt Tactic/DyadicRec.lean:111, which
named `typeII_disc_reduce` and cited an `omega` line of another theorem). Only its sentence's own names can show it.

FORMS READ: `File.lean:N` and a slash list `File.lean:N/M/K` (one cite per member), in a tracked .lean file (the
citing population of check_cite_anchor's Tree). Not read: a range `:N-M`, a bare `:M` after a comma, a locator that
check_cite_anchor already reads as NAMED or as a BARE member, on any line that cite stands on (a cite wrapped onto
the next line is not counted twice).
"""
import collections
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_cite_anchor as cca  # noqa: E402  (the resolver, DECL and the comment lexer; never edited from here)

PLAIN_ONE = re.compile(r"(?<![A-Za-z0-9_./-])([A-Za-z0-9_./-]+\.lean)`?:(\d+)(?![0-9]|`?\s*[-–]\s*\d|/\d)")
PLAIN_LIST = re.compile(r"(?<![A-Za-z0-9_./-])([A-Za-z0-9_./-]+\.lean)`?:(\d+)((?:/\d+)+)(?![0-9])")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_.'!?]*")
END = re.compile(r"[.!?][\"*_)`]*(?:\s|$)")
CLASSES = ("HOLDS", "DRIFTED", "RE-HOMED", "AMBIGUOUS", "EDITED", "BORN-BLANK", "BORN-EOF", "UNRESOLVED")
STALE = ("DRIFTED", "RE-HOMED", "AMBIGUOUS", "BORN-BLANK", "BORN-EOF")
PRECISION = "38 OTHER read by hand on 2026-12-03: 6 born off, 2 owner checks, 1 held elsewhere, 29 deliberate"
LIMITS = ("LIMITS: report only; HOLDS and DRIFTED's new line never say C was right (a cite wrong when written holds); "
          "NAME is a check read by hand, from backtick spans in the cite's sentence only, cut at sentence ends (so a "
          "name in an earlier table cell is not seen); C is the commit that last wrote the citing line, so a cite "
          "written before its target took that form is judged at C; renames are not followed (UNRESOLVED); text is "
          "compared per line after trailing spaces; EDITED is not judged; the off-at walk reads the cited file's "
          "versions in log order after C (on a merged history it can name a side-branch version dated before C); a "
          "range, a bare `:M` after a comma and a cite in a non-.lean file are not read; HOLDS cannot tell two copies "
          "of T inside D apart (counted as HOLDS-REPEATED); dates are UTC; the citing lines are read from the working "
          "tree and blamed at HEAD, so run it on a clean checkout; measured after rekey_cites at the heads of the 124 "
          "salt pull requests merged since 2026-10-27 that re-keyed a cite (read 2026-12-03): 0 false STALE among 1,966 rows on "
          "re-keyed lines")
DELTA_LIMITS = ("DELTA LIMITS: REV is taken as given, so it must be the merge-base (with any other commit the other "
                "side's edits count as this pull request's); REV is read in a temporary worktree, and a REV git cannot "
                "read or check out is NO VERDICT (rc 3), never green; a citing file renamed between REV and HEAD is "
                "followed only where `git diff -M` pairs it (a rename it misses reds that file's stale rows); a row the "
                "pull request re-worded is paired with a row at REV left over in the same (citing file, locator, N), in "
                "file order, so a stale cite deleted and another written to the same locator in one citing file reads "
                "as the same row; NAME OTHER on lines the pull request wrote is printed and never red; a wrong re-key "
                "onto a non-blank line reads HOLDS (C is the re-key) and only that NAME list can show it")
ENV = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}


def git(root, *a):
    return subprocess.run(["git", "-C", root, *a], capture_output=True, env=ENV)


class Hist:
    """Versions of files and blame, read from the git repository at ROOT (cached)."""

    def __init__(self, root):
        self.root, self.cache = root, {}

    def show(self, rev, path):
        k = ("show", rev, path)
        if k not in self.cache:
            p = git(self.root, "show", f"{rev}:{path}")
            if p.returncode:
                self.cache[k] = None
            else:
                L = p.stdout.decode("utf-8", "replace").split("\n")
                self.cache[k] = L[:-1] if L and L[-1] == "" else L
        return self.cache[k]

    def blame(self, path):
        """final line -> (commit, author date), from `git blame --line-porcelain HEAD`."""
        k = ("blame", path)
        if k not in self.cache:
            p = git(self.root, "blame", "--line-porcelain", "HEAD", "--", path)
            res, cur = {}, None
            if p.returncode == 0:
                for l in p.stdout.decode("utf-8", "replace").split("\n"):
                    if l.startswith("\t"):
                        if cur:
                            res[cur[1]] = (cur[0], cur[2])
                        cur = None
                    elif (m := re.match(r"^([0-9a-f]{40}) \d+ (\d+)", l)):
                        cur = [m.group(1), int(m.group(2)), None]
                    elif cur and l.startswith("author-time "):
                        cur[2] = time.strftime("%Y-%m-%d", time.gmtime(int(l.split()[1])))
            self.cache[k] = res
        return self.cache[k]


def decls_of(L):
    """(keyword line, last name component) for every declaration outside a block comment."""
    inside = cca.starts_in_comment(L)
    return [(i, cca.last(m.group(1))) for i, l in enumerate(L, 1) if not inside[i - 1] and (m := cca.DECL.match(l))]


def in_doc_above(L, N, k):
    """Is line N inside the doc block directly above keyword line k (over blank, `@[` and `--` lines)?"""
    skip = lambda s: not s.strip() or s.lstrip().startswith(("@[", "--"))
    j = k - 1
    while j >= 1 and skip(L[j - 1]):
        j -= 1
    if j < 1 or not L[j - 1].rstrip().endswith("-/"):
        return N < k and all(skip(L[i - 1]) for i in range(N, k))
    o = j
    while o >= 1 and "/-" not in L[o - 1]:
        o -= 1
    return o >= 1 and o <= N < k


def anchor(D, N, L):
    """The declaration line N belongs to: the next one when N is in the doc block directly above its keyword, else the
    last keyword at or above N. (keyword line, name), or (0, None)."""
    best, nxt = (0, None), None
    for d in D:
        if d[0] > N:
            nxt = d
            break
        best = d
    return nxt if nxt and in_doc_above(L, N, nxt[0]) else best


def sentence_names(S, ln, loc):
    """Identifiers inside backtick spans in the SENTENCE holding the cite: the citing line cut at the sentence ends
    around the locator, extended to at most 2 lines above while no sentence end is met (a blank line, `/-`, `-/` or
    `--` alone stops it). A span holding `.lean` is skipped; each identifier by its last component, 3+ characters."""
    line = S[ln - 1]
    m = re.search(r"(?<![A-Za-z0-9_./-])" + re.escape(loc) + r"`?:\d", line)
    pos = m.start() if m else 0
    before, after = line[:pos], line[pos:]
    ends = list(END.finditer(before))
    if ends:
        before = before[ends[-1].end():]
    e = END.search(after)
    ctx, k = before + (after[:e.start()] if e else after), ln - 1
    while not ends and k >= 1 and k >= ln - 2:
        prev = S[k - 1].rstrip()
        if not prev.strip() or prev.strip() in ("/-", "-/", "--"):
            break
        ends = list(END.finditer(prev))
        ctx = (prev[ends[-1].end():] if ends else prev) + " " + ctx
        k -= 1
    out = set()
    for span in re.findall(r"`([^`]+)`", ctx):
        if ".lean" not in span:
            out |= {t.split(".")[-1] for t in IDENT.findall(span) if len(t.split(".")[-1]) >= 3}
    return out


def off_at(h, C, cited, n, tc, name):
    """The first version of CITED after C (log order) whose line N is not TC, or is TC in a declaration other than
    NAME: (sha, date), or None."""
    p = git(h.root, "log", "--reverse", "--format=%H %at", f"{C}..HEAD", "--", cited)
    for v in p.stdout.decode().split("\n"):
        if not v.strip():
            continue
        sha, at = v.split()[:2]
        date = time.strftime("%Y-%m-%d", time.gmtime(int(at)))              # UTC, as C's date is
        L = h.show(sha, cited)
        if L is None or n > len(L) or L[n - 1].rstrip() != tc or anchor(decls_of(L), n, L)[1] != name:
            return sha[:10], date
    return None


def cites(tree, root):
    """(citing, line, locator, n, cited file or None) for every plain cite in the citing population."""
    # NAMED and BARE locators: check_cite_anchor's, on every line each one stands on (its tree.spans: the name's line,
    # and the next one when the file and the number wrap there)
    rows = cca.scan(root, tree=tree)
    taken = {(r[0], ln, r[4]) for r in rows for ln in tree.spans[r]}
    out = []
    for rel in tree.files:
        for i, line in enumerate(tree.lines(rel)):
            found = [(m.group(1), int(m.group(2))) for m in PLAIN_ONE.finditer(line)]
            for m in PLAIN_LIST.finditer(line):
                found += [(m.group(1), int(x)) for x in [m.group(2)] + m.group(3).split("/")[1:]]
            for loc, n in found:
                if (rel, i + 1, n) in taken:
                    continue
                c, f = tree.resolve(loc, "")
                out.append((rel, i + 1, loc, n, None if c else f))
    return out


def judge(h, tree, row):
    rel, ln, loc, n, cited = row
    d = dict(citing=rel, ln=ln, loc=loc, n=n, cited=cited)
    if cited is None:
        return dict(d, cls="UNRESOLVED", why="no one tracked file at HEAD")
    b = h.blame(rel).get(ln)
    if not b:
        return dict(d, cls="UNRESOLVED", why="no blame for the citing line")
    C, Cdate = b[0], b[1]                                                  # the full sha to git; fmt prints 10
    d.update(C=C, Cdate=Cdate)
    LC = h.show(C, cited)
    if LC is None:
        return dict(d, cls="UNRESOLVED", why="the cited path does not exist at C")
    if n < 1 or n > len(LC):
        return dict(d, cls="BORN-EOF")
    tc = LC[n - 1].rstrip()
    DC = decls_of(LC)
    aC = anchor(DC, n, LC)
    d.update(aC=aC)
    if not tc.strip():
        return dict(d, cls="BORN-BLANK")
    named = sentence_names(tree.lines(rel), ln, loc) & {x[1] for x in DC}
    d.update(text=tc.strip()[:80], named=sorted(named),
             name="NONE" if not named else "MATCH" if aC[1] in named else "OTHER")
    LH = h.show("HEAD", cited) or []
    DH = decls_of(LH)
    cands = [i for i, l in enumerate(LH, 1) if l.rstrip() == tc]
    pref = [i for i in cands if anchor(DH, i, LH)[1] == aC[1]]
    if n <= len(LH) and LH[n - 1].rstrip() == tc:
        if anchor(DH, n, LH)[1] == aC[1]:
            return dict(d, cls="HOLDS", repeated=len(pref) > 1)
        return dict(d, cls="RE-HOMED", to=pref[0] if len(pref) == 1 else None, off=off_at(h, C, cited, n, tc, aC[1]))
    if not cands:
        cls, to = "EDITED", None
    elif len(pref) == 1:
        cls, to = "DRIFTED", pref[0]
    elif not pref and len(cands) == 1:
        cls, to = "DRIFTED", cands[0]
    else:
        cls, to = "AMBIGUOUS", None
    return dict(d, cls=cls, to=to, off=off_at(h, C, cited, n, tc, aC[1]))


def fmt(d):
    s = f"  {d['cls']:<10} {d['citing']}:{d['ln']}  {d['loc']}:{d['n']}"
    if d.get("C"):
        s += f"  C {d['C'][:10]} ({d['Cdate']})"
    if d.get("aC") and d["aC"][1]:
        s += f"  in `{d['aC'][1]}` :{d['aC'][0]} at C"
    if d.get("to"):
        s += f"  text now at :{d['to']} ({d['to'] - d['n']:+d})"
    if d.get("off"):
        s += f"  off at {d['off'][0]} ({d['off'][1]})"
    if d.get("why"):
        s += f"  ({d['why']})"
    if d.get("name") == "OTHER":
        s += f"  NAME OTHER {d['named']}: read by hand"
    return s


def run(root, verbose=False, out=print):
    t0 = time.time()
    tree, h = cca.Tree(root), Hist(root)
    res = [judge(h, tree, r) for r in cites(tree, root)]
    for d in res:
        if verbose or d["cls"] not in ("HOLDS", "UNRESOLVED") or d.get("name") == "OTHER":   # UNRESOLVED: counted
            out(fmt(d))
    c = collections.Counter(d["cls"] for d in res)
    nm = collections.Counter(d.get("name", "NONE") for d in res)
    out(f"check_plain_cites: REPORT (never red): {len(res)} plain cite(s) in {len(tree.files)} .lean file(s): "
        + " · ".join(f"{k} {c[k]}" for k in CLASSES) + f"; STALE {sum(c[k] for k in STALE)}; "
        f"HOLDS-REPEATED {sum(1 for d in res if d.get('repeated'))} (HOLDS where T stands more than once inside D); "
        f"NAME MATCH {nm['MATCH']} · OTHER {nm['OTHER']} (a check: {PRECISION}); {time.time() - t0:.1f} s")
    out(LIMITS)
    return res


# ------------------------------------------------------------------------------------------------ the delta
def keyed(root, res, renamed=None):
    """[(key, row)] in the report's order. key = (citing file, the citing line's text, locator, N, ordinal among equal
    keys); RENAMED maps a citing path at REV to its path at HEAD."""
    seen, out, text = collections.Counter(), [], {}
    for d in res:
        if d["citing"] not in text:
            with open(os.path.join(root, d["citing"]), encoding="utf-8", errors="replace") as fh:
                text[d["citing"]] = fh.read().split("\n")
        k = ((renamed or {}).get(d["citing"], d["citing"]), text[d["citing"]][d["ln"] - 1].strip(), d["loc"], d["n"])
        seen[k] += 1
        out.append((k + (seen[k],), d))
    return out


def pair(head, base):
    """For each HEAD row (by index), its row at REV or None: first by the full key, then the rows left on both sides in
    file order within (citing file, locator, N)."""
    bkey = {k: d for k, d in base}
    part, used, left = {}, set(), []
    for i, (k, _) in enumerate(head):
        if k in bkey:
            part[i] = bkey[k]
            used.add(k)
        else:
            left.append(i)
    rest = collections.defaultdict(list)
    for k, d in base:
        if k not in used:
            rest[(k[0], k[2], k[3])].append(d)
    for i in left:
        k = head[i][0]
        q = rest.get((k[0], k[2], k[3]))
        part[i] = q.pop(0) if q else None
    return part


def renames(root, rev):
    """{path at REV: path at HEAD} for every file `git diff -M` reports renamed between REV and HEAD."""
    f = git(root, "diff", "--name-status", "-M", "-z", rev, "HEAD").stdout.decode("utf-8", "replace").split("\0")
    m, i = {}, 0
    while i < len(f) and f[i]:
        if f[i][0] in "RC":
            if f[i][0] == "R":
                m[f[i + 1]] = f[i + 2]
            i += 3
        else:
            i += 2
    return m


def delta(root, rev, verbose=False, out=print, got=None):
    """The delta against REV: rc 0, 1 (a NEW STALE row) or 3 (NO VERDICT: REV could not be read). GOT, a dict, receives
    the rows (for the self-test)."""
    t0 = time.time()

    def no_verdict(why):
        out(f"check_plain_cites: NO VERDICT (rc 3, never green): --base {rev}: {why}")
        out(LIMITS)
        out(DELTA_LIMITS)
        return 3

    p = git(root, "rev-parse", "--verify", "--quiet", rev + "^{commit}")
    if p.returncode:
        return no_verdict("not a commit git can read here")
    B = p.stdout.decode().strip()
    hs, bs = [], []
    head = keyed(root, run(root, verbose=verbose, out=hs.append))
    th = time.time() - t0
    tmp = tempfile.mkdtemp(prefix="check-plain-cites-base-")
    wt = os.path.join(tmp, "base")
    try:
        p = git(root, "worktree", "add", "--quiet", "--detach", wt, B)
        if p.returncode:
            return no_verdict("git worktree add failed: " + p.stderr.decode("utf-8", "replace").strip()[:300])
        base = keyed(wt, run(wt, out=bs.append), renames(root, B))
    except Exception as e:                                                  # a crash at REV is no verdict, not green
        return no_verdict(f"reading it raised {e!r}")
    finally:
        git(root, "worktree", "remove", "--force", wt)
        shutil.rmtree(tmp, ignore_errors=True)
    tb = time.time() - t0 - th
    part = pair(head, base)
    new, kept = [], set()
    for i, (k, d) in enumerate(head):
        if d["cls"] in STALE:
            if part[i] is not None and part[i]["cls"] in STALE:
                kept.add(id(part[i]))
            else:
                new.append((d, part[i]))
    mine = set(git(root, "rev-list", f"{B}..HEAD").stdout.decode().split())
    names = [d for _, d in head if d.get("name") == "OTHER" and d.get("C") in mine]
    if got is not None:
        got.update(new=new, names=names, head=[d for _, d in head], base=[d for _, d in base])
    if verbose:
        for s in hs[:-2]:                                                   # the head's rows; its summary is below
            out(s)
    for d, b in new:
        out("  NEW STALE " + fmt(d)[2:] + ("  (no row at the base)" if b is None else f"  (at the base: {b['cls']})"))
    for d in names:
        out("  NAME OTHER ON A LINE THIS PULL REQUEST WROTE (read by hand, never red) " + fmt(d)[2:])
    sb = sum(1 for _, d in base if d["cls"] in STALE)
    out("  at the head: " + [s for s in hs if s.startswith("check_plain_cites: REPORT")][0])
    out("  at the base: " + [s for s in bs if s.startswith("check_plain_cites: REPORT")][0])
    out(f"check_plain_cites: DELTA (red on NEW STALE) against --base {B[:10]}: NEW STALE {len(new)}; STALE at the base "
        f"{sb}, at the head {sum(1 for _, d in head if d['cls'] in STALE)}, gone {sb - len(kept)}; NAME OTHER on lines "
        f"this pull request wrote {len(names)} (printed, never red); head {th:.1f} s, base {tb:.1f} s, "
        f"{time.time() - t0:.1f} s in all")
    out(LIMITS)
    out(DELTA_LIMITS)
    return 1 if new else 0


# ------------------------------------------------------------------------------------------------ self-test
def self_test():
    """A scratch repository, GIT_* stripped, plants one cite per class and arm; each expected value is the plant's own."""
    fails, n = [], 0

    def check(what, cond):
        nonlocal n
        n += 1
        print(("PASS " if cond else "FAIL ") + what)
        if not cond:
            fails.append(what)

    A1 = ["theorem alpha : True := trivial", "", "theorem beta : True := by", "  trivial", "theorem gamma : True := by",
          "  trivial"]
    with tempfile.TemporaryDirectory(prefix="check-plain-cites-") as t:
        g = lambda *a: subprocess.run(["git", "-C", t, "-c", "user.name=t", "-c", "user.email=t@t", *a],
                                      capture_output=True, text=True, env=ENV)
        put = lambda name, lines: open(os.path.join(t, name), "w").write("\n".join(lines) + "\n")
        commit = lambda msg: (g("add", "-A"), g("commit", "-q", "-m", msg), g("rev-parse", "--short=10", "HEAD"))[2] \
            .stdout.strip()
        g("init", "-q")
        put("A.lean", A1)
        put("R.lean", ["theorem r1 : True := by", "  trivial", "theorem r2 : True := by", "  trivial"])
        put("E.lean", ["theorem e : 1 = 1 := rfl"])
        put("M.lean", ["theorem m : True := by", "  trivial"])
        put("Q.lean", ["theorem q1 : True := by", "  trivial", "theorem q3 : True := trivial"])
        put("D.lean", ["theorem d0 : True := trivial", "/-- same -/", "theorem d1 : True := trivial", "/-- same -/",
                       "theorem d2 : True := trivial"])
        put("K.lean", ["theorem kk1 : True := by", "/-", "theorem fake : True := trivial", "-/", "  trivial"])
        put("P.lean", ["theorem p0 : True := by", "  exact trivial", "theorem p1 : True := by", "  exact trivial"])
        put("W.lean", ["theorem w1 : True := by", "  trivial", "theorem w2 : True := by", "  exact trivial"])
        put("Y.lean", ["theorem y1 : True := by", "  exact True.intro", "theorem y2 : True := trivial"])
        B1 = ["-- see A.lean:1 (alpha)", "-- see A.lean:3 (beta, re-keyed later)", "-- see A.lean:2 (a blank)",
              "-- see A.lean:99 (past the end)", "-- see A.lean:4 (inside beta)", "-- see R.lean:2 (inside r1)",
              "-- see E.lean:1 (e, edited later)", "-- see M.lean:2 (inside m)", "-- see N.lean:1 (not yet written)",
              "-- see A.lean:6 (inside gamma, never moved)", "-- see Q.lean:2 (inside q1; q2 is added after it)",
              "-- see D.lean:2 (d1's doc line; dX is added above it)",
              "-- the sentence names `alpha` across a line", "-- break, and cites A.lean:5", "",
              "-- `gamma` sits at A.lean:5.", "-- a list A.lean:1/3 (alpha, beta)",
              "-- `beta` (`A.lean:3`) is NAMED, so check_cite_anchor reads it and this check does not",
              "-- a range A.lean:3-4 is not read",
              "-- `kk1` holds the step at K.lean:5 (a `theorem` inside a block comment is no declaration)",
              "-- `alpha` is elsewhere. Here the cite is A.lean:5 alone",
              "-- see P.lean:4 (inside p1; p0 above it holds the same text)",
              "-- see W.lean:2 (inside w1; gains a trailing space, then a twin)",
              "-- see W.lean:4 (inside w2; gains a trailing space, then moves down)",
              "-- see Y.lean:2 (inside y1; the text moves into y2)",
              "-- a NAMED cite wrapped after its name, `beta`",
              "-- (`A.lean:3`) stands on this line too, so this check does not read it",
              "-- and in the parenthesis (`beta`,",
              "-- `Z.lean:3`) the same, where the gate reads that form"]
        put("B.lean", B1)
        c1 = commit("c1")
        put("A.lean", ["-- one", "-- two"] + A1)
        put("N.lean", ["theorem n : True := trivial"])
        put("W.lean", ["theorem w1 : True := by", "  trivial ", "theorem w2 : True := by", "  exact trivial "])
        c2 = commit("c2: A.lean grows by 2 at its top; two W.lean lines gain a trailing space")
        B3 = list(B1)
        B3[1] = "-- see A.lean:5 (beta, re-keyed)"
        B3[9] = "-- see A.lean:8 (inside gamma, re-keyed)"
        put("B.lean", B3)
        c3 = commit("c3: two cites re-keyed by hand")
        put("R.lean", ["theorem r0 : True := by", "  trivial", "theorem r1 : True := by", "  trivial",
                       "theorem r2 : True := by", "  trivial"])
        put("E.lean", ["theorem e : 2 = 2 := rfl"])
        put("M.lean", ["-- x", "theorem m : True := by", "  trivial", "  trivial"])
        put("Q.lean", ["-- top", "theorem q1 : True := by", "  trivial", "theorem q2 : True := by", "  trivial",
                       "theorem q3 : True := trivial"])
        put("D.lean", ["theorem d0 : True := trivial", "theorem dX : True := trivial", "/-- same -/",
                       "theorem d1 : True := trivial", "/-- same -/", "theorem d2 : True := trivial"])
        put("K.lean", ["-- top", "theorem kk1 : True := by", "  trivial"])
        put("P.lean", ["theorem p0 : True := by", "  exact trivial", "theorem p1 : True := by", "  -- x",
                       "  exact trivial"])
        put("W.lean", ["theorem w1 : True := by", "  trivial ", "  trivial", "theorem w2 : True := by",
                       "  exact trivial "])
        put("Y.lean", ["theorem y1 : True := trivial", "theorem y2 : True := by", "  exact True.intro"])
        c4 = commit("c4: r0 above r1; e edited; m gains a second trivial; q2 added; dX added; K's comment gone;"
                    " p1 gains a line; w1 gains a twin; y1's step moves into y2")
        sink = []
        res = run(t, out=sink.append)
        got = {(d["citing"], d["ln"], d["n"]): d for d in res}
        want = {(1, 1): ("DRIFTED", 3, c2), (2, 5): ("HOLDS", None, None), (3, 2): ("BORN-BLANK", None, None),
                (4, 99): ("BORN-EOF", None, None), (5, 4): ("DRIFTED", 6, c2), (6, 2): ("RE-HOMED", 4, c4),
                (7, 1): ("EDITED", None, c4), (8, 2): ("AMBIGUOUS", None, c4), (9, 1): ("UNRESOLVED", None, None),
                (10, 8): ("HOLDS", None, None), (11, 2): ("DRIFTED", 3, c4), (12, 2): ("DRIFTED", 3, c4),
                (14, 5): ("DRIFTED", 7, c2), (16, 5): ("DRIFTED", 7, c2), (17, 1): ("DRIFTED", 3, c2),
                (17, 3): ("DRIFTED", 5, c2), (20, 5): ("DRIFTED", 3, c4), (21, 5): ("DRIFTED", 7, c2),
                (22, 4): ("DRIFTED", 5, c4), (23, 2): ("HOLDS", None, None), (24, 4): ("DRIFTED", 5, c4),
                (25, 2): ("DRIFTED", 3, c4)}
        mine = sorted((ln, nn) for (f, ln, nn) in got if f == "B.lean")
        gate = cca.scan(t, tree=cca.Tree(t))
        inparen = any(r[0] == "B.lean" and r[1] == 28 for r in gate)     # #924's form, read by the gate at :28
        pop = sorted(list(want) + ([] if inparen else [(29, 3)]))
        check(f"the population is B.lean's {len(pop)} plain cites, not the NAMED one (:18) or the range (:19) (got"
              f" {mine})", mine == pop)
        check("a cite the gate reads stands on every line of its spans, so neither the file line of a NAMED cite"
              " wrapped after its name (B.lean:27) nor, where the gate reads that form, the file line of a wrapped"
              " (`Name`, `File.lean:N`) (:29) is a plain cite; the plain finder does see both locators",
              any(r[0] == "B.lean" and r[1] == 26 for r in gate) and ("B.lean", 27, 3) not in got
              and (not inparen or ("B.lean", 29, 3) not in got)
              and all(PLAIN_ONE.search(B1[k]) for k in (26, 28)))
        for (ln, nn), (cls, to, off) in sorted(want.items()):
            d = got.get(("B.lean", ln, nn), {})
            ok = d.get("cls") == cls and d.get("to") == to and (off is None or (d.get("off") or ("",))[0] == off)
            check(f"B.lean:{ln} :{nn} reads {cls}" + (f" to :{to}" if to else "") + (f" off at {off}" if off else "")
                  + f" (got {d.get('cls')} to {d.get('to')} off {d.get('off')})", ok)
        check("a re-keyed cite's C is the re-key commit c3, not c1, and C is held as a full sha",
              got.get(("B.lean", 2, 5), {}).get("C", "")[:10] == c3 and got.get(("B.lean", 1, 1), {}).get("C", "")[:10]
              == c1 and len(got.get(("B.lean", 1, 1), {}).get("C", "")) == 40)
        check("HOLDS-REPEATED marks exactly the HOLDS whose text stands twice inside its declaration (B.lean:23)",
              [k for k, d in got.items() if d.get("repeated")] == [("B.lean", 23, 2)])
        check("a doc line belongs to the declaration below it (D.lean:2 at C in `d1`)",
              (got.get(("B.lean", 12, 2), {}).get("aC") or (0, None))[1] == "d1")
        check("NAME reads OTHER where the sentence names another declaration (B.lean:14), MATCH where it names the cited"
              " one (:16), NONE where it names none (:1), and a sentence ended by a period lends no name to the next"
              " (:17)", got.get(("B.lean", 14, 5), {}).get("name") == "OTHER"
              and got.get(("B.lean", 16, 5), {}).get("name") == "MATCH"
              and got.get(("B.lean", 1, 1), {}).get("name") == "NONE"
              and got.get(("B.lean", 17, 1), {}).get("name") == "NONE")
        check("a `theorem` inside a block comment is no declaration: K.lean:5 at C is in `kk1`, NAME MATCH (B.lean:20)",
              (got.get(("B.lean", 20, 5), {}).get("aC") or (0, None))[1] == "kk1"
              and got.get(("B.lean", 20, 5), {}).get("name") == "MATCH")
        check("a sentence ended earlier on the citing line lends it no name (B.lean:21 names `alpha` before a period)",
              got.get(("B.lean", 21, 5), {}).get("name") == "NONE")
        summ = [s for s in sink if s.startswith("check_plain_cites: REPORT")]
        check(f"the summary line counts {len(pop)} cites, STALE 17, HOLDS-REPEATED 1, NAME OTHER 1 and the measured"
              " precision, then the LIMITS", len(summ) == 1 and f" {len(pop)} plain cite(s) " in summ[0]
              and "; STALE 17;" in summ[0]
              and "; HOLDS-REPEATED 1 (" in summ[0]
              and " OTHER 1 (a check: " + PRECISION + ")" in summ[0] and sink[-1] == LIMITS)
    # ---- THE DELTA (--base): a second scratch repository. c0 writes the cites; c1, the base, puts a blank line in z1,
    # so three of them are STALE there. The pull request p1 changes what each arm names. Every row is the plant's own.
    with tempfile.TemporaryDirectory(prefix="check-plain-cites-delta-") as t:
        g = lambda *a: subprocess.run(["git", "-C", t, "-c", "user.name=t", "-c", "user.email=t@t", *a],
                                      capture_output=True, text=True, env=ENV)
        put = lambda name, lines: open(os.path.join(t, name), "w").write("\n".join(lines) + "\n")
        commit = lambda msg: (g("add", "-A"), g("commit", "-q", "-m", msg), g("rev-parse", "HEAD"))[2].stdout.strip()
        g("init", "-q")
        X = ["theorem x1 : True := by", "  exact trivial", "theorem x2 : True := by", "  exact True.intro",
             "theorem x3 : True := trivial"]
        W = ["theorem w_one : True := trivial", "theorem w_two : True := trivial"]   # NAME reads 3+ characters
        put("X.lean", X)
        put("W.lean", W)
        put("Z.lean", ["theorem z1 : True := by", "  trivial", "theorem z2 : True := by", "  exact z1"])
        S = ["-- see X.lean:2 (holds at the base; the pull request puts a line atop X.lean)",
             "-- see Z.lean:2 (stale at the base, untouched)", "-- twin X.lean:4", "-- twin X.lean:4",
             "-- see Z.lean:2 (stale at the base; the pull request re-words this line)",
             "-- `w_two` holds at W.lean:1 (NAME OTHER, untouched)"]
        put("S.lean", S)
        put("R.lean", ["-- see Z.lean:4 (stale at the base; the pull request renames this file)"])
        Y = ["theorem y_one : True := by", "  exact trivial", "theorem y_two : True := trivial"]
        put("Y.lean", Y)
        put("T.lean", ["-- twin Y.lean:2"])
        commit("c0")
        put("Y.lean", Y[:1] + [""] + Y[1:])
        put("T.lean", ["-- twin Y.lean:2", "-- twin Y.lean:2"])
        commit("cA: a blank line in y_one, and T.lean's second twin written onto it (BORN-BLANK)")
        put("Y.lean", Y)
        put("Z.lean", ["theorem z1 : True := by", "", "  trivial", "theorem z2 : True := by", "  exact z1"])
        c1 = commit("c1, the base: y_one restored (T.lean:1 HOLDS, T.lean:2 stays BORN-BLANK); a blank line in z1")
        g("checkout", "-q", "-b", "pr")
        put("X.lean", ["-- one line atop, no re-key"] + X)
        put("Y.lean", ["-- one line atop, no re-key"] + Y)
        g("mv", "R.lean", "R2.lean")
        S2 = S[:4] + ["-- see Z.lean:2 (stale at the base; re-worded by the pull request)"] + S[5:] + [
            "-- `w_two` holds at W.lean:1 (written by the pull request)",
            "-- see Z.lean:2 (written by the pull request onto a blank line)"]
        put("S.lean", S2)
        p1 = commit("p1: a line atop X.lean and Y.lean; R.lean renamed; S.lean:5 re-worded; S.lean:7 and :8 written")

        def drive(rev):
            got, sink = {}, []
            rc = delta(t, rev, out=sink.append, got=got)
            at = lambda rows: {(d["citing"], d["ln"], d["n"]): d for d in rows}
            return rc, sink, got, at(got.get("head", [])), at(d for d, _ in got.get("new", []))

        rc, sink, got, head, new = drive(c1)
        want = {("S.lean", 1, 2): "DRIFTED", ("S.lean", 3, 4): "DRIFTED", ("S.lean", 4, 4): "DRIFTED",
                ("S.lean", 8, 2): "BORN-BLANK", ("T.lean", 1, 2): "DRIFTED"}
        check(f"p1 against c1: rc 1 and NEW STALE is exactly S.lean:1, :3, :4, :8 and T.lean:1 (got rc {rc}, "
              f"{sorted((k[0], k[1], v['cls']) for k, v in new.items())})",
              rc == 1 and {k: v["cls"] for k, v in new.items()} == want)
        check("the two verbatim twins S.lean:3 and :4 are BOTH new (the head's rows are a list: none is dropped)",
              ("S.lean", 3, 4) in new and ("S.lean", 4, 4) in new)
        tb = {(d["citing"], d["ln"]): d["cls"] for d in got.get("base", [])}
        check(f"T.lean's verbatim twins differ at the base (got {tb.get(('T.lean', 1))}, {tb.get(('T.lean', 2))}): the "
              "ordinal pairs each with its own row, so T.lean:1 is new and T.lean:2 (BORN-BLANK at both) is not; a key "
              "without the ordinal pairs both with the last", tb.get(("T.lean", 1)) == "HOLDS"
              and tb.get(("T.lean", 2)) == "BORN-BLANK" and ("T.lean", 1, 2) in new and ("T.lean", 2, 2) not in new
              and head.get(("T.lean", 2, 2), {}).get("cls") == "BORN-BLANK")
        keep = {("S.lean", 2, 2): "DRIFTED", ("S.lean", 5, 2): "BORN-BLANK", ("R2.lean", 1, 4): "DRIFTED"}
        check(f"STALE at the head and at the base, so not new: S.lean:2 untouched, S.lean:5 re-worded (paired in its "
              f"(file, locator, N)), R2.lean:1 renamed from R.lean (got {[(k, head.get(k, {}).get('cls')) for k in keep]})",
              all(head.get(k, {}).get("cls") == c and k not in new for k, c in keep.items()))
        check("R2.lean:1's C is c0 (blame follows the rename), so the rename arm reads a row STALE at both commits",
              head.get(("R2.lean", 1, 4), {}).get("C") == g("rev-list", "--max-parents=0", "HEAD").stdout.strip())
        check("NAME OTHER on a line the pull request wrote lists S.lean:7 only (S.lean:6 is NAME OTHER, not written by it)",
              [(d["citing"], d["ln"]) for d in got.get("names", [])] == [("S.lean", 7)]
              and head.get(("S.lean", 6, 1), {}).get("name") == "OTHER")
        dl = [s for s in sink if s.startswith("check_plain_cites: DELTA")]
        check("the DELTA line reads NEW STALE 5, STALE at the base 4, at the head 9, gone 0, one NAME row and the seconds,"
              " then LIMITS and DELTA_LIMITS", len(dl) == 1 and ": NEW STALE 5; STALE at the base 4, at the head 9, gone 0;"
              " NAME OTHER on lines this pull request wrote 1 (" in dl[0] and " s in all" in dl[0]
              and sink[-2:] == [LIMITS, DELTA_LIMITS])
        check("the base's temporary worktree is removed", g("worktree", "list", "--porcelain").stdout.count("worktree ") == 1)
        check("the caller's checkout is never moved: HEAD is still p1 and the tree is clean after the run (the base is read"
              " in its own worktree, not by a checkout another process could race)",
              g("rev-parse", "HEAD").stdout.strip() == p1 and g("status", "--porcelain").stdout == "")
        # h2c's control: one line atop a cited file with no re-key reds; the same commit followed by the re-key does not.
        g("checkout", "-q", "-b", "ctl", c1)
        put("X.lean", ["-- one line atop, no re-key"] + X)
        commit("k1: one line atop X.lean, no re-key")
        rc1, _, _, _, new1 = drive(c1)
        put("S.lean", [S[0].replace("X.lean:2", "X.lean:3"), S[1], "-- twin X.lean:5", "-- twin X.lean:5"] + S[4:])
        commit("k2: the three cites of X.lean re-keyed")
        rc2, _, _, head2, new2 = drive(c1)
        check(f"CONTROL: a line atop X.lean with no re-key reds (rc {rc1}, new {sorted(k[1] for k in new1)}); the re-key "
              f"after it does not (rc {rc2}, new {len(new2)}, S.lean:1 {head2.get(('S.lean', 1, 3), {}).get('cls')})",
              rc1 == 1 and sorted(k[1] for k in new1) == [1, 3, 4] and rc2 == 0 and not new2
              and head2.get(("S.lean", 1, 3), {}).get("cls") == "HOLDS")
        # a merge of main: m1 (on main) makes S.lean:6 stale; merged into the branch, it is not the branch's.
        g("checkout", "-q", "-b", "main2", c1)
        put("W.lean", ["-- one line atop W.lean, on main"] + W)
        m1 = commit("m1: on main, a line atop W.lean")
        g("checkout", "-q", "ctl")
        g("merge", "-q", "--no-edit", "main2")
        rc3, _, _, head3, new3 = drive(g("merge-base", m1, "HEAD").stdout.strip())
        rc4, _, _, _, new4 = drive(c1)
        check(f"a merge of main against the merge-base: S.lean:6 is STALE at the head and not new (rc {rc3}, "
              f"{head3.get(('S.lean', 6, 1), {}).get('cls')}); against the pre-merge base c1 it reads new (rc {rc4})",
              rc3 == 0 and head3.get(("S.lean", 6, 1), {}).get("cls") == "DRIFTED" and not new3
              and rc4 == 1 and list(new4) == [("S.lean", 6, 1)])
        rc5, sink5, _, _, _ = drive("0" * 40)
        rc6, _, _, _, _ = drive("no-such-rev")
        rc7, _, _, _, new7 = drive("HEAD")
        real = globals()["run"]

        def crash_at_base(root, **kw):
            if root != t:
                raise OSError("planted: the read at the base fails")
            return real(root, **kw)

        globals()["run"] = crash_at_base
        try:
            rc8, sink8, _, _, _ = drive(c1)
        finally:
            globals()["run"] = real
        check(f"a base git cannot read is NO VERDICT, rc 3, never green (rc {rc5} and {rc6}); the head against itself is "
              f"rc 0 (rc {rc7})", rc5 == 3 and rc6 == 3 and any("NO VERDICT" in s for s in sink5)
              and sink5[-1] == DELTA_LIMITS and rc7 == 0 and not new7)
        check(f"a crash while the base is read is NO VERDICT, rc 3 (rc {rc8}), and its worktree is removed",
              rc8 == 3 and any("NO VERDICT" in s and "planted" in s for s in sink8)
              and g("worktree", "list", "--porcelain").stdout.count("worktree ") == 1)
    print(f"self-test: {n - len(fails)} of {n} pass" + ("" if not fails else f"; FAILED: {fails}"))
    return 0 if not fails else 1


def main(argv):
    if argv == ["--self-test"]:
        return self_test()
    root, verbose, rev, i = os.path.dirname(os.path.dirname(os.path.abspath(__file__))), False, None, 0
    while i < len(argv):
        if argv[i] == "--root" and i + 1 < len(argv):
            root, i = argv[i + 1], i + 2
        elif argv[i] == "--base" and i + 1 < len(argv):
            rev, i = argv[i + 1], i + 2
        elif argv[i] == "--verbose":
            verbose, i = True, i + 1
        else:
            print(__doc__, file=sys.stderr)
            return 2
    if rev is not None:
        return delta(root, rev, verbose=verbose)
    run(root, verbose=verbose)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
