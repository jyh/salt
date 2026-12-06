#!/usr/bin/env python3
"""check_plain_cites -- A PLAIN `File.lean:N` (NO NAME): DOES LINE N STILL HOLD WHAT IT HELD WHEN THE CITE WAS WRITTEN?

REPORT ONLY. It never goes red on a cite; the exit code is 0 unless the self-test fails (1) or the usage is wrong (2).
In CI the self-test runs in the job's self-tests step, which is NOT continue-on-error, so a broken self-test reds the
job; the report runs alone in a continue-on-error step, so the job reads `success` whatever it printed: the receipt
is the summary line.

usage:  python3 scripts/check_plain_cites.py [--root DIR] [--verbose]      (--verbose also lists HOLDS and UNRESOLVED)
        python3 scripts/check_plain_cites.py --self-test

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
re-keyed faithfully while wrong) reads HOLDS, or DRIFTED to a line just as wrong (salt's `dyadic_cover_sum_le` docstring
named `typeII_disc_reduce` but cited another theorem's `omega` line until #922). Only its sentence's names can show it.

FORMS READ: `File.lean:N` and a slash list `File.lean:N/M/K` (one cite per member), in the .lean files
check_cite_anchor reads (its `candidates`: git's files when the root is a work tree's top level, so a scratch file git
ignores is counted and not read; else every file under the root), named by a `files:` line as the gate's are. Not
read: a range (below), a bare `:M` after a comma, a locator that check_cite_anchor already reads as NAMED or as a BARE
member, judged or not (NOT-DECLARED and FOREIGN cites are the gate's too), on any line that cite stands on (a cite
wrapped onto the next line is not counted twice). The key is the line AND the number: a plain cite of another number
on such a line is still read.

RANGES, a second summary line: `File.lean:N-M` (or an en dash) and the short form `` `Leaf`:N-M `` name their file, and
each END is judged as a plain cite of it, at the same C. A range HOLDS when both ends do; it is STALE when either end is
DRIFTED, RE-HOMED, AMBIGUOUS or BORN-EOF, or both ends were blank at C (it anchors nothing; a plain BORN-BLANK cite is
STALE too); BLANK-END when one end was blank at C and the other holds (a block is often closed by its blank line, so
this is not called stale); then EDITED, else UNRESOLVED. A backtick before the end (`File.lean:N-`M``) is the same
range, and its start is not a plain cite. A range with an end blank at C
is read again at C's FIRST PARENT: when the parent's same numbers held a block whose first line is not blank (its last
may be the blank line that closes it, as BLANK-END allows), and that block stands exactly once at C, at other numbers,
the cite was written from the parent's numbering in the commit that moved its block. It reads STALE-VIEW, with the
block's lines at C and today, and NAME: MATCH when the cite's sentence names a declaration whose keyword line is in the
parent's block (h2c's second method on the 17 moved ranges found one, HDoorArc.lean:379). An end below its start (`:1069-79`) is ABBREV: counted, not judged. A BARE range `:N-M` names no
file on its token: counted, not judged.
"""
import collections
import os
import re
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_cite_anchor as cca  # noqa: E402  (the resolver, DECL and the comment lexer; never edited from here)

PLAIN_ONE = re.compile(r"(?<![A-Za-z0-9_./-])([A-Za-z0-9_./-]+\.lean)`?:(\d+)(?![0-9]|`?\s*[-–]\s*`?\d|/\d)")
PLAIN_LIST = re.compile(r"(?<![A-Za-z0-9_./-])([A-Za-z0-9_./-]+\.lean)`?:(\d+)((?:/\d+)+)(?![0-9])")
RANGE_FILE = re.compile(r"(?<![A-Za-z0-9_./-])([A-Za-z0-9_./-]+\.lean)`?:(\d+)`?\s*[-–]\s*`?(\d+)(?![0-9])")
RANGE_SHORT = re.compile(r"`([A-Za-z0-9_]+)`:(\d+)\s*[-–]\s*`?(\d+)(?![0-9])")
RANGE_BARE = re.compile(r"(?<![A-Za-z0-9_./`'-])`?:(\d+)`?\s*[-–]\s*`?(\d+)(?![0-9])")
RANGE_CLASSES = ("HOLDS", "STALE", "STALE-VIEW", "BLANK-END", "EDITED", "UNRESOLVED", "ABBREV")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_.'!?]*")
END = re.compile(r"[.!?][\"*_)`]*(?:\s|$)")
CLASSES = ("HOLDS", "DRIFTED", "RE-HOMED", "AMBIGUOUS", "EDITED", "BORN-BLANK", "BORN-EOF", "UNRESOLVED")
STALE = ("DRIFTED", "RE-HOMED", "AMBIGUOUS", "BORN-BLANK", "BORN-EOF")
PRECISION = ("38 OTHER read by hand on 2026-12-03, an earlier population (salt 542f14d5 and saltworks 8ce3bb47), not "
             "this run's: 6 born off, 2 owner checks, 1 held elsewhere, 29 deliberate")
LIMITS = ("LIMITS: report only; HOLDS and DRIFTED's new line never say C was right (a cite wrong when written holds); "
          "NAME is a check read by hand, from backtick spans in the cite's sentence only, cut at sentence ends (so a "
          "name in an earlier table cell is not seen); C is the commit that last wrote the citing line, so a cite "
          "written before its target took that form is judged at C; renames are not followed (UNRESOLVED); text is "
          "compared per line after trailing spaces; EDITED is not judged; the off-at walk reads the cited file's "
          "versions in log order after C (on a merged history it can name a side-branch version dated before C); a "
          "bare range and an abbreviated one are counted and not judged; STALE-VIEW reads C's first parent only (a cite "
          "written from an older version, or a single cite, is judged at C as above), and a cite of new text placed "
          "above a block that moves in the same commit reads STALE-VIEW too (its NAME says which); a bare `:M` after a "
          "comma and a cite in a "
          "non-.lean file are not read; HOLDS cannot tell two copies "
          "of T inside D apart (counted as HOLDS-REPEATED); dates are UTC; the citing lines are read from the working "
          "tree and blamed at HEAD, so run it on a clean checkout; never measured after "
          "rekey_cites on a pull request's own head, so a DRIFTED on a pull request is a report, not a finding")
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


def sentence_names(S, ln, loc, needle=None):
    """Identifiers inside backtick spans in the SENTENCE holding the cite: the citing line cut at the sentence ends
    around the locator, extended to at most 2 lines above while no sentence end is met (a blank line, `/-`, `-/` or
    `--` alone stops it). A span holding `.lean` is skipped; each identifier by its last component, 3+ characters.
    The locator is found by `needle` when one is given (a SHORT range's `` `Leaf`:N `` holds no `Leaf.lean`)."""
    line = S[ln - 1]
    m = re.search(needle or r"(?<![A-Za-z0-9_./-])" + re.escape(loc) + r"`?:\d", line)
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


def ranges(tree):
    """([(citing, line, form, locator, n, m, cited file or None)] for every FILE or SHORT range, BARE count)."""
    out, bare = [], 0
    for rel in tree.files:
        for i, line in enumerate(tree.lines(rel)):
            for form, rx, suffix in (("FILE", RANGE_FILE, ""), ("SHORT", RANGE_SHORT, ".lean")):
                for m in rx.finditer(line):
                    loc = m.group(1) + suffix
                    c, f = tree.resolve(loc, "")
                    out.append((rel, i + 1, form, loc, int(m.group(2)), int(m.group(3)), None if c else f))
            bare += len(RANGE_BARE.findall(line))          # its lookbehind refuses a colon after a file or a `Leaf`
    return out, bare


def judge_range(h, tree, row):
    """Both ends judged as plain cites of the range's file; the range's class from the two."""
    rel, ln, form, loc, n, m, cited = row
    d = dict(citing=rel, ln=ln, form=form, loc=loc, n=n, m=m, cited=cited)
    if m < n:
        return dict(d, cls="ABBREV")
    ea, eb = judge(h, tree, (rel, ln, loc, n, cited)), judge(h, tree, (rel, ln, loc, m, cited))
    ends = {ea["cls"], eb["cls"]}
    if "BORN-BLANK" in ends:
        v = parent_view(h, tree, row, ea.get("C") or eb.get("C"))
        if v:
            return dict(d, cls="STALE-VIEW", ends=(ea, eb), view=v)
    if ends == {"HOLDS"}:
        cls = "HOLDS"
    elif ends & {"DRIFTED", "RE-HOMED", "AMBIGUOUS", "BORN-EOF"} or ends == {"BORN-BLANK"}:
        cls = "STALE"
    elif ends == {"BORN-BLANK", "HOLDS"}:
        cls = "BLANK-END"
    elif "EDITED" in ends:
        cls = "EDITED"
    else:
        cls = "UNRESOLVED"
    return dict(d, cls=cls, ends=(ea, eb))


def parent_view(h, tree, row, C):
    """Lines n..m at C's first parent, when the first is not blank and that block stands once at C at other numbers: its
    lines at C and today (None where it does not stand once), the declarations whose keyword line is in it, and NAME.
    None when there is no such view."""
    rel, ln, form, loc, n, m, cited = row
    if not C or cited is None or n < 1:
        return None
    LP, LC = h.show(C + "^", cited), h.show(C, cited)
    if not LP or LC is None or m > len(LP) or not LP[n - 1].strip():
        return None
    blk = [x.rstrip() for x in LP[n - 1:m]]
    k = len(blk)

    def at(L):
        R = [x.rstrip() for x in L]
        return [i + 1 for i in range(len(R) - k + 1) if R[i:i + k] == blk]
    sc = at(LC)
    if len(sc) != 1 or sc[0] == n:
        return None
    sh = at(h.show("HEAD", cited) or [])
    declared = sorted({x[1] for x in decls_of(LP) if n <= x[0] <= m})
    needle = "`" + re.escape(loc[:-len(".lean")]) + r"`:\d" if form == "SHORT" else None
    named = sentence_names(tree.lines(rel), ln, loc, needle)
    return dict(atC=(sc[0], sc[0] + k - 1), to=(sh[0], sh[0] + k - 1) if len(sh) == 1 else None, decls=declared,
                name="NONE" if not named else "MATCH" if named & set(declared) else "OTHER")


def fmt_range(d):
    s = f"{d['cls']:10s} {d['citing']}:{d['ln']}  {d['loc']}:{d['n']}-{d['m']}"
    for e in d.get("ends", ()):
        s += f"  [{e['cls']}" + (f" -> :{e['to']}" if e.get("to") else "") + "]"
    if d.get("view"):
        v = d["view"]
        s += f"  C^ held it: at C :{v['atC'][0]}-{v['atC'][1]}, today " + (
            f":{v['to'][0]}-{v['to'][1]}" if v["to"] else "not once") + f", NAME {v['name']}"
    return s + (f"  C {d['ends'][0]['C'][:10]}" if d.get("ends") and d["ends"][0].get("C") else "")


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


def files_line(tree, only, why):
    """The gate's `files:` line, for the population this check read (check_cite_anchor's candidates)."""
    if only is None:
        why = why or "no list of files was given"
        return (f"files: {len(tree.files)} .lean file(s), every one under the root ({why}: git was not asked which "
                f"are the tree's)")
    return (f"files: {len(tree.files)} .lean file(s) that git tracks or could add (the root is a git work tree's top "
            f"level); {len(tree.skipped)} more under the root, which git ignores, are not read")


def run(root, verbose=False, out=print):
    t0 = time.time()
    only, why = cca.candidates(root)                       # the gate's population, so a scratch file is not read
    tree, h = cca.Tree(root, only), Hist(root)
    res = [judge(h, tree, r) for r in cites(tree, root)]
    for d in res:
        if verbose or d["cls"] not in ("HOLDS", "UNRESOLVED") or d.get("name") == "OTHER":   # UNRESOLVED: counted
            out(fmt(d))
    out(files_line(tree, only, why))
    c = collections.Counter(d["cls"] for d in res)
    nm = collections.Counter(d.get("name", "NONE") for d in res)
    out(f"check_plain_cites: REPORT (never red): {len(res)} plain cite(s) in {len(tree.files)} .lean file(s): "
        + " · ".join(f"{k} {c[k]}" for k in CLASSES) + f"; STALE {sum(c[k] for k in STALE)}; "
        f"HOLDS-REPEATED {sum(1 for d in res if d.get('repeated'))} (HOLDS where T stands more than once inside D); "
        f"NAME MATCH {nm['MATCH']} · OTHER {nm['OTHER']} (a check: {PRECISION}); {time.time() - t0:.1f} s")
    rows, bare = ranges(tree)
    rr = [judge_range(h, tree, r) for r in rows]
    for d in rr:
        if verbose or d["cls"] not in ("HOLDS", "UNRESOLVED"):
            out(fmt_range(d))
    rc = collections.Counter(d["cls"] for d in rr)
    fc = collections.Counter(d["form"] for d in rr)
    out(f"check_plain_cites: RANGES (never red): {len(rr)} range(s) that name their file (FILE {fc['FILE']} · SHORT "
        f"{fc['SHORT']}): " + " · ".join(f"{k} {rc[k]}" for k in RANGE_CLASSES)
        + f"; BARE {bare} (no file on the token: counted, not judged)")
    out(LIMITS)
    return res


# ------------------------------------------------------------------------------------------------ self-test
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


def self_test():
    return _git_free_self_test(_self_test_inner)


def _self_test_inner():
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
              "-- `Z.lean:3`) the same, where the gate reads that form", "",
              "-- `beta` (`A.lean:3`) beside a plain cite of another number, D.lean:1 (d0, never moved)", "",
              "-- `nosuch` (`A.lean:4`) is declared nowhere and `gone` (`X9.lean:2`) is in no file here", "",
              "-- see A.lean:5, and on the next line",
              "-- `beta` (`:5`) is the member that reads it", "",
              "-- the range H.lean:1-2 holds, and `H`:1-2 is the same range in the short form",
              "-- H.lean:1–3 ends on a blank line (an en dash)",
              "-- a bare range (`:1-2`) names no file",
              "-- an abbreviated end H.lean:3-1 is counted, not judged"]
        put("H.lean", ["theorem h1 : True := by", "  trivial", "", "theorem h2 : True := trivial"])   # never changes
        V1 = ["theorem vee1 : True := by", "  trivial", "theorem vee2 : True := by", "  trivial",
              "theorem vee3 : True := trivial"]
        put("V.lean", V1)
        put("U.lean", ["theorem u1 : True := by", "  trivial", "", "theorem u2 : True := trivial"])
        put("T.lean", ["theorem t1 : True := by", "  trivial"])
        put("G.lean", ["theorem g1 : True := trivial", "", "", "theorem g2 : True := trivial"])   # never changes
        put("B.lean", B1)
        put(".gitignore", ["scratch/"])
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
        B3b = B3 + ["-- `vee1` was read at V.lean:1-2 in the parent of the commit that moves it down by 2",
                    "-- U.lean:3-4 (the parent's same numbers start on a blank line)",
                    "-- T.lean:1-2 (the parent's block stands twice in this commit)",
                    "-- H.lean:1-2 holds, written where a parent exists",
                    "-- `vee1` sits at V.lean:3-4, written in the commit that moved it there",
                    "-- H.lean:1-3, written where a parent exists (its block never moved)"]
        put("B.lean", B3b)
        put("V.lean", ["-- v", ""] + V1)
        put("U.lean", ["-- u", "theorem u1 : True := by", "  trivial", "", "theorem u2 : True := trivial"])
        put("T.lean", ["-- t", "", "theorem t1 : True := by", "  trivial", "theorem t1 : True := by", "  trivial"])
        c3b = commit("c3b: three range cites written in the commit that moves their files' blocks")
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
        put("V.lean", ["-- v", "-- w", ""] + V1)
        put("B.lean", B3b + ["-- G.lean:2-3 has both ends blank at C, and its parent's same numbers are blank too.",
                             "-- First `vee2` is here. Then `V`:3-4 reads `vee1`, written in the commit that moves it",
                             "-- H.lean:1-`2` holds, with a backtick before its end"])
        c4 = commit("c4: r0 above r1; e edited; m gains a second trivial; q2 added; dX added; K's comment gone;"
                    " p1 gains a line; w1 gains a twin; y1's step moves into y2; V.lean gains a line at its top;"
                    " B.lean gains three range cites")
        os.makedirs(os.path.join(t, "scratch"))
        S1 = ["-- see A.lean:1 (a scratch file git ignores)"]
        put("scratch/S.lean", S1)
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
                (25, 2): ("DRIFTED", 3, c4), (31, 1): ("HOLDS", None, None)}
        mine = sorted((ln, nn) for (f, ln, nn) in got if f == "B.lean")
        gt = cca.Tree(t, cca.candidates(t)[0])
        gate = cca.scan(t, tree=gt)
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
        check("the key is the line AND the number: a plain cite beside a gate-read cite of another number on its line"
              " (B.lean:31, D.lean:1 beside `beta` (`A.lean:3`)) is still read, and HOLDS",
              any(r[0] == "B.lean" and r[1] == 31 and r[4] == 3 for r in gate)
              and got.get(("B.lean", 31, 1), {}).get("cls") == "HOLDS")
        check("a cite the gate reads and does not judge is the gate's too: NOT-DECLARED `nosuch` (`A.lean:4`) and"
              " FOREIGN `gone` (`X9.lean:2`) at B.lean:33 are not plain cites; the plain finder does see both locators",
              {(r[3], r[5]) for r in gate if r[0] == "B.lean" and r[1] == 33}
              == {("nosuch", "NOT-DECLARED"), ("gone", "FOREIGN")}
              and ("B.lean", 33, 4) not in got and ("B.lean", 33, 2) not in got
              and len(PLAIN_ONE.findall(B1[32])) == 2)
        bare = [r for r in gate if r[0] == "B.lean" and r[2] == "BARE" and r[4] == 5]
        check("a BARE member on the line after its file cite (`beta` (`:5`) at B.lean:36, under A.lean:5 at :35) stands"
              " on both lines, so the file cite's locator at :35, the FIRST line of that span, is not a plain cite",
              [(r[1], sorted(gt.spans[r])) for r in bare] == [(36, [35, 36])] and ("B.lean", 35, 5) not in got
              and PLAIN_ONE.search(B1[34]) is not None)
        tracked = sorted(x for x in os.listdir(t) if x.endswith(".lean"))
        check(f"the population is the gate's candidates: scratch/S.lean, which git ignores, is not read (its plain cite"
              f" is not counted), the `files:` line says so, and the report counts the {len(tracked)} tracked files",
              not any(k[0].startswith("scratch/") for k in got)
              and PLAIN_ONE.search(S1[0]) is not None
              and [x for x in sink if x.startswith("files: ")] == [files_line(gt, set(tracked), None)]
              and "; 1 more under the root, which git ignores," in files_line(gt, set(tracked), None)
              and any(s.startswith("check_plain_cites: REPORT") and f" in {len(tracked)} .lean file(s): " in s
                      for s in sink))

        class NoSpans:                                   # a gate from before #923: its Tree carries no spans
            files = ["B.lean"]

            def lines(self, rel):
                return ["-- `beta` (`A.lean:3`)"]

            def resolve(self, loc, name):
                return None, "A.lean"
        scan0, raised = cca.scan, None
        cca.scan = lambda root, skip=(), tree=None: [("B.lean", 1, "NAMED", "beta", 3, "ON", "A.lean", (), "A.lean")]
        try:
            cites(NoSpans(), t)
        except AttributeError as e:
            raised = str(e)
        finally:
            cca.scan = scan0
        check("no fallback: a gate whose Tree carries no spans raises here (it is never read as the printed line alone)",
              raised is not None and "spans" in raised)
        rrows, rbare = ranges(gt)
        rr = {(d["citing"], d["ln"], d["form"], d["n"], d["m"]): d for d in (judge_range(Hist(t), gt, r) for r in rrows)}
        rg = lambda ln, form, a, b: rr.get(("B.lean", ln, form, a, b), {})            # noqa: E731
        check("a FILE range whose two ends moved reads STALE, each end with its new line (B.lean:19, A.lean:3-4 -> 5-6)",
              rg(19, "FILE", 3, 4).get("cls") == "STALE"
              and [e.get("to") for e in rg(19, "FILE", 3, 4).get("ends", ())] == [5, 6])
        check("a FILE range that holds, and the same range in the SHORT form `H`:1-2, read HOLDS (B.lean:38)",
              rg(38, "FILE", 1, 2).get("cls") == "HOLDS" and rg(38, "SHORT", 1, 2).get("cls") == "HOLDS")
        check("a range whose end was blank at C while its start holds reads BLANK-END, not STALE (B.lean:39, H.lean:1–3,"
              " written with an en dash)",
              rg(39, "FILE", 1, 3).get("cls") == "BLANK-END"
              and [e.get("cls") for e in rg(39, "FILE", 1, 3).get("ends", ())] == ["HOLDS", "BORN-BLANK"])
        check("an abbreviated end (B.lean:41, H.lean:3-1) is ABBREV and not judged; the BARE range at :40 is counted, not"
              " read; no range is a plain cite",
              rg(41, "FILE", 3, 1).get("cls") == "ABBREV" and "ends" not in rg(41, "FILE", 3, 1) and rbare == 1
              and not any(k[1] == 40 for k in rr)
              and not any(ln in (19, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50) for (f, ln, nn) in got))
        v42 = rg(42, "FILE", 1, 2)
        check("a range written from its parent's numbering in the commit that moved its block reads STALE-VIEW: V.lean:1-2"
              " (B.lean:42) held vee1 at c3, stands once at c3b at 3-4, and today at 4-5 (c4 adds a line above); C is c3b; the"
              " sentence names `vee1`, declared in the parent's block: NAME MATCH",
              v42.get("cls") == "STALE-VIEW"
              and v42.get("view") == dict(atC=(3, 4), to=(4, 5), decls=["vee1"], name="MATCH")
              and v42["ends"][0].get("C", "")[:10] == c3b
              and "C^ held it: at C :3-4, today :4-5, NAME MATCH" in fmt_range(v42))
        check("no stale view where the parent's same numbers start on a blank line (U.lean:3-4, B.lean:43) or where the"
              " parent's block stands twice at C (T.lean:1-2, B.lean:44): both stay BLANK-END; and none at a root commit"
              " (H.lean:1–3, B.lean:39, is c1's)",
              rg(43, "FILE", 3, 4).get("cls") == "BLANK-END" and rg(44, "FILE", 1, 2).get("cls") == "BLANK-END"
              and "view" not in rg(43, "FILE", 3, 4) and "view" not in rg(44, "FILE", 1, 2)
              and rg(39, "FILE", 1, 3).get("cls") == "BLANK-END")
        check("no stale view where the parent's block stands at C at the SAME numbers (H.lean:1-3 written at c3b, B.lean:47,"
              " ends on its blank line): BLANK-END",
              rg(47, "FILE", 1, 3).get("cls") == "BLANK-END" and "view" not in rg(47, "FILE", 1, 3)
              and rg(47, "FILE", 1, 3)["ends"][0].get("C", "")[:10] == c3b)
        check("a range whose ends are not blank at C is judged at C, though the parent's same numbers held a block that"
              " moved at C (V.lean:3-4 written at c3b, B.lean:46: vee1 then, vee2 in the parent): STALE, each end with"
              " its new line, no view",
              rg(46, "FILE", 3, 4).get("cls") == "STALE" and "view" not in rg(46, "FILE", 3, 4)
              and [e.get("to") for e in rg(46, "FILE", 3, 4).get("ends", ())] == [4, 5])
        check("a range whose ends are not blank at C is not read at the parent, though it has one: H.lean:1-2 written at"
              " c3b (B.lean:45) reads HOLDS, with no view",
              rg(45, "FILE", 1, 2).get("cls") == "HOLDS" and "view" not in rg(45, "FILE", 1, 2)
              and rg(45, "FILE", 1, 2)["ends"][0].get("C", "")[:10] == c3b)
        check("a range with BOTH ends blank at C anchors nothing and reads STALE, not BLANK-END (G.lean:2-3, B.lean:48;"
              " its parent's same numbers are blank too, so there is no view)",
              rg(48, "FILE", 2, 3).get("cls") == "STALE" and "view" not in rg(48, "FILE", 2, 3)
              and [e.get("cls") for e in rg(48, "FILE", 2, 3).get("ends", ())] == ["BORN-BLANK", "BORN-BLANK"])
        v49 = rg(49, "SHORT", 3, 4)
        check("a SHORT range's STALE-VIEW reads NAME from the sentence holding its own token: `V`:3-4 (B.lean:49,"
              " written at c4, which moves vee1 from 3-4 to 4-5) follows a sentence naming `vee2`, and its own names"
              " `vee1`: NAME MATCH",
              v49.get("cls") == "STALE-VIEW"
              and v49.get("view") == dict(atC=(4, 5), to=(4, 5), decls=["vee1"], name="MATCH")
              and v49["ends"][0].get("C", "")[:10] == c4)
        check("a backtick before a range's end does not make its start a plain cite: H.lean:1-`2` (B.lean:50) is one"
              " FILE range, HOLDS, and no plain cite",
              rg(50, "FILE", 1, 2).get("cls") == "HOLDS" and not any(k[1] == 50 for k in got))

        class ZHist:                                     # C^ and C of a file whose parent's LAST line moves down at C
            def show(self, rev, path):
                z = ["theorem z1 : True := trivial", "", "theorem z2 : True := trivial"]
                return z if rev == "cz^" else ["-- top"] + z

        class ZTree:
            def lines(self, rel):
                return ["-- Z.lean:0-3 and Z.lean:3-3"]
        zrow = lambda a, b: ("B.lean", 1, "FILE", "Z.lean", a, b, "Z.lean")          # noqa: E731
        check("parent_view reads no line 0: a range from :0 (Z.lean:0-3) has no view, where index -1 would read the"
              " parent's LAST line, which stands once at C at other numbers; the control :3-3 on the same stub does",
              parent_view(ZHist(), ZTree(), zrow(0, 3), "cz") is None
              and (parent_view(ZHist(), ZTree(), zrow(3, 3), "cz") or {}).get("atC") == (4, 4))
        check("the RANGES line counts the plants (FILE 12 · SHORT 2: HOLDS 4 · STALE 3 · STALE-VIEW 2 · BLANK-END 4 ·"
              " ABBREV 1; BARE 1) and the LIMITS line stays last",
              [s for s in sink if s.startswith("check_plain_cites: RANGES")]
              == ["check_plain_cites: RANGES (never red): 14 range(s) that name their file (FILE 12 · SHORT 2): HOLDS"
                  " 4 · STALE 3 · STALE-VIEW 2 · BLANK-END 4 · EDITED 0 · UNRESOLVED 0 · ABBREV 1; BARE 1 (no file on the"
                  " token: counted, not judged)"] and sink[-1] == LIMITS)
        same = []
        for only_, why_ in ((cca.candidates(t)[0], None), (None, "a reason the caller gives")):
            gs = []
            try:                                   # a raise in either branch is this arm's FAIL, not a crash
                cca.run(t, "", out=gs.append, only=only_, why=why_)
                same.append([x for x in gs if x.startswith("files: ")]
                            == [files_line(cca.Tree(t, only_), only_, why_)])
            except Exception as e:  # noqa: BLE001
                same.append(f"raised {type(e).__name__}")
        check("files_line() prints the gate's own `files:` line byte for byte, run on this fixture in BOTH branches (git's"
              " files, and every file with the caller's reason)", same == [True, True])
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
    print(f"self-test: {n - len(fails)} of {n} pass" + ("" if not fails else f"; FAILED: {fails}"))
    return 0 if not fails else 1


def main(argv):
    if argv == ["--self-test"]:
        return self_test()
    root, verbose, i = os.path.dirname(os.path.dirname(os.path.abspath(__file__))), False, 0
    while i < len(argv):
        if argv[i] == "--root" and i + 1 < len(argv):
            root, i = argv[i + 1], i + 2
        elif argv[i] == "--verbose":
            verbose, i = True, i + 1
        else:
            print(__doc__, file=sys.stderr)
            return 2
    run(root, verbose=verbose)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
