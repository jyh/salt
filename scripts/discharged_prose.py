#!/usr/bin/env python3
"""discharged_prose.py -- a proof lands; which sentences still call the proposition open? REPORT-ONLY: never a red.

THE CLASS. docs/methods-catalogue.tsv gives each proposition the corpus takes as a hypothesis a status. When a pull
request moves one from OPEN to DISCHARGED, every sentence that called it open, unproved or without a producer becomes
false, and nothing else in the diff shows it. #1035 left such sentences, and 8 files were corrected after it.

USAGE   python3 scripts/discharged_prose.py <base rev> <head rev>
        python3 scripts/discharged_prose.py --self-test
The two copies of the table are compared; only propositions that moved OPEN -> DISCHARGED are looked for, at the head:
  BY NAME   a comment sentence of a tracked .lean file, or a sentence of a .md or .tex file, that holds the
            proposition's last name component as a whole word beside an openness phrase (OPEN below);
  OWN DOC   an openness phrase in the docstring directly above the proposition's own `def`, name or no name.
A phrase is read across a line break and the marker that opens the next line (`--`, `>`, `%`): the prose here is hard-wrapped.

THE FIRST LINE IS ALWAYS ONE OF THREE, so that a broken run never reads as a clean one:
  discharged_prose: no status moved OPEN to DISCHARGED (...)
  discharged_prose: N line(s) ...                              (N may be 0: propositions moved, no sentence was found)
  discharged_prose: could not run: <why>
Exit status 0 in all three; 1 only from a failing --self-test.

A LINE IS A CANDIDATE TO READ, NOT A FINDING. Two kinds are true as written: a dated one ("open when this landed", a
quoted old docstring) and one about another object ("discharges X from Y").

DECLARED LIMITS (the short form is printed under every report; "could not run" is no report and stands alone):
  * a sentence that names the proposition in English is not seen, and neither is a list that leaves a premise out;
  * the openness phrases are a fixed list (OPEN; SAMPLES has one sentence for each); dated records are not read (docs/exploration, docs/blueprints,
    docs/reports, the queue, archives, the generated pages);
  * a move to GUARDED is not reported: a witness at special arguments leaves "open" true. A proposition that the
    pull request adds, or that loses its DISCHARGED status, is not reported, and neither is one whose row is renamed or
    leaves the table;
  * a sentence ends at a full stop or a semicolon before a capital, or at a blank line: a name and a phrase in two
    sentences are not joined, and a list without stops is one sentence. A comment inside a comment is read to its first -/;
  * the status is the table's: if the table at the head is stale, so is this report (methods_catalogue.py --check).
"""
import os, re, shutil, subprocess, sys, tempfile

TABLE = "docs/methods-catalogue.tsv"
SKIP = re.compile(r"/exploration/|/blueprints/|docs/reports/|ARCHIVE|CATALOGUE|CENSUS|docs/QUEUE")
OPEN = re.compile(
    r"no\W{0,4}(?:\w+\W+){0,2}producer|no (?:proof|supplier|discharge)"
    r"|(?:is|are|remains?|still|stays?|left)\W{1,4}(?:an? )?(?:\w+ )?(?:open|unproved|unproven|unpaid|owed)\b"
    r"|not (?:a|yet a) theorem|neither\W{1,4}(?:\w+\W+){0,3}is a theorem"
    r"|(?:is|are|has|have) not (?:yet )?(?:been )?(?:proved|proven|discharged|landed|built)|\(open\)|not (?:yet )?(?:proved|proven|discharged) (?:here|anywhere|in)"
    r"|undischarged|never discharged|zero discharges|would discharge|no theorem (?:of|in) the corpus|nobody (?:has )?prove"
    r"|open (?:rider|residue|debt|item|leaf|hypothesis|slot)|remaining (?:obligation|leaf|debt)|not landed"
    r"|(?:one|only|last) (?:open|missing) (?:input|slot|hypothesis)|\bTODO\b", re.I)
WORD = re.compile(r"(?<![A-Za-z0-9_'₀-₉])([A-Za-z_][A-Za-z0-9_'₀-₉]*)")
COMMENT = re.compile(r"/-.*?-/|--[^\n]*(?:\n[ \t]*--[^\n]*)*", re.S)
# no colon: "Still open: `X`." is one sentence, and so is "`X` (honestly: no theorem of the corpus)"
SPLIT = re.compile(r"(?<=[.;])\s+(?=[A-Z⛔⭐⚠*`⟦(])|\n\s*\n")
GAP = re.compile(r"\s*\n[ \t]*(?:--|>|%)?[ \t]*|[ \t]+")
LIMITS = ("  LIMITS: a line is a candidate to READ: a dated sentence, or one about another object, is true as written. Not seen: a\n"
          "    proposition named in English, a phrase that is not on the list, a list that leaves a premise out, dated records, a move\n"
          "    to GUARDED, a row renamed or removed, a stale table.")


class CannotRun(Exception):
    pass


def git(root, *args, stdin=None):
    r = subprocess.run(["git", "-C", root, *args], input=stdin, capture_output=True)
    if r.returncode:
        raise CannotRun(f"git {args[0]} {args[-1]}: {r.stderr.decode('utf-8', 'replace').strip()[:160] or 'rc %d' % r.returncode}")
    return r.stdout


def table(root, rev):
    """{proposition: (status, file, line)} from the tracked table at rev."""
    rows = {}
    for l in git(root, "show", f"{rev}:{TABLE}").decode("utf-8", "replace").split("\n"):
        c = l.split("\t")
        if c[0] != "hyp":
            continue
        m = re.fullmatch(r"(.+):(\d+)", c[3]) if len(c) > 3 else None
        if not m:
            raise CannotRun(f"{TABLE} at {rev[:12]}: a hyp row with no status or no file:line: {l[:80]!r}")
        rows[c[1]] = (c[2], m[1], int(m[2]))
    if not rows:
        raise CannotRun(f"{TABLE} at {rev[:12]} holds no hyp row")
    return rows


def moved(base, head):
    up = sorted(p for p, (s, _f, _l) in head.items() if s == "DISCHARGED" and p in base and base[p][0] == "OPEN")
    for word in ("OPEN", "DISCHARGED"):
        if not any(s == word for s, _f, _l in list(base.values()) + list(head.values())):
            raise CannotRun(f"neither table holds {'an' if word == 'OPEN' else 'a'} {word} row, so the status words have changed")
    return up


def is_read(f):
    """The files whose prose is read: tracked .lean, .md and .tex, without the dated records and the generated pages."""
    return bool(re.search(r"\.(lean|md|tex)$", f)) and not SKIP.search(f)


def texts(root, rev):
    fs = [f for f in git(root, "ls-tree", "-r", "-z", "--name-only", rev).decode("utf-8", "replace").split("\0") if is_read(f)]
    blob = git(root, "cat-file", "--batch", stdin="".join(f"{rev}:{f}\n" for f in fs).encode())
    p = 0
    for f in fs:
        e = blob.index(b"\n", p)
        h = blob[p:e].split()
        if len(h) != 3 or h[1] != b"blob":
            raise CannotRun(f"{f} at {rev[:12]} could not be read: {blob[p:e][:80]!r}")
        n = int(h[2])
        yield f, blob[e + 1:e + 1 + n].decode("utf-8", "replace")
        p = e + 1 + n + 1


def sentences(f, t):
    """(offset, sentence) over the prose of a file: comments of a .lean file, everything of a .md or .tex file."""
    for o, c in ([(m.start(), m[0]) for m in COMMENT.finditer(t)] if f.endswith(".lean") else [(0, t)]):
        a = 0
        for m in SPLIT.finditer(c):
            yield o + a, c[a:m.start()]
            a = m.end()
        yield o + a, c[a:]


def phrase(s):
    """(start, end) in s of the first openness phrase, or None. A line break with the marker of the next line, or a run of
    blanks, reads as ONE blank, whatever its width; the offsets are those of s."""
    out, at, p = [], [], 0
    for m in GAP.finditer(s):
        out += [s[p:m.start()], " "]
        at += [*range(p, m.start()), m.start()]
        p = m.end()
    m = OPEN.search("".join(out) + s[p:])
    at += range(p, len(s) + 1)
    return m and (at[m.start()], at[m.end() - 1] + 1)


def around(s, a):
    """The sentence on one line in 300 characters at most, with the phrase that starts at a inside them."""
    before, after = " ".join(s[:a].split()), " ".join(s[a:].split())
    return ((before if len(before) <= 180 else "..." + before[-177:]) + " " + after).strip()[:300]


def own_doc(t, line):
    """(offset, text) of the docstring directly above line `line` (attributes and modifiers passed), or None. A plain comment
    there is no docstring, and nothing above it is."""
    L = t.split("\n")
    j = line - 2
    while j >= 0 and re.match(r"\s*(@\[|set_option\b|open\b.* in$|noncomputable\b|private\b|omit\b|include\b|variable\b)", L[j]):
        j -= 1
    if j < 0 or not L[j].rstrip().endswith("-/"):
        return None
    e = j
    while j >= 0 and not L[j].lstrip().startswith("/-"):
        j -= 1
    return None if j < 0 or not L[j].lstrip().startswith("/--") else (len("\n".join(L[:j])) + (j > 0), "\n".join(L[j:e + 1]))


def report(root, base, head):
    """The lines to print; the first is one of the three."""
    try:
        for r in (base, head):
            git(root, "rev-parse", "--verify", "--quiet", r + "^{commit}")
        tb, th = table(root, base), table(root, head)
        up = moved(tb, th)
        size = f"hyp rows: base {len(tb)}, head {len(th)}"
        if not up:
            return [f"discharged_prose: no status moved OPEN to DISCHARGED ({size})", LIMITS]
        short = {}
        for p in up:
            short.setdefault(p.split(".")[-1], []).append(p)
        defs = {}
        for p in up:
            defs.setdefault(th[p][1], []).append((th[p][2], p))
        hits, seen = {}, set()
        for f, t in texts(root, head):
            seen.add(f)
            if any(n in t for n in short):
                for o, s in sentences(f, t):
                    names = {w for w in WORD.findall(s) if w in short}
                    m = phrase(s) if names else None
                    if m:
                        hits[(f, t.count("\n", 0, o + m[0]) + 1)] = (", ".join(sorted(names)), around(s, m[0]))
            for line, p in defs.get(f, ()):
                d = own_doc(t, line)
                m = d and phrase(d[1])
                if m:
                    hits.setdefault((f, t.count("\n", 0, d[0] + m[0]) + 1), (p.split(".")[-1] + ", its own docstring", around(d[1], m[0])))
        gone = sorted(set(defs) - seen)
        if gone:
            raise CannotRun(f"the table names a file that the head does not have: {gone[0]}")
        out = [f"discharged_prose: {len(hits)} line(s) that may still call open what is now DISCHARGED: {', '.join(up)} ({size})"]
        out += [f"  {f}:{l} [{n}] {s}" for (f, l), (n, s) in sorted(hits.items())]
        return out + [LIMITS]
    except CannotRun as e:
        return [f"discharged_prose: could not run: {e}"]
    except Exception as e:  # a crash is a run that did not happen, and it must say so
        return [f"discharged_prose: could not run: {type(e).__name__}: {e}"]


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


# One sentence for every phrase and every word that OPEN lists, "|" between them: a phrase that leaves OPEN reds P1.
SAMPLES = """no producer|no remaining producer|no proof|no supplier|no discharge|is open|are unproved|remains unproven|remain undischarged
|still unpaid|stays owed|left open|is an open|not a theorem|not yet a theorem|neither of the two is a theorem
|is not proved|are not yet proven|has not been proved|have not been built|has not yet landed|is not built|is not discharged|(OPEN)|not proved here|not yet proven anywhere
|not discharged in|undischarged|never discharged|zero discharges|would discharge|no theorem of the corpus|no theorem in the corpus
|nobody has proved|nobody proves|open rider|open residue|open debt|open item|open leaf|open hypothesis|open slot|remaining obligation
|remaining leaf|remaining debt|not landed|one open input|only missing slot|last missing hypothesis|still open|TODO""".replace("\n", "").split("|")


def _text_arms(arm):
    """The arms that need no repository: the reader's own functions over strings."""
    def lines(f, t):
        """The lines at which `Rider` stands in one sentence with a phrase."""
        return [t.count("\n", 0, o + phrase(x)[0]) + 1 for o, x in sentences(f, t) if "Rider" in WORD.findall(x) and phrase(x)]

    arm("P1 every sample is an openness phrase", [x for x in SAMPLES if not phrase(x)], [])
    arm("P2 a phrase that wraps at any of its blanks is read, whatever the indent and the next line's marker",
        [(x, w) for x in SAMPLES for w in ("\n", "\n        ", "\n  -- ", "\n> ", "\n% ", "  ", "\t") if not phrase(x.replace(" ", w))], [])
    arm("P3 what is no openness phrase", [x for x in ("is proved", "is opened here", "an open set", "a producer", "is a theorem", "is discharged",
                                                     "the method todoist") if phrase(x)], [])
    w = "A header\n        and `Rider`, which has two open\n    riders here."
    arm("P4 the offsets of a wrapped phrase are those of the text", w[slice(*phrase(w))], "open\n    rider")
    arm("P5 a wrapped phrase beside the name, at its first line, in a block comment, line comments, Markdown and TeX",
        [lines("a.lean", "/- x\n`Rider` has two open\nriders. -/\n"), lines("a.lean", "-- `Rider` is not a\n-- theorem.\n"),
         lines("a.md", "> `Rider` is not a\n> theorem.\n"), lines("a.tex", "x\n% Rider is not\n% proved.\n")], [[2], [1], [1], [2]])
    arm("P6 a colon does not part a name from its phrase",
        [lines("a.md", "Still open: `Rider`.\n"), lines("a.md", "`Rider` is one input (honestly: `X`; it has\nno producer).\n")], [[1], [2]])
    arm("P7 a name and a phrase in two sentences are not joined: a full stop, a semicolon, a blank line",
        [lines("a.md", "`Rider` is proved." + g + "The other one is still open.\n") for g in (" ", "\n", "\n\n")]
        + [lines("a.md", "`Rider` is proved; `X` is still open.\n"), lines("a.md", "`Rider` is proved\n\nstill open\n")], [[]] * 5)
    arm("P8 the files that are read", [f for f in ("README.md", "Salt/P.lean", "docs/RESULTS.md", "papers/flagship/main.tex", "docs/exploration/x.md",
        "docs/blueprints/x.md", "docs/reports/x.md", "docs/QUEUE.md", "docs/X-ARCHIVE.md", "docs/CATALOGUE.md", "docs/FULCRUM-CENSUS.md", "scripts/x.py") if is_read(f)],
        ["README.md", "Salt/P.lean", "docs/RESULTS.md", "papers/flagship/main.tex"])
    d = "/-- Still open. -/\ntheorem a : True := trivial\n\n%s\ndef Rider : Prop := True\n"
    arm("P9 a plain comment or a section header above a def is no docstring, and the one above it is another's",
        [own_doc(d % c, 5) for c in ("/- plain -/", "/-! header -/", "-- line")] + [own_doc(d % "/-- Its own. -/", 5)[1]], [None, None, None, "/-- Its own. -/"])
    long = "`Rider` " + "and so on " * 60 + "is still\nopen " + "for now " * 60
    arm("P10 a long sentence is cut around its phrase", ("is still open for now" in around(long, phrase(long)[0]), len(around(long, phrase(long)[0])) <= 300), (True, True))
    row = lambda *w: {str(i): (x, "f", 1) for i, x in enumerate(w)}

    def words(b, h):
        try:
            return moved(b, h)
        except CannotRun as e:
            return str(e)
    arm("P11 a table without one of the two status words cannot be read; one side that holds it is enough",
        [words(row("open", "DISCHARGED"), row("open", "DISCHARGED")), words(row("OPEN", "done"), row("OPEN", "done")), words(row("OPEN"), row("DISCHARGED"))],
        ["neither table holds an OPEN row, so the status words have changed", "neither table holds a DISCHARGED row, so the status words have changed", ["0"]])


def self_test():
    return _git_free_self_test(_self_test_inner)


def _self_test_inner():
    arms = []
    scratch = tempfile.mkdtemp(prefix="discharged-prose-selftest-")
    try:
        def g(*a):
            return subprocess.run(["git", "-C", scratch, "-c", "user.name=t", "-c", "user.email=t@example.invalid",
                                   "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *a],
                                  capture_output=True, text=True, check=True).stdout.strip()

        def commit(files):
            for f, t in files.items():
                p = os.path.join(scratch, f)
                if t is None:
                    os.remove(p)
                    continue
                os.makedirs(os.path.dirname(p), exist_ok=True)
                open(p, "w", encoding="utf-8").write(t)
            g("add", "-A")
            g("commit", "-q", "--allow-empty", "-m", "x")
            return g("rev-parse", "HEAD")

        def tab(**status):
            return "# generated\nrecord\tname\tstatus\tfile:line\thang\tproducers\n" + "".join(
                f"hyp\tSalt.{n}\t{s}\tSalt/P.lean:{i}\t1\t\n" for n, (s, i) in status.items())

        def arm(label, got, want):
            arms.append((label, got == want, got, want))

        P = ("/-- The rider. It is NOT a theorem\nof this corpus. -/\ndef Rider : Prop := True\n\n"
             "/-- Still open. -/\n@[reducible]\ndef Other : Prop := True\n")
        PROSE = ("/- A header.\n\n`Rider` has\nno producer anywhere. Next. -/\n"
                 "-- `RiderTwo` has no producer; `Rider'` is still open.\n"
                 "theorem Rider_no_producer : \"Rider is still open\" = \"\" := sorry\n/-- `Other` is still open. -/\n")
        _text_arms(arm)
        g("init", "-q")
        b = commit({TABLE: tab(Rider=("OPEN", 3), Other=("OPEN", 7), Done=("DISCHARGED", 3)), "Salt/P.lean": P, "Salt/Q.lean": PROSE,
                    "docs/RESULTS.md": "Row 1. `Rider` is still open.\n", "docs/exploration/x.md": "`Rider` is still open.\n",
                    "docs/QUEUE.md": "`Rider` is still open.\n"})
        same = commit({"Salt/Z.lean": "-- nothing\n"})
        arm("S1 no move: the first of the three lines, with both sizes", report(scratch, b, same),
            ["discharged_prose: no status moved OPEN to DISCHARGED (hyp rows: base 3, head 3)", LIMITS])
        one = commit({TABLE: tab(Rider=("DISCHARGED", 3), Other=("OPEN", 7), Done=("DISCHARGED", 3))})
        r = report(scratch, b, one)
        where = [re.match(r"  (\S+) \[([^\]]*)\]", x)[1] for x in r[1:-1]]
        arm("S2 a move: N lines, and the proposition is named", r[0],
            "discharged_prose: 3 line(s) that may still call open what is now DISCHARGED: Salt.Rider (hyp rows: base 3, head 3)")
        arm("S3 by name at the line of the PHRASE, in a comment and in docs/RESULTS.md; a longer name, a primed name, code, a string and dated records are not read",
            where, ["Salt/P.lean:1", "Salt/Q.lean:4", "docs/RESULTS.md:1"])
        arm("S4 the def's own docstring, without the name", "its own docstring" in r[1], True)
        arm("S5 the limits stand under a report with lines, with none moved, and with 0 lines", [r[-1], report(scratch, b, same)[-1]], [LIMITS] * 2)
        g("checkout", "-q", same)
        guarded = commit({TABLE: tab(Rider=("GUARDED", 3), Other=("OPEN", 7), Done=("DISCHARGED", 3))})
        arm("S6 OPEN to GUARDED is no move", report(scratch, b, guarded)[0][:52], "discharged_prose: no status moved OPEN to DISCHARGED")
        arm("S7 GUARDED to DISCHARGED, and DISCHARGED to OPEN, are no move",
            [report(scratch, guarded, one)[0][:33], report(scratch, one, b)[0][:33]], ["discharged_prose: no status moved"] * 2)
        fixed = commit({TABLE: tab(Rider=("DISCHARGED", 3), Other=("OPEN", 7), Done=("DISCHARGED", 3)), "Salt/P.lean": P.replace("It is NOT a theorem", "It is a theorem"),
                        "Salt/Q.lean": "-- `Rider` is proved.\n", "docs/RESULTS.md": "Row 1. `Rider` is proved.\n"})
        arm("S8 a move whose sentences were corrected: 0 line(s), and not the no-move line", (report(scratch, b, fixed)[0][:29], report(scratch, b, fixed)[1:]), ("discharged_prose: 0 line(s) t", [LIMITS]))
        two = commit({TABLE: tab(Rider=("DISCHARGED", 3), Other=("DISCHARGED", 7), Done=("DISCHARGED", 3)), "Salt/Q.lean": PROSE})
        arm("S9 two moves: each is searched; an attribute between docstring and def is passed", [x.split("]")[0] for x in report(scratch, b, two)[1:-1]],
            ["  Salt/P.lean:5 [Other, its own docstring", "  Salt/Q.lean:4 [Rider", "  Salt/Q.lean:7 [Other"])
        new = commit({TABLE: tab(Rider=("OPEN", 3), Other=("OPEN", 7), Done=("DISCHARGED", 3), Fresh=("DISCHARGED", 3))})
        arm("S10 a proposition the head adds is no move", report(scratch, b, new)[0][:33], "discharged_prose: no status moved")
        bad = {"C1 an unknown revision": (b, "no-such-rev"),
               "C2 no table at the head": (b, commit({TABLE: None})),
               "C3 an empty table": (b, commit({TABLE: "# generated\n"})),
               "C4 a hyp row with no file:line, beside good ones": (b, commit({TABLE: tab(Rider=("OPEN", 3), Done=("DISCHARGED", 3)) + "hyp\tSalt.Other\tOPEN\n"})),
               "C5 the status words changed": (commit({TABLE: tab(Rider=("open", 3))}), commit({TABLE: tab(Rider=("proved", 3))})),
               "C6 the table names a file the head does not have": (b, commit({TABLE: tab(Rider=("DISCHARGED", 3)), "Salt/P.lean": None}))}
        for label, (x, y) in bad.items():
            r = report(scratch, x, y)
            arm(label + ": could not run, one line, with the reason", (len(r), r[0][:33], len(r[0]) > 40), (1, "discharged_prose: could not run: ", True))
        arm("C7 a crash is a run that did not happen", report(scratch, b, None)[0][:33], "discharged_prose: could not run: ")
        copy = os.path.join(scratch, "scripts", "discharged_prose.py")
        os.makedirs(os.path.dirname(copy))
        shutil.copyfile(os.path.abspath(__file__), copy)
        run = lambda *a: (lambda x: (x.returncode, x.stdout))(subprocess.run([sys.executable, copy, *a], capture_output=True, text=True, encoding="utf-8",
                                                                             env={**os.environ, "PYTHONIOENCODING": "utf-8"}))
        arm("M1 the script itself, run as CI runs it: rc 0 and the report of its own repository", run(b, one), (0, "\n".join(report(scratch, b, one)) + "\n"))
        arm("M2 a wrong call: rc 0 and the third line", [(c, o[:40]) for c, o in (run(), run(b), run("--no-such", b))], [(0, "discharged_prose: could not run: usage: ")] * 3)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    bad = [a for a in arms if not a[1]]
    for label, ok, got, want in arms:
        print(("ok   " if ok else "FAIL ") + label + ("" if ok else f"\n       got  {got!r}\n       want {want!r}"))
    print(f"discharged_prose --self-test: {'FAIL' if bad else 'PASS'} ({len(arms)} arms, {len(bad)} failed)")
    return 1 if bad else 0


def main(argv):
    if argv == ["--self-test"]:
        return self_test()
    if len(argv) != 2 or argv[0].startswith("-") or argv[1].startswith("-"):
        print("discharged_prose: could not run: usage: discharged_prose.py <base rev> <head rev> | --self-test")
        return 0
    print("\n".join(report(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), *argv)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
