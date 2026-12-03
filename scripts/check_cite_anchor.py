#!/usr/bin/env python3
"""Does a line cite that NAMES a declaration land on that declaration's keyword line?

  python3 scripts/check_cite_anchor.py              the gate: rc 1 on an OFF cite or a malformed pins file
  python3 scripts/check_cite_anchor.py --base REV   and the pins ratchet: rc 1 if the pins file has more rows than at REV
  python3 scripts/check_cite_anchor.py --list       print each OFF cite as a pins row (class `owed`); rc 0
  python3 scripts/check_cite_anchor.py --verbose    also print the pinned cites and the cites not judged
  python3 scripts/check_cite_anchor.py --self-test

WHY. scripts/rekey_cites.py re-keys a cite by the offset an EDIT moves its line, and reads only the cites into
files a diff touches. A cite that is already off its declaration is therefore carried faithfully ever after
(salt #886: `Salt/Weil/Sawtooth.lean` cited a theorem 34 lines above its keyword line for four months). This
gate asks the tree instead of the edit: at this tree, is the named declaration where the cite says?

WHAT IS READ. Every `.lean` file under the root (directories whose name starts with `.` are skipped), every line,
two forms only:
  NAMED  `Name` (`File.lean:N`)      a backticked name, then a parenthesised file and line; also WRAPPED: the
         name ends its line and the parenthesis opens the next one (after a leading `--` or `>`); printed at
         the name's line
  BARE   `Name` (`:N`) or `Name` (:N)  in the rest of the line of a `File.lean:N` cite (named or not) and the 3
         lines after it, up to a blank line or the next `File.lean:N`; it belongs to that cite's file.
         A PAIR `A` / `B` (`:N` / `:M`) is two members, A at N and B at M.
The cited file is the one `.lean` file under the root (in CI: the tracked ones) whose path ends with the path as written; a BARE leaf (no directory)
with no such file is the one file with that leaf name, else (several) the one of them that declares the name. A
path written with directories that no tracked file ends with is another project's. A declaration line begins, after attributes and modifiers, with
theorem, lemma, def, abbrev, structure, class, instance, inductive, opaque or axiom, and does not start inside a
block comment (a docstring line `theorem the ...` is prose). Names are compared by their last dotted component.

THE TEST. With K a keyword line of the name in the cited file:
  ON       N = K
  PINNED   N - K is the offset of a row of the pins file for (citing file, cited file, name), or that triple has
           a `*` row. Each row covers ONE cite; a cite repeated in a file needs its row repeated.
  OFF      neither: rc 1. Fix the number, or pin the cite if its author meant that line.
  not judged: the file is another project's (a path with directories that no file here ends with, or a leaf
           no file here has), several files share a bare leaf and not exactly one declares the name, or no
           declaration line of the cited file has the name (a structure field, a binder, a suffix, a rename).
           Counted, never OFF.

THE PINS FILE (scripts/cite_anchor_pins.tsv; tab-separated; `#` lines are comments):
  citing <TAB> cited <TAB> name <TAB> offset <TAB> class <TAB> note
  offset  a signed non-zero integer: the cite stands that many lines from the keyword line (-1 is the last line
          of the docstring, +9 a binder of the statement). The key is the OFFSET and not the number, because
          rekey_cites.py rewrites the number whenever the cited file moves and keeps the offset. `*` only with
          class off-name.
  class   author    the line its author cited, inside the named declaration, by the record of its writing commit
          off-name  the cite was written on a line of ANOTHER declaration than the one its sentence names
          hand      read by hand and left
          owed      a drift not yet repaired; the change that repairs it removes the row
A row that covers no cite is printed (`UNUSED`) and does not fail: the change that paid it may be another one.
THE RATCHET (--base REV): the pins file may not have MORE rows than at REV. A new cite follows the convention
(the keyword line); a pinned cite whose declaration grew is re-pinned by editing its row, never by a new one.
If REV has no pins file the ratchet starts here.

LIMITS, printed beside every verdict: a plain `File.lean:N` with no backticked name is not read, nor is a range
or a list inside the parentheses, nor a REMARK after the number (`Name` (`File.lean:N`, a remark): a cite of that
shape can stand off its declaration unseen), nor a cite wrapped anywhere but between the name and the parenthesis.
Every `Name` (`File.lean:N` on one line whose parenthesis does not close right after the number is COUNTED and
printed above the verdict (`not read: K`; with --verbose one line each); none is classified. Names outside [A-Za-z0-9_.'!?] and the
subscript digits are not read; the not-judged cites are counted and not examined; a row traded for another keeps
the count and passes the ratchet (the diff of the pins file is what a reader reads); text only, no elaboration.
The two forms and the classes follow the name-anchored census of 2026-12-02; this file's own text is not read.
"""
import collections
import os
import re
import subprocess
import sys
import tempfile

PINS = "scripts/cite_anchor_pins.tsv"
HEADER = ["citing", "cited", "name", "offset", "class", "note"]
CLASSES = ("author", "off-name", "hand", "owed")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*"
                  r"(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped|local)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque|axiom)\s+([^\s:({\[]+)")
NAME = r"[A-Za-z_][A-Za-z0-9_.'!?₀-₉]*"
NAMED = re.compile(r"`(" + NAME + r")`\s*\(`?([A-Za-z0-9_./-]+\.lean):(\d+)`?\)")
PLAIN = re.compile(r"([A-Za-z0-9_./-]+\.lean)`?:(\d+)")
BARE = re.compile(r"`(" + NAME + r")`\s*\(`?:(\d+)(?![0-9:])")
CONT = re.compile(r"^\s*(?:--|>)?\s*")
# a NAMED opening whose parenthesis does not close right after the number (a remark, a range or a list follows, or
# the line ends): not read, counted. The lookahead spans the digits, so a shorter match of the number cannot pass it.
UNREAD = re.compile(r"`(" + NAME + r")`\s*\(`?([A-Za-z0-9_./-]+\.lean):(\d+)(?!\d*`?\))")
PAIR = re.compile(r"`(" + NAME + r")`\s*/\s*`(" + NAME + r")`\s*\(`?:(\d+)`?\s*/\s*`?:(\d+)(?![0-9:])")
LIMITS = ("LIMITS: a plain `File.lean:N` without a backticked name, a range, a list or a remark after the number inside "
          "the parentheses (`Name` (`File.lean:N`, a remark)) and a cite wrapped elsewhere than between the name and the "
          "parenthesis are not read; the one-line cites whose parenthesis holds more than the file and line are counted "
          "above (`not read`) and never judged; not-judged cites are counted, not examined; text only")


def last(name):
    return name.rsplit(".", 1)[-1]


def starts_in_comment(lines):
    """Per line: does it START inside a block comment? `/-` opens one at any depth (so `/--` and `/-!` do), `-/`
    closes one, they nest, and at depth 0 a `--` ends the line. String literals are not lexed."""
    out, depth = [], 0
    for l in lines:
        out.append(depth > 0)
        j = 0
        while j < len(l):
            two = l[j:j + 2]
            if two == "/-":
                depth += 1
                j += 2
            elif two == "-/" and depth > 0:
                depth -= 1
                j += 2
            elif depth == 0 and two == "--":
                break
            else:
                j += 1
    return out


class Tree:
    def __init__(self, root):
        self.root = root
        self.files, self.leaf = [], collections.defaultdict(list)
        for d, dirs, fs in os.walk(root):
            dirs[:] = sorted(x for x in dirs if not x.startswith("."))
            for f in sorted(fs):
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(d, f), root).replace(os.sep, "/")
                    self.files.append(rel)
                    self.leaf[f].append(rel)
        self._lines, self._decls = {}, {}

    def lines(self, rel):
        if rel not in self._lines:
            with open(os.path.join(self.root, rel), encoding="utf-8", errors="replace") as fh:
                self._lines[rel] = fh.read().split("\n")
        return self._lines[rel]

    def decls(self, rel):
        """last name component -> the keyword lines (1-based) that declare it."""
        if rel not in self._decls:
            L = self.lines(rel)
            inside = starts_in_comment(L)
            m = collections.defaultdict(list)
            for i, l in enumerate(L):
                g = DECL.match(l)
                if g and not inside[i]:
                    m[last(g.group(1))].append(i + 1)
            self._decls[rel] = m
        return self._decls[rel]

    def resolve(self, path, name):
        """(None, the one file) or ("FOREIGN" | "AMBIGUOUS", None)."""
        cands = self.leaf.get(path.rsplit("/", 1)[-1], [])
        full = [c for c in cands if c == path or c.endswith("/" + path)]
        if len(full) == 1:
            return None, full[0]
        if not cands or ("/" in path and not full):
            return "FOREIGN", None
        if len(cands) == 1:
            return None, cands[0]
        declaring = [c for c in cands if last(name) in self.decls(c)]
        return (None, declaring[0]) if len(declaring) == 1 else ("AMBIGUOUS", None)


def classify(tree, path, name, n):
    """(status, cited file, offsets): ON, OFFSET (with the set of N - K), NOT-DECLARED, FOREIGN or AMBIGUOUS."""
    c, f = tree.resolve(path, name)
    if c:
        return c, None, ()
    ks = tree.decls(f).get(last(name))
    if not ks:
        return "NOT-DECLARED", f, ()
    if n in ks:
        return "ON", f, ()
    return "OFFSET", f, tuple(sorted(n - k for k in ks))


def scan(root, skip=()):
    """Every cite of the two forms: (citing, line, form, name, n, status, cited file, offsets, path as written)."""
    tree, rows = Tree(root), []
    for rel in tree.files:
        if rel in skip:
            continue
        L = tree.lines(rel)
        for i, line in enumerate(L):
            for m in NAMED.finditer(line):
                name, path, n = m.group(1), m.group(2), int(m.group(3))
                st, f, offs = classify(tree, path, name, n)
                rows.append((rel, i + 1, "NAMED", name, n, st, f, offs, path))
            if i + 1 < len(L) and line.rstrip().endswith("`"):
                head = line.rstrip()
                joined = head + " " + L[i + 1][CONT.match(L[i + 1]).end():]
                for m in NAMED.finditer(joined):
                    if m.start() < len(head) < m.end():
                        name, path, n = m.group(1), m.group(2), int(m.group(3))
                        st, f, offs = classify(tree, path, name, n)
                        rows.append((rel, i + 1, "NAMED", name, n, st, f, offs, path))
            for pm in PLAIN.finditer(line):
                region, at = line[pm.end():], [(i + 1, len(line) - pm.end())]
                for k in range(1, 4):
                    if i + k >= len(L) or not L[i + k].strip():
                        break
                    region += "\n" + L[i + k]
                    at.append((i + k + 1, len(region)))
                nxt = PLAIN.search(region)
                if nxt:
                    region = region[:nxt.start()]
                members, taken = [], []
                for pr in PAIR.finditer(region):
                    members.append((pr.start(1), pr.group(1), int(pr.group(3))))
                    members.append((pr.start(2), pr.group(2), int(pr.group(4))))
                    taken.append((pr.start(), pr.end()))
                for bm in BARE.finditer(region):
                    if not any(s <= bm.start() < e for s, e in taken):
                        members.append((bm.start(1), bm.group(1), int(bm.group(2))))
                for pos, name, n in sorted(members):
                    st, f, offs = classify(tree, pm.group(1), name, n)
                    ln = next(l for l, end in at if pos <= end)
                    rows.append((rel, ln, "BARE", name, n, st, f, offs, pm.group(1)))
    return rows


def unread(root, skip=()):
    """(citing, line, name, path as written, n): every `Name` (`File.lean:N` on one line whose parenthesis does not
    close right after the number. Counted beside the verdict; never classified, never judged."""
    tree, rows = Tree(root), []
    for rel in tree.files:
        if rel in skip:
            continue
        for i, line in enumerate(tree.lines(rel)):
            for m in UNREAD.finditer(line):
                rows.append((rel, i + 1, m.group(1), m.group(2), int(m.group(3))))
    return rows


def parse_pins(text):
    """(rows, errors). rows: (citing, cited, name, offset, class, note), offset an int or '*'."""
    rows, errs, seen_header = [], [], False
    for k, l in enumerate(text.split("\n"), 1):
        if not l.strip() or l.startswith("#"):
            continue
        c = l.split("\t")
        if not seen_header:
            seen_header = True
            if c != HEADER:
                errs.append(f"pins line {k}: the header is not {' <TAB> '.join(HEADER)}")
            continue
        if len(c) != len(HEADER):
            errs.append(f"pins line {k}: {len(c)} fields, not {len(HEADER)}")
            continue
        citing, cited, name, off, cls, note = c
        if cls not in CLASSES:
            errs.append(f"pins line {k}: class `{cls}` is not one of {', '.join(CLASSES)}")
            continue
        if off == "*":
            if cls != "off-name":
                errs.append(f"pins line {k}: offset `*` is for class off-name only")
                continue
        elif not re.fullmatch(r"[+-]?[0-9]+", off) or int(off) == 0:
            errs.append(f"pins line {k}: offset `{off}` is not a signed non-zero integer or `*`")
            continue
        else:
            off = int(off)
        rows.append((citing, cited, last(name), off, cls, note))
    if not seen_header and not errs:
        errs.append("pins: no header line")
    return rows, errs


def judge(cites, pins):
    """(off, pinned, unused): each OFFSET cite takes ONE pin row, an exact offset before a `*`."""
    left = collections.Counter((p[0], p[1], p[2], p[3]) for p in pins)
    off, pinned = [], []
    for r in cites:
        citing, _ln, _form, name, _n, st, f, offs, _path = r
        if st != "OFFSET":
            continue
        key = next(((citing, f, last(name), o) for o in offs if left[(citing, f, last(name), o)] > 0), None)
        if key is None and left[(citing, f, last(name), "*")] > 0:
            key = (citing, f, last(name), "*")
        if key is None:
            off.append(r)
        else:
            left[key] -= 1
            pinned.append((r, key[3]))
    unused = [(k, n) for k, n in sorted(left.items(), key=lambda kv: tuple(map(str, kv[0]))) if n > 0]
    return off, pinned, unused


def ratchet(base_text, head_text):
    """None, or the reason the pins file grew. base_text None: no pins file at the base (the ratchet starts)."""
    if base_text is None:
        return None
    nb, nh = len(parse_pins(base_text)[0]), len(parse_pins(head_text)[0])
    return None if nh <= nb else f"the pins file has {nh} rows and had {nb} at the base: a new cite follows the " \
                                 f"convention (the keyword line); re-pin by editing a row, never by adding one"


def show_base(root, rev):
    """The pins file at REV, or None if REV has none. A REV git cannot read is an error, not a missing file."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    ok = subprocess.run(["git", "-C", root, "rev-parse", "--verify", "--quiet", rev + "^{commit}"],
                        capture_output=True, env=env)
    if ok.returncode != 0:
        raise SystemExit(f"check_cite_anchor: --base {rev} is not a commit git can read here")
    p = subprocess.run(["git", "-C", root, "show", f"{rev}:{PINS}"], capture_output=True, env=env)
    return p.stdout.decode("utf-8", "replace") if p.returncode == 0 else None


def fmt(r, tree_note=""):
    citing, ln, form, name, n, st, f, offs, path = r
    where = f"{f}" if f else path
    tail = f"  (offset {', '.join(f'{o:+d}' for o in offs)} from the keyword line)" if offs else ""
    return f"{citing}:{ln}  {form} `{name}` ({where}:{n}){tail}{tree_note}"


def run(root, pins_text, base_text=False, verbose=False, listing=False, out=print):
    """The gate on a tree. base_text False: no ratchet asked. Returns the rc."""
    cites = scan(root, skip=("scripts/check_cite_anchor.py",))
    pins, errs = parse_pins(pins_text) if pins_text is not None else ([], [])
    off, pinned, unused = judge(cites, pins)
    t = collections.Counter(r[5] for r in cites)
    if listing:
        out("\t".join(HEADER))
        for r in off:
            out("\t".join([r[0], r[6], last(r[3]), f"{r[7][0]:+d}", "owed", f"{r[2]} :{r[4]} at line {r[1]}"]))
        return 0
    for e in errs:
        out("MALFORMED " + e)
    for r in off:
        out("OFF     " + fmt(r))
    if verbose:
        for r, o in pinned:
            out("PINNED  " + fmt(r) + f"  [pin {o if o == '*' else format(o, '+d')}]")
        for r in cites:
            if r[5] in ("NOT-DECLARED", "FOREIGN", "AMBIGUOUS"):
                out(f"{r[5]:13s} " + fmt(r))
    for (citing, cited, name, o), n in unused:
        out(f"UNUSED  pins row covers no cite ({n}x): {citing} -> {cited} `{name}` offset "
            f"{o if o == '*' else format(o, '+d')}: remove it")
    grew = ratchet(base_text, pins_text or "") if base_text is not False else None
    if grew:
        out("RATCHET " + grew)
    bad = bool(off or errs or grew)
    ur = unread(root, skip=("scripts/check_cite_anchor.py",))
    if verbose:
        for citing, ln, name, path, n in ur:
            out(f"NOT-READ      {citing}:{ln}  `{name}` ({path}:{n} ...")
    out(f"not read: {len(ur)} one-line cite(s) whose parenthesis holds more than the file and line "
        f"(a remark, a range or a list after the number); none is judged")
    nj = t["NOT-DECLARED"] + t["FOREIGN"] + t["AMBIGUOUS"]
    out(f"check_cite_anchor: {'FAIL' if bad else 'OK'} -- {len(cites)} cites read: ON {t['ON']} · PINNED {len(pinned)} "
        f"· OFF {len(off)} · not judged {nj} (NOT-DECLARED {t['NOT-DECLARED']}, FOREIGN {t['FOREIGN']}, AMBIGUOUS "
        f"{t['AMBIGUOUS']}); pins rows {len(pins)}, unused {sum(n for _k, n in unused)}"
        + ("" if base_text is False else "; ratchet " + ("GREW" if grew else "held" if base_text is not None
                                                          else "starts here (no pins file at the base)")))
    out(LIMITS)
    return 1 if bad else 0


def self_test():
    """Git-free: fixture trees in a temporary directory. Expected line numbers are derived from the fixture text."""
    fails = []

    def check(what, cond):
        print(("ok   " if cond else "FAIL ") + what)
        if not cond:
            fails.append(what)

    a = ["/-- The first result.",
         "second docstring line. -/",
         "theorem foo (h : True) :",
         "    True := by",
         "  trivial",
         "",
         "/-- The next result is not this one;",
         "theorem bar of the source is where it comes from. -/",
         "@[simp]",
         "lemma baz : True := trivial",
         "",
         "namespace N",
         "noncomputable def qux : Nat := 1",
         "end N",
         "@[simp] theorem inl : True := trivial",
         ""]
    kfoo, kbaz, kqux = a.index("theorem foo (h : True) :") + 1, a.index("lemma baz : True := trivial") + 1, \
        a.index("noncomputable def qux : Nat := 1") + 1
    prose = a.index("theorem bar of the source is where it comes from. -/") + 1
    kinl = a.index("@[simp] theorem inl : True := trivial") + 1
    b = [f"-- on the keyword line: `foo` (`A.lean:{kfoo}`)",                              # 1
         f"-- the docstring's last line: `foo` (`Salt/A.lean:{kfoo - 1}`)",                # 2
         f"-- a proof line: `foo` (`A.lean:{kfoo + 2}`)",                                  # 3
         f"-- another declaration's line: `baz` (`A.lean:{kfoo}`)",                        # 4
         f"-- a prose line that looks like a declaration: `bar` (`A.lean:{prose}`)",       # 5
         "-- another project: `Finset.sum_comm` (`Mathlib/Algebra/BigOperators/Basic.lean:1`)",    # 6
         "-- no such file here: `foo` (`Nowhere.lean:3`)",                                 # 7
         "-- one of two files declares it: `c_one` (`C.lean:1`)",                          # 8
         "-- both files declare it: `c_two` (`C.lean:2`)",                                 # 9
         f"-- a namespaced name: `N.qux` (`A.lean:{kqux}`)",                               # 10
         f"-- a list: `foo` (`A.lean:{kfoo}`) and `baz` (`:{kbaz}`), then",                # 11
         "-- on the next line `qux` (`:99`).",                                             # 12
         "",                                                                               # 13
         "-- after a blank line a member is not read: `foo` (`:77`)",                      # 14
         f"-- the same off cite again: `foo` (`A.lean:{kfoo + 2}`)",                       # 15
         f"-- a pair: `foo` (`A.lean:{kfoo}`), `baz` / `N.qux` (`:{kbaz}` / `:{kqux}`)",   # 16
         f"-- two files: `foo` (`A.lean:{kfoo}`), `c_two` (`Salt/Y/C.lean:2`) and `c_two` (`:2`)",   # 17
         f"-- an attribute on the keyword's own line: `inl` (`A.lean:{kinl}`)",              # 18
         "wrapped inside a block comment or docstring, the name ends the line: `foo`",       # 19
         f"  (`A.lean:{kfoo}`) and after a line-comment prefix:",                            # 20
         "-- the name `baz`",                                                                # 21
         f"-- (`A.lean:{kbaz}`) is read too.",                                               # 22
         f"-- a whole cite `foo` (`A.lean:{kfoo}`) on a line that ends with a name `inl`",   # 23
         f"-- (`A.lean:{kinl}`).",                                                           # 24
         f"-- directories no file here has: `foo` (`Elsewhere/Dir/A.lean:{kfoo + 1}`)",      # 25
         f"-- a remark after the number: `foo` (`A.lean:{kfoo + 1}`, the statement)",       # 26
         f"-- a range: `foo` (`A.lean:{kfoo}–{kfoo + 2}`)",                                 # 27
         f"-- a list: `foo` (`A.lean:{kfoo}, :{kbaz}`)",                                    # 28
         f"-- a parenthesis left open on its line: `foo` (`A.lean:{kfoo + 1}`",             # 29
         "--   and closed here)",                                                            # 30
         ""]
    with tempfile.TemporaryDirectory() as d:
        for rel, body in (("Salt/A.lean", a), ("Salt/B.lean", b),
                          ("Salt/X/C.lean", ["theorem c_one : True := trivial", "theorem c_two : True := trivial"]),
                          ("Salt/Y/C.lean", ["-- nothing", "theorem c_two : True := trivial"]),
                          ("Salt/Basic.lean", ["theorem sum_comm : True := trivial"]),
                          (".lake/Z.lean", [f"-- skipped: `foo` (`A.lean:{kfoo + 1}`)"])):
            os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
            with open(os.path.join(d, rel), "w", encoding="utf-8") as fh:
                fh.write("\n".join(body))
        cites = scan(d)
        by = {(r[1], r[2], r[3]): r for r in cites if r[0] == "Salt/B.lean" and r[1] != 15}
        st = lambda ln, form, name: by.get((ln, form, name), [None] * 9)[5]
        offs = lambda ln, form, name: by.get((ln, form, name), [None] * 9)[7]
        check("a cite on the keyword line is ON", st(1, "NAMED", "foo") == "ON")
        check("a cite on the docstring's last line is at offset -1", offs(2, "NAMED", "foo") == (-1,))
        check("a cite on a proof line is at offset +2", offs(3, "NAMED", "foo") == (2,))
        check("a cite on another declaration's line is off the name",
              st(4, "NAMED", "baz") == "OFFSET" and offs(4, "NAMED", "baz") == (kfoo - kbaz,))
        check("a docstring line that begins `theorem bar` is not a declaration", st(5, "NAMED", "bar") == "NOT-DECLARED")
        check("a Mathlib path is FOREIGN though a file here has its leaf and declares the name on that line",
              st(6, "NAMED", "Finset.sum_comm") == "FOREIGN")
        check("a leaf no file has is FOREIGN", st(7, "NAMED", "foo") == "FOREIGN")
        check("a path with directories no file here ends with is FOREIGN, though one file has its leaf",
              st(25, "NAMED", "foo") == "FOREIGN")
        check("a shared leaf resolves to the one file that declares the name",
              st(8, "NAMED", "c_one") == "ON" and by[(8, "NAMED", "c_one")][6] == "Salt/X/C.lean")
        check("a shared leaf both files declare the name in is AMBIGUOUS", st(9, "NAMED", "c_two") == "AMBIGUOUS")
        check("a name is compared by its last component", st(10, "NAMED", "N.qux") == "ON")
        check("an attribute on the keyword's own line does not hide the declaration", st(18, "NAMED", "inl") == "ON")
        check("a cite wrapped between the name and the parenthesis is read, at the name's line",
              st(19, "NAMED", "foo") == "ON" and st(21, "NAMED", "baz") == "ON")
        check("a whole cite on a line that ends with a wrapped name is read once, and the wrapped one too",
              [(r[3], r[5]) for r in cites if r[1] == 23 and r[2] == "NAMED"] == [("foo", "ON"), ("inl", "ON")])
        check("a bare member after a file cite is read against that file", st(11, "BARE", "baz") == "ON")
        check("a bare member on the next line is read, at its own line",
              st(12, "BARE", "qux") == "OFFSET" and offs(12, "BARE", "qux") == (99 - kqux,))
        check("a bare member after a blank line is not read", not any(r[1] == 14 for r in cites))
        check("a path as written picks its file among several with the leaf", st(17, "NAMED", "c_two") == "ON"
              and by[(17, "NAMED", "c_two")][6] == "Salt/Y/C.lean")
        check("a member belongs to the LAST file cite before it, and to no earlier one",
              [(r[6], r[5]) for r in cites if r[1] == 17 and r[2] == "BARE"] == [("Salt/Y/C.lean", "ON")])
        check("a pair `A` / `B` (`:N` / `:M`) reads A at N and B at M",
              st(16, "BARE", "baz") == "ON" and st(16, "BARE", "N.qux") == "ON"
              and sum(1 for r in cites if r[1] == 16 and r[2] == "BARE") == 2)
        check("a directory whose name starts with a dot is not read", not any(r[0].startswith(".lake") for r in cites))
        hdr = "\t".join(HEADER) + "\n"
        row = lambda citing, name, off, cls: "\t".join([citing, "Salt/A.lean", name, str(off), cls, "self-test"]) + "\n"
        allp = (hdr + row("Salt/B.lean", "foo", -1, "author") + row("Salt/B.lean", "foo", "+2", "author")
                + row("Salt/B.lean", "foo", "+2", "author") + row("Salt/B.lean", "baz", "*", "off-name")
                + row("Salt/B.lean", "N.qux", 99 - kqux, "hand"))
        sink = []
        rc = run(d, allp, out=sink.append)
        check("every off cite pinned: rc 0, 5 PINNED, 0 OFF", rc == 0 and "PINNED 5 · OFF 0" in sink[-2])
        sink = []
        rc = run(d, hdr, out=sink.append)
        check("no pins: rc 1 and one OFF line per off cite",
              rc == 1 and sum(1 for x in sink if x.startswith("OFF ")) == 5)
        one = allp.replace(row("Salt/B.lean", "foo", "+2", "author"), "", 1)
        sink = []
        rc = run(d, one, out=sink.append)
        check("a cite written twice needs its row twice: one row leaves one OFF",
              rc == 1 and sum(1 for x in sink if x.startswith("OFF ")) == 1 and "B.lean:15" in "".join(sink))
        sink = []
        rc = run(d, allp.replace("\t-1\t", "\t-2\t"), out=sink.append)
        check("a pin at another offset does not cover the cite, and is printed UNUSED",
              rc == 1 and any(x.startswith("OFF ") and "B.lean:2 " in x for x in sink)
              and any(x.startswith("UNUSED") for x in sink))
        sink = []
        rc = run(d, allp + row("Salt/B.lean", "foo", -7, "owed"), out=sink.append)
        check("a row that covers no cite is UNUSED and does not fail",
              rc == 0 and sum(1 for x in sink if x.startswith("UNUSED")) == 1)
        for what, text in (("offset 0", allp + row("Salt/B.lean", "foo", 0, "author")),
                           ("`*` outside class off-name", allp + row("Salt/B.lean", "foo", "*", "author")),
                           ("an unknown class", allp + row("Salt/B.lean", "foo", -3, "fine")),
                           ("a short row", allp + "Salt/B.lean\tSalt/A.lean\tfoo\t-3\n"),
                           ("a wrong header", allp.replace("citing\t", "page\t", 1))):
            sink = []
            rc = run(d, text, out=sink.append)
            check(f"a malformed pins file ({what}) is rc 1", rc == 1 and any(x.startswith("MALFORMED") for x in sink))
        sink = []
        rc = run(d, allp, listing=True, out=sink.append)
        check("--list prints nothing but the header when every cite is pinned", rc == 0 and len(sink) == 1)
        sink = []
        run(d, hdr, listing=True, out=sink.append)
        relist = "\n".join(sink) + "\n"
        check("the rows --list prints, used as the pins file, make the gate green", run(d, relist, out=lambda _x: None) == 0)
        check("the ratchet: no pins file at the base starts it", ratchet(None, allp) is None)
        check("the ratchet: the same number of rows holds", ratchet(allp, allp.replace("\t-1\t", "\t-2\t")) is None)
        check("the ratchet: fewer rows holds", ratchet(allp, one) is None)
        check("the ratchet: one more row is refused", ratchet(one, allp) is not None)
        sink = []
        rc = run(d, allp, base_text=one, out=sink.append)
        check("a grown pins file is rc 1 though every cite is covered",
              rc == 1 and any(x.startswith("RATCHET") for x in sink))
        ur = [r for r in unread(d) if r[0] == "Salt/B.lean"]
        check("a remark, a range, a list and an open parenthesis after the number are counted as not read, on their lines",
              [r[1] for r in ur] == [26, 27, 28, 29] and all(r[2] == "foo" for r in ur))
        check("none of the four is read as a cite, and no closed cite is counted as not read",
              not any(r[0] == "Salt/B.lean" and r[1] >= 26 for r in cites) and len(unread(d)) == 4)
        sink = []
        run(d, allp, out=sink.append)
        check("the count of not-read cites is printed above the verdict",
              len(sink) >= 3 and sink[-3].startswith("not read: 4 ") and sink[-2].startswith("check_cite_anchor: OK"))
    print(f"check_cite_anchor --self-test: {'FAIL' if fails else 'OK'} ({len(fails)} failed)")
    return 1 if fails else 0


def main(argv):
    if "--self-test" in argv:
        return self_test()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    base, verbose, listing, i = False, False, False, 0
    while i < len(argv):
        a = argv[i]
        if a == "--base" and i + 1 < len(argv):
            base = argv[i + 1]
            i += 1
        elif a == "--verbose":
            verbose = True
        elif a == "--list":
            listing = True
        else:
            print(__doc__.split("\n\n")[1])
            return 2
        i += 1
    p = os.path.join(root, PINS)
    pins_text = None
    if os.path.exists(p):
        with open(p, encoding="utf-8") as fh:
            pins_text = fh.read()
    base_text = show_base(root, base) if base is not False else False
    return run(root, pins_text, base_text=base_text, verbose=verbose, listing=listing)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
