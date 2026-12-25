#!/usr/bin/env python3
"""Does a line cite that NAMES a declaration land on that declaration's keyword line?

  python3 scripts/check_cite_anchor.py              the gate: rc 1 on an OFF cite or a malformed pins file
  python3 scripts/check_cite_anchor.py --base REV   and the pins ratchet: rc 1 if the pins file has more rows than at REV
  python3 scripts/check_cite_anchor.py --list       print each OFF cite as a pins row (class `owed`); rc 0
  python3 scripts/check_cite_anchor.py --verbose    also print the pinned cites and the cites not judged
  python3 scripts/check_cite_anchor.py --mend       write the keyword line into each OFF cite of the forms SELF and
                                                    AWAY, print each, then the gate
  python3 scripts/check_cite_anchor.py --self-test

WHY. scripts/rekey_cites.py re-keys a cite by the offset an EDIT moves its line, and reads only the cites into
files a diff touches. A cite that is already off its declaration is therefore carried faithfully ever after
(salt #886: `Salt/Weil/Sawtooth.lean` cited a theorem 34 lines above its keyword line for four months). This
gate asks the tree instead of the edit: at this tree, is the named declaration where the cite says?

WHAT IS READ. When the root is the top level of a git work tree: the `.lean` files under it that git tracks or
could add (`git ls-files --cached --others --exclude-standard`). A file git IGNORES (a scratch file) is not the
tree's: it is counted and not read. An untracked file git does not ignore IS read, as CI will read it once it is
committed. Otherwise (no git, no work tree, or a copy of the tree that sits inside another work tree, where git
lists nothing for a directory that work tree ignores): every `.lean` file under the root. Either way directories
whose name starts with `.` are skipped, and a line `files:` above every verdict says which was read and how many.
Every line of those files, five forms only:
  NAMED  `Name` (`File.lean:N`)      a backticked name, then a parenthesised file and line; also WRAPPED: the
         name ends its line and the parenthesis opens the next one (after a leading `--` or `>`); printed at
         the name's line. Also with a REMARK: `Name` (`File.lean:N`, a remark) or (`File.lean:N`; a remark):
         after the number a `,` or a `;`; the remark may run on to the next line, and the cite may be wrapped
         as above. A second line number after the comma (`, :M` or `,12`, backticked or not, after any white
         space, on the line or the next) is a list, not a remark, and is not read.
         Also with the name IN THE PARENTHESIS: (`Name`, `File.lean:N`), the name first, then a `,` and the file
         and line (the file with backticks or none); the parenthesis closes there or a `,` or a `;` opens a
         remark, as above; the file may open the next line; printed at the name's line. Not read: a second file
         inside the parenthesis (looked for up to the next parenthesis of either kind, on the cite's line and the
         next one, and no further), a name that is not first in it, two names before the file. A Lean modifier or
         declaration word first inside it (`private`, `theorem`, ...: MODIFIER) is a remark on the name directly
         before the parenthesis, and that name is the cite's: `Name` (`private`, `File.lean:N`); with no name
         there it is not read.
  BARE   `Name` (`:N`) or `Name` (:N)  in the rest of the line of a `File.lean:N` cite (named or not) and the 3
         lines after it, up to a blank line or the next `File.lean:N`; it belongs to that cite's file.
         A PAIR `A` / `B` (`:N` / `:M`) is two members, A at N and B at M.
  LEAF   `Leaf.decl` (:N), `Leaf.decl` (`:N`) or `Leaf.decl (:N)`  the file named by the name's first component
         (its stem: `Leaf.lean`), one space before the parenthesis, the last in the backticks; read only when the
         tree resolves that stem to one file and the file declares the name. These are the shapes rekey_cites
         re-keys. A range or a list after the number is not read: a digit or a `:` right after it, or a `-`, `–`,
         `,`, `;`, `/` or `and` and then a second number; other text after it is a remark, and the number is read
         (`(:12 or 14)` is read at 12). A LEAF cite in a BARE member region is read once, as LEAF, against its own
         file, never as a member of the region's file.
  SELF   `name` (:N), `name` (`:N`) or `name (:N)`  where the CITING file itself declares the name: the docstring
         habit of naming a declaration of the same file and then its line. Also WRAPPED: the name ends its line and
         the parenthesis opens the next one (after a leading `--` or `>`); printed at the name's line. A range or a
         list after the number is not read, as for LEAF. A cite that is LEAF, or a BARE member of a file that
         declares the name, of a leaf several files here share or of a file that is not here (nobody read whether it
         declares the name), is that form's and not this one's; a member of a file here that does not declare the
         name, when the citing file does, is SELF. rekey_cites re-keys such a cite
         only while its number was right at the base and stands on the name's own line, so a number that a branch
         writes itself, one that a merge leaves behind (each side right alone, the merged file neither's) and a
         wrapped one are seen here and nowhere else (88 of them in one batch of merges, 2026-12-22).
  AWAY   the shapes of SELF, wrapped too, for a `name` that the citing file does not declare and ONE other file here
         does: the cite is read against that file. The cite may leave out the front of the name (`tail` for `T.tail`)
         or put more before it, if each part more is the file's own: a directory or the stem of its path, or a part
         of a namespace it opens (`Salt.T.tail`; not `M.tail`). When several files declare it the cite is
         AMBIGUOUS, not judged; when none does it is not a cite (a binder, a Mathlib name). A range or a list is not
         read. A cite that is LEAF or a BARE member is that form's; a member of a file here that does not declare
         the name, when one other file does, is AWAY; so is a `T.tail` that one other file declares when the citing
         file has only a `U.tail`. rekey_cites does not read this form: 22 of 71 were off when it
         was first read (2026-12-22), six of them moved by a deletion that every gate had passed.
The cited file is the one file read (above) whose path ends with the path as written; a BARE leaf (no directory)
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
           declaration line of the cited file has the name (NOT-DECLARED: a structure field, a binder, a
           suffix, a rename; another project's file cited by a bare leaf that a file here shares; a member
           that belongs to another file than the last one cited before it; a word before the parenthesis
           that is not the cite's subject). Counted, never OFF. A NOT-DECLARED cite whose name another file
           here declares is counted beside it and printed by --verbose (`ELSEWHERE`, with that file and
           line): a candidate for a reader, not a verdict, since a field or a binder can share a name.

THE MENDER (--mend). A deletion above a declaration moves it, and every `name` (:N) that stands for it in this file or
in another goes off; rekey_cites re-keys the first kind only, and the second not at all. --mend writes the keyword line
into the number, digits only, for an OFF cite of the form SELF or AWAY whose name has ONE keyword line, and prints
`MENDED` with the old and the new number. It does not know what the author meant: a number that was put on purpose on
another line, or that stands beside the wrong name, gets the name's line too. Read each printed cite in its sentence,
or pin it. The other forms, and a name with several keyword lines, are left OFF and counted. So is every OFF cite whose
(citing file, cited file, name) has a pins row of another class than `owed`, whether the row covers a cite now or not:
the edit that puts a cite off also takes a pinned one from under its row, and nobody but its reader knows which it was.
So is a cite in a file whose bytes this script would not write back as they are (CRLF, a byte that is not UTF-8).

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
If REV has no pins file the ratchet starts here. ONE growth is not ratcheted: a row that covers a cite, off its
keyword line, that STOOD AT REV and that the reader AT REV, run on this tree, does not read. A reader that reads
more cites may need rows for cites that were always there; a new cite, or a cite the old reader read, buys none.
When the pins file grew, the gate runs REV's own copy of this file over this tree (`git show
REV:scripts/check_cite_anchor.py`; nothing else is run), takes the cites it does not read that STOOD AT REV: every
line the cite's text stands on (the name's line; the next one too when the file and the number are there; for a
bare member its own line and its file cite's) is, stripped, a line of REV's copy of the citing file, and a line
stands only as many times as that copy has it (a cite on a line written or reworded in this change is a new cite;
so is a copy of a line, and every cite of a file renamed in it), matches each added row to ONE such cite by citing file, cited file, name
and offset (a `*` row matches none), and
prints `RATCHET not applied` with both row counts when every row of the growth is matched; otherwise it fails and
prints how many were. A copy at REV that cannot be read or run waives nothing; a REV with no copy read nothing.
Every other test stands either way.

LIMITS, printed beside every verdict: a plain `File.lean:N` with no backticked name is not read, nor is a range
or a list inside the parentheses, nor text after the number that no `,` or `;` opens (a dash, a colon, `'s`),
nor a remark that begins with a digit or a `:` (it reads as a list), nor a cite wrapped anywhere but between the
name and the parenthesis (or, with the name inside, after its comma). Every `Name` (`File.lean:N` and every
(`Name`, `File.lean:N` on one line whose parenthesis does not close right after the
number and that is not read as a cite with a remark is COUNTED and
printed above the verdict (`not read: K`; with --verbose one line each); none is classified. Names outside [A-Za-z0-9_.'!?] and the
subscript digits are not read; the not-judged cites are counted and not examined; a row traded for another keeps
the count and passes the ratchet, and a growth that is not ratcheted is matched by key, never by reading the
sentence (either way the diff of the pins file is what a reader reads); `stood at REV` is a test of line TEXT and
not of position: a line moved within its file stands, and of several lines of one text that hold such cites the
first ones stand, as many as REV's copy has; text only, no elaboration.
The NAMED and BARE forms and the classes follow the name-anchored census of 2026-12-02, the LEAF form a census of
2026-12-09 at main 616ce8bd (the three shapes, 147 cites, 33 off); this file's own text is not read.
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
# the declaration keywords, ONE list: DECL reads a keyword line with it and elsewhere() looks for a name with it
KEYWORD = r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque|axiom)"
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*"
                  r"(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped|local)\s+)*"
                  + KEYWORD + r"\s+([^\s:({\[]+)")
NAME = r"[A-Za-z_][A-Za-z0-9_.'!?₀-₉]*"
NAMED = re.compile(r"`(" + NAME + r")`\s*\(`?([A-Za-z0-9_./-]+\.lean):(\d+)`?\)")
PLAIN = re.compile(r"([A-Za-z0-9_./-]+\.lean)`?:(\d+)")
BARE = re.compile(r"`(" + NAME + r")`\s*\(`?:(\d+)(?![0-9:])")
CONT = re.compile(r"^\s*(?:--|>)?\s*")
# a NAMED opening whose parenthesis does not close right after the number (a range, a list or other text follows, or
# the line ends): counted as not read unless REMARK reads it. The lookahead spans the digits, so a shorter match of
# the number cannot pass it.
UNREAD = re.compile(r"`(" + NAME + r")`\s*\(`?([A-Za-z0-9_./-]+\.lean):(\d+)(?!\d*`?\))")
# a NAMED cite with a REMARK: after the number (and its backtick) a `,` or a `;`, and what follows it is not a second
# line number (`:M`, `` `:M` `` or a digit, after any white space: that is a list, which is not read).
REMARK = re.compile(r"`(" + NAME + r")`\s*\(`?([A-Za-z0-9_./-]+\.lean):(\d+)`?[,;](?!\s*`?:?\d)")
# the name INSIDE the parenthesis: (`Name`, `File.lean:N` ...). INPAREN reads it when the parenthesis closes right after
# the number, or a `,` or a `;` opens a remark there (not a second line number: that is a list); the caller drops a
# match whose remark holds a second file. INPAREN_OPEN is every opening of the form, for the count of those not read.
INPAREN_OPEN = re.compile(r"\(\s*`(" + NAME + r")`\s*,\s*`?([A-Za-z0-9_./-]+\.lean):(\d+)")
INPAREN = re.compile(INPAREN_OPEN.pattern + r"`?\s*(?:\)|[,;](?!\s*`?:?\d))")
# Lean words that stand first in such a parenthesis as a REMARK on the name before it, never as a name: declaration
# modifiers and declaration keywords. A word that is not here is taken as a name (and read NOT-DECLARED if it is none).
# NOT DECL's lists, on purpose: `public` and `example` are here and not in DECL (as a remark they are never a name, and
# an `example` declares none), and DECL's `scoped` and `local` are not here. Do not unify the two without reading both.
MODIFIER = frozenset(("private", "protected", "public", "noncomputable", "partial", "unsafe", "nonrec",
                      "theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "example",
                      "axiom", "opaque"))
BEFORE = re.compile(r"`(" + NAME + r")`\s*$")
PAIR = re.compile(r"`(" + NAME + r")`\s*/\s*`(" + NAME + r")`\s*\(`?:(\d+)`?\s*/\s*`?:(\d+)(?![0-9:])")
# LEAF (row 594): the file named by its stem as the name's first component, in the three shapes rekey_cites re-keys:
# `Leaf.decl` (:N), `Leaf.decl` (`:N`) (one space before the parenthesis) and `Leaf.decl (:N)` (the parenthesis inside
# the backticks). Group 1 the stem, 2 the rest of the name, 3 or 4 the number. A range or a list after the number is
# not read: a digit or a `:` right after it, or LEAF_LIST (a `-`, `–`, `,`, `;`, `/` or `and`, then a second number).
# Any other text after the number is a remark and the number is read. It is a cite of this form only when leaf_path()
# finds the file and the file declares the name.
LEAF_LIST = r"`?\s*(?:[,;/–-]|and\b)\s*`?:?\d"
LEAF = re.compile(r"`([A-Z][A-Za-z0-9_]*)\.(" + NAME + r")(?:` \(`?:(\d+)(?![0-9:]|" + LEAF_LIST + r")| \(:(\d+)\)`)")
# SELF (row 695): a declaration of the CITING file and its line, in the three shapes of LEAF; the name is any backticked
# token without white space, a parenthesis, a comma, a `;` or a `:` (the file must declare it, so a wide class is safe).
# Group 1 the name, 2 or 3 the number.
SELF = re.compile(r"`([^`\s(),;:]+)(?:`\s*\(`?:(\d+)(?![0-9:]|" + LEAF_LIST + r")| \(:(\d+)\)`)")
LIMITS = ("LIMITS: a plain `File.lean:N` without a backticked name, a range or a list inside the parentheses, text after "
          "the number that no `,` or `;` opens, a remark that begins with a digit or a `:`, a second file inside the "
          "parenthesis of (`Name`, `File.lean:N`, ...) (looked for only up to the next parenthesis of either kind, on "
          "the cite's line and the next one), a Lean modifier word inside it with no name before it and a cite wrapped elsewhere than between the name and the "
          "parenthesis (or after that form's comma) are not read; the one-line cites among them are counted above "
          "(`not read`) and never judged; a LEAF cite with a range or a list after the number (a `-`, `–`, `,`, `;`, `/` "
          "or `and` and then a second number; any other joining word is read as a remark and the first number is "
          "judged), two spaces before its "
          "parenthesis or a wrap there (the last two are read as AWAY), a stem several files share unless exactly one of them declares the name, or a name its leaf does not "
          "declare is not read and not counted; a SELF cite whose number is a range or a list, or stands after other words "
          "(`name` (stated, :N)), or whose name the citing file does not declare, is not read and not counted, and one that "
          "follows a cite of ANOTHER file which declares the same name is read against that file; an AWAY cite whose number is a range or a list, or "
          "whose name no file here declares, is not read and not counted, and one whose name several files declare is "
          "not judged, and the order of the parts before a name is not read; not-judged cites are counted, not examined (those whose name another file "
          "declares are candidates only); text only")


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
    def __init__(self, root, only=None):
        """ONLY: the candidate paths (relative to ROOT), or None for every file. A .lean file the walk finds that
        is not a candidate is listed in `skipped` and not read. `spans`: cite -> the lines its text stands on."""
        self.root = root
        self.files, self.leaf, self.skipped = [], collections.defaultdict(list), []
        self.spans = collections.defaultdict(set)
        for d, dirs, fs in os.walk(root):
            dirs[:] = sorted(x for x in dirs if not x.startswith("."))
            for f in sorted(fs):
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(d, f), root).replace(os.sep, "/")
                    if only is not None and rel not in only:
                        self.skipped.append(rel)
                        continue
                    self.files.append(rel)
                    self.leaf[f].append(rel)
        self._lines, self._decls, self._written, self._quals, self._declared = {}, {}, {}, {}, None

    def lines(self, rel):
        if rel not in self._lines:
            with open(os.path.join(self.root, rel), encoding="utf-8", errors="replace") as fh:
                self._lines[rel] = fh.read().split("\n")
        return self._lines[rel]

    def exact(self, rel):
        """True if the file's bytes are its lines joined by a newline: only then does writing the lines back change nothing."""
        with open(os.path.join(self.root, rel), "rb") as fh:
            return fh.read() == "\n".join(self.lines(rel)).encode("utf-8", "replace")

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

    def written(self, rel):
        """declared name as its line writes it (`S15Sel.head`) -> its keyword lines (1-based)."""
        if rel not in self._written:
            L, m = self.lines(rel), collections.defaultdict(list)
            for ks in self.decls(rel).values():
                for k in ks:
                    m[DECL.match(L[k - 1]).group(1)].append(k)
            self._written[rel] = {x: sorted(ks) for x, ks in m.items()}
        return self._written[rel]

    def declared(self):
        """last name component -> [(file, the name as its line writes it, keyword line)] over every file read."""
        if self._declared is None:
            self._declared = collections.defaultdict(list)
            for rel in self.files:
                for w, ks in self.written(rel).items():
                    self._declared[last(w)].extend((rel, w, k) for k in ks)
        return self._declared

    def qualifiers(self, rel):
        """What may stand before a name of this file: the parts of its path, and of each `namespace` line."""
        if rel not in self._quals:
            self._quals[rel] = set(rel[:-len(".lean")].split("/"))
            for l in self.lines(rel):
                m = re.match(r"\s*namespace\s+(\S+)", l)
                if m:
                    self._quals[rel].update(m.group(1).split("."))
        return self._quals[rel]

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


def leaf_path(tree, stem, name):
    """The path a LEAF cite names (`Stem.lean`), when the tree resolves it to one file and that file declares the
    name's last component; else None, and the text is not a cite of this form (`Salt.MR.x` does not hide behind a
    root `Salt.lean`)."""
    path = stem + ".lean"
    c, f = tree.resolve(path, name)
    return path if c is None and last(name) in tree.decls(f) else None


def agrees(tree, f, w, name):
    """Can a cite of NAME mean the declaration that file F writes as W? See away()."""
    return w == name or w.endswith("." + name) or (
        name.endswith("." + w) and set(name[:-len(w) - 1].split(".")) <= tree.qualifiers(f))


def away(tree, name):
    """(file, keyword lines) of what an AWAY cite names, asked only when the citing file has no declaration that agrees
    with the name: the declarations of that name in the ONE file here that has any; (None, ()) when several files have one; None when none does, and the text is not a cite of
    this form. A name agrees with a declaration written `T.tail` when it is that, or its end (`tail`), or that behind
    qualifiers that are the file's own (`Salt.T.tail`): each a directory or the stem of its path, or a part of a
    namespace it opens. `M.tail` is not `T.tail`, and Mathlib's `Finset.x` is not a file's `x`. The parts are a set:
    their order, and which namespace a declaration stands in, are not read (a false OFF is possible, never a false ON)."""
    hits = [(f, k) for f, w, k in tree.declared().get(last(name), ()) if agrees(tree, f, w, name)]
    files = {f for f, _k in hits}
    if not files:
        return None
    return (files.pop(), sorted(k for _f, k in hits)) if len(files) == 1 else (None, ())


def with_next(L, i):
    """(head, ext): line i without its trailing white space, and the same followed by a space and the next line
    (its leading `--` or `>` dropped). A REMARK match in ext belongs to line i when it STARTS inside head."""
    head = L[i].rstrip()
    nxt = L[i + 1][CONT.match(L[i + 1]).end():] if i + 1 < len(L) else ""
    return head, (head + " " + nxt).rstrip()


def inparen(head, ext):
    """The INPAREN matches in EXT (a line and the next, as with_next gives them) that belong to the line HEAD: those
    that start in it and whose remark, up to the next parenthesis of either kind, holds no second `.lean` file."""
    return [m for m in INPAREN.finditer(ext)
            if m.start() < len(head)
            and (m.group(0).endswith(")") or ".lean" not in re.split(r"[()]", ext[m.end():], maxsplit=1)[0])]


def inparen_name(ext, m):
    """The name an INPAREN match cites: its inside token, unless that is a word of MODIFIER. Then the token is a
    remark on the name that stands directly before the parenthesis (white space only between them), and that name
    is the cite's; with no name there, None: the match is not a cite."""
    if m.group(1) not in MODIFIER:
        return m.group(1)
    b = BEFORE.search(ext[:m.start()])
    return b.group(1) if b else None


def scan(root, skip=(), tree=None):
    """Every cite of the five forms: (citing, line, form, name, n, status, cited file, offsets, path as written).
    Beside each, in tree.spans: the lines its text stands on (the name's line; the next one too when the file and
    the number are there; for a BARE member the lines of the member and the line of its file cite)."""
    tree, rows = tree or Tree(root), []

    def add(row, lines):
        rows.append(row)
        tree.spans[row].update(lines)

    for rel in tree.files:
        if rel in skip:
            continue
        L = tree.lines(rel)
        own, claimed = tree.decls(rel), set()     # claimed: (line, name, n) of every LEAF and BARE cite, for SELF and AWAY
        for i, line in enumerate(L):
            for m in NAMED.finditer(line):
                name, path, n = m.group(1), m.group(2), int(m.group(3))
                st, f, offs = classify(tree, path, name, n)
                add((rel, i + 1, "NAMED", name, n, st, f, offs, path), (i + 1,))
            head, ext = with_next(L, i)
            for m in REMARK.finditer(ext):
                if m.start() < len(head):
                    name, path, n = m.group(1), m.group(2), int(m.group(3))
                    st, f, offs = classify(tree, path, name, n)
                    add((rel, i + 1, "NAMED", name, n, st, f, offs, path),
                        (i + 1,) if m.end() <= len(head) else (i + 1, i + 2))
            for m in inparen(head, ext):
                name, path, n = inparen_name(ext, m), m.group(2), int(m.group(3))
                if name is None:
                    continue
                st, f, offs = classify(tree, path, name, n)
                add((rel, i + 1, "NAMED", name, n, st, f, offs, path),
                    (i + 1,) if m.end(3) <= len(head) else (i + 1, i + 2))
            if i + 1 < len(L) and line.rstrip().endswith("`"):
                head = line.rstrip()
                joined = head + " " + L[i + 1][CONT.match(L[i + 1]).end():]
                for m in NAMED.finditer(joined):
                    if m.start() < len(head) < m.end():
                        name, path, n = m.group(1), m.group(2), int(m.group(3))
                        st, f, offs = classify(tree, path, name, n)
                        add((rel, i + 1, "NAMED", name, n, st, f, offs, path), (i + 1, i + 2))
            for m in LEAF.finditer(line):
                name = m.group(1) + "." + m.group(2)
                path = leaf_path(tree, m.group(1), name)
                if path is not None:
                    n = int(m.group(3) or m.group(4))
                    st, f, offs = classify(tree, path, name, n)
                    claimed.add((i + 1, name, n))
                    add((rel, i + 1, "LEAF", name, n, st, f, offs, path), (i + 1,))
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
                    members.append((pr.start(1), pr.group(1), int(pr.group(3)), pr.start(), pr.end()))
                    members.append((pr.start(2), pr.group(2), int(pr.group(4)), pr.start(), pr.end()))
                    taken.append((pr.start(), pr.end()))
                for bm in BARE.finditer(region):
                    lm = LEAF.match(region, bm.start())
                    if lm and leaf_path(tree, lm.group(1), lm.group(1) + "." + lm.group(2)) is not None:
                        continue                                   # a LEAF cite: read on its own line, above
                    if not any(s <= bm.start() < e for s, e in taken):
                        members.append((bm.start(1), bm.group(1), int(bm.group(2)), bm.start(), bm.end()))
                where = lambda pos: next(l for l, end in at if pos <= end)
                for pos, name, n, s, e in sorted(members):
                    st, f, offs = classify(tree, pm.group(1), name, n)
                    if st == "NOT-DECLARED" and last(name) in own:
                        continue                                   # the citing file's own name: a SELF cite, read below
                    if st == "NOT-DECLARED" and SELF.match(region, s) and away(tree, name):
                        continue                                   # another file's name: an AWAY cite, read below
                    if st != "NOT-DECLARED":
                        claimed.add((where(pos), name, n))
                    add((rel, where(pos), "BARE", name, n, st, f, offs, pm.group(1)),
                        {i + 1} | set(range(where(s), where(e - 1) + 1)))
        for i, line in enumerate(L):
            head = line.rstrip()
            ext = with_next(L, i)[1] if head.endswith("`") else head
            for m in SELF.finditer(ext):
                name, n = m.group(1), int(m.group(2) or m.group(3))
                if m.start() >= len(head) or (i + 1, name, n) in claimed:
                    continue
                mine = last(name) in own
                if mine and not any(agrees(tree, rel, w, name) for w in tree.written(rel) if last(w) == last(name)):
                    mine = away(tree, name) is None                # `U.tail` is here and `T.tail` is another file's
                if mine:
                    form, f = "SELF", rel
                    ks = tree.written(rel).get(name) or own[last(name)]   # `S.head` beside `T.head`: the name as written
                else:
                    hit = away(tree, name)
                    if hit is None:
                        continue                                   # no file here declares it: a binder, a Mathlib name
                    form, (f, ks) = "AWAY", hit
                offs = () if n in ks else tuple(sorted(n - k for k in ks))
                add((rel, i + 1, form, name, n, "AMBIGUOUS" if f is None else "OFFSET" if offs else "ON", f, offs,
                     f or "several files"), (i + 1,) if m.end() <= len(head) else (i + 1, i + 2))
    return rows


def unread(root, skip=(), tree=None):
    """(citing, line, name, path as written, n): every `Name` (`File.lean:N` on one line whose parenthesis does not
    close right after the number and that is not read as a cite with a remark. Counted beside the verdict; never
    classified, never judged."""
    tree, rows = tree or Tree(root), []
    for rel in tree.files:
        if rel in skip:
            continue
        L = tree.lines(rel)
        for i, line in enumerate(L):
            head, ext = with_next(L, i)
            read = {m.start() for m in REMARK.finditer(ext) if m.start() < len(head)}
            for m in UNREAD.finditer(line):
                if m.start() not in read:
                    rows.append((rel, i + 1, m.group(1), m.group(2), int(m.group(3))))
            read = {m.start() for m in inparen(head, ext) if inparen_name(ext, m) is not None}
            for m in INPAREN_OPEN.finditer(line):
                if m.start() not in read:
                    rows.append((rel, i + 1, m.group(1), m.group(2), int(m.group(3))))
    return rows


def elsewhere(tree, cites):
    """[(cite, [(file, keyword lines), ...])]: each NOT-DECLARED cite whose name (last component) some OTHER file
    under the root declares. Counted beside NOT-DECLARED; never judged (a field or a binder can share a name)."""
    nd = [r for r in cites if r[5] == "NOT-DECLARED"]
    names = sorted({last(r[3]) for r in nd})
    if not names:
        return []
    quick = re.compile(KEYWORD + r"\s+"
                       r"(?:[^\s:({\[]*\.)?(?:" + "|".join(re.escape(n) for n in names) + r")(?![^\s:({\[])")
    where = collections.defaultdict(list)
    for rel in tree.files:
        if quick.search("\n".join(tree.lines(rel))):
            d = tree.decls(rel)
            for n in names:
                if n in d:
                    where[n].append((rel, d[n]))
    # the cited file itself is never among them: NOT-DECLARED says it has no keyword line of the name
    return [(r, where[last(r[3])]) for r in nd if where.get(last(r[3]))]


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


def mend(tree, off, pins=()):
    """(texts, edits, left). For each cite of OFF of the form SELF or AWAY whose name has one keyword line: its number
    becomes that line, digits only. texts: citing file -> its new lines; edits: (citing, the line the number stands on,
    name, old, new); left: how many OFF cites stay (another form, several keyword lines, a pins row that somebody read
    for that name between those two files, a file that would not be written back byte for byte)."""
    texts, edits, left = {}, [], 0
    held = {(p[0], p[1], p[2]) for p in pins if p[4] != "owed"}
    for r in off:
        rel, ln, form, name, n, _st, f, offs, _path = r
        if form not in ("SELF", "AWAY") or len(offs) != 1 or (rel, f, last(name)) in held or not tree.exact(rel):
            left += 1
            continue
        L, i, new = texts.get(rel) or list(tree.lines(rel)), ln - 1, str(n - offs[0])
        head = L[i].rstrip()
        ext = with_next(L, i)[1] if head.endswith("`") else head      # as scan reads it
        m = next(m for m in SELF.finditer(ext) if m.start() < len(head) and m.group(1) == name
                 and int(m.group(2) or m.group(3)) == n)
        s, e = m.span(2) if m.group(2) else m.span(3)
        if s >= len(head):                                            # the number stands on the next line
            i, cut = i + 1, len(head) + 1 - CONT.match(L[i + 1]).end()
            s, e = s - cut, e - cut
        L[i] = L[i][:s] + new + L[i][e:]
        texts[rel] = L
        edits.append((rel, i + 1, name, n, int(new)))
    return texts, edits, left


def run_mend(root, pins_text, only=None, why=None, out=print):
    """--mend: write what mend() gives, print each edit, then the gate's own verdict on the mended tree."""
    tree = Tree(root, only)
    pins = parse_pins(pins_text)[0] if pins_text is not None else []
    texts, edits, left = mend(tree, judge(scan(root, tree=tree), pins)[0], pins)
    for rel, L in texts.items():
        with open(os.path.join(root, rel), "w", encoding="utf-8", newline="") as fh:
            fh.write("\n".join(L))
    for rel, ln, name, old, new in edits:
        out(f"MENDED  {rel}:{ln}  `{name}` (:{old}) -> (:{new})"
            + ("  [the line is over 100 characters now]"
               if len(tree.lines(rel)[ln - 1]) <= 100 < len(texts[rel][ln - 1]) else ""))
    out(f"mended: {len(edits)} cite(s) in {len(texts)} file(s), digits only; {left} OFF cite(s) are left: of another form, with "
        f"several keyword lines, with a pins row for that name, or in a file that is not plain UTF-8 with newlines. Read each "
        f"mended one in its sentence: the number is the NAME's line now")
    return run(root, pins_text, only=only, why=why, out=out)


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


def candidates(root):
    """(ONLY, WHY). ONLY: the `.lean` paths under ROOT that git tracks or could add (`ls-files --cached --others
    --exclude-standard`, relative to ROOT), asked only when ROOT is the TOP LEVEL of a git work tree, by realpath.
    Otherwise ONLY is None, the caller reads every file under ROOT, and WHY says which case it is: for a tree that
    sits under an IGNORED directory of an outer work tree (a snapshot extracted inside a checkout) git lists no
    file at all, and an empty list would read as a tree with no cite. The caller's GIT_* variables are not passed."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    try:
        top = subprocess.run(["git", "-C", root, "rev-parse", "--show-toplevel"], capture_output=True, env=env)
    except OSError:
        return None, "git could not be run"
    if top.returncode != 0:
        return None, "the root is not in a git work tree"
    if os.path.realpath(os.fsdecode(top.stdout).rstrip("\n")) != os.path.realpath(root):
        return None, "the root is inside a git work tree and is not its top level"
    p = subprocess.run(["git", "-C", root, "ls-files", "-z", "--cached", "--others", "--exclude-standard",
                        "--", "*.lean"], capture_output=True, env=env)
    if p.returncode != 0:
        return None, "git ls-files failed"
    return {x for x in os.fsdecode(p.stdout).split("\0") if x}, None


def fmt(r, tree_note=""):
    citing, ln, form, name, n, st, f, offs, path = r
    where = f"{f}" if f else path
    tail = f"  (offset {', '.join(f'{o:+d}' for o in offs)} from the keyword line)" if offs else ""
    return f"{citing}:{ln}  {form} `{name}` ({where}:{n}){tail}{tree_note}"


def base_reader_cites(root, rev):
    """(SEEN, WHY, HAD). SEEN: the cites the copy of this file AT REV reads on THIS tree, as a set of (citing file,
    line, name, number). REV has no copy: an empty set, it read nothing. REV has one that cannot be read or run
    here: SEEN is None and WHY the reason, and the caller waives nothing. HAD(citing file, line text): how many
    lines of REV's copy of the citing file are that text, stripped (0 when REV has no such file). Called after
    show_base, which has checked REV."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    path = "scripts/check_cite_anchor.py"
    at_rev = {}

    def had(citing, text):
        if citing not in at_rev:
            q = subprocess.run(["git", "-C", root, "show", f"{rev}:{citing}"], capture_output=True, env=env)
            at_rev[citing] = (collections.Counter(x.strip() for x in q.stdout.decode("utf-8", "replace").split("\n"))
                              if q.returncode == 0 else collections.Counter())
        return at_rev[citing][text]

    ls = subprocess.run(["git", "-C", root, "ls-tree", "--name-only", rev, "--", path], capture_output=True, env=env)
    if ls.returncode != 0:
        return None, f"git ls-tree {rev} failed", None
    if not ls.stdout.strip():
        return set(), None, had
    p = subprocess.run(["git", "-C", root, "show", f"{rev}:{path}"], capture_output=True, env=env)
    if p.returncode != 0:
        return None, f"git show {rev}:{path} failed", None
    ns = {"__name__": "check_cite_anchor_at_base", "__file__": os.path.abspath(__file__)}
    try:
        exec(compile(p.stdout.decode("utf-8"), f"{rev}:{path}", "exec"), ns)
        return {(r[0], r[1], r[3], r[4]) for r in ns["scan"](root)}, None, had
    except (Exception, SystemExit) as e:        # another version of this program: any failure of it waives nothing
        return None, f"{type(e).__name__}: {e}", None


def standing(tree, cands, had):
    """The test STOOD AT THE BASE over the cites CANDS, as a predicate. A cite stood when EVERY line its text stands
    on (tree.spans) is, stripped, a line of the base's copy of its citing file, and a line stands only as many times
    as the base has it: HAD(citing file, text) is that count, asked once per text. Among the lines of one text that
    hold such cites, the first HAD of them stand, in line order; the copies after them are new lines. Two cites on
    one line stand or fall with it."""
    count, text = {}, lambda r, ln: tree.lines(r[0])[ln - 1].strip()

    def n(r, ln):
        k = (r[0], text(r, ln))
        if k not in count:
            count[k] = int(had(*k))
        return count[k]

    span = lambda r: sorted(tree.spans.get(r) or {r[1]})
    whole = [r for r in cands if all(n(r, ln) > 0 for ln in span(r))]
    lines = collections.defaultdict(set)
    for r in whole:
        for ln in span(r):
            lines[(r[0], text(r, ln))].add(ln)
    ok = {(k[0], ln) for k, lns in lines.items() for ln in sorted(lns)[:count[k]]}
    good = {r for r in whole if all((r[0], ln) in ok for ln in span(r))}
    return lambda r: r in good


def covered_growth(cites, head_rows, base_rows, seen, stood):
    """(GROWTH, COVERED). GROWTH: how many more rows the pins file has than at the base. COVERED: how many of the rows
    it GAINED (a multiset of citing, cited, name, offset) are each matched to ONE cite that stands off its keyword
    line, that the base's reader does not read (SEEN, as base_reader_cites gives it) and that STOOD at the base
    (STOOD(cite): its own line is a line of the base's copy of the citing file). A cite is matched once; a `*`
    row is matched to none, since `*` is no cite's offset and nothing says which cite it is for."""
    key = lambda p: (p[0], p[1], p[2], p[3])
    gained = collections.Counter(map(key, head_rows))
    gained.subtract(collections.Counter(map(key, base_rows)))
    fresh = [r for r in cites if r[5] == "OFFSET" and (r[0], r[1], r[3], r[4]) not in seen and stood(r)]
    used, covered = set(), 0
    for k in sorted((k for k, n in gained.items() if n > 0), key=lambda k: tuple(map(str, k))):
        for _ in range(gained[k]):
            j = next((j for j, r in enumerate(fresh)
                      if j not in used and (r[0], r[6], last(r[3])) == k[:3] and k[3] in r[7]), None)
            if j is not None:
                used.add(j)
                covered += 1
    return len(head_rows) - len(base_rows), covered


def run(root, pins_text, base_text=False, verbose=False, listing=False, out=print, base_read=None, only=None,
        why=None):
    """The gate on a tree. base_text False: no ratchet asked. base_read: what the base's reader reads here, as
    base_reader_cites returns it, or a callable that returns that (called only if the pins file grew), or the bare
    set (a fixture's: every cite is then taken to have stood at the base); None: nothing is waived. only, why: as
    candidates returns them (only None: every file under the root is read). Returns the rc."""
    tree = Tree(root, only)
    cites = scan(root, tree=tree)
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
    if off:
        def _off_line(r):
            line = "OFF     " + fmt(r)
            if r[7] and "  (offset " in line:
                tgt = ", ".join(f":{r[4] - o}" for o in r[7])
                head, tail = line.split("  (offset ", 1)
                return f"{head} [cite points to :{r[4]}, declaration at {tgt}]  (offset {tail}"
            return line
        out(_off_line(off[0]))
        out("Next step: update each cited line number to its declaration line, or run `python3 scripts/check_cite_anchor.py --mend`.")
        for r in off[1:]:
            out(_off_line(r))
    if verbose:
        for r, o in pinned:
            out("PINNED  " + fmt(r) + f"  [pin {o if o == '*' else format(o, '+d')}]")
        for r in cites:
            if r[5] in ("NOT-DECLARED", "FOREIGN", "AMBIGUOUS"):
                out(f"{r[5]:13s} " + fmt(r))
    ew = elsewhere(tree, cites)
    if verbose:
        for r, hits in ew:
            out("ELSEWHERE     " + fmt(r) + "  declared at " + "; ".join(
                f"{rel}:{','.join(map(str, ks))}" for rel, ks in hits[:3]) + (" ..." if len(hits) > 3 else ""))
    for (citing, cited, name, o), n in unused:
        out(f"UNUSED  pins row covers no cite ({n}x): {citing} -> {cited} `{name}` offset "
            f"{o if o == '*' else format(o, '+d')}: give it the new offset if its cite still stands, else remove it")
    grew = ratchet(base_text, pins_text or "") if base_text is not False else None
    waived, cover = False, None
    if grew and base_read is not None:
        got = base_read() if callable(base_read) else base_read
        got = got if isinstance(got, tuple) else (got, None, None)
        seen, bwhy, had = got[0], got[1], (got[2] if len(got) > 2 else None)
        if seen is None:
            out(f"RATCHET the reader at the base could not be run on this tree ({bwhy}): no row is waived")
        else:
            stood = (lambda r: True) if had is None else standing(
                tree, [r for r in cites if r[5] == "OFFSET" and (r[0], r[1], r[3], r[4]) not in seen], had)
            cover = covered_growth(cites, pins, parse_pins(base_text)[0], seen, stood)
            waived = cover[1] >= cover[0]
    if waived:
        out("RATCHET not applied: " + grew.split(":")[0] + f", and each of the {cover[0]} more covers a cite, off its "
            "keyword line, that stood at the base and that the reader at the base, run on this tree, does not read. "
            "The pins diff is its reader's to read")
    elif grew:
        out("RATCHET " + grew + ("" if cover is None else f"; {cover[1]} of the {cover[0]} more cover a cite that "
                                 "stood at the base and that the reader at the base does not read (a row is waived "
                                 "only for such a cite)"))
    bad = bool(off or errs or (grew and not waived))
    ur = unread(root, tree=tree)
    if verbose:
        for citing, ln, name, path, n in ur:
            out(f"NOT-READ      {citing}:{ln}  `{name}` ({path}:{n} ...")
    if only is None:
        out(f"files: {len(tree.files)} .lean file(s), every one under the root ({why or 'no list of files was given'}: "
            f"git was not asked which are the tree's)")
    else:
        out(f"files: {len(tree.files)} .lean file(s) that git tracks or could add (the root is a git work tree's top "
            f"level); {len(tree.skipped)} more under the root, which git ignores, are not read"
            + (": " + ", ".join(tree.skipped[:5]) + (" ..." if len(tree.skipped) > 5 else "")
               if verbose and tree.skipped else ""))
    out(f"not read: {len(ur)} one-line cite(s) whose parenthesis holds more than the file, the line and a remark "
        f"(a range, a list, or text after the number that no `,` or `;` opens); none is judged")
    nj = t["NOT-DECLARED"] + t["FOREIGN"] + t["AMBIGUOUS"]
    out(f"check_cite_anchor: {'FAIL' if bad else 'OK'} -- {len(cites)} cites read: ON {t['ON']} · PINNED {len(pinned)} "
        f"· OFF {len(off)} · not judged {nj} (NOT-DECLARED {t['NOT-DECLARED']}, {len(ew)} of them declared in another "
        f"file here; FOREIGN {t['FOREIGN']}, AMBIGUOUS "
        f"{t['AMBIGUOUS']}); pins rows {len(pins)}, unused {sum(n for _k, n in unused)}"
        + ("" if base_text is False else "; ratchet " + (
            "NOT APPLIED (each added row covers a cite the base's reader does not read)" if waived
            else "GREW" if grew else "held" if base_text is not None
            else "starts here (no pins file at the base)")))
    out(LIMITS)
    return 1 if bad else 0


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
    """Fixture trees in a temporary directory; expected line numbers are derived from the fixture text. The arms of
    `git_arms` build scratch repositories and run THIS file's main() in them, as CI does (--base)."""
    fails = []

    def check(what, cond):
        print(("ok   " if cond else "FAIL ") + what)
        if not cond:
            fails.append(what)

    def gate(root, pins_text, **kw):
        """run() on a fixture tree: (rc, the lines it printed). A crash is rc None and three lines, the last one
        `CRASH ...`, so the arm that asked goes red by its own test and the arms after it still run."""
        sink = []
        try:
            return run(root, pins_text, out=sink.append, **kw), sink
        except Exception as e:
            return None, ["", "", f"CRASH {type(e).__name__}: {e}"]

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
         "-- after a blank line a member is not read: `foo` (`:77`, `:78`)",                      # 14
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
         f"-- a remark after the number: `foo` (`A.lean:{kfoo}`, the statement)",           # 26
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
        rc, sink = gate(d, allp)
        check("every off cite pinned: rc 0, 5 PINNED, 0 OFF", rc == 0 and "PINNED 5 · OFF 0" in sink[-2])
        rc, sink = gate(d, hdr)
        check("no pins: rc 1 and one OFF line per off cite",
              rc == 1 and sum(1 for x in sink if x.startswith("OFF ")) == 5)
        one = allp.replace(row("Salt/B.lean", "foo", "+2", "author"), "", 1)
        rc, sink = gate(d, one)
        check("a cite written twice needs its row twice: one row leaves one OFF",
              rc == 1 and sum(1 for x in sink if x.startswith("OFF ")) == 1 and "B.lean:15" in "".join(sink))
        rc, sink = gate(d, allp.replace("\t-1\t", "\t-2\t"))
        check("a pin at another offset does not cover the cite, and is printed UNUSED",
              rc == 1 and any(x.startswith("OFF ") and "B.lean:2 " in x for x in sink)
              and any(x.startswith("UNUSED") for x in sink))
        rc, sink = gate(d, allp + row("Salt/B.lean", "foo", -7, "owed"))
        check("a row that covers no cite is UNUSED and does not fail",
              rc == 0 and sum(1 for x in sink if x.startswith("UNUSED")) == 1)
        for what, text in (("offset 0", allp + row("Salt/B.lean", "foo", 0, "author")),
                           ("`*` outside class off-name", allp + row("Salt/B.lean", "foo", "*", "author")),
                           ("an unknown class", allp + row("Salt/B.lean", "foo", -3, "fine")),
                           ("a short row", allp + "Salt/B.lean\tSalt/A.lean\tfoo\t-3\n"),
                           ("a wrong header", allp.replace("citing\t", "page\t", 1))):
            rc, sink = gate(d, text)
            check(f"a malformed pins file ({what}) is rc 1, by a MALFORMED line and not by a crash",
                  rc == 1 and any(x.startswith("MALFORMED") for x in sink))
        rc, sink = gate(d, allp, listing=True)
        check("--list prints nothing but the header when every cite is pinned", rc == 0 and len(sink) == 1)
        _rc, sink = gate(d, hdr, listing=True)
        relist = "\n".join(sink) + "\n"
        check("the rows --list prints, used as the pins file, make the gate green", gate(d, relist)[0] == 0)
        check("the ratchet: no pins file at the base starts it", ratchet(None, allp) is None)
        check("the ratchet: the same number of rows holds", ratchet(allp, allp.replace("\t-1\t", "\t-2\t")) is None)
        check("the ratchet: fewer rows holds", ratchet(allp, one) is None)
        check("the ratchet: one more row is refused", ratchet(one, allp) is not None)
        rc, sink = gate(d, allp, base_text=one)
        check("a grown pins file is rc 1 though every cite is covered",
              rc == 1 and any(x.startswith("RATCHET") for x in sink))
        seen_all = {(r[0], r[1], r[3], r[4]) for r in cites}
        twice = sorted(k for k in seen_all if k[0] == "Salt/B.lean" and k[2] == "foo" and k[3] == kfoo + 2)
        twice = twice if len(twice) == 2 else [None, None]      # not the fixture assumed: the arms below go red
        rc, sink = gate(d, allp, base_text=one, base_read=seen_all)
        check("a grown pins file is refused when the base's reader reads every cite here: the row is for no cite "
              "it newly reads, and the gate says how many of the added rows are covered",
              rc == 1 and [x for x in sink if x.startswith("RATCHET")] != []
              and not any(x.startswith("RATCHET not applied") for x in sink)
              and any(x.startswith("RATCHET") and "0 of the 1 more" in x for x in sink))
        rc, sink = gate(d, allp, base_text=one, base_read=seen_all - {twice[1]})
        check("a row that covers a cite the base's reader does not read is not ratcheted: rc 0, and the gate says "
              "so with both row counts",
              twice[1] is not None and rc == 0
              and [x.startswith("RATCHET not applied") and "5 rows" in x and "had 4" in x
                   for x in sink if x.startswith("RATCHET")] == [True]
              and "ratchet NOT APPLIED" in sink[-2])
        rc, sink = gate(d, allp + row("Salt/B.lean", "foo", -7, "owed"), base_text=one,
                        base_read=seen_all - {twice[1]})
        check("two added rows and one newly read cite: refused, 1 of the 2 covered (a row that covers no cite "
              "is not waived)",
              rc == 1 and any(x.startswith("RATCHET") and "1 of the 2 more" in x for x in sink))
        rc, sink = gate(d, allp, base_text=one, base_read=seen_all - {twice[0], twice[1]})
        check("one added row is covered once though two cites it could cover are newly read", rc == 0)
        rc, sink = gate(d, allp, base_text=one, base_read=(seen_all - {twice[1]}, None, lambda citing, text: False))
        check("a cite the base's reader does not read but whose line did NOT stand at the base is a new cite: "
              "its row is not waived, 0 of the 1",
              rc == 1 and any(x.startswith("RATCHET") and "0 of the 1 more" in x for x in sink))
        asked = []
        rc, sink = gate(d, allp, base_text=one,
                        base_read=(seen_all - {twice[1]}, None, lambda citing, text: asked.append((citing, text)) or True))
        check("the question asked of the base is the citing file and the cite's own line, stripped",
              rc == 0 and len(asked) == 1 and asked[0][0] == "Salt/B.lean" and "`foo`" in asked[0][1]
              and asked[0][1] == asked[0][1].strip())
        rc, sink = gate(d, allp + row("Salt/B.lean", "foo", -9, "owed"),
                        base_text=one + row("Salt/B.lean", "foo", -7, "owed"), base_read=seen_all - {twice[1]})
        check("a TRADE beside a covered row: one row replaced by another and one row added for a newly read cite "
              "is a growth of ONE, and it is covered (the growth is the count's difference, not the rows gained)",
              rc == 0 and [x.startswith("RATCHET not applied") and "6 rows" in x and "had 5" in x and "the 1 more" in x
                           for x in sink if x.startswith("RATCHET")] == [True])
        none2 = one.replace(row("Salt/B.lean", "foo", "+2", "author"), "", 1)
        rc, sink = gate(d, allp, base_text=none2, base_read=seen_all - {twice[1]})
        check("a cite is matched ONCE: two equal added rows and one newly read cite they both fit: 1 of the 2",
              rc == 1 and any(x.startswith("RATCHET") and "1 of the 2 more" in x for x in sink))
        rc, sink = gate(d, allp + row("Salt/B.lean", "foo", -7, "owed"), base_text=allp,
                        base_read=seen_all - {twice[1]})
        check("a row at ANOTHER OFFSET than the newly read cite's is not matched to it: 0 of the 1",
              rc == 1 and any(x.startswith("RATCHET") and "0 of the 1 more" in x for x in sink))
        rc, sink = gate(d, allp + row("Salt/Zed.lean", "foo", "+2", "author"), base_text=allp,
                        base_read=seen_all - {twice[1]})
        check("a row for ANOTHER CITING FILE than the newly read cite's is not matched to it: 0 of the 1",
              rc == 1 and any(x.startswith("RATCHET") and "0 of the 1 more" in x for x in sink))
        star = allp + row("Salt/B.lean", "baz", "*", "off-name")
        rc, sink = gate(d, star, base_text=allp, base_read=set())
        check("an added `*` row is never waived, though the base's reader reads nothing",
              rc == 1 and any(x.startswith("RATCHET") and "0 of the 1 more" in x for x in sink))

        def never():
            raise AssertionError("the base's reader was run though the pins file did not grow")

        rc, sink = gate(d, allp, base_text=allp, base_read=never)
        check("when the pins file did not grow the base's reader is not run, and the ratchet reads `held`",
              rc == 0 and "ratchet held" in sink[-2] and not any(x.startswith("RATCHET") for x in sink))
        rc, sink = gate(d, allp, base_text=one, base_read=lambda: (None, "it raised"))
        check("a base reader that cannot be run waives nothing, and the gate says why",
              rc == 1 and any(x.startswith("RATCHET") and "could not be run" in x and "it raised" in x for x in sink)
              and not any(x.startswith("RATCHET not applied") for x in sink))
        rc, sink = gate(d, allp, base_text=one, base_read=lambda: (None, "it raised"), why="the caller's reason")
        check("the reason the base's reader could not be run stays on the RATCHET line: it does not replace, on the "
              "`files:` line, the reason every file was read",
              any(x.startswith("RATCHET") and "it raised" in x and "the caller's reason" not in x for x in sink)
              and [("the caller's reason" in x and "it raised" not in x) for x in sink if x.startswith("files: ")]
              == [True])
        minus1 = [k for k in seen_all if k[0] == "Salt/B.lean" and k[2] == "foo" and k[3] == kfoo - 1]
        rc, sink = gate(d, one, base_text=one.replace(row("Salt/B.lean", "foo", -1, "author"), "", 1),
                        base_read=seen_all - set(minus1))
        check("the waiver lifts the ratchet only: beside a grown pins file whose one added row is covered "
              "(`RATCHET not applied`) an OFF cite is still rc 1",
              len(minus1) == 1 and rc == 1 and sum(1 for x in sink if x.startswith("OFF ")) == 1
              and [x.startswith("RATCHET not applied") for x in sink if x.startswith("RATCHET")] == [True])
        rc, sink = gate(d, one, base_text=one.replace(row("Salt/B.lean", "foo", -1, "author"), "", 1),
                        base_read=seen_all - set(minus1), why="the caller's reason")
        check("nor does a base reader that RAN replace it: beside `RATCHET not applied` the `files:` line still gives "
              "the reason every file was read",
              [x.startswith("RATCHET not applied") for x in sink if x.startswith("RATCHET")] == [True]
              and [("the caller's reason" in x) for x in sink if x.startswith("files: ")] == [True])
        check("a remark after the number does not hide the cite: it is read", st(26, "NAMED", "foo") == "ON")
        ur = [r for r in unread(d) if r[0] == "Salt/B.lean"]
        check("a range, a list and an open parenthesis after the number are counted as not read, on their lines",
              [r[1] for r in ur] == [27, 28, 29] and all(r[2] == "foo" for r in ur))
        check("none of the three is read as a cite, and no cite that is read is counted as not read",
              not any(r[0] == "Salt/B.lean" and r[1] >= 27 for r in cites) and len(unread(d)) == 3)
        _rc, sink = gate(d, allp)
        check("the count of not-read cites is printed above the verdict",
              len(sink) >= 3 and sink[-3].startswith("not read: 3 ") and sink[-2].startswith("check_cite_anchor: OK"))
    # a second tree: the remark shape, the lists it must not swallow, nested comments, an exact row beside a `*`
    # row, and a name the cited file does not declare while another file does
    dn = ["/- an outer comment",
          "/- an inner one -/",
          "theorem nested : True := trivial",
          "the outer one closes here -/",
          "theorem after_nested : True := trivial",
          ""]
    knest, kafter = dn.index("theorem nested : True := trivial") + 1, dn.index("theorem after_nested : True := trivial") + 1
    rm = [f"-- a remark off the keyword line: `foo` (`A.lean:{kfoo - 1}`, the docstring's last line)",       # 1
         f"-- a semicolon opens a remark too: `baz` (`A.lean:{kbaz}`; the lemma)",                           # 2
         f"-- no backticks in the parenthesis: `foo` (A.lean:{kfoo}, body from :{kfoo + 1})",                # 3
         f"-- the remark runs to the next line: `N.qux` (`A.lean:{kqux + 1}`,",                              # 4
         "--   the line after the definition) and is read at the name's line",                              # 5
         f"-- a list is not a remark: `foo` (`A.lean:{kfoo}`, `:{kbaz}`)",                                   # 6
         f"-- nor is a list without backticks: `foo` (A.lean:{kfoo}, :{kbaz})",                              # 7
         f"-- nor a list whose second member is on the next line: `foo` (`A.lean:{kfoo}`,",                  # 8
         f"--   `:{kbaz}`)",                                                                                 # 9
         f"-- a second number right after the comma: `foo` (`A.lean:{kfoo},{kbaz}`)",                        # 10
         "-- wrapped between the name and the parenthesis, with a remark: `baz`",                            # 11
         f"-- (`A.lean:{kbaz - 1}`, its attribute line)",                                                    # 12
         f"-- a dash is not a remark: `foo` (`A.lean:{kfoo}` — the first result)",                           # 13
         f"-- two spaces before a second number: `foo` (`A.lean:{kfoo}`,  :{kbaz})",                         # 14
         f"-- the paragraph ends on the comma: `baz` (`A.lean:{kbaz}`,",                                     # 15
         ""]
    ex = [f"-- at the pinned offset: `foo` (`A.lean:{kfoo + 1}`)",                                            # 1
         f"-- at another offset: `foo` (`A.lean:{kfoo + 2}`)",                                               # 2
         f"-- a declaration-shaped line inside a nested comment: `nested` (`D.lean:{knest}`)",               # 3
         f"-- the declaration after it: `after_nested` (`D.lean:{kafter}`)",                                 # 4
         "-- the cited file does not declare it, another file does: `c_only` (`A.lean:1`)",                 # 5
         "-- no file declares it: `hbinder` (`A.lean:3`)",                                                  # 6
         ""]
    with tempfile.TemporaryDirectory() as d2:
        for rel, body in (("Salt/A.lean", a), ("Salt/R.lean", rm), ("Salt/E.lean", ex), ("Salt/D.lean", dn),
                          ("Salt/C.lean", ["theorem c_only : True := trivial"])):
            os.makedirs(os.path.dirname(os.path.join(d2, rel)), exist_ok=True)
            with open(os.path.join(d2, rel), "w", encoding="utf-8") as fh:
                fh.write("\n".join(body))
        cites2 = scan(d2)
        by2 = {(x[0], x[1], x[3]): x for x in cites2}
        st2 = lambda f, ln, name: by2.get((f, ln, name), [None] * 9)[5]
        offs2 = lambda f, ln, name: by2.get((f, ln, name), [None] * 9)[7]
        R, E = "Salt/R.lean", "Salt/E.lean"
        check("a cite with a remark after the number is read: off its keyword line it is at its offset",
              st2(R, 1, "foo") == "OFFSET" and offs2(R, 1, "foo") == (-1,))
        check("a semicolon opens a remark too", st2(R, 2, "baz") == "ON")
        check("a remark cite without backticks in the parenthesis is read, and its remark may hold a line number",
              st2(R, 3, "foo") == "ON")
        check("a remark that runs to the next line is read, at the name's line", offs2(R, 4, "N.qux") == (1,))
        check("a cite whose comma ends its paragraph is read", st2(R, 15, "baz") == "ON")
        check("a cite wrapped between the name and the parenthesis is read with its remark, at the name's line",
              offs2(R, 11, "baz") == (-1,))
        check("a second line number after the comma (on the line or the next, with backticks or none, after one "
              "space, two or none) and a dash are not remarks: none is read as a cite",
              not any(x[0] == R and x[1] in (6, 7, 8, 9, 10, 13, 14) for x in cites2))
        check("each of those six is counted as not read, a path without backticks included, and no cite that is "
              "read is", [x[1] for x in unread(d2) if x[0] == R] == [6, 7, 8, 10, 13, 14] and len(unread(d2)) == 6)
        check("block comments nest: a declaration-shaped line after an inner comment closes is still inside the "
              "outer one, and the declaration after the outer one closes is read",
              st2(E, 3, "nested") == "NOT-DECLARED" and st2(E, 4, "after_nested") == "ON")
        hdr = "\t".join(HEADER) + "\n"
        row2 = lambda citing, name, off, cls: "\t".join([citing, "Salt/A.lean", name, str(off), cls, "self-test"]) + "\n"
        p2 = (hdr + row2(R, "foo", -1, "author") + row2(R, "N.qux", "+1", "hand") + row2(R, "baz", -1, "owed")
              + row2(E, "foo", "+1", "author") + row2(E, "foo", "*", "off-name"))
        rc, sink = gate(d2, p2)
        check("an exact row is spent before a `*` row: a cite at the pinned offset and one elsewhere are both "
              "covered, and no row is left", rc == 0 and "PINNED 5 · OFF 0" in sink[-2] and "unused 0" in sink[-2]
              and not any(x.startswith("UNUSED") for x in sink))
        check("the remark cites that are read leave the not-read count at six",
              len(sink) >= 3 and sink[-3].startswith("not read: 6 "))
        check("a name the cited file does not declare while another file here does is counted beside NOT-DECLARED, "
              "and printed only on request", "NOT-DECLARED 3, 1 of them declared in another file here" in sink[-2]
              and not any(x.startswith("ELSEWHERE") for x in sink))
        rc, sink = gate(d2, hdr)
        check("without pins every remark cite off its keyword line is OFF",
              rc == 1 and sorted(x.split()[1] for x in sink if x.startswith("OFF ")) ==
              sorted([f"{E}:1", f"{E}:2", f"{R}:1", f"{R}:11", f"{R}:4"]))
        _rc, sink = gate(d2, p2, verbose=True)
        ew = [x for x in sink if x.startswith("ELSEWHERE")]
        check("--verbose prints that cite with the file and line that declare the name, and no cite of a name "
              "that no file declares", len(ew) == 1 and f"{E}:5 " in ew[0] and "Salt/C.lean:1" in ew[0])
        # a third tree: one name per declaration keyword, each declared in a file of its own (the pattern is a
        # filter on whole files: beside a declaration under another keyword, a missing keyword would not show)
        kws = KEYWORD[3:-1].split("|")
        with tempfile.TemporaryDirectory() as d3:
            for rel, body in (("Salt/A.lean", ["theorem a_one : True := trivial"]),
                              ("Salt/Q.lean", [f"-- `k_{k}` (`A.lean:1`)" for k in kws]),
                              *[(f"Salt/K_{k}.lean", [f"{k} k_{k} : True := trivial"]) for k in kws]):
                os.makedirs(os.path.dirname(os.path.join(d3, rel)), exist_ok=True)
                with open(os.path.join(d3, rel), "w", encoding="utf-8") as fh:
                    fh.write("\n".join(body))
            t3 = Tree(d3)
            ew3 = elsewhere(t3, scan(d3, tree=t3))
            check(f"a name declared in another file is found under each of the {len(kws)} declaration keywords, in a "
                  "file that holds no other declaration (`lemma`, `abbrev`, `instance` and the rest, not only "
                  "`theorem` and `def`)",
                  len(kws) == 10 and sorted((r[1], r[3], w) for r, w in ew3)
                  == [(i + 1, f"k_{k}", [(f"Salt/K_{k}.lean", [1])]) for i, k in enumerate(kws)])
        # the files that are read: every one under the root, or the candidates a caller hands in (main: git's)
        files_line = lambda sink: [x for x in sink if x.startswith("files: ")]
        every = {os.path.relpath(os.path.join(dd, f), d2).replace(os.sep, "/")
                 for dd, _ds, fs in os.walk(d2) for f in fs}
        rc, sink = gate(d2, p2)
        check("the files that were read are printed on every run, above the not-read line: with no candidate list, "
              "every .lean file under the root, and the line says git was not asked",
              rc == 0 and len(sink) >= 4 and sink[-4].startswith(f"files: {len(every)} ")
              and "every one under the root" in sink[-4] and len(files_line(sink)) == 1)
        with open(os.path.join(d2, "ScratchZ.lean"), "w", encoding="utf-8") as fh:
            fh.write(f"-- a scratch file: `foo` (`A.lean:{kfoo + 5}`)\n")
        rc, sink = gate(d2, p2)
        check("with no candidate list a scratch file under the root is read: its OFF cite fails",
              rc == 1 and [x.split()[1] for x in sink if x.startswith("OFF ")] == ["ScratchZ.lean:1"])
        rc, sink = gate(d2, p2, only=every)
        check("with a candidate list a file outside it is not read (its cite is not OFF, the cites are the "
              "tree's) and it is counted in the files line, which names it only on request",
              rc == 0 and "PINNED 5 · OFF 0" in sink[-2] and sink[-3].startswith("not read: 6 ")
              and len(sink) >= 4 and sink[-4].startswith(f"files: {len(every)} ")
              and "git tracks or could add" in sink[-4] and "; 1 more " in sink[-4] and "ScratchZ" not in sink[-4])
        _rc, sink = gate(d2, p2, only=every, verbose=True)
        check("--verbose names the files that are not read", [("ScratchZ.lean" in x) for x in files_line(sink)] == [True])
        rc, sink = gate(d2, p2, only=every | {"Salt/Ghost.lean", "ScratchZ.lean"})
        check("a candidate the walk does not find is not invented, and a candidate file is read",
              rc == 1 and [x.split()[1] for x in sink if x.startswith("OFF ")] == ["ScratchZ.lean:1"]
              and [("; 0 more " in x) for x in files_line(sink)] == [True])
        rc, sink = gate(d2, p2, only=set())
        check("an EMPTY candidate list is a list: no file is read and every .lean file is counted as not read",
              rc == 0 and " 0 cites read" in sink[-2] and len(sink) >= 4
              and sink[-4].startswith("files: 0 ") and f"; {len(every) + 1} more " in sink[-4])
    # a third tree: the lines a cite stands on, and what `stood at the base` asks of each (the code reader's WR and
    # DUP, and a head line with white space around it). The base's reader is taken to read no cite here.
    sp = ["-- a wrapped cite off its line, with no remark: `foo`",                                   # 1
          f"-- (`A.lean:{kfoo + 1}`)",                                                               # 2
          f"-- a member whose file cite is on the line above it: see A.lean:{kfoo},",                # 3
          f"-- and `baz` (`:{kbaz + 1}`) there",                                                     # 4
          f"-- the same line twice: `foo` (`A.lean:{kfoo + 2}`)",                                    # 5
          f"-- the same line twice: `foo` (`A.lean:{kfoo + 2}`)",                                    # 6
          f"-- two cites on one line: `foo` (`A.lean:{kfoo + 3}`) and `baz` (`A.lean:{kbaz + 2}`)",  # 7
          f"   -- white space around the line: `baz` (`A.lean:{kbaz + 3}`)  ",                       # 8
          "-- wrapped, with a remark: `N.qux`",                                                      # 9
          f"-- (`A.lean:{kqux + 1}`, the line after it)",                                            # 10
          f"-- on one line, its remark runs on: `foo` (`A.lean:{kfoo + 4}`, a remark that goes",     # 11
          "--   on to this line, which holds no part of the cite)",                                  # 12
          "-- one name line, twice: `baz`",                                                          # 13
          f"-- (`A.lean:{kbaz + 4}`, the first of the two)",                                         # 14
          "-- one name line, twice: `baz`",                                                          # 15
          f"-- (`A.lean:{kbaz + 5}`, the second)",                                                   # 16
          ""]
    with tempfile.TemporaryDirectory() as d3:
        for rel, body in (("Salt/A.lean", a), ("Salt/S.lean", sp)):
            os.makedirs(os.path.dirname(os.path.join(d3, rel)), exist_ok=True)
            with open(os.path.join(d3, rel), "w", encoding="utf-8") as fh:
                fh.write("\n".join(body))
        S = "Salt/S.lean"
        c3 = [x for x in scan(d3) if x[5] == "OFFSET"]
        hdr = "\t".join(HEADER) + "\n"
        row3 = lambda x: "\t".join([S, "Salt/A.lean", last(x[3]), f"{x[7][0]:+d}", "owed", "self-test"]) + "\n"
        p3 = hdr + "".join(map(row3, c3))
        n3, text = len(c3), lambda k: sp[k - 1].strip()
        check("the third tree: its cites off their keyword lines are at the lines the fixture gives them",
              sorted((x[1], x[2], last(x[3])) for x in c3) == [(1, "NAMED", "foo"), (4, "BARE", "baz"), (5, "NAMED", "foo"),
                                                              (6, "NAMED", "foo"), (7, "NAMED", "baz"), (7, "NAMED", "foo"),
                                                              (8, "NAMED", "baz"), (9, "NAMED", "qux"), (11, "NAMED", "foo"),
                                                              (13, "NAMED", "baz"), (15, "NAMED", "baz")])

        def stood3(counts, asked=None, pins=None):
            """The gate on the third tree, its rows added against a header-only base whose reader reads no cite;
            COUNTS: line text -> how many lines of the base's copy have it (1 where not given). Returns the rc, the
            RATCHET lines and where the OFF lines are."""
            def had(citing, t):
                if asked is not None:
                    asked.append((citing, t))
                return counts.get(t, 1)
            rc, sink = gate(d3, p3 if pins is None else pins, base_text=hdr, base_read=(set(), None, had))
            return rc, [x for x in sink if x.startswith("RATCHET")], [x.split()[1] for x in sink if x.startswith("OFF ")]

        base3 = {text(5): 2, text(13): 2}       # the two line texts this tree has twice
        asked3 = []
        rc, rt, _off = stood3(base3, asked3)
        check("the control of the third tree: every line stood (the repeated ones twice): every row is waived",
              rc == 0 and [x.startswith("RATCHET not applied") and f"the {n3} more" in x for x in rt] == [True])
        check("the base is asked every line a cite stands on, each stripped, and no other: the name's line AND "
              "the line that holds the number of a wrapped cite, a member's line AND its file cite's, a line with "
              "white space around it without it; NOT the line a one-line cite's remark runs on to",
              {t for _c, t in asked3} == {text(k) for k in (1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16)}
              and all(c == S for c, _t in asked3))
        for what, k in (("a wrapped cite whose NUMBER line did not stand at the base (the name's line did)", 2),
                        ("a wrapped cite with a remark whose number line did not stand", 10),
                        ("a wrapped cite whose NAME line did not stand (the number's did)", 1),
                        ("a member whose FILE CITE's line did not stand (its own did)", 3)):
            rc, rt, _off = stood3({**base3, text(k): 0})
            check(f"{what} is a cite reworded in this change: its row is not waived, {n3 - 1} of the {n3}",
                  rc == 1 and [f"{n3 - 1} of the {n3} more" in x for x in rt] == [True])
        rc, rt, _off = stood3({**base3, text(12): 0})
        check("a one-line cite whose remark runs on to a line that did not stand at the base stood all the same "
              "(that line holds no part of the cite): every row is waived",
              rc == 0 and [x.startswith("RATCHET not applied") for x in rt] == [True])
        rc, rt, _off = stood3({**base3, text(5): 1})
        check("a line text the base has ONCE and this tree twice stands once: the copy's row is not waived, "
              f"{n3 - 1} of the {n3}", rc == 1 and [f"{n3 - 1} of the {n3} more" in x for x in rt] == [True])
        rc, rt, _off = stood3({**base3, text(7): 0})
        check("two cites on ONE line stand or fall with that one line: it stood once and both are waived (the "
              f"control above); it did not, and neither is, {n3 - 2} of the {n3}",
              rc == 1 and [f"{n3 - 2} of the {n3} more" in x for x in rt] == [True])
        rc, rt, _off = stood3({**base3, text(8): 0})
        check("a line with white space around it is asked without it, and is refused when the base has no such "
              f"line: {n3 - 1} of the {n3}", rc == 1 and [f"{n3 - 1} of the {n3} more" in x for x in rt] == [True])
        rc, rt, _off = stood3({**base3, text(13): 1})
        check("two wrapped cites share a name line the base has ONCE, and each number line stood: one cite stood, "
              f"not both (a standing number line does not carry a copied name line): {n3 - 1} of the {n3}",
              rc == 1 and [f"{n3 - 1} of the {n3} more" in x for x in rt] == [True])
        second = [x for x in c3 if x[1] == 15]
        rc, rt, off3 = stood3({**base3, text(13): 1}, pins=hdr + "".join(row3(x) for x in c3 if x[1] != 15))
        check("of those two it is the FIRST that stood: with a row for the first and none for the second, the "
              "first's row is waived (and the second is OFF, having no row)",
              len(second) == 1 and rc == 1 and off3 == [f"{S}:15"]
              and [x.startswith("RATCHET not applied") and f"the {n3 - 1} more" in x for x in rt] == [True])
    # a fourth tree: the name INSIDE the parenthesis, (`Name`, `File.lean:N`)
    ip = [f"-- in the parenthesis, on its keyword line: (`foo`, `A.lean:{kfoo}`)",                              # 1
          f"-- off it: (`foo`, `A.lean:{kfoo + 1}`), and no backticks on the file: (`baz`, A.lean:{kbaz + 1})",  # 2
          f"-- with a remark: (`baz`, `A.lean:{kbaz}`, the lemma) and (`N.qux`, `A.lean:{kqux + 2}`; later)",    # 3
          "-- across the join, the file on the next line: (`foo`,",                                            # 4
          f"--   `A.lean:{kfoo + 2}`) is read at the name's line",                                              # 5
          f"-- a range: (`foo`, `A.lean:{kfoo}–{kfoo + 2}`) and with a hyphen (`foo`, `A.lean:{kfoo}-{kfoo + 2}`)",   # 6
          f"-- a list: (`foo`, `A.lean:{kfoo}`, `:{kbaz}`) and with no backticks (`foo`, A.lean:{kfoo}, {kbaz})",     # 7
          f"-- a second file inside: (`foo`, `A.lean:{kfoo + 1}`, see `A.lean:{kbaz}`)",                        # 8
          f"-- a dash is not a remark: (`foo`, `A.lean:{kfoo + 1}` — the first result)",                        # 9
          f"-- a name that is not first: (see `foo`, `A.lean:{kfoo + 1}`)",                                     # 10
          f"-- white space inside the parenthesis: ( `baz` , `A.lean:{kbaz + 2}` )",                            # 11
          f"-- two names and one file: (`foo`, `baz`, `A.lean:{kfoo + 1}`)",                                    # 12
          f"-- the remark runs on: (`baz`, `A.lean:{kbaz + 3}`, a remark that goes",                            # 13
          "--   on to this line)",                                                                             # 14
          f"-- the comma ends the line: (`foo`, `A.lean:{kfoo + 3}`,",                                          # 15
          "--   and the remark is all here)",                                                                  # 16
          f"-- a second number on the next line is a list: (`foo`, `A.lean:{kfoo + 1}`,",                       # 17
          f"--   `:{kbaz}`)",                                                                                   # 18
          f"-- a name before the parenthesis too: `baz` (`foo`, `A.lean:{kfoo + 4}`)",                          # 19
          f"-- the parenthesis closes on the next line: (`baz`, `A.lean:{kbaz + 4}`",                           # 20
          "--   )",                                                                                             # 21
          ""]
    with tempfile.TemporaryDirectory() as d4:
        for rel, body in (("Salt/A.lean", a), ("Salt/P.lean", ip)):
            os.makedirs(os.path.dirname(os.path.join(d4, rel)), exist_ok=True)
            with open(os.path.join(d4, rel), "w", encoding="utf-8") as fh:
                fh.write("\n".join(body))
        P = "Salt/P.lean"
        tree4 = Tree(d4)
        c4 = [x for x in scan(d4, tree=tree4) if x[0] == P]
        got4 = sorted((x[1], last(x[3]), x[5], x[7]) for x in c4)
        check("the name inside the parenthesis, (`Name`, `File.lean:N`), is read: on its keyword line it is ON, off "
              "it at its offset, with backticks on the file or none, with white space inside the parenthesis, with a "
              "remark after a `,` or a `;` that may run on, and with the file on the next line (read at the name's)",
              got4 == sorted([(1, "foo", "ON", ()), (2, "foo", "OFFSET", (1,)), (2, "baz", "OFFSET", (1,)),
                              (3, "baz", "ON", ()), (3, "qux", "OFFSET", (2,)), (4, "foo", "OFFSET", (2,)),
                              (11, "baz", "OFFSET", (2,)), (13, "baz", "OFFSET", (3,)), (15, "foo", "OFFSET", (3,)),
                              (19, "foo", "OFFSET", (4,)), (20, "baz", "OFFSET", (4,))]))
        check("a range, a list (on the line or the next), a second file inside the parenthesis, a dash after the "
              "number, a name that is not first and two names before one file are not read as cites",
              not any(x[1] in (6, 7, 8, 9, 10, 12, 17, 18) for x in c4))
        check("the cites of that form that are on one line and not read are counted as not read, each at its line "
              "(the two of a line twice); a cite that is read is not counted",
              [r[1] for r in unread(d4) if r[0] == P] == [6, 6, 7, 7, 8, 9, 17])
        check("a cite of that form stands on the name's line, and on the next one too when its file is there",
              {(x[1], last(x[3])): sorted(tree4.spans[x]) for x in c4 if x[1] in (2, 4, 13, 15, 20)}
              == {(2, "foo"): [2], (2, "baz"): [2], (4, "foo"): [4, 5], (13, "baz"): [13], (15, "foo"): [15],
                  (20, "baz"): [20]})
        hdr = "\t".join(HEADER) + "\n"
        p4 = hdr + "".join("\t".join([P, "Salt/A.lean", last(x[3]), f"{x[7][0]:+d}", "owed", "self-test"]) + "\n"
                           for x in c4 if x[5] == "OFFSET")
        rc, sink = gate(d4, p4)
        check("each cite of that form off its keyword line takes one pins row, as any cite does: every one pinned "
              "is rc 0; with no pins each is an OFF line",
              rc == 0 and f"PINNED {sum(1 for x in c4 if x[5] == 'OFFSET')} · OFF 0" in sink[-2]
              and sorted(x.split()[1] for x in gate(d4, hdr)[1] if x.startswith("OFF "))
              == sorted(f"{P}:{x[1]}" for x in c4 if x[5] == "OFFSET"))
    # a fifth tree: a Lean modifier or declaration word first inside the parenthesis, and the second-file window
    words = sorted(MODIFIER)
    mp = [f"-- a modifier inside is a remark on the name before it: `baz` (`private`, `A.lean:{kbaz}`)",         # 1
          "-- the same across the join: `N.qux` (`private`,",                                                 # 2
          f"--   `A.lean:{kqux + 1}`)",                                                                         # 3
          f"-- a modifier with no name before the parenthesis is no cite: (`private`, `A.lean:{kfoo}`)",        # 4
          f"-- nor with text between the name and the parenthesis: `foo` is (`theorem`, `A.lean:{kfoo}`)",      # 5
          f"-- a name inside stays the cite's name, whatever stands before: `baz` (`foo.mono`, `A.lean:{kfoo}`)",    # 6
          f"-- a second file past an inner parenthesis is not seen: (`foo`, `A.lean:{kfoo}`, as (i) in `A.lean:{kbaz}`)",  # 7
          f"-- nor one that a remark reaches two lines down: (`foo`, `A.lean:{kfoo}`, a remark",                # 8
          "--   that goes on",                                                                                 # 9
          f"--   to `A.lean:{kbaz}`)",                                                                          # 10
          ] + [f"-- `foo` (`{w}`, `A.lean:{kfoo}`)" for w in words] + [""]                                      # 11 ...
    with tempfile.TemporaryDirectory() as d5:
        for rel, body in (("Salt/A.lean", a), ("Salt/M.lean", mp)):
            os.makedirs(os.path.dirname(os.path.join(d5, rel)), exist_ok=True)
            with open(os.path.join(d5, rel), "w", encoding="utf-8") as fh:
                fh.write("\n".join(body))
        Mf = "Salt/M.lean"
        tree5 = Tree(d5)
        c5 = [x for x in scan(d5, tree=tree5) if x[0] == Mf]
        got5 = sorted((x[1], x[3], x[5], x[7]) for x in c5)
        check("a Lean modifier or declaration word first inside the parenthesis is a remark on the name that stands "
              "directly before it: that name is the cite's (on its keyword line ON, across the join read at the "
              "name's line at its offset)",
              [g for g in got5 if g[0] <= 3] == [(1, "baz", "ON", ()), (2, "N.qux", "OFFSET", (1,))]
              and sorted(tree5.spans[x] for x in c5 if x[1] == 2) == [{2, 3}])
        check("with no name directly before the parenthesis such a word is no cite: it is not read, and on one line "
              "it is counted as not read",
              [g for g in got5 if g[0] in (4, 5)] == [] and [r[1] for r in unread(d5) if r[0] == Mf] == [4, 5])
        check("a name inside the parenthesis stays the cite's name whatever stands before it (the word list does not "
              "take names)", [g for g in got5 if g[0] == 6] == [(6, "foo.mono", "NOT-DECLARED", ())])
        check("every word of the list, one line each, is read as a remark on `foo`: no word of it is taken as a name",
              len(words) >= 12 and [g for g in got5 if g[0] >= 11]
              == [(11 + k, "foo", "ON", ()) for k in range(len(words))])
        check("the second-file filter looks only as far as the next parenthesis of either kind, on the cite's line "
              "and the next one: a second file past an inner parenthesis, or two lines down, does not stop the cite "
              "being read (LIMITS says so)",
              [g for g in got5 if g[0] in (7, 8)] == [(7, "foo", "ON", ()), (8, "foo", "ON", ())]
              and "up to the next parenthesis" in LIMITS)
    # a tree for the SELF form: `name` (:N) in a file that declares `name` itself (row 695)
    sf = ["theorem alpha : True := trivial",                                     # 1
          "theorem T.head : True := trivial",                                    # 2
          "theorem S.head : True := trivial",                                    # 3
          "theorem κ_floor' : True := trivial",                                  # 4
          "/-- `alpha` (:1) the plain shape on the keyword line",                 # 5
          "`alpha` (`:1`) the number in its own backticks",                      # 6
          "`alpha (:1)` the parenthesis inside the backticks",                   # 7
          "`alpha` (:4) three lines below it",                                   # 8
          "`alpha` (`:3`) two lines below it",                                   # 9
          "`alpha (:2)` one line below it",                                      # 10
          "a wrapped cite, the name ends its line: `alpha`",                     # 11
          "(:1), `T.head` (:2) whole, and one whose number is off: `alpha`",      # 12
          "(:5) here. -/",                                                       # 13
          "-- after a line-comment leader: `alpha`",                             # 14
          "-- (:6) it is read too",                                              # 15
          "-- `S.head` (:3) is the name as written, `S.head` (:2) is not",       # 16
          "-- `Z.head` (:2) is written nowhere: by its last component it is on",  # 17
          "-- `κ_floor'` (:4) a name in any letters, `κ_floor'` (:3) off",       # 18
          "-- `nowhere` (:1) a name this file does not declare",                 # 19
          "-- `alpha` (:1-3) a range, `alpha` (:4, :5) a list",                  # 20
          "",                                                                    # 21
          "-- `K.lean:1` then `alpha` (:2): K does not declare it, this file does",       # 22
          "",                                                                    # 23
          "-- `K.lean:1` then `k1` (:1) and `both` (:1): K declares them",       # 24
          "",                                                                    # 25
          "-- `Mathlib/Foo.lean:7` then `alpha` (:3): a line of a file that is not here",  # 26
          "",                                                                    # 27
          "theorem both : True := trivial",                                      # 28
          "-- `both` (:28) with no file cite above it, `L.alpha` (:1) by its stem", # 29
          ""]
    with tempfile.TemporaryDirectory() as ds:
        for rel, body in (("Salt/L.lean", sf), ("Salt/K.lean", ["theorem both : True := trivial", "theorem k1 : True := trivial", ""])):
            os.makedirs(os.path.dirname(os.path.join(ds, rel)), exist_ok=True)
            with open(os.path.join(ds, rel), "w", encoding="utf-8") as fh:
                fh.write("\n".join(body))
        treeS = Tree(ds)
        cs = [x for x in scan(ds, tree=treeS) if x[0] == "Salt/L.lean"]
        gs = sorted((x[1], x[2], x[3], x[5], x[7]) for x in cs)
        at = lambda *lns: [g for g in gs if g[0] in lns]
        check("SELF: the three shapes on the keyword line of the citing file's own declaration are ON, each read once",
              at(5, 6, 7) == [(k, "SELF", "alpha", "ON", ()) for k in (5, 6, 7)])
        check("SELF: each shape off the keyword line is an OFFSET by its own offset",
              at(8, 9, 10) == [(8, "SELF", "alpha", "OFFSET", (3,)), (9, "SELF", "alpha", "OFFSET", (2,)),
                               (10, "SELF", "alpha", "OFFSET", (1,))])
        check("SELF: a wrapped cite is read at the name's line, off its keyword line too, inside a docstring and after a "
              "`--` leader, and it stands on both lines; a whole cite on the second line is read once, at its own",
              at(11, 12, 13, 14, 15) == [(11, "SELF", "alpha", "ON", ()), (12, "SELF", "T.head", "ON", ()),
                                         (12, "SELF", "alpha", "OFFSET", (4,)),
                                         (14, "SELF", "alpha", "OFFSET", (5,))]
              and [sorted(treeS.spans[x]) for x in cs if x[1] == 12 and x[4] == 5] == [[12, 13]])
        check("SELF: of two declarations with one last component the one written as the cite writes it is meant",
              at(16) == [(16, "SELF", "S.head", "OFFSET", (-1,)), (16, "SELF", "S.head", "ON", ())])
        check("SELF: a qualified name no line writes is compared by its last component, as in the other forms",
              at(17) == [(17, "SELF", "Z.head", "ON", ())])
        check("SELF: a name in letters outside NAME is read, since the file must declare it",
              at(18) == [(18, "SELF", "κ_floor'", "OFFSET", (-1,)), (18, "SELF", "κ_floor'", "ON", ())])
        check("SELF: a name the citing file does not declare, a range and a list are not read (LIMITS says so)",
              at(19, 20) == [] and "a SELF cite whose number is a range or a list" in LIMITS)
        check("SELF: in a file cite's member region a name that file does not declare and the citing file does is the "
              "citing file's, read once, as SELF",
              at(22) == [(22, "SELF", "alpha", "OFFSET", (1,))])
        check("SELF: ... but after a cite of a file that is NOT HERE it stays that cite's member, FOREIGN and not judged",
              at(26) == [(26, "BARE", "alpha", "FOREIGN", ())])
        check("SELF: a member the cited file declares stays that file's, read once, as BARE, though the citing file "
              "declares the name too (LIMITS says so)",
              at(24) == [(24, "BARE", "both", "ON", ()), (24, "BARE", "k1", "OFFSET", (-1,))]
              and "is read against that file" in LIMITS)
        check("SELF: with no file cite above it that name is the citing file's; a name by the file's own stem stays LEAF",
              at(29) == [(29, "LEAF", "L.alpha", "ON", ()), (29, "SELF", "both", "ON", ())])
        offS = [x for x in cs if x[5] == "OFFSET"]
        rowS = lambda x: "\t".join([x[0], x[6], last(x[3]), f"{x[7][0]:+d}", "hand", "self-test"]) + "\n"
        hdS = "\t".join(HEADER) + "\n"
        full, bare_ = gate(ds, hdS + "".join(map(rowS, offS))), gate(ds, hdS)
        check("SELF: an off cite of the form is an OFF line and rc 1, and takes one pins row like any cite",
              full[0] == 0 and bare_[0] == 1
              and [x for x in bare_[1] if x.startswith("OFF ") and "SELF `S.head` (Salt/L.lean:2)" in x] != []
              and sum(x.startswith("OFF ") for x in bare_[1]) == len(offS) == 9)
    # a tree for the AWAY form: `name` (:N) of a declaration that one OTHER file here has (row 701)
    aw = ["/-- `far` (:3) the plain shape, on the keyword line of another file's declaration",  # 1
          "`far` (`:3`) the number in its own backticks, `far (:3)` inside them",   # 2
          "`far` (:5) two lines below it",                                          # 3
          "a wrapped cite, the name ends its line: `F.far`",                        # 4
          "(:2) one line above it. -/",                                             # 5
          "theorem here : True := trivial",                                         # 6
          "-- `here` (:6) this file's own, SELF; `twice` (:1) two files declare it",  # 7
          "-- `M.tail` (:4) by its last part only: F writes `T.tail`, not the same name",  # 8
          "-- `tail` (:4) and `Salt.Sp.T.tail` (:4) agree with `T.tail`, `T.tail` (:1) is off, `toe` (:7) is `T.toe`",  # 9
          "-- `nowhere` (:1) a binder; `Finset.far` (:1) Mathlib's: Finset is no part of F",  # 10
          "-- `far` (:3-9) a range, `far` (:3, :4) a list",                         # 11
          "",                                                                       # 12
          "-- `G.lean:1` then `far` (:9): G does not declare it, F alone does",     # 13
          "",                                                                       # 14
          "-- `G.lean:1` then `twice` (:9): G declares it, so it is G's",           # 15
          "",                                                                       # 16
          "-- `Mathlib/Foo.lean:7` then `far` (:9): a line of a file that is not here",  # 17
          "",                                                                       # 18
          "-- `G.lean:1` then `far` (:9, :12): a list stays that cite's member",    # 19
          "",                                                                       # 20
          "-- `F.far` (:3) by its stem is LEAF; `prose` (:2) is a word in a comment of F",  # 21
          "",                                                                       # 22
          "-- `G.lean:1` then `far` (:8) alone, and `far` / `twice` (`:8` / `:1`) in a pair",  # 23
          "",                                                                       # 24
          "theorem U.tail : True := trivial",                                       # 25
          "-- `T.tail` (:4) is F's, `U.tail` (:25) and `tail` (:25) are this file's, `W.tail` (:25) nobody's",  # 26
          ""]
    with tempfile.TemporaryDirectory() as da:
        for rel, body in (("Salt/L.lean", aw),
                          ("Salt/F.lean", ["/-- a comment of F:", "theorem prose the word in it -/",
                                           "private theorem far : True := trivial", "theorem T.tail : True := trivial",
                                           "theorem twice : True := trivial", "namespace Sp", "theorem T.toe : True := trivial", ""]),
                          ("Salt/G.lean", ["theorem twice : True := trivial", ""])):
            os.makedirs(os.path.dirname(os.path.join(da, rel)), exist_ok=True)
            with open(os.path.join(da, rel), "w", encoding="utf-8") as fh:
                fh.write("\n".join(body))
        treeA = Tree(da)
        ca = [x for x in scan(da, tree=treeA) if x[0] == "Salt/L.lean"]
        ga = sorted((x[1], x[2], x[3], x[5], x[6], x[7]) for x in ca)
        at, F = lambda *lns: [g for g in ga if g[0] in lns], "Salt/F.lean"
        check("AWAY: the three shapes on the keyword line of the one other file's declaration are ON, each read once",
              at(1, 2) == [(1, "AWAY", "far", "ON", F, ()), (2, "AWAY", "far", "ON", F, ()), (2, "AWAY", "far", "ON", F, ())])
        check("AWAY: off the keyword line it is an OFFSET by its own offset, wrapped too, and it stands on both lines",
              at(3, 4, 5) == [(3, "AWAY", "far", "OFFSET", F, (2,)), (4, "AWAY", "F.far", "OFFSET", F, (-1,))]
              and [sorted(treeA.spans[x]) for x in ca if x[1] == 4] == [[4, 5]])
        check("AWAY: the citing file's own name stays SELF, and a name that two other files declare is AMBIGUOUS, not judged",
              at(7) == [(7, "AWAY", "twice", "AMBIGUOUS", None, ()), (7, "SELF", "here", "ON", "Salt/L.lean", ())])
        check("AWAY: the front of the name may be missing, and what stands before it must be the file's own (its path, a "
              "namespace); the last part alone is not enough",
              at(8, 9) == [(8, "SELF", "M.tail", "OFFSET", "Salt/L.lean", (-21,)), (9, "AWAY", "Salt.Sp.T.tail", "ON", F, ()),
                           (9, "AWAY", "T.tail", "OFFSET", F, (-3,)), (9, "AWAY", "toe", "ON", F, ()),
                           (9, "SELF", "tail", "OFFSET", "Salt/L.lean", (-21,))])
        check("AWAY: a name that no file here declares, one behind another library's qualifier, a word in a comment, a range and a list are not read (LIMITS says so)",
              at(10, 11) == [] and [g for g in ga if g[2] == "prose"] == []
              and "no file here declares" in LIMITS and "AWAY cite whose number is a range or a list" in LIMITS)
        check("AWAY: in a file cite's member region a name that file does not declare and one other file does is that "
              "other file's, read once, as AWAY; a member the file declares stays its own",
              at(13, 15) == [(13, "AWAY", "far", "OFFSET", F, (6,)), (15, "BARE", "twice", "OFFSET", "Salt/G.lean", (8,))])
        check("AWAY: ... but after a cite of a file that is NOT HERE it stays FOREIGN, and a list stays that cite's member: "
              "neither is judged",
              at(17, 19) == [(17, "BARE", "far", "FOREIGN", None, ()), (19, "BARE", "far", "NOT-DECLARED", "Salt/G.lean", ())])
        check("AWAY: a name by its file's stem stays LEAF, read once",
              at(21) == [(21, "LEAF", "F.far", "ON", F, ())])
        check("AWAY: a member read as NOT-DECLARED in a pair does not hide the same name and number standing alone",
              at(23) == [(23, "AWAY", "far", "OFFSET", F, (5,)), (23, "BARE", "far", "NOT-DECLARED", "Salt/G.lean", ()),
                         (23, "BARE", "twice", "ON", "Salt/G.lean", ())])
        check("AWAY: where the citing file declares only another name with that last part, the whole name decides; when "
              "nobody declares the whole name the citing file's stays the reading",
              at(26) == [(26, "AWAY", "T.tail", "ON", F, ()), (26, "SELF", "U.tail", "ON", "Salt/L.lean", ()),
                         (26, "SELF", "W.tail", "ON", "Salt/L.lean", ()), (26, "SELF", "tail", "ON", "Salt/L.lean", ())])
        rowA = lambda x: "\t".join([x[0], x[6], last(x[3]), f"{x[7][0]:+d}", "hand", "self-test"]) + "\n"
        hdA, offA = "\t".join(HEADER) + "\n", [x for x in ca if x[5] == "OFFSET"]
        full, bare_ = gate(da, hdA + "".join(map(rowA, offA))), gate(da, hdA)
        check("AWAY: an off cite of the form is an OFF line that names the other file and rc 1, and takes one pins row",
              full[0] == 0 and bare_[0] == 1 and len(offA) == 8
              and [x for x in bare_[1] if x.startswith("OFF ") and "AWAY `F.far` (Salt/F.lean:2)" in x] != []
              and sum(x.startswith("OFF ") for x in bare_[1]) == 8)
        # --mend on the same tree: eight OFF cites, seven SELF or AWAY (two of them on line 9, one wrapped) and one BARE
        read_ = lambda rel: open(os.path.join(da, rel), encoding="utf-8", newline="").read().split("\n")
        before, sinkM = {rel: read_(rel) for rel in treeA.files}, []
        # first with one of them pinned: it stays as it is
        bareA = [x for x in offA if x[2] == "BARE"]
        awayA = [x for x in offA if x[1] == 3]
        treeM = Tree(da)
        pinsA = parse_pins(hdA + rowA(awayA[0]))[0]
        _tx, ed, stay = mend(treeM, judge(scan(da), pinsA)[0], pinsA)
        farA = [x for x in offA if last(x[3]) == "far" and x[1] != 3]
        check("mend: a pinned cite is not mended, nor another of that name; a BARE one is left; all are counted, and mend() "
              "itself writes nothing",
              len(bareA) == 1 and len(farA) == 3 and len(ed) == 3 and stay == 4 and "far" not in [last(e[2]) for e in ed]
              and {rel: read_(rel) for rel in treeA.files} == before
              and {rel: treeM.lines(rel) for rel in treeA.files} == before)
        pinB = hdA + rowA(bareA[0])                                   # from here the BARE one has its row
        rcM = run_mend(da, pinB, out=sinkM.append)
        after = {rel: read_(rel) for rel in treeA.files}
        digits = lambda l: re.sub(r"\d+", "#", l)
        check("mend: every OFF cite of the two forms gets its name's keyword line, the wrapped one on its second line and "
              "both of one line; the gate after it is rc 0",
              rcM == 0 and sum(x.startswith("MENDED ") for x in sinkM) == 7
              and [x for x in scan(da) if x[5] == "OFFSET" and x[2] in ("SELF", "AWAY")] == []
              and "Salt/L.lean:5  `F.far` (:2) -> (:3)" in "\n".join(sinkM)
              and "(:3)" in after["Salt/L.lean"][4] and before["Salt/L.lean"][3] == after["Salt/L.lean"][3])
        check("mend: only digits change, and only on the lines it prints",
              all(list(map(digits, before[rel])) == list(map(digits, after[rel])) for rel in before)
              and sorted({f"{rel}:{i + 1}" for rel in before for i, (x, y) in enumerate(zip(before[rel], after[rel])) if x != y})
              == sorted({x.split()[1] for x in sinkM if x.startswith("MENDED ")}))
        sinkN = []
        check("mend: a second run writes nothing", run_mend(da, pinB, out=sinkN.append) == 0
              and sinkN[0].startswith("mended: 0 cite(s)") and {rel: read_(rel) for rel in treeA.files} == after)
        with open(os.path.join(da, "Salt/M.lean"), "w", encoding="utf-8") as fh:
            fh.write("\n".join(["-- `far` (:3) ON, `far` (:1) AWAY, `F.far` (:1) LEAF, `two` (:9) of two keyword lines", "",
                                "-- `far` (`Salt/F.lean:1`) NAMED", "theorem A.two : True := trivial",
                                "theorem B.two : True := trivial", ""]))
        sinkO = []
        rcO = run_mend(da, pinB, out=sinkO.append)
        check("mend: the other forms and a name with two keyword lines stay OFF, are counted, and the rc stays 1",
              rcO == 1 and [x for x in sinkO if x.startswith("MENDED ")] == ["MENDED  Salt/M.lean:1  `far` (:1) -> (:3)"]
              and any("; 3 OFF cite(s) are left" in x for x in sinkO)
              and read_("Salt/M.lean")[:3] == ["-- `far` (:3) ON, `far` (:3) AWAY, `F.far` (:1) LEAF, `two` (:9) of two keyword lines", "",
                                               "-- `far` (`Salt/F.lean:1`) NAMED"])
        rowN = "\t".join(["Salt/N.lean", F, "far", "-2", "hand", "self-test"]) + "\n"
        def pinned_(rel, text, row):
            with open(os.path.join(da, rel), "wb") as fh:
                fh.write(text)
            pp = parse_pins(hdA + row)[0]
            o, p, _u = judge([x for x in scan(da) if x[0] == rel], pp)
            return o, p, pp
        offN, pinnedN, ppN = pinned_("Salt/N.lean", b"-- `far` (:1) and `far` (:1)\n", rowN)
        check("mend: of two equal cites on one line with one pins row, the unpinned one is left: nobody can tell them apart",
              len(offN) == 1 and len(pinnedN) == 1 and mend(Tree(da), offN, ppN) == ({}, [], 1)
              and len(mend(Tree(da), offN)[1]) == 1)
        offN, pinnedN, ppN = pinned_("Salt/N.lean", b"-- `far` (:1)\n-- `far` (:1)\n", rowN)
        check("mend: ... and so on two lines, where the row went to the first",
              len(offN) == 1 and len(pinnedN) == 1 and mend(Tree(da), offN, ppN) == ({}, [], 1))
        # the edit that puts the cite off takes it from under its row: `far` was on line 4 and pinned at (:6), +2; it is on 3 now
        rowP = rowN.replace("\t-2\t", "\t+2\t")
        offN, pinnedN, ppN = pinned_("Salt/N.lean", b"-- `far` (:6)\n", rowP)
        check("mend: a cite whose row covers it no more is left, not taken for a plain drift; an `owed` row holds nothing",
              len(offN) == 1 and pinnedN == [] and mend(Tree(da), offN, ppN) == ({}, [], 1)
              and [e[3:] for e in mend(Tree(da), offN, parse_pins(hdA + rowP.replace("\thand\t", "\towed\t"))[0])[1]] == [(6, 3)])
        sinkP = []
        rcP = run_mend(da, hdA + rowP, only={"Salt/N.lean", "Salt/F.lean"}, out=sinkP.append)
        with open(os.path.join(da, "Salt/N.lean"), "rb") as fh:
            check("mend: ... the command itself leaves it too, says so, and the gate after it is red",
                  fh.read() == b"-- `far` (:6)\n" and rcP == 1 and sinkP[0].startswith("mended: 0 cite(s)")
                  and "; 1 OFF cite(s) are left" in sinkP[0])
        raw_ = (b"-- `far` (:1)\r\n-- end\r\n", b"-- caf\xe9 `far` (:1)\n", b"-- caf\xc3\xa9 `far` (:1)\n")
        got = []
        for text in raw_:
            o, _p, _pp = pinned_("Salt/N.lean", text, "")
            left_, sinkR = mend(Tree(da), o)[2], []
            run_mend(da, hdA, only={"Salt/N.lean", "Salt/F.lean"}, out=sinkR.append)
            with open(os.path.join(da, "Salt/N.lean"), "rb") as fh:
                got.append((len(o), left_, fh.read() == text))
        check("mend: a file with CRLF or a byte that is not UTF-8 is left as it is, byte for byte; plain UTF-8 is mended",
              got == [(1, 1, True), (1, 1, True), (1, 0, False)])
    # a sixth tree: the LEAF form, `Leaf.decl` (:N) in its three shapes (row 594): the file is named by its stem only
    lf = [f"-- `A.foo` (:{kfoo}) the plain shape on its keyword line",                                  # 1
          f"-- `A.foo` (`:{kfoo}`) the number in its own backticks",                                    # 2
          f"-- `A.foo (:{kfoo})` the parenthesis inside the backticks",                                 # 3
          f"-- `A.foo (:{kfoo + 2})` inside the backticks, on a proof line",                            # 4
          f"-- `A.baz` (`:{kbaz - 1}`) the backticked number on the attribute line",                    # 5
          f"-- `A.N.qux` (:{kqux}) a namespaced declaration",                                           # 6
          "-- `A.nope` (:1) a name the leaf does not declare is not this form",                         # 7
          "-- `Zed.foo` (:1) a stem no file has is not this form",                                      # 8
          f"-- `A.foo` (:{kfoo}-{kfoo + 3}) a range is not read",                                       # 9
          f"-- after a file cite `K.lean:1` the member `A.foo` (:{kfoo + 2}) is the leaf's, read once",  # 10
          "",                                                                                           # 11
          f"-- `A.foo`  (:{kfoo}) two spaces",                                                          # 12
          f"-- `A.foo` (:{kfoo}4-{kfoo}9) a range whose number has the keyword line as a prefix",       # 13
          f"-- `A.foo` (`:{kfoo}4–{kfoo}9`) the same with an en-dash, in backticks",                    # 14
          f"-- `A.foo` (`:{kfoo}`, {kqux} lines) a list after a comma",                                 # 15
          f"-- `A.foo` (:{kfoo}; :{kbaz}) a list after a semicolon",                                    # 16
          f"-- `A.foo` (:{kfoo}/{kbaz}) a list after a slash",                                          # 17
          f"-- `A.foo` (:{kfoo} / :{kbaz}) a slash with spaces",                                        # 18
          f"-- `A.foo` (:{kfoo} and :{kbaz}) a list joined by and",                                     # 19
          f"-- `A.foo` (:{kfoo} and {kbaz}) and with a bare second number",                             # 20
          f"-- `A.foo` (:{kfoo}:4) a colon after the number",                                           # 21
          f"-- `A.foo` (:{kfoo}, a remark) a comma remark",                                             # 22
          f"-- `A.foo` (:{kfoo}; a remark) a semicolon remark",                                         # 23
          f"-- `A.foo` (:{kfoo} or {kbaz}) another joining word is a remark",                           # 24
          f"-- `A.foo` (`:{kfoo}`, `:{kbaz}`) a list whose second number is in backticks",              # 25
          f"-- `A.foo` (`:{kfoo}`; `:{kbaz}`) the same after a semicolon",                              # 26
          f"-- `A.foo` (`:{kfoo}` and `:{kbaz}`) the same joined by and",                               # 27
          f"-- `A.foo` (`:{kfoo}`/`:{kbaz}`) the same after a slash",                                   # 28
          f"-- `A.foo` (`:{kfoo}`-`:{kbaz}`) the same after a hyphen",                                  # 29
          f"-- `A.foo` (`:{kfoo}`–`:{kbaz}`) the same after an en-dash",                                # 30
          ""]
    with tempfile.TemporaryDirectory() as d6:
        for rel, body in (("Salt/A.lean", a), ("Salt/K.lean", ["theorem k1 : True := trivial", ""]), ("Salt/L.lean", lf)):
            os.makedirs(os.path.dirname(os.path.join(d6, rel)), exist_ok=True)
            with open(os.path.join(d6, rel), "w", encoding="utf-8") as fh:
                fh.write("\n".join(body))
        Lf = "Salt/L.lean"
        c6 = [x for x in scan(d6) if x[0] == Lf]
        got6 = sorted((x[1], x[2], x[3], x[5], x[6], x[7]) for x in c6)
        A6 = "Salt/A.lean"
        check("LEAF: the three shapes on the keyword line are ON, each read once, against the stem's file",
              [g for g in got6 if g[0] <= 3] == [(k, "LEAF", "A.foo", "ON", A6, ()) for k in (1, 2, 3)])
        check("LEAF: off the keyword line it is an OFFSET by its own offset (inside the backticks; a backticked number "
              "on the attribute line), and a namespaced declaration is read by its last component",
              [g for g in got6 if g[0] in (4, 5, 6)] == [(4, "LEAF", "A.foo", "OFFSET", A6, (2,)),
                                                          (5, "LEAF", "A.baz", "OFFSET", A6, (-1,)),
                                                          (6, "LEAF", "A.N.qux", "ON", A6, ())])
        check("LEAF: a name the leaf does not declare, a stem no file has, a range and two spaces are not this form; the "
              "one with two spaces is AWAY, since one file declares the name",
              [g for g in got6 if g[0] in (7, 8, 9, 12)] == [(12, "AWAY", "A.foo", "ON", A6, ())])
        check("LEAF: a range or a list after the number is not read, by any of its separators (`-`, `–`, `,`, `;`, `/`, "
              "`and`, a `:`), with or without spaces or a backtick around the second number, and never at a shorter "
              "prefix of a number that has the keyword "
              "line as one (`:34-39` is not read at 3)",
              [g for g in got6 if 13 <= g[0] <= 21 or 25 <= g[0] <= 30] == [])
        check("LEAF: a remark after a `,` or a `;`, and another joining word, are read: the cite is judged at its first "
              "number (LIMITS says so)",
              [g for g in got6 if g[0] in (22, 23, 24)] == [(k, "LEAF", "A.foo", "ON", A6, ()) for k in (22, 23, 24)]
              and "any other joining word is read as a remark" in LIMITS)
        check("LEAF: in a file cite's member region the leaf's cite is read once, as LEAF against its own file, never "
              "as a BARE member of the region's file",
              [g for g in got6 if g[0] == 10] == [(10, "LEAF", "A.foo", "OFFSET", A6, (2,))])
        hdr6 = "\t".join(HEADER) + "\n"
        p6 = hdr6 + "".join("\t".join([Lf, A6, nm, f"{o:+d}", "author", "self-test"]) + "\n"
                            for nm, o in (("foo", 2), ("baz", -1), ("foo", 2)))
        rc6, sink6 = gate(d6, p6)
        check("LEAF: an off cite of the form takes one pins row like any cite (all pinned: rc 0); unpinned it is an "
              "OFF line and rc 1",
              rc6 == 0 and "PINNED 3 · OFF 0" in sink6[-2]
              and gate(d6, hdr6)[0] == 1
              and sorted(x.split()[1] for x in gate(d6, hdr6)[1] if x.startswith("OFF "))
              == sorted([f"{Lf}:4", f"{Lf}:5", f"{Lf}:10"]))
    ran = []
    git_arms(lambda what, cond: (ran.append(what), check(what, cond))[1])
    want = ("git: the fixture", "git N:", "git W:", "git C:", "git O:", "git R:", "git R-indent:", "git R-new:",
            "git R-newfile:", "git R2:", "git X:", "git Z:", "git Z-new:", "git R-indent-head:", "git WS:", "git WR:",
            "git WR-first:", "git DUP:", "git DUP-2:", "git P:", "git P-ignored:", "git P-env:", "git P-untracked:",
            "git M:", "git P-leaf:", "git P-nested:", "git P-nested-base:", "git P-nogit:", "git P-nopath:", "git P-index:")
    check("every arm that drives main() through git ran (a self-test that dropped them would read green)",
          [w for w in want if not any(x.startswith(w) for x in ran)] == [] and len(ran) == len(want))
    print(f"check_cite_anchor --self-test: {'FAIL' if fails else 'OK'} ({len(fails)} failed)")
    return 1 if fails else 0


def git_arms(check):
    """main() through git: each arm is a scratch repository with one commit (the base) and a changed working tree,
    and runs the copy of this file in it with `--base HEAD` (P-nested: a copy of the tree under a directory the
    repository ignores, run with no base). The fixture cites `baz` one line above its keyword."""
    with open(os.path.abspath(__file__), "rb") as fh:
        me = fh.read()
    a = ["/-- doc. -/", "theorem foo : True := trivial", "", "/-- doc. -/", "theorem baz : True := trivial", ""]
    kfoo, kbaz = a.index("theorem foo : True := trivial") + 1, a.index("theorem baz : True := trivial") + 1
    on = f"-- on its keyword line: `foo` (`A.lean:{kfoo}`)"
    offc = f"-- one line above it: `baz` (`A.lean:{kbaz - 1}`)"
    hdr = "\t".join(HEADER) + "\n"
    prow = "\t".join(["Salt/B.lean", "Salt/A.lean", "baz", "-1", "author", "self-test"]) + "\n"
    stub_empty = b"def scan(root, skip=()):\n    return []\n"
    stub_raises = b"raise RuntimeError('the base reader of the self-test')\n"

    def repo(top, reader, b_lines):
        """A repository at TOP whose one commit holds READER (bytes, or None for no reader), a header-only pins
        file, Salt/A.lean and Salt/B.lean; False if git could not build it."""
        files = {"Salt/A.lean": "\n".join(a).encode(), "Salt/B.lean": ("\n".join(b_lines) + "\n").encode(),
                 PINS: hdr.encode()}
        if reader is not None:
            files["scripts/check_cite_anchor.py"] = reader
        for rel, body in files.items():
            os.makedirs(os.path.dirname(os.path.join(top, rel)), exist_ok=True)
            with open(os.path.join(top, rel), "wb") as fh:
                fh.write(body)
        g = ["git", "-C", top, "-c", "user.name=self-test", "-c", "user.email=self-test@example.invalid",
             "-c", "commit.gpgsign=false"]
        return all(subprocess.run(g + c, capture_output=True).returncode == 0
                   for c in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "the base"]))

    def put(top, rel, body):
        with open(os.path.join(top, rel), "wb") as fh:
            fh.write(body if isinstance(body, bytes) else body.encode())

    def at_base(top):
        p = subprocess.run([sys.executable, os.path.join(top, "scripts", "check_cite_anchor.py"), "--base", "HEAD"],
                           capture_output=True, text=True, encoding="utf-8")
        return p.returncode, p.stdout.split("\n")

    rat = lambda sink: [x for x in sink if x.startswith("RATCHET")]
    with tempfile.TemporaryDirectory() as t:
        n = os.path.join(t, "n")
        built = repo(n, me, [on])
        rc, sink = at_base(n)
        check("git: the fixture repository is built, the base itself is green and its ratchet holds",
              built and rc == 0 and "ratchet held" in sink[-3])
        put(n, "Salt/B.lean", "\n".join([on, offc]) + "\n")
        put(n, PINS, hdr + prow)
        rc, sink = at_base(n)
        check("git N: a NEW cite off its keyword line with a pins row, the reader untouched: rc 1, RATCHET, 0 of 1",
              rc == 1 and len(rat(sink)) == 1 and not rat(sink)[0].startswith("RATCHET not applied")
              and "0 of the 1 more" in rat(sink)[0])
        put(n, "scripts/check_cite_anchor.py", me + b"\n# one comment line\n")
        rc, sink = at_base(n)
        check("git W: the same with ONE COMMENT LINE appended to the reader is refused the same way (an edit of "
              "the reader buys no row: the base's reader reads that cite)",
              rc == 1 and len(rat(sink)) == 1 and not rat(sink)[0].startswith("RATCHET not applied")
              and "0 of the 1 more" in rat(sink)[0])
        put(n, PINS, hdr)
        rc, sink = at_base(n)
        check("git C: W's reader edit with no row: rc 1 by an OFF line, and no RATCHET line",
              rc == 1 and any(x.startswith("OFF ") for x in sink) and not rat(sink))
        r = os.path.join(t, "r")
        built = repo(r, stub_empty, [on, offc])
        put(r, "scripts/check_cite_anchor.py", me)
        put(r, PINS, hdr + prow)
        rc, sink = at_base(r)
        check("git R: the base's reader reads no cite, this one reads the cite that was always there, and its row "
              "is not ratcheted: rc 0, `RATCHET not applied` with 1 row against 0",
              built and rc == 0 and len(rat(sink)) == 1 and rat(sink)[0].startswith("RATCHET not applied")
              and "1 rows and had 0" in rat(sink)[0] and "ratchet NOT APPLIED" in sink[-3])
        w = os.path.join(t, "w")
        built = repo(w, stub_empty, [on])
        put(w, "scripts/check_cite_anchor.py", me)
        put(w, "Salt/B.lean", "\n".join([on, offc]) + "\n")
        put(w, PINS, hdr + prow)
        rc, sink = at_base(w)
        check("git R-new: the base's reader reads no cite AND the cite is new in this change (its line does not "
              "stand in the base's copy of the citing file): its row is refused, 0 of the 1",
              built and rc == 1 and len(rat(sink)) == 1 and not rat(sink)[0].startswith("RATCHET not applied")
              and "0 of the 1 more" in rat(sink)[0])
        os.makedirs(os.path.join(w, "Salt"), exist_ok=True)
        put(w, "Salt/B.lean", on + "\n")
        put(w, "Salt/C.lean", offc + "\n")
        put(w, PINS, hdr + prow.replace("Salt/B.lean", "Salt/C.lean"))
        rc, sink = at_base(w)
        check("git R-newfile: the same cite in a file that is NEW in this change (the base has no copy of it): "
              "refused, 0 of the 1",
              rc == 1 and len(rat(sink)) == 1 and not rat(sink)[0].startswith("RATCHET not applied")
              and "0 of the 1 more" in rat(sink)[0])
        put(r, PINS, hdr + prow + prow.replace("\t-1\t", "\t-9\t"))
        rc, sink = at_base(r)
        check("git R2: two rows for that one cite: rc 1, 1 of the 2 covered",
              rc == 1 and len(rat(sink)) == 1 and "1 of the 2 more" in rat(sink)[0])
        x = os.path.join(t, "x")
        built = repo(x, stub_raises, [on, offc])
        put(x, "scripts/check_cite_anchor.py", me)
        put(x, PINS, hdr + prow)
        rc, sink = at_base(x)
        check("git X: a base reader that raises waives nothing: rc 1, and the gate names the failure",
              built and rc == 1 and any("could not be run" in y and "RuntimeError" in y for y in rat(sink))
              and not any(y.startswith("RATCHET not applied") for y in rat(sink)))
        z = os.path.join(t, "z")
        built = repo(z, None, [on, offc])
        os.makedirs(os.path.join(z, "scripts"), exist_ok=True)
        put(z, "scripts/check_cite_anchor.py", me)
        put(z, PINS, hdr + prow)
        rc, sink = at_base(z)
        check("git Z: a base with a pins file and NO reader read nothing: the row for the cite is not ratcheted",
              built and rc == 0 and len(rat(sink)) == 1 and rat(sink)[0].startswith("RATCHET not applied"))
        o = os.path.join(t, "o")
        built = repo(o, me, [on, offc])
        put(o, PINS, hdr + prow)
        rc, sink = at_base(o)
        check("git O: a cite that stood at the base and that the base's reader READS (the base was red by it) buys "
              "no row either: refused, 0 of the 1",
              built and rc == 1 and len(rat(sink)) == 1 and not rat(sink)[0].startswith("RATCHET not applied")
              and "0 of the 1 more" in rat(sink)[0])
        zn = os.path.join(t, "zn")
        built = repo(zn, None, [on])
        os.makedirs(os.path.join(zn, "scripts"), exist_ok=True)
        put(zn, "scripts/check_cite_anchor.py", me)
        put(zn, "Salt/B.lean", "\n".join([on, offc]) + "\n")
        put(zn, PINS, hdr + prow)
        rc, sink = at_base(zn)
        check("git Z-new: a base with NO reader, and the cite is new in this change: refused all the same, 0 of the 1",
              built and rc == 1 and len(rat(sink)) == 1 and "0 of the 1 more" in rat(sink)[0])
        ri = os.path.join(t, "ri")
        built = repo(ri, stub_empty, [on, "   " + offc + "  "])
        put(ri, "scripts/check_cite_anchor.py", me)
        put(ri, "Salt/B.lean", "\n".join([on, offc]) + "\n")
        put(ri, PINS, hdr + prow)
        rc, sink = at_base(ri)
        check("git R-indent: a cite whose line stood at the base with other white space around it stood there: "
              "its row is not ratcheted",
              built and rc == 0 and len(rat(sink)) == 1 and rat(sink)[0].startswith("RATCHET not applied"))
        rh = os.path.join(t, "rh")
        built = repo(rh, stub_empty, [on, offc])
        put(rh, "scripts/check_cite_anchor.py", me)
        put(rh, "Salt/B.lean", "\n".join([on, "   " + offc + "  "]) + "\n")
        put(rh, PINS, hdr + prow)
        rc, sink = at_base(rh)
        check("git R-indent-head: the same with the white space on THIS tree's line and none at the base: it stood",
              built and rc == 0 and len(rat(sink)) == 1 and rat(sink)[0].startswith("RATCHET not applied"))
        # the lines a cite stands on (the code reader's WR and DUP fixtures, through main() and git)
        name_line, num_on, num_off = "-- see `baz`", f"-- (`A.lean:{kbaz}`, the keyword line)", \
            f"-- (`A.lean:{kbaz - 1}`, the line above it)"
        ws = os.path.join(t, "ws")
        built = repo(ws, stub_empty, [on, name_line, num_off])
        put(ws, "scripts/check_cite_anchor.py", me)
        put(ws, PINS, hdr + prow)
        rc, sink = at_base(ws)
        check("git WS: a WRAPPED cite both of whose lines stood at the base, that the base's reader does not read: "
              "its row is not ratcheted",
              built and rc == 0 and len(rat(sink)) == 1 and rat(sink)[0].startswith("RATCHET not applied"))
        wr = os.path.join(t, "wr")
        built = repo(wr, stub_empty, [on, name_line, num_on])
        put(wr, "scripts/check_cite_anchor.py", me)
        put(wr, "Salt/B.lean", "\n".join([on, name_line, num_off]) + "\n")
        put(wr, PINS, hdr + prow)
        rc, sink = at_base(wr)
        check("git WR: a wrapped cite whose NUMBER line is rewritten in this change (the name's line is untouched) "
              "is a new cite: its row is refused, 0 of the 1",
              built and rc == 1 and len(rat(sink)) == 1 and not rat(sink)[0].startswith("RATCHET not applied")
              and "0 of the 1 more" in rat(sink)[0])
        wf = os.path.join(t, "wf")
        built = repo(wf, stub_empty, [on, name_line, num_off])
        put(wf, "scripts/check_cite_anchor.py", me)
        put(wf, "Salt/B.lean", "\n".join([on, name_line, f"-- (`A.lean:{kbaz - 2}`, two lines above it)",
                                          "-- other text", name_line, num_off]) + "\n")
        put(wf, PINS, hdr + prow + prow.replace("\t-1\t", "\t-2\t"))
        rc, sink = at_base(wf)
        check("git WR-first: a NEW wrapped cite that copies the name line of an always-there wrapped cite and "
              "stands ABOVE it does not take that line from it: the old cite's row is still waived and the new "
              "one's is not, 1 of the 2",
              built and rc == 1 and len(rat(sink)) == 1 and "1 of the 2 more" in rat(sink)[0]
              and not any(x.startswith("OFF ") for x in sink))
        dup = os.path.join(t, "dup")
        built = repo(dup, stub_empty, [on, offc])
        put(dup, "scripts/check_cite_anchor.py", me)
        put(dup, "Salt/B.lean", "\n".join([on, offc, "-- other text", offc]) + "\n")
        put(dup, PINS, hdr + prow + prow)
        rc, sink = at_base(dup)
        check("git DUP: a COPY of an always-there cite's line, added in this change, with a row for each: the base "
              "has one line of that text, so one stands: rc 1, 1 of the 2",
              built and rc == 1 and len(rat(sink)) == 1 and "1 of the 2 more" in rat(sink)[0])
        dup2 = os.path.join(t, "dup2")
        built = repo(dup2, stub_empty, [on, offc, "-- other text", offc])
        put(dup2, "scripts/check_cite_anchor.py", me)
        put(dup2, PINS, hdr + prow + prow)
        rc, sink = at_base(dup2)
        check("git DUP-2: the same two lines when BOTH stood at the base: both rows are not ratcheted (a line "
              "stands as many times as the base has it)",
              built and rc == 0 and len(rat(sink)) == 1 and rat(sink)[0].startswith("RATCHET not applied")
              and "2 rows and had 0" in rat(sink)[0])
        # the files that are read: git's, when the root is a work tree's top level
        fl = lambda sink: [x for x in sink if x.startswith("files: ")]
        read = lambda sink: [x.split(" cites read")[0].split()[-1] for x in sink if x.startswith("check_cite_anchor: ")]
        p = os.path.join(t, "p")
        built = repo(p, me, [on])
        put(p, ".gitignore", "Scratch*.lean\ncopy/\nsnap/\n")
        rc, sink = at_base(p)
        n_files, n_read = (fl(sink) + [""])[0].split(" ")[1:2], read(sink)
        check("git P: in a repository the files read are the ones git tracks or could add, and the line that says "
              "so is printed: the clean tree is rc 0 with none left unread",
              built and rc == 0 and [("git tracks or could add" in x and "; 0 more " in x) for x in fl(sink)] == [True]
              and n_files == ["2"])
        put(p, "ScratchQ.lean", offc + "\n")
        rc, sink = at_base(p)
        check("git P-ignored: a file git IGNORES, with a cite off its keyword line, is not the tree's: rc 0, the "
              "same files and cites read, and it is counted as one more",
              rc == 0 and not any(x.startswith("OFF ") for x in sink) and read(sink) == n_read and len(n_read) == 1
              and [x.split(" ")[1:2] == n_files and "; 1 more " in x for x in fl(sink)] == [True])
        nowhere = os.path.join(t, "no-such-repository")
        q = subprocess.run([sys.executable, os.path.join(p, "scripts", "check_cite_anchor.py"), "--base", "HEAD"],
                           capture_output=True, text=True, encoding="utf-8",
                           env=dict(os.environ, GIT_DIR=nowhere, GIT_WORK_TREE=nowhere))
        check("git P-env: the same run with GIT_DIR and GIT_WORK_TREE naming a place that is no repository reads "
              "the same: the caller's GIT_* variables do not choose the files",
              q.returncode == 0 and [x for x in q.stdout.split("\n") if x.startswith(("files: ", "check_cite_anchor: "))]
              == [x for x in sink if x.startswith(("files: ", "check_cite_anchor: "))] and len(fl(sink)) == 1)
        os.remove(os.path.join(p, "ScratchQ.lean"))
        put(p, "Salt/New.lean", offc + "\n")
        rc, sink = at_base(p)
        check("git P-untracked: a file git does NOT ignore and does not track yet is read (CI will read it once it "
              "is committed): its cite off its keyword line is rc 1",
              rc == 1 and [x.split()[1] for x in sink if x.startswith("OFF ")] == ["Salt/New.lean:1"]
              and [("; 0 more " in x) for x in fl(sink)] == [True])
        os.remove(os.path.join(p, "Salt/New.lean"))
        os.makedirs(os.path.join(p, "copy"), exist_ok=True)
        put(p, "copy/A.lean", "\n".join(a))
        put(p, "Salt/B.lean", "\n".join([on, offc]) + "\n")
        rc, sink = at_base(p)
        check("git P-leaf: an IGNORED copy of the cited file (the same leaf name, the same declarations) does not "
              "make the cite ambiguous: the cite off its keyword line is still rc 1, and nothing is AMBIGUOUS",
              rc == 1 and [x.split()[1] for x in sink if x.startswith("OFF ")] == ["Salt/B.lean:2"]
              and any(x.startswith("check_cite_anchor: FAIL") and "AMBIGUOUS 0)" in x for x in sink))
        snap = os.path.join(p, "snap")
        for rel, body in (("scripts/check_cite_anchor.py", me), (PINS, hdr), ("Salt/A.lean", "\n".join(a)),
                          ("Salt/B.lean", "\n".join([on, offc]) + "\n")):
            os.makedirs(os.path.dirname(os.path.join(snap, rel)), exist_ok=True)
            put(snap, rel, body)
        q = subprocess.run([sys.executable, os.path.join(snap, "scripts", "check_cite_anchor.py")],
                           capture_output=True, text=True, encoding="utf-8")
        sink = q.stdout.split("\n")
        check("git P-nested: a copy of the tree under an IGNORED directory of another repository is not that "
              "repository's top level, and git lists none of its files: every file under it is read (its cite off "
              "its keyword line is rc 1, not a tree of 0 cites), and the line says git was not asked",
              q.returncode == 1 and [x.split()[1] for x in sink if x.startswith("OFF ")] == ["Salt/B.lean:2"]
              and [("every one under the root" in x and x.split(" ")[1:2] == ["2"]) for x in fl(sink)] == [True])
        put(snap, PINS, hdr + prow)
        rc, sink = at_base(snap)
        check("git P-nested-base: the same copy with `--base HEAD` and a pins file grown by one row: the base's "
              "reader is run for the ratchet (a RATCHET line), and the `files:` line still says why every file was "
              "read (not the top level), not the base reader's reason or none",
              len(rat(sink)) == 1 and [("every one under the root" in x and "is not its top level" in x
                                        and "no list of files was given" not in x) for x in fl(sink)] == [True])
        put(snap, PINS, hdr)

        def bare_run(top, **kw):
            """The copy of this file in TOP with no base: (rc, the lines, the one files line or '')."""
            q = subprocess.run([sys.executable, os.path.join(top, "scripts", "check_cite_anchor.py")],
                               capture_output=True, text=True, encoding="utf-8", **kw)
            lines = q.stdout.split("\n")
            return q.returncode, lines, (fl(lines) + [""])[0] if len(fl(lines)) <= 1 else ""

        walked = lambda rc, lines, f, why: (rc == 1 and [x.split()[1] for x in lines if x.startswith("OFF ")]
                                            == ["Salt/B.lean:2"] and "every one under the root" in f and why in f)
        ng = os.path.join(t, "ng")
        for rel, body in (("scripts/check_cite_anchor.py", me), (PINS, hdr), ("Salt/A.lean", "\n".join(a)),
                          ("Salt/B.lean", "\n".join([on, offc]) + "\n"), (".git", "not a git file\n")):
            os.makedirs(os.path.dirname(os.path.join(ng, rel)), exist_ok=True)
            put(ng, rel, body)
        check("git P-nogit: a tree git cannot place in a work tree (its `.git` is not a repository) is not read as "
              "an empty one: every file under it is read, and the line says why",
              walked(*bare_run(ng), "the root is not in a git work tree"))
        mg = os.path.join(t, "mg")
        built = repo(mg, me, [on])
        g = ["git", "-C", mg, "-c", "user.name=self-test", "-c", "user.email=self-test@example.invalid",
             "-c", "commit.gpgsign=false"]
        do = lambda *c: subprocess.run(g + list(c), capture_output=True).returncode == 0
        s0 = [f"-- line {k} of the file" for k in range(1, 12)] + ["theorem sigma : True := trivial", ""]
        ours = s0[:2] + ["-- two lines of ours,", f"-- the cite: `sigma` (:{len(s0) + 1})"] + s0[2:]
        theirs = s0[:9] + ["-- three", "-- lines", "-- of theirs"] + s0[9:]
        put(mg, "Salt/S.lean", "\n".join(s0))
        steps = [do("add", "-A"), do("commit", "-q", "-m", "S"), do("branch", "theirs")]
        put(mg, "Salt/S.lean", "\n".join(ours))
        ours_rc = at_base(mg)[0]
        steps += [do("commit", "-q", "-a", "-m", "ours"), do("checkout", "-q", "theirs")]
        put(mg, "Salt/S.lean", "\n".join(theirs))
        theirs_rc = at_base(mg)[0]
        steps += [do("commit", "-q", "-a", "-m", "theirs"), do("merge", "-q", "--no-edit", "master" if do(
            "rev-parse", "--verify", "--quiet", "refs/heads/master") else "main")]
        rc, sink = at_base(mg)
        check("git M: a cite written on one side of a merge while the other side moved the declaration's lines: each side "
              "is green alone, git merges them without a conflict, and the merged tree is rc 1 with that one cite OFF by "
              "the other side's three lines",
              built and all(steps) and ours_rc == 0 and theirs_rc == 0 and rc == 1
              and [x.split("  (offset ")[1] for x in sink if x.startswith("OFF ")] == ["-3 from the keyword line)"])
        px = os.path.join(t, "px")
        built = repo(px, me, [on, offc])
        os.makedirs(os.path.join(t, "no-git-here"))
        check("git P-nopath: with no git to run, the same: every file is read, and the line says why",
              built and walked(*bare_run(px, env=dict(os.environ, PATH=os.path.join(t, "no-git-here"))),
                               "git could not be run"))
        put(px, ".git/index", b"not an index\n")
        check("git P-index: a work tree whose file list git cannot give (its index is unreadable): the same",
              walked(*bare_run(px), "git ls-files failed"))


def main(argv):
    if "--self-test" in argv:
        return self_test()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    base, verbose, listing, mending, i = False, False, False, False, 0
    while i < len(argv):
        a = argv[i]
        if a == "--base" and i + 1 < len(argv):
            base = argv[i + 1]
            i += 1
        elif a == "--verbose":
            verbose = True
        elif a == "--list":
            listing = True
        elif a == "--mend" and len(argv) == 1:
            mending = True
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
    base_read = (lambda: base_reader_cites(root, base)) if base is not False else None
    only, why = candidates(root)
    if mending:
        return run_mend(root, pins_text, only=only, why=why)
    return run(root, pins_text, base_text=base_text, verbose=verbose, listing=listing, base_read=base_read,
               only=only, why=why)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
