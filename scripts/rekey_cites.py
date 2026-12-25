#!/usr/bin/env python3
"""Re-key hand-written `path/Leaf.lean:N` cites that an edit moves, verified by content.

  python3 scripts/rekey_cites.py BASE [HEAD]          census only (rc 1 if a cite is stale)
  python3 scripts/rekey_cites.py BASE [HEAD] --apply  rewrite the moved cites in the working tree
  python3 scripts/rekey_cites.py BASE [HEAD] --draft-reads   print a `.rekey-reads` row for each stale cite
  python3 scripts/rekey_cites.py --self-test

BASE and HEAD are git revisions (HEAD defaults to `HEAD`). For every `.lean` file the diff
BASE..HEAD MODIFIES (not adds or deletes), the base and head texts are aligned with
`difflib.SequenceMatcher`. A base line inside an `equal` block maps to its head line, and its text
is the same by construction; a base line in a replaced or deleted block has NO head line, except
(a) a MOVED line, whose text occurs exactly once in each file and is at least MOVE_MIN (16) characters
stripped: it maps to that one head line (salt #629: a body moved above its docstring), and (b) a NESTED
re-key: a line whose head text is its base text with this tool's own re-keys applied to the cites inside
it maps as equal (h2c, salt #567: a re-key inside a cited range never poisons the range), and (c) a REPAIRED
self cite: a line whose only change is a self cite `name` (:N) that HEAD carries on the keyword line of the one
declaration of that name in its file maps as equal, whatever number it carried at BASE (a cite repaired by hand
to its declaration; any other hand number is an edit and the line has no head line).

A cite is read from each tracked text file AS IT IS AT BASE, in the forms `Leaf.lean:N`,
`Leaf.lean:N–M` and `Leaf.lean:N-M`, with or without a directory prefix, and a LIST `Leaf.lean:N, :K–L, :J`
is ONE cite, and so is a SLASH list `Leaf.lean:N/K/J` (every `:K` or `/K` names a line of the same file; classed by its
worst member, rewritten whole). The SHORT form `Leaf:N` (no `.lean`, no directory; also `` `Leaf`:N `` and `` `Leaf` :N ``)
is read the same way, with the same ranges and lists, for a leaf exactly one tracked `.lean` file has. So is the
PARENTHESISED form `` `Leaf.decl` (:N) `` (also `` `Leaf.lean` (:N–M) `` and `` `Leaf` (:N) ``), the docstring habit of
naming a declaration and then its line, with the number in its own backticks too (`` `Leaf.decl` (`:N`) ``), or with the
parenthesis inside the backticks after a declaration name (`` `Leaf.decl (:N)` ``). So is the SELF form `` `name` (:N) ``
in an edited `.lean` file that itself declares `name`: while N is the keyword line of the one declaration of that name in
the file at BASE, the cite is keyed by the NAME and goes to that declaration's keyword line at HEAD (KEPT, RE-KEYED, or
REPORTED when the name is gone or declared twice at HEAD and the cite, or a moved bare member of its sentence, still stands;
GONE when they went too). One that
is off its declaration at BASE is counted SELF-OFF and not read. This file's own text is not read: its cites are
quotations. A prefix must match the
edited file's path; a bare leaf counts only when one tracked `.lean` file has that leaf name. Each
cite is classed:

  KEPT       its line(s) map to the same number
  RE-KEYED   its line(s) map to other numbers (rewritten with --apply)
  DONE       re-keyed already at HEAD (decided per group of re-keys sharing a cite text, so a hand fix
             beside a stale cite in the same file still reads DONE; when a new line carries the new number too,
             the counts do not fit, and each line that carried the old one is looked up instead)
  REPORTED   a cited line has no head line (edited or deleted), a range lost its interior
             contiguity, the target was RENAMED, or a list RUNS ON in a form not otherwise read
             (`:N,K` / `:N/:K`) and a member moved, read or unread: NEVER rewritten, read by hand
  PRE-STALE  the cite was past the base file's end already: printed, not this edit's
  HAND       a range that would be REPORTED (an edited line INSIDE it) whose two ENDPOINTS map, and whose citing
             file at HEAD carries that endpoint image instead of the old cite: a re-key made by hand. Printed and
             counted, never stale; whether the range still spans what its sentence means is read by hand (salt #645)
  INTERIOR   a range with an edited line INSIDE it whose two endpoints map to THEMSELVES (so the interior kept its
             line count): the only image is the old cite, so no hand number can fix it. Printed and counted, never
             stale, never rewritten; whether it still spans what its sentence means is read by hand (paper on salt
             #462, AnnHead:424-490). In a list beside a member that MOVED, the whole list is REPORTED
  GONE       a cite that would be REPORTED (its line was edited or deleted) whose citing file at HEAD no longer
             carries it: the sentence was deleted, or the number dropped for a name. Decided on HEAD's citing text:
             the exact cite text occurs 0 times there, and every cite of that target it does carry was written at
             BASE or vouched for by this tool's own checks (the re-key of a cite read DONE, the image of a range read
             HAND), so a number REPLACED by hand stays REPORTED, and so does a removal beside a cite written fresh
             into the same target, a number this tool only WOULD write included (an AMBIGUOUS cite's, a re-key still
             owed). Never a cite into a RENAMED or deleted target, never a list that RUNS ON, and never while a bare
             member of the cite's sentence that this edit moved still stands in the citing file (by counts): those
             stay REPORTED. Printed and counted, never stale (math's batch 23: prose deleted with the copy it
             described cited two root lines the same edit changed)
  AMBIGUOUS  a bare leaf shared by several files: not re-keyed, counted; one the EDITED file's map would move
             or report is PRINTED with that file and its class (`write the path and it is read`), never
             rewritten and never counted stale (h2c's census, 11-05: 27 of 98 such cites meant the moved file)
  NESTED     not a class: KEPT or RE-KEYED cites whose line(s) mapped only through a nested
             re-key, counted beside the verdict
  REPAIRED   not a class: KEPT or RE-KEYED cites whose line(s) mapped only through a self cite
             repaired to its declaration's keyword line, counted beside the verdict
  READ       a cite that would be REPORTED or RE-KEYED, and that a non-author has read: a row of `.rekey-reads` that
             THIS diff adds names it (A READ CITE, below). Printed with its reader and counted, never stale
  PINNED     the citing file says its citations refer to an ARCHIVED snapshot (a published
             manuscript): its cites are correct against the archive, so never re-keyed; counted
  FOREIGN    a `.rekey-pins` row of tier `foreign` declares the cite to be of ANOTHER PROJECT'S file (its path
             also parses as a path here) or of another commit's tree: never read as a cite of this tree, never rewritten; counted, never stale
  BARE       not a cite class: a `:N` (or `:N–M`) LATER in a KEPT or RE-KEYED cite's sentence, after other words
             (`X.lean:5025 · :5332 _gk`), whose line this edit moved or edited: PRINTED with the number the cite's
             file maps it to (or `read by hand`), never rewritten, never counted stale, because a member can mean a
             file named earlier. Read through the cite's line and up to 3 more lines of its paragraph, stopping at
             the next named cite (a capitalised `Word :N` only when Word is a tracked `.lean` stem); it belongs to
             the LAST cite this run matched before it, so it is printed ONCE, by that cite, and only if that cite reads
             members (a REPORTED or PINNED cite and a run-on list read none; an AMBIGUOUS cite reads them on each
             candidate file this edit touched, `IF it means` that file), and never when it is that
             cite's own number (the cite's row carries it); one HEAD already
             carries re-keyed after the same words is not printed (h2c on
             salt #636, #641, #642: the cycle moved the head cite and left these, so a sentence cited one file at
             two trees). The author keys each by the name beside it or by its writing commit. After a cite read
             GONE, a moved member that no longer stands as written is printed too, unless HEAD's citing file carries
             its re-key more often than BASE did (by counts: the cleared sentence is not read again, so a member
             re-keyed by hand to a wrong number would otherwise pass unprinted).
             THE MEMBER'S FILE is the one its NAME gives, when a backticked token stands right before it
             (`` `NumeralKq.thm` (:448) `` after a cite of another file): a token ending in `.lean` is that file; else
             the file its qualified stem gives, the cite's file, the citing file, or the one file that declares its last
             component, in that order, read from the declaration lines of the tracked `.lean` files at BASE. The row
             names that file and carries ITS number: where that file kept the line, or this edit did not touch it, the
             row reads `stands as written` and carries none. A name no file (or more than one) declares prints `file
             unresolved` and keeps the cite's file as an IF, as a member with no token before it does.

A DECLARED PIN (the helm's XF ruling, 2026-11-05) pins part of any text page: a row of `.rekey-pins` names the page, a
phrase that must occur exactly once in it (whitespace-flattened), a scope (`page`, `below` the phrase, or the
`next-block` after it) and a tier (`numbers`: the page says what tree its line numbers belong to; `read-at`: it names
the tree it was read at). A cite in scope is PINNED and never re-keyed. A row whose phrase is absent or repeated is a
BROKEN pin, and every cite on that page is REPORTED until the page is read again. Rows are read at BASE, so a pin
added in the same diff does not yet bind.

A FOREIGN CITE is declared in the same file by a row of tier `foreign`: the page, the cite's EXACT TEXT as this tool
prints it (`BV/Defs.lean:368`), the scope word `cite`, and `foreign`. It says the cite is of ANOTHER PROJECT'S file whose
path also parses as a path of this repository, or of a file of this repository in ANOTHER COMMIT'S tree that the cite's own
sentence names ("its line at the manuscript's commit"), on a page whose other cites are of the current tree. Every
occurrence of that text on that page is FOREIGN: never re-keyed,
never REPORTED, never PRE-STALE, counted and named in the report. It is not a pin: the page's other cites are read as
usual, and a page may carry several foreign rows and a pin row. A foreign row whose cite stands nowhere on its page at
BASE is REPORTED (fix or remove the row). Without a row such a cite reads PRE-STALE only while the file here is shorter
than the foreign number; once the file grows past it, an edit above that line would re-key another project's number.
LIMIT: the key is (page, cite text), so a cite of THIS repository with the same text on the same page is FOREIGN too.

THE PIN QUESTION is asked by this tool. A `.md` page that NAMES A TREE (a line the tree needles hit: `HEAD = <sha>`,
`read at main <sha>`, `as of commit`, `branch main`, `working tree`, `Base at freeze: <sha>`; read with backticks removed
and each line joined with the next) may be stating the tree its numbers belong to. A cite this run would RE-KEY on such
a page is REPORTED, with the page's first such line quoted, unless the pins file holds a row for the page at BASE: a pin
row, or a row of tier `not-a-pin` (page, the reason in a few words, the scope word `page`, `not-a-pin`) recording that
the page was read and is not a pin. Only a cite the run would re-key is reported; KEPT cites and other files are read
as before. LIMITS: a needle hit is a question, not a pin; a page that states its tree in other words is not seen; a
`not-a-pin` row is not re-opened when the page later gains another tree-naming line.

A READ CITE. This tool maps lines, so a cite whose target line was reworded in place stays REPORTED although it is right,
and so does a cite that was wrong at BASE and was mended by hand. Such a cite goes green when somebody else has read it: one
row of `.rekey-reads`, nine TAB-separated cells, the form of `.prose-lean-reads`:

  id   page   cite at BASE   cite at HEAD   line-sha12   target-sha12   author   reader   YYYY-MM-DD

`cite at BASE` is the cite as this tool prints it. `cite at HEAD` is the cite that stands in its place, or one of three words:
SAME (the text did not change), NONE (the sentence stays and carries no number), QUOTE (a string of a `.py` file that is no
cite of this tree, a self-test's example; its lasting cure is a `foreign` row of `.rekey-pins`, which binds from the next
diff on). `line-sha12` hashes the line(s) of the page the cite stands on at HEAD (for NONE, the
line of its sentence) with the line above and the line below unless blank (a table row stands alone), and `target-sha12` the
line(s) it names at HEAD (`-` for NONE and QUOTE), both whitespace-flattened and with every `:N` in them masked, so that a
re-key of a neighbour does not undo a read. Both cites are spelled as this tool prints them (`--draft-reads` does). One row takes ONE cite. It is taken
only if: this tool reads that cite as stale; the page carries the HEAD cite, on a line with that hash; the counts agree (the
old number is gone if the row says it changed, and the new one is there once more than BASE and this tool's other re-keys
explain); the HEAD cite names one tracked file, lines inside it, not all blank, with that hash; the reader is not the author; and the id is
the file's only one. Any other row that this diff adds is REFUSED, printed with what was found, and rc is 1: a row for
a cite that is not stale too, so a row that nothing needs is taken out before the merge. Rows are read at HEAD, so
a read binds in the pull request that needs it. A row that already stands at BASE is SPENT: counted, and it takes nothing,
so a read never covers a later edit.

--apply edits a citing file only where the same cite text is present at HEAD, in its base order;
a citing file whose cite occurrences differ between BASE and HEAD is REPORTED for that cite.
A file is PINNED when it is a DECLARED published manuscript (PUBLISHED), or when, whitespace
flattened, its own text (a .tex file) says `citations refer to the archived snapshot`, or it is a main.tex whose
sibling ERRATA.md says `kept as published` / `kept as submitted` (an UNDECLARED pin, printed so it is
added to the list). A diff that EDITS a pinned file is REFUSED, rc 3, before any census or --apply. Generated pages are skipped (their generators re-key them). Exit 0 when nothing is stale after the
run (no REPORTED, and no RE-KEYED left unapplied), 1 otherwise, 2 on a usage error, 3 refused.

RECORDS: --apply also re-hashes a prose record. A cite inside a sentence a non-author has read is part of that
sentence's hash (claim-sha12 in .prose-lean-reads), so a re-key alone turns the record STALE-CLAIM and the required
prose check red (the helm's ruling, XF, 10-27). After the rewrite, a record of an edited citing file whose sentence was a
claim sentence of that file at BASE and is not one after it is re-hashed iff the BASE sentence with exactly the applied re-keys
substituted (simultaneously, as in the file) IS a claim sentence of the rewritten file, read by check_prose_lean's own
splitter. Only claim-sha12 changes; id, declaration, readers and date stand, because the read sentence and the new one
differ only by the cite numbers this tool verified. Anything else (a changed word, a cite this run did not apply) is
RECORD-STALE, printed and counted (rc 1), and a reader re-reads it. A
.prose-lean-baseline row hit by a re-key is printed as BASELINE-HIT and NOT rewritten: the ratchet refuses a re-hashed
baseline row, so it needs a record (read by hand).

LIMITS, printed with every verdict: only `.lean` targets; cites in other forms (a list member
without its colon or slash, `:N, M`; "line N" prose) are not read; a cite written fresh at HEAD is not checked; content equality is per
line, so a cite of a line whose MEANING moved while its text stayed is KEPT or RE-KEYED as text;
a line that changed only by this tool's own re-key of a cite inside it counts as unchanged (NESTED), and so does
a line whose only change is a self cite repaired to its declaration's keyword line at HEAD (REPAIRED);
a cite already WRONG at BASE moves with its line and stays wrong: the map is faithful to the number,
never to the declaration the sentence names (h2c's hand read of salt #636).
"""
from __future__ import annotations

import difflib
import functools
import hashlib
import os
import re
import subprocess
import sys
from collections import Counter
from itertools import product

# This tool's own source quotes cites as examples (salt #570's carry re-keyed two of them into strings that
# never occurred): a quotation is not a cite, so the file is never read as a citing source.
SELF = "scripts/rekey_cites.py"
GENERATED = {"docs/CATALOGUE.md", "docs/METHODS-CATALOGUE.md", "docs/methods-catalogue.tsv",
             "docs/FULCRUM-CENSUS.md", "docs/TACTICS-CATALOGUE.md"}
# Published manuscripts: their file:line locators cite an archived snapshot, so they stay byte-identical
# and a correction goes to their ERRATA (the helm's scope of condition 5, 10-27). Declared here; the two
# word roads below (the file's own clause, a sibling ERRATA's) catch one that is not declared yet.
PUBLISHED = ("papers/witness/main.tex",    # Zenodo snapshot; "citations refer to the archived snapshot"
             "papers/flagship/main.tex")   # its ERRATA: "kept as submitted"
PIN_PHRASE = "citations refer to the archived snapshot"
ERRATA_PHRASES = ("kept as published", "kept as submitted")
PINS_FILE = ".rekey-pins"   # declared pins, one TAB-separated row each: page, phrase, scope, tier (XF, 11-05)
FOREIGN_TIER = "foreign"    # a row of this tier declares a cite of another project's file, or of another commit's tree: page, cite text, `cite`, foreign
NOT_PIN_TIER = "not-a-pin"  # a row of this tier records a page that names a tree, was read, and is NOT a pin: page, reason, `page`, not-a-pin
# THE TREE NEEDLES: a line of a `.md` page that NAMES A TREE. Run on the line with backticks, asterisks and underscores
# removed and whitespace flattened, JOINED WITH THE NEXT LINE (a hard wrap must not hide a phrase); a match counts for the
# line it starts on. A hit is a QUESTION, not a pin: a page can name a sha for something other than its numbers.
_SHA = r"[0-9a-f]{7,40}\b"
TREE_NEEDLES = [re.compile(p, re.I) for p in (
    r"\bHEAD\b.{0,12}?\b" + _SHA,                                    # HEAD = <sha>, HEAD `<sha>`
    r"(?:@|\bat|\bbranch)\s+(?:salt\s+)?main\b",                    # @ main, at main, branch main
    r"\bas of\s+(?:HEAD|commit|" + _SHA + ")",                      # as of HEAD, as of commit, as of <sha>
    r"\b(?:current|valid)\s+(?:at|against)\s+(?:HEAD|main)\b",      # (line numbers) current at HEAD: a pinned page says this
    r"\b(?:read|verified|re-verified|scouted|harvested|checked|pinned|taken|measured)\s+(?:at|against)\s+"
    r"(?:salt\s+)?(?:main\s+|HEAD\s+|commit\s+)?" + _SHA,            # read at (salt) (main) <sha>
    r"\bbase\b[^.]{0,60}?\b(?=[0-9a-f]*\d)(?=[0-9a-f]*[a-f])[0-9a-f]{7,12}\b",   # Base (commit) at freeze: <sha>
    r"\b(?:tree|read|scout|harvest|verified|numbers)\b.*?\b(?:commit|at)\s+" + _SHA,          # a reading word, then
    r"\b(?:commit|at)\s+" + _SHA + r".*?\b(?:tree|read|scout|harvest|verified|numbers)\b",   # `at <sha>`; or before it
    r"\bworking tree\b",
    r"\bAFTER\s+" + _SHA + r"\s+LANDED")]


def tree_line(text):
    """(1-based line, its flattened text) of the FIRST line of `text` a tree needle hits, or None."""
    L = [" ".join(re.sub(r"[`*_]", "", ln).split()) for ln in (text or "").split("\n")]
    for i, ln in enumerate(L):
        s = ln + " " + (L[i + 1] if i + 1 < len(L) else "")
        if any(m.start() < max(1, len(ln)) for p in TREE_NEEDLES for m in p.finditer(s)):
            return i + 1, ln
    return None
READS_FILE = ".rekey-reads"  # cites a non-author has read, one TAB-separated row of nine cells each (A READ CITE, above)
TEXT = (".lean", ".md", ".tex", ".tsv", ".py", ".txt", ".yml")
LIMITS = ("LIMITS: .lean targets only; forms Leaf.lean:N and :N–M / :N-M, and a list Leaf.lean:N, :K as ONE cite; "
          "the short form Leaf:N / `Leaf`:N / `Leaf` :N for a unique leaf (not Leaf :N, not Dir/Leaf:N); "
          "the parenthesised form `Leaf.decl` (:N) / `Leaf.decl` (`:N`) / `Leaf` (:N) / `Leaf.decl (:N)` for a unique leaf (one space before the parenthesis; not unbackticked, not `Leaf (:N)` with no declaration, not (Leaf.lean :N)); "
          "a slash list Leaf.lean:N/K too; a list member without its colon or slash and prose line numbers are not read; this tool's own source is not read (its cites are quotations); a cite written fresh at HEAD is not checked; content equality is "
          "per line (a line whose meaning moved but whose text did not is not caught); a record is re-hashed only "
          "under --apply (a re-key made by hand, read DONE, leaves its records to the prose check); a line "
          "changed only by this tool's re-key of a cite inside it counts as unchanged (NESTED), and so does a line whose "
          "only change is a self cite `name` (:N) repaired to the keyword line of the one declaration of that name in "
          "its file at HEAD (REPAIRED; any other hand number is an edit); a cite already WRONG at "
          "BASE moves with its line and stays wrong (the map is faithful to the number, not to the name the sentence "
          "gives: salt #636, QUEUE-ARCHIVE :5654 and :1586); a BARE member is printed, never rewritten, read only through "
          "its paragraph's next 3 lines and only up to the next named cite (a `Word :N` stops it only when Word is a .lean stem), "
          "owned by the LAST cite this run matched before it: never printed when it is that cite's own number, printed once "
          "when that cite lists it, and not printed when that cite reads no members (a cite read REPORTED or PINNED "
          "and a run-on list read none: the cite's own row or its pin carries the sentence; an AMBIGUOUS cite reads its members "
          "on each candidate file this edit touched that kept or moved the cite's own line, one row per such file; a cite of a file "
          "this edit did not touch still lends its number and the members after it to the cite before it), and mapped on the file the name right before "
          "it gives, else on the cite's file (a member already wrong at BASE prints its moved line, not the name's: salt #641, "
          ":6062 _gk_kwide); a HAND range is checked at its two endpoints only, never its interior; an INTERIOR "
          "range is not checked at all: its endpoints did not move and its interior changed, so rc 0 says nothing about "
          "whether it still spans what its sentence means (read each printed INTERIOR row by hand); a GONE cite is "
          "decided inside its own citing file only: a sentence MOVED to another file takes its stale cite with it "
          "unread (a cite written fresh at HEAD is not checked), a citing file deleted or renamed stays REPORTED, a "
          "cite into a renamed or deleted TARGET stays REPORTED, one of two identical cites removed stays REPORTED, a "
          "list that runs on (`:N, K` / `:N/:K`) is never cleared, even when its sentence was deleted whole, and a "
          "deleted sentence that also cites a SHIFTED (not edited) line is cleared only for its edited-line cite (the "
          "shifted one stays RE-KEYED, or REPORTED under --apply); a bare member of a cleared cite's sentence is "
          "checked by COUNT, a text heuristic: the cite stays REPORTED while HEAD's citing file carries that moved "
          "`:N` more often than BASE did less the cleared cites that carried it, so the same `:N` removed elsewhere in "
          "the file can clear it, one written fresh elsewhere can hold it, and a member kept in a form BARE does not "
          "read (prose `line N`) is not seen; the own number of a later cite this run matched is that cite's and holds "
          "nothing, but a member AFTER such a later cite still holds the cleared cite (the nearest cite is a guess, and "
          "this hold is not cleared on a guess), and so does the number of a later cite of a file this edit did not "
          "touch; a moved member of a cleared cite that those counts read as not standing "
          "never holds the run, re-keyed by hand right or wrong: it is PRINTED as a BARE row unless HEAD's citing file "
          "carries its re-key more often than BASE did, by COUNT again, so a sentence deleted whole prints it too (and "
          "so do the two cleared cases just named: the same `:N` removed elsewhere, the member kept as prose), a "
          "re-key of the same number written elsewhere in the file hides it, and a member whose own line was edited "
          "is always printed; a BARE member's file is the one its NAME gives: the ONE backticked token right before it "
          "(the line above counts), a file when it ends in .lean, else matched by its last dotted component against the "
          "declaration lines of the tracked .lean files at BASE (the keyword first on its line; a `have`, a structure "
          "field and a name the sentence gives in words are not seen): the file its qualified stem gives if that file "
          "declares it, else the cite's file, else the citing file, else the one file that declares it, else `file "
          "unresolved` with the cite's file as an IF; a resolved member is classed on ITS file's map, and reads `stands "
          "as written`, with no number, where that file kept the line or this edit did not touch it (a file past whose "
          "end it points is not checked then); the name decides the FILE only: nothing checks that the number is a line "
          "of that declaration; a member with no such token, a member after an AMBIGUOUS cite and a moved member of a "
          "GONE cite are mapped on the cite's file as before; and a member with no head cite of an edited file within "
          "3 lines above it is read by no run, whatever its own file did; a SELF cite `name` (:N) is read only in an "
          "edited .lean file that declares the name once at BASE with N on that keyword line, and is keyed by the NAME, "
          "never by the line map: it goes to the keyword line of the one declaration of that name at HEAD, so a "
          "declaration renamed away or declared twice at HEAD is REPORTED while its cite stands, or while HEAD's file cites "
          "that name at another number more often than BASE did (each number is counted alone); one that was off its "
          "declaration at BASE, a range, a list, and a name the file declares twice are NOT read and not printed "
          "(counted SELF-OFF: they can still print as BARE members of a cite above them); a declaration quoted in a "
          "comment is not one (a `\"` inside a comment opens no string, nor does the char literal `'\"'`; a raw string "
          "`r#\"…\"#` is lexed as an ordinary one, and the tree has none); three more spellings of a self cite are not read and not counted: the number in its "
          "own backticks (`name` (`:N`)), the parenthesis inside them (`name (:N)`), and words between the name and "
          "the number (`name` (stated, :N)); an extra copy of a moved self cite written fresh at HEAD with the right "
          "number leaves the moved ones RE-KEYED, not DONE (texts are counted); a name declared in a "
          "namespace block is matched by its last component, so two declarations sharing it are `twice`; the forms "
          "`name`:N and `name` :N are not read as cites; and the same form naming a declaration of ANOTHER file is "
          "read only as a BARE member; a READ cite is as good as its reader: the gate checks that the row names a cite that "
          "stands, a line that exists and two different names, never that the line is the right one or that the reader "
          "read it; its two hashes mask every `:N`, so a number changed beside the cite or inside the target line does "
          "not undo the read, and a cite moved after it onto a second line of the same text is not seen; a sentence is hashed "
          "only as far as the lines next to its cite; which line a NONE row is signed on is its reader's word; a row counts as new when BASE does not hold it, so a run from an older BASE reads rows "
          "that were spent long ago and can refuse them; and a SELF cite by its bare name is never "
          "taken by a row: put its number right (one that carries its file's stem, `S.name` (:N) in S.lean, is a cite of that file: "
          "a row takes it).")


LAST = {}                     # the last --apply's record verdicts (read by the self-test)


def git(root, *a):
    r = subprocess.run(["git", "-C", root, *a], capture_output=True, text=True, encoding="utf-8")
    if r.returncode:
        raise RuntimeError(f"git {' '.join(a)}: {r.stderr.strip()}")
    return r.stdout


BLOB = re.compile(rb"[0-9a-f]{40,64} blob ([0-9]+)\n")     # the header `git cat-file --batch` prints before a file's bytes
_READER = []            # [root, process]: the one `git cat-file --batch` that `show` keeps, for the repository it read last


def _reader(root):
    """The running `git cat-file --batch` of `root`. One process answers every `show` of a repository: with one `git show`
    a file, a census of this tree started about 1,800 processes, and the self-test 6,801 (60 of its 76 s, 2026-12-23)."""
    if _READER and (_READER[0] != root or _READER[1].poll() is not None):
        _READER[1].stdin.close()
        _READER[1].stdout.close()
        _READER[1].wait()
        _READER.clear()
    if not _READER:
        _READER[:] = [root, subprocess.Popen(["git", "-C", root, "cat-file", "--batch"], stdin=subprocess.PIPE,
                                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)]
    return _READER[1]


def show(root, rev, path):
    """The text of the file `path` at `rev`, or None if `rev` holds no such file (a directory is none). The process looks a
    ref up at each question, so a commit made between two calls is seen. Line ends are read as `git show` in text mode read
    them: CRLF and a lone CR are one newline."""
    if "\n" in f"{rev}{path}":
        return None                                  # one question a line: `git ls-tree` quotes such a name in any case
    p = _reader(root)
    p.stdin.write(f"{rev}:{path}\n".encode("utf-8", "surrogateescape"))
    p.stdin.flush()
    head = p.stdout.readline()
    if not head:
        raise RuntimeError(f"git cat-file --batch ended in {root} at {rev}:{path}")
    m = BLOB.fullmatch(head)
    if not m:
        other = re.fullmatch(rb"[0-9a-f]{40,64} [a-z]+ ([0-9]+)\n", head)
        if other:                                    # a tree or a commit: its bytes follow and must be read past
            p.stdout.read(int(other.group(1)) + 1)
        return None
    n = int(m.group(1))
    raw = p.stdout.read(n + 1)
    if len(raw) != n + 1:                            # a damaged object: git prints the header, then dies in its bytes
        raise RuntimeError(f"git cat-file --batch ended in {root} within {rev}:{path}: {len(raw)} of {n} bytes")
    return raw[:-1].decode("utf-8", "replace").replace("\r\n", "\n").replace("\r", "\n")


MOVE_MIN = 16           # a moved line maps only if its stripped text is at least this long


def line_map(old: str, new: str) -> dict:
    """base line -> head line. Lines in an `equal` block map by position. A line the differ left unmatched
    (a MOVE: salt #629, a body moved above its docstring, so the docstring sat on opposite sides of the matched
    body) maps to its head line when its text occurs EXACTLY ONCE in each file, is at least MOVE_MIN characters
    stripped. A duplicated, short or edited line still has no head line. (The `taken` test is a belt, not a
    condition: a text unique in both files cannot have its head twin inside an equal block, whose base line would
    be a second copy; paper's read of salt #633.)"""
    a, b = old.split("\n"), new.split("\n")
    m = {}
    for tag, i1, i2, j1, _ in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if tag == "equal":
            for k in range(i2 - i1):
                m[i1 + k + 1] = j1 + k + 1
    ca, cb = Counter(a), Counter(b)
    where = {t: j + 1 for j, t in enumerate(b) if cb[t] == 1}
    taken = set(m.values())
    for i, t in enumerate(a):
        if i + 1 in m or len(t.strip()) < MOVE_MIN or ca[t] != 1 or t not in where or where[t] in taken:
            continue
        m[i + 1] = where[t]
        taken.add(where[t])
    return m


ALONE = r"(?!,\s*[0-9]|/:[0-9])"     # not the head of a list that RUNS ON (RUNON)


def occ_re(cite, alone=False):
    # a bare cite must not match inside a longer path, a longer number, or the start of a range
    # ... nor the head of a LIST cite (`X.lean:5` inside `X.lean:5, :7` or `X.lean:5/7` is that list's, read as one cite)
    # `alone` (a SELF cite, whose run-on list is not read and has no row): nor the head of a list that runs on. Any other
    # form's run-on list IS a row under its head's text, so there the head counts
    return re.compile(r"(?<![A-Za-z0-9_./])" + re.escape(cite) + r"(?![0-9]|[–-][0-9]|,\s*:[0-9]|/[0-9])"
                      + (ALONE if alone else ""))


def flat(t):
    return " ".join((t or "").split())


def pin_road(root, rev, src, text, published):
    """Why a citing file is pinned at rev (None if it is not): declared, its own clause, or its ERRATA."""
    if src in published:
        return "declared"
    if src.endswith(".tex") and PIN_PHRASE in flat(text):   # a manuscript's clause, never code quoting it
        return "own clause"
    if src.rsplit("/", 1)[-1] == "main.tex":
        er = show(root, rev, (src.rsplit("/", 1)[0] + "/" if "/" in src else "") + "ERRATA.md")
        if any(ph in flat(er) for ph in ERRATA_PHRASES):
            return "ERRATA"
    return None


def declared_pins(root, rev):
    """{page: (phrase, scope, tier)} from PINS_FILE at rev ('#' lines and blank lines skipped). A row of tier
    `foreign` or `not-a-pin` is not a pin and is not returned here (`declared_foreign`, `declared_not_pins`)."""
    out = {}
    for ln in (show(root, rev, PINS_FILE) or "").split("\n"):
        if ln.strip() and not ln.startswith("#"):
            page, phrase, scope, tier = ln.split("\t")
            if tier not in (FOREIGN_TIER, NOT_PIN_TIER):
                out[page] = (phrase, scope, tier)
    return out


def declared_not_pins(root, rev):
    """{page: reason} from the PINS_FILE rows of tier `not-a-pin` at rev: pages that name a tree, were read, and are
    not pins (the second cell is the reason, free text; the third cell is `page`)."""
    out = {}
    for ln in (show(root, rev, PINS_FILE) or "").split("\n"):
        if ln.strip() and not ln.startswith("#"):
            page, reason, _scope, tier = ln.split("\t")
            if tier == NOT_PIN_TIER:
                out[page] = reason
    return out


def declared_foreign(root, rev):
    """{page: {cite text, ...}} from the PINS_FILE rows of tier `foreign` at rev: cites of ANOTHER PROJECT'S file
    that parse as a path of this repository. The second cell is the cite's exact text as this tool prints it
    (`BV/Defs.lean:368`), the third cell is `cite`. A page may carry several such rows, and a pin row as well."""
    out = {}
    for ln in (show(root, rev, PINS_FILE) or "").split("\n"):
        if ln.strip() and not ln.startswith("#"):
            page, cite, _scope, tier = ln.split("\t")
            if tier == FOREIGN_TIER:
                out.setdefault(page, set()).add(cite)
    return out


MASK = re.compile(r":\d+(?:[–-]\d+)?(?:(?:,\s*:?|/:?)\d+(?:[–-]\d+)?)*")
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*")
DAY = re.compile(r"\d{4}-\d{2}-\d{2}")


def read_sha(text):
    """The hash a read is bound to: the text whitespace-flattened, every `:N` (range, list) in it masked."""
    return hashlib.sha256(MASK.sub(":#", flat(text)).encode("utf-8")).hexdigest()[:12]


def place_sha(lines, i, j):
    """read_sha of the lines i to j (from 0) of a page and of the line next to them on each side (a blank one adds nothing to
    the hash): a wrapped sentence begins above its cite. A table row (`|`) stands alone, or every edit of a table would
    undo its reads."""
    if lines[i].lstrip().startswith("|"):
        return read_sha("\n".join(lines[i:j + 1]))
    return read_sha("\n".join(lines[max(i - 1, 0):j + 2]))


def carried(text, cite):
    """[(line number, place_sha of the line(s) it stands on, spans of a run-on tail)] for each place `text` carries `cite`."""
    out, lines = [], text.split("\n")
    for m in occ_re(cite).finditer(text):
        end, more = m.end(), []
        while True:
            t = RUNTAIL.match(text, end)
            if not t:
                break
            more.append((int(t.group(2)), int(t.group(4) or t.group(2))))
            end = t.end()
        a = text.count("\n", 0, m.start())
        out.append((a + 1, place_sha(lines, a, text.count("\n", 0, end)), more))
    return out


def cite_targets(cite, files):
    """[(file, [(lo, hi), ...])] for every tracked `.lean` file that the WHOLE of `cite` names, by the census's patterns."""
    out = []
    for f in files:
        leaf = f.rsplit("/", 1)[-1]
        if not leaf.endswith(".lean") or leaf[:-len(".lean")] not in cite:
            continue
        for pat in cite_res(leaf):
            m = pat.fullmatch(cite)
            if m and (not m.group(1) or f.endswith(m.group(1) + leaf)):
                out.append((f, [(int(m.group(2)), int(m.group(4) or m.group(2)))]
                            + [(int(x.group(2)), int(x.group(4) or x.group(2))) for x in MEMBER.finditer(m.group(5))]))
                break
    return out


def target_sha(root, head, files, cite, more):
    """(read_sha of the lines `cite` names at HEAD, None) or (None, why it names none). `more`: the spans of a run-on
    tail, hashed with the rest (past the file's end they count as empty: `X.lean:5, 2026` is no list)."""
    hit = cite_targets(cite, files)
    if len(hit) != 1:
        return None, (f"`{cite}` names {len(hit)} files: write the path" if hit else
                      f"`{cite}` is a self cite by its bare name, which no read takes: put its number right"
                      if SELF_RE.fullmatch(cite) else
                      f"`{cite}` names no tracked .lean file (spell it as this tool prints it)")
    f, spans = hit[0]
    lines = show(root, head, f).split("\n")
    if lines and not lines[-1]:
        lines.pop()
    for lo, hi in spans:
        if not 1 <= lo <= hi <= len(lines):
            return None, f"`{cite}`: {f} has {len(lines)} lines at HEAD, and no line or range {lo}–{hi}"
    named = "\n".join("\n".join(lines[lo - 1:hi]) for lo, hi in spans)
    if not named.strip():
        return None, f"`{cite}`: the line it names in {f} is blank at HEAD"
    return read_sha("\n".join([named] + ["\n".join(lines[max(lo, 1) - 1:hi]) for lo, hi in more])), None


def new_reads(root, base, head):
    """(rows of READS_FILE at HEAD that BASE does not hold, spent rows, refused lines [(id, page, why)])."""
    old = set((show(root, base, READS_FILE) or "").split("\n"))
    lines = [ln for ln in (show(root, head, READS_FILE) or "").split("\n") if ln.strip() and not ln.startswith("#")]
    ids = Counter(ln.split("\t")[0] for ln in lines)
    good, spent, bad = [], 0, []
    for ln in lines:
        if ln in old:
            spent += 1
            continue
        c = ln.split("\t")
        why = None
        if len(c) != 9 or not all(x.strip() for x in c):
            why = f"expected 9 TAB-separated cells, none empty; this row has {len(c)}"
        elif "?" in c[1:6]:
            why = "a `?` of the draft is left in it: write the cite as it stands at HEAD, or NONE, and its hashes"
        elif ids[c[0]] > 1:
            why = f"the id stands on {ids[c[0]]} lines: one row, one id"
        elif not NAME.fullmatch(c[6]) or not NAME.fullmatch(c[7]):
            why = f"author {c[6]!r} and reader {c[7]!r} must each name somebody"
        elif c[6].lower() == c[7].lower():
            why = f"the reader {c[7]!r} is the author"
        elif not DAY.fullmatch(c[8]):
            why = f"the date {c[8]!r} is not YYYY-MM-DD"
        elif c[3] == "QUOTE" and not c[1].endswith(".py"):
            why = "QUOTE is for a string of a .py file; a cite in prose names a line or is taken out"
        elif c[3] in ("NONE", "QUOTE") and c[5] != "-":
            why = f"{c[3]} names no line, so its target cell is `-`"
        if why:
            bad.append((c[0], c[1] if len(c) > 1 else "?", why))
        else:
            good.append(c)
    return good, spent, bad


STALE = ("REPORTED", "RE-KEYED")


def surplus(b, h, rows, src, moves=()):
    """k -> how many more times HEAD's page carries the cite text k than BASE, this run's own verdicts (DONE, HAND)
    and `moves` [(old cite, new cite or None)] explain. The base cite of a mended sentence must not stand (<= 0) and
    its new cite must be there (>= 0)."""
    delta = Counter()
    for r in rows:
        if r["src"] == src and r["cls"] in ("DONE", "HAND"):
            delta[r["cite"]] -= 1
            delta[r["new"]] += 1
    for old, new in moves:
        delta[old] -= 1
        if new:
            delta[new] += 1
    return lambda k: len(occ_re(k).findall(h)) - len(occ_re(k).findall(b)) - delta[k]


def mark_read(root, base, head, rows, cls):
    """Take each stale cite that a new row of READS_FILE covers (class READ); a new row that covers none, or whose
    claims do not hold at HEAD, is a REPORTED row of READS_FILE itself, so rc is 1 until it is mended or taken out."""
    good, spent, bad = new_reads(root, base, head)
    cls["SPENT"] = spent
    files = git(root, "ls-tree", "-r", "--name-only", head).split() if good else []
    by = {}
    for c in good:
        by.setdefault(c[1], []).append(c)
    for page, reads in by.items():
        b, h = show(root, base, page), show(root, head, page)
        if b is None or h is None:
            bad += [(c[0], page, f"the page is absent at {'BASE' if b is None else 'HEAD'}") for c in reads]
            continue
        free = [r for r in rows if r["src"] == page and r["cls"] in STALE and not r.get("pin")]
        paired = []
        for c in reads:
            r = next((r for r in free if r["cite"] == c[2]), None)
            if r is None:
                bad.append((c[0], page, f"no stale cite `{c[2]}` on that page is left for this row: take the row out"))
                continue
            free = [x for x in free if x is not r]
            paired.append((c, r, c[2] if c[3] in ("SAME", "QUOTE") else None if c[3] == "NONE" else c[3]))
        over = surplus(b, h, rows, page, [(r["cite"], now) for _, r, now in paired])
        used = Counter()
        for c, r, now in paired:
            why, spot = None, None
            if now is None:
                hl = h.split("\n")
                places = [(i + 1, place_sha(hl, i, i), []) for i in range(len(hl))]
            else:
                places = carried(h, now)
            here = [p for p in places if p[1] == c[4]]
            if now is not None and not places:
                why = f"the page does not carry `{now}` at HEAD"
            elif used[now, c[4]] >= len(here):
                why = (f"no line of the page hashes {c[4]} at HEAD" if now is None else
                       f"`{now}` stands on no line that hashes {c[4]}, or other rows took them all; at HEAD: "
                       + ", ".join(f"line {i} {sh}" for i, sh, _ in places[:6]))
            elif now != r["cite"] and over(r["cite"]) > 0:
                why = f"the page still carries `{r['cite']}`, which the row says is gone"
            elif now is not None and over(now) < 0:
                why = f"the page carries `{now}` fewer times than its rows and re-keys say"
            else:
                spot = here[used[now, c[4]]]
                used[now, c[4]] += 1
            if spot and now is None:
                line = h.split("\n")[spot[0] - 1]
                near = {r["target"]} | {f for f in files if f.endswith(".lean") and f.rsplit("/", 1)[-1][:-5] in line}
                fresh = sorted(k for f in near for k in set(target_cites(line, f)) if over(k) > 0)
                if fresh:
                    why = f"NONE, but its line {spot[0]} carries a cite BASE did not: `{fresh[0]}`; name it in the cell"
            elif spot and c[3] != "QUOTE":
                sha, why = target_sha(root, head, files, now, spot[2])
                if sha and sha != c[5]:
                    why = f"the line(s) `{now}` names hash {sha} at HEAD, and the read was of {c[5]}: read it again"
            if why:
                bad.append((c[0], page, why))
                continue
            cls[r["cls"]] -= 1
            cls["READ"] += 1
            for k, name in (("nested", "NESTED"), ("repaired", "REPAIRED")):   # they count KEPT or RE-KEYED rows only
                if r.get(k):
                    cls[name] -= 1
                    r[k] = False
            r.update(cls="READ", new=now or "(no number)", why=f"read by {c[7]}, {c[8]}; author {c[6]}; {READS_FILE} {c[0]}")
    for rid, page, why in bad:
        cls["REPORTED"] += 1
        rows.append(dict(src=READS_FILE, target=page, cite=rid, cls="REPORTED", new=None, nested=False, runon=False,
                         pin=True, why=f"row refused ({page}): {why}"))


def draft_reads(root, base, head, rows):
    """The rows of READS_FILE that would take what is stale now, for a reader to check and name: author, reader and
    date are `?`, which the gate refuses. A cite whose place at HEAD this tool cannot tell gets `?` there too."""
    files = git(root, "ls-tree", "-r", "--name-only", head).split()
    tag, out, used = git(root, "rev-parse", head).strip()[:8], [], Counter()
    for r in rows:
        if r["cls"] not in STALE or r.get("pin") or r.get("alone"):      # no read answers a pin question or a bare self cite
            continue
        b, h = show(root, base, r["src"]), show(root, head, r["src"])
        now, word, spot, sha = None, "?", None, None
        if b is not None and h is not None:
            over = surplus(b, h, rows, r["src"])
            fresh = sorted(k for k in set(target_cites(h, r["target"])) if over(k) > 0)
            if over(r["cite"]) >= 0:
                now, word = r["cite"], "SAME"
            elif len(fresh) == 1:
                now = word = fresh[0]
        if now:
            places = carried(h, now)
            spot = places[min(used[r["src"], now], len(places) - 1)] if places else None
            used[r["src"], now] += 1
        if spot:
            sha, why = target_sha(root, head, files, now, spot[2])
            if not sha and r["src"].endswith(".py") and word == "SAME":
                word, sha = "QUOTE", "-"
        out.append("\t".join((f"rk-{tag}-{len(out) + 1:02d}", r["src"], r["cite"], word, spot[1] if spot else "?",
                              sha or "?", "?", "?", "?")))
    return out


def pin_scope(text, phrase, scope):
    """The 1-based lines a declared pin covers. The phrase must occur EXACTLY ONCE, whitespace-flattened (a hard
    wrap cannot hide it); scope `page` is every line, `below` every line after the phrase, `next-block` the first
    non-blank block after the phrase's paragraph (the table a lead-in sentence introduces). Raises ValueError on an
    absent or repeated phrase. Ported from h2c's declared_pins.py (salt-cites sweep, 2026-11-05)."""
    flat_, idx, prev = [], [], True
    for ln, line in enumerate(text.split("\n"), 1):
        for ch in line + "\n":
            if ch.isspace():
                if not prev:
                    flat_.append(" "); idx.append(ln); prev = True
            else:
                flat_.append(ch); idx.append(ln); prev = False
    s, p = "".join(flat_), " ".join(phrase.split())
    k = s.find(p)
    if k < 0:
        raise ValueError("its phrase is absent")
    if s.find(p, k + 1) >= 0:
        raise ValueError("its phrase occurs more than once")
    lines, b = text.split("\n"), idx[k + len(p) - 1]
    if scope == "page":
        return set(range(1, len(lines) + 1))
    if scope == "below":
        return set(range(b + 1, len(lines) + 1))
    if scope == "next-block":
        i = b
        while i < len(lines) and lines[i].strip():
            i += 1
        while i < len(lines) and not lines[i].strip():
            i += 1
        j = i
        while j < len(lines) and lines[j].strip():
            j += 1
        if i == j:
            raise ValueError("no block follows its phrase")
        return set(range(i + 1, j + 1))
    raise ValueError("unknown scope " + scope)


def refusals(root, base, head, published=PUBLISHED):
    """Pinned manuscripts the diff BASE..HEAD edits: a re-key must never touch one."""
    out = git(root, "diff", "--name-only", base, head).split()
    return sorted(f for f in out if f.endswith(TEXT)
                  and pin_road(root, base, f, show(root, base, f), published))


# A list-form cite `Leaf.lean:N, :K–L, :J` is ONE cite: every `:K` after the first names a line of the same file
# (salt #570: a re-key of the first member alone left `XCeil.lean:152, :135` with a stale second member).
# A SLASH list `Leaf.lean:N/K/J` is the same one cite (paper's LOW on salt #572: `PriceTwo.lean:391/316` had its
# `/316` neither re-keyed nor REPORTED).
TAIL = r"((?:(?:,\s*:|/)\d+(?:[–-]\d+)?)*)"
MEMBER = re.compile(r"(,\s*:|/)(\d+)(?:([–-])(\d+))?")
RUNON = re.compile(r",\s*\d|/:\d")     # a member written without its colon, or `/:K`: not read
RUNON_LINE = re.compile(RUNON.pattern + r"|,\s*$")     # ... where one LINE is read: the list may go on below
RUNTAIL = re.compile(r"(,\s*|/:)(\d+)(?:([–-])(\d+))?")


def runon_kept(m, nb, mt, text, head_text):
    """A KEPT cite whose list runs on in a form not otherwise read (`X.lean:2,9`, `X.lean:2/:9`): map those
    members too (paper on salt #627: the read member KEPT hid an unread one that moved). All kept: KEPT. One moved
    or edited: REPORTED, unless HEAD's citing file already carries the whole list re-keyed and not the old one
    (DONE, a hand fix). Returns (class, rewritten cite or None, why or None)."""
    at, parts, old_tail, new_tail, moved = mt.end(), [], "", "", False
    while True:
        rm = RUNTAIL.match(text, at)
        if not rm:
            break
        a = int(rm.group(2)); b = int(rm.group(4)) if rm.group(4) else a
        c, new = span_class(m, nb, a, b, rm.group(3) is not None)
        if c != "KEPT":
            moved = True
        if c in ("KEPT", "RE-KEYED") and new_tail is not None:
            new_tail += rm.group(1) + str(new[0]) + (f"{rm.group(3)}{new[1]}" if rm.group(3) else "")
        else:
            new_tail = None                     # an edited or past-the-end member: no rewrite exists
        old_tail += rm.group(0)
        at = rm.end()
    if not moved:
        return "KEPT", mt.group(0), None
    old, new = mt.group(0) + old_tail, (mt.group(0) + new_tail) if new_tail is not None else None
    if new is not None and head_text is not None and occ_re(new).search(head_text) and not occ_re(old).search(head_text):
        return "DONE", new, "the unread list members were re-keyed at HEAD"
    return "REPORTED", None, "the list runs on past the members this tool reads, and one of those moved"



# A BARE member: a `:N` (or `:N–M`) LATER in the cite's sentence, after other words (`X.lean:5025 · :5332 _gk`), which
# no form above reads as the cite's own. h2c on salt #636 (merged) and on #641/#642: the cycle moved the head cite and
# left these, so the sentence cited one file at two trees. Read from the cite's end through the rest of its line and up
# to BARE_LINES more lines (to a blank line), stopping at the next NAMED cite (a member after it is that cite's).
BARE = re.compile(r"(?<![A-Za-z0-9_.\]/:])(:)(\d+)(?:([–-])(\d+))?(?![0-9:])")
NAMED_ANY = re.compile(r"(?:[A-Za-z0-9_./-]+\.(?:lean|md|txt|py|tex|tsv|json|yml|sh)`?:\d)"
                       r"|(?:(?<![A-Za-z0-9_])([A-Z][A-Za-z0-9_]*)`? ?:\d)")   # group 1: a SHORT-form word, kept only if a stem
BARE_LINES = 3


def bare_region(text, mt, stems=None):
    """The text after cite match `mt` that bare members are read from: from `mt.end()` through the rest of the cite's
    line and up to BARE_LINES more lines of its paragraph, cut at the next NAMED cite."""
    end = text.find("\n", mt.end())
    end = len(text) if end < 0 else end
    for _ in range(BARE_LINES):
        nxt = text.find("\n", end + 1)
        nxt = len(text) if nxt < 0 else nxt
        if end >= len(text) or not text[end + 1:nxt].strip():
            break
        end = nxt
    region = text[mt.end():end]
    for stop in NAMED_ANY.finditer(region):         # a capitalised word stops the region only if it is a `.lean` stem
        if stop.group(1) is None or stems is None or stop.group(1) in stems:   # (paper on #643: `Lemma :15`, `C :17`)
            region = region[:stop.start()]
            break
    return region


def bare_moved(m, nb, text, mt, stems=None):
    """(region, [(match in region, class, new member or None)]): the text after cite match `mt` that bare members
    are read from (it starts at `mt.end()`), and the bare `:N` members in it whose line this edit moved or edited
    (RE-KEYED / REPORTED by `span_class`). KEPT and past-the-end members are not listed."""
    region = bare_region(text, mt, stems)
    moved = []                                      # (match, class, new member or None)
    for bm in BARE.finditer(region):
        a = int(bm.group(2)); b = int(bm.group(4)) if bm.group(4) else a
        c, new = span_class(m, nb, a, b, bm.group(3) is not None)
        if c in ("RE-KEYED", "REPORTED"):
            moved.append((bm, c, (":" + str(new[0]) + (f"{bm.group(3)}{new[1]}" if bm.group(3) else "")) if new else None))
    return region, moved


def bare_members(m, nb, text, mt, head_text, rep, stems=None):
    """[(place in `text`, member text, class, new member or None)] for the bare `:N` members after cite match `mt`
    whose line this edit moved or edited (`bare_moved`), less any member HEAD already carries re-keyed after the same
    words (a hand fix: DONE). The place is the member's colon, which `census` uses to say WHOSE member it is."""
    region, moved = bare_moved(m, nb, text, mt, stems)

    def rebuilt(upto):                              # region[:upto] with every moved member before it re-keyed
        out, at = [], 0
        for bm, _, newm in moved:
            if bm.end() > upto:
                break
            out += [region[at:bm.start()], newm or bm.group(0)]; at = bm.end()
        return "".join(out) + region[at:upto]
    out = []
    for bm, c, newm in moved:
        if newm and head_text is not None and any(h + rebuilt(bm.end()) in head_text
                                                   for h in {mt.group(0), rep or mt.group(0)}):
            continue                                # HEAD carries it re-keyed after the same words: DONE
        out.append((mt.end() + bm.start(), bm.group(0), c, newm))
    return out


# THE MEMBER'S FILE. A bare member carries no file, and the cite before it is only the nearest one: a census of the
# bare members in Lean comments at salt main f6a31934 (h2c, 2026-12-01) found 36 of 221 numbers to be lines of a file
# that is NOT that cite's (the citing file itself 21, a file a qualified name gives 8, the one file declaring the name
# 7). For such a member the BARE row offered a number of the wrong file: at 36948511..e11a0c8a, Salt/MR/V7A.lean:35's
# `(:448)`, the keyword line of a NumeralKq.lean theorem named right before it, printed `-> :437` on ZeroFreeReal.lean's
# map (the hand re-key wrote 242, the theorem's line, against the row). The sentence usually NAMES what the number is a
# line of: a backticked token right before it. So a member with such a token is classed on the file the token gives,
# and the row says which file that is and why.
DECL = re.compile(r"\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|axiom|opaque)\s+([^\s:({\[⦃]+)")
DECL_GREP = "(theorem|lemma|def|abbrev|instance|structure|inductive|class|axiom|opaque)[[:space:]]"


def declared_names(root, rev):
    """{last dotted component of a declared name: {file, ...}} over the tracked `.lean` files at `rev`, from one
    `git grep` of declaration lines (DECL: the keyword at the line's start, after modifiers and one attribute block).
    A name declared inside a `namespace` block is known by its last component only, which is how a member's name is
    matched too. Not read: a declaration whose keyword is not first on its line, `have` names, structure fields."""
    r = subprocess.run(["git", "-C", root, "grep", "-a", "-z", "-E", "-e", DECL_GREP, rev, "--", "*.lean"],
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
    if r.returncode not in (0, 1):                  # 1: no line matched
        raise RuntimeError(f"git grep (declared names): {r.stderr.strip()}")
    out = {}
    for ln in r.stdout.split("\n"):
        path, sep, body = ln.partition("\0")
        dm = DECL.match(body) if sep and path.startswith(rev + ":") else None
        name = dm.group(1).split(".{")[0].rstrip(".") if dm else ""
        if name:
            out.setdefault(name.rsplit(".", 1)[-1], set()).add(path[len(rev) + 1:])
    return out


def name_before(lead):
    """The backticked token right before a bare member, or None. `lead` is the region's text up to the member: it is
    flattened (so the token may end the line above the member) with `--` comment leaders dropped. Read: a closed token
    at most six characters of space, `(` or backtick before the member (`` `X.decl` (:N) ``, `` `X.decl`:N ``), or the
    one token of a backtick still open (`` `X.decl :N` ``). ONE token, and never one holding a colon, a comma or a
    parenthesis (a cite, a list, a signature)."""
    lead = " ".join(re.sub(r"(?m)^\s*--+", " ", lead).split())
    t = re.search(r"`([^`]+)$", lead) if lead.count("`") % 2 == 1 else None
    if not (t and " " not in t.group(1)):
        t = re.search(r"`([^`\s]+)`[ (`]{0,6}$", lead)
    name = t.group(1) if t else ""
    return name if re.fullmatch(r"[^\s`(),;:]+", name) and re.search(r"[A-Za-z_]", name) else None


def member_file(name, f, src, decls, lean_files, by_stem):
    """(file, clause) for the file the NAME before a bare member gives, or (None, clause) when it gives none. `f` is
    the file of the cite before the member, `src` the citing file. In order: a token ending in `.lean` is that file
    (one tracked file of that path or leaf); a qualified name `Stem.x` whose stem is a tracked file's: the ONE file of
    that stem that declares `x`, or the citing file when it is one of several, else none of them (a name
    qualified by another file's stem is never the cite's or the citing file's by default); the cite's file, if it
    declares the last component; the citing file, if it does; the one file that does."""
    raw = name.lstrip("…").rstrip(".")
    if raw.endswith(".lean"):
        c = [x for x in lean_files if x == raw or x.endswith("/" + raw)]
        return (c[0], f"`{raw}` is the file {c[0]}") if len(c) == 1 else (None, f"{len(c)} tracked files are `{raw}`")
    last = raw.rsplit(".", 1)[-1]
    files = decls.get(last, set())
    if "." in raw:
        q = by_stem.get(raw.rsplit(".", 1)[0].rsplit(".", 1)[-1], ())
        named = [x for x in q if x in files]
        if len(named) > 1:
            named = [x for x in named if x == src]
            if not named:
                return None, f"{len(q)} files are named like the stem of `{raw}`, and more than one declares `{last}`"
        if named:
            return named[0], f"`{raw}` is declared in {named[0]} (the file its qualified name gives)"
        if q and len(files) > 1:
            return None, f"no file named like the stem of `{raw}` declares `{last}`, and {len(files)} others do"
    if f in files:
        return f, f"`{last}` is declared in {f} (the cite's file)"
    if src in files:
        return src, f"`{last}` is declared in {src} (the citing file)"
    if len(files) == 1:
        g = next(iter(files))
        return g, f"`{last}` is declared in {g} (the one file that declares it)"
    return None, (f"{len(files)} files declare `{last}`" if files else f"no tracked .lean file declares `{last}`")


def bare_by_name(f, src, maps, nbase, text, mt, head_text, rep, stems, whose):
    """The BARE rows of a cite `mt` of file `f` standing in citing file `src`, each member classed on the file its
    NAME gives: [(place in `text`, member text, file, new member or None, stands, why)]. `whose(name, f, src)` is
    `member_file` over the declared names at BASE. A member is listed when the cite's file OR its own file moved or
    edited its line:
      no name before it, or a name that gives no file: the cite's file, as `bare_members` reads it (an IF);
      a name that gives the cite's file: the same row, with the reason;
      a name that gives ANOTHER file: that file's class and number. Where that file kept the line, or this edit did
        not touch the file, the row reads `stands as written` and carries NO number: the cite's file moved a line of
        that number, and the member is not that line.
    A member HEAD already carries re-keyed (to the number printed here) after the same words is not listed: DONE."""
    region = bare_region(text, mt, stems)
    live, cand = ("RE-KEYED", "REPORTED"), []
    for bm in BARE.finditer(region):
        a = int(bm.group(2)); b = int(bm.group(4)) if bm.group(4) else a
        ranged = bm.group(3) is not None
        member = lambda new: (":" + str(new[0]) + (f"{bm.group(3)}{new[1]}" if ranged else "")) if new else None
        cf, newf = span_class(maps[f], nbase[f], a, b, ranged)
        lead = region[:bm.start()]
        cut = mt.group(0).startswith("`") if mt.group(0).count("`") % 2 else lead[:1] == "`" and "`" not in mt.group(0)
        name = name_before(lead.replace("`", "", 1) if cut else lead)      # the cite's own closer, when it stands in `lead`
        g, clause = whose(name, f, src) if name else (None, None)
        if g is None or g == f:
            if cf in live:
                why = ("a bare member after the cite; "
                       + ("" if name is None else f"file unresolved: {clause}; " if g is None else f"{clause}: {cf}; ")
                       + (f"IF it means {f}: {cf}; " if g is None else "") + "key it by its name or its writing commit")
                cand.append((bm, f, member(newf), False, why))
            continue
        cg, newg = span_class(maps[g], nbase[g], a, b, ranged) if g in maps else ("UNTOUCHED", None)
        if cf not in live and cg not in live:
            continue
        there = {"RE-KEYED": "RE-KEYED there", "REPORTED": "its line there was edited: read by hand",
                 "INTERIOR": "a range edited inside there: read by hand",
                 "PRE-STALE": "past that file's end at BASE: read by hand", "KEPT": "it stands as written there",
                 "UNTOUCHED": "this edit did not touch that file, so it stands as written"}[cg]
        cand.append((bm, g, member(newg) if cg == "RE-KEYED" else None, cg in ("KEPT", "UNTOUCHED"),
                     f"a bare member after a cite of {f}, but {clause}: a line of {g}, {there}; never key it on {f}'s map"))

    def rebuilt(upto):                              # region[:upto] with every listed member before it re-keyed
        out, at = [], 0
        for bm, _, newm, _, _ in cand:
            if bm.end() > upto:
                break
            out += [region[at:bm.start()], newm or bm.group(0)]; at = bm.end()
        return "".join(out) + region[at:upto]
    out = []
    for bm, g, newm, stands, why in cand:
        if newm and head_text is not None and any(h + rebuilt(bm.end()) in head_text
                                                   for h in {mt.group(0), rep or mt.group(0)}):
            continue                                # HEAD carries it re-keyed after the same words: DONE
        out.append((mt.end() + bm.start(), bm.group(0), g, newm, stands, why))
    return out


# THE SELF CITE `` `name` (:N) `` in a `.lean` file that itself declares `name`: the docstring habit of naming a
# declaration of the same file and then its line (`` `m4_wave_exit` (:410), at the lever. ``). No form above reads it:
# `name` is no file's stem. At salt main 17565d08, 460 such numbers stand in `.lean` files and 278 of them are off the
# declaration they name (h2c's census, 2026-12-01): the file grew above them and no run ever moved them. It is read
# here BY NAME, not by line map: while its number is the keyword line of the one declaration of that name in the file
# at BASE, it is re-keyed to the keyword line of the one declaration of that name at HEAD. Group 1 is the (always
# empty) prefix, as in `paren_re`.
SELF_RE = re.compile(r"(?<![A-Za-z0-9_./])()`[^`\s(),;:]+` \(:(\d+)(?:([–-])(\d+))?" + TAIL)


CODE_TOKEN = re.compile(r'/-|-/|--|"')


def code_only(text):
    """A `.lean` text with every comment blanked and every line kept: `/- … -/` nests, `--` runs to its line's end, and a
    string literal is skipped (a `--` inside one is no comment). A statement QUOTED in a comment is not a declaration."""
    out, at, depth, i = [], 0, 0, 0
    while True:
        tk = CODE_TOKEN.search(text, i)
        if not tk:
            break
        t, s, i = tk.group(0), tk.start(), tk.end()
        if depth:                       # inside a block comment only the nesting counts: a `"` or `--` there is text
            if t == "/-":
                depth += 1
            elif t == "-/":
                depth -= 1
                if depth == 0:
                    out.append("\n" * text.count("\n", at, i)); at = i
        elif t == "/-":
            out.append(text[at:s]); at = s; depth = 1
        elif t == "--":                 # a line comment runs to its line's end: a `"` in it opens nothing
            end = text.find("\n", s)
            end = len(text) if end < 0 else end
            out.append(text[at:s]); at = i = end
        elif t == '"' and text[s + 1:s + 2] == "'" and (text[s - 1:s] == "'" or text[max(s - 2, 0):s] == "'\\"):
            i = s + 2                   # the char literals '"' and '\"' open no string
        elif t == '"':                  # a string in code: skip to its closing quote, past escapes
            j = s + 1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = min(j + 1, len(text))
    out.append("\n" * text.count("\n", at) if depth else text[at:])
    return "".join(out)


def decl_lines(text):
    """{last dotted component of a declared name: [its keyword lines, 1-based]} of one `.lean` text (DECL), its comments
    blanked first (`code_only`): a dropped declaration quoted in a comment gives its cite no line to go to."""
    out = {}
    for i, ln in enumerate(code_only(text or "").split("\n"), 1):
        dm = DECL.match(ln)
        name = dm.group(1).split(".{")[0].rstrip(".") if dm else ""
        if name:
            out.setdefault(name.rsplit(".", 1)[-1], []).append(i)
    return out


def gone_members(m, nb, text, mt, head_text, stems, spans):
    """For a self cite `mt` that HEAD dropped with its declaration, the bare members of its sentence whose line this edit
    moved or edited: ([`:N -> :K` of each that still stands], [(place, member, new) of each that neither stands nor is
    re-keyed]). By counts, like `mark_gone`. A `:N` inside another cite (`spans`, or a self cite) is that cite's."""
    taken = [*spans, *((x.start(), x.end()) for x in SELF_RE.finditer(text))]
    ms = [(mt.end() + bm.start(), bm.group(0), newm) for bm, _, newm in bare_moved(m, nb, text, mt, stems)[1]]
    ms = [x for x in ms if not any(a <= x[0] < b for a, b in taken)]
    was, now = (Counter(x.group(0) for x in BARE.finditer(t)) for t in (text, head_text))
    mine = Counter(t for _, t, _ in ms)
    stands = sorted({f"{t} -> {newm or 'read by hand'}" for _, t, newm in ms if now[t] > max(was[t] - mine[t], 0)})
    return stands, [x for x in ms if not (x[2] and now[x[2]] > was[x[2]])]


def self_last(mt):
    """The last dotted component of the name in a SELF_RE match."""
    return mt.group(0)[1:].split("`", 1)[0].lstrip("…").rstrip(".").rsplit(".", 1)[-1]


def self_rekey(mt, kb, kh):
    """A SELF_RE match `mt` in a file whose keyword lines are `kb` at BASE and `kh` at HEAD (`decl_lines`): None when it
    is NOT READ (a range or a list, a name the file declares not at all or more than once at BASE, or a number that is
    not that declaration's keyword line at BASE); else the keyword lines of that name at HEAD, as a list: one line is
    where the cite goes, none or several is a declaration gone or repeated."""
    last = self_last(mt)
    if mt.group(3) or mt.group(5) or kb.get(last) != [int(mt.group(2))]:
        return None
    return kh.get(last, [])


def hand_image(m, mt):
    """The endpoint image of a REPORTED RANGE cite (`X.lean:N–M`, no list members), or None. A range is REPORTED when a
    line INSIDE it was edited; its two endpoints can still map, and a by-hand re-key to that image is right and was read
    as stale on every run (math's salt #645: flags.md `M4BaseNarrow:259-493` -> `260-488`, `M4CoprimeSupply:408-637`
    -> `409-632`). `mark_hand` decides whether HEAD carries it. Only the ENDPOINTS are checked: whether the range still
    spans what its sentence means is the reader's, which is why the row is printed."""
    if not mt.group(3) or (mt.re.groups >= 5 and mt.group(5)):
        return None
    a, b = m.get(int(mt.group(2))), m.get(int(mt.group(4)))
    if a is None or b is None or a >= b:
        return None
    new = mt.group(0).split(":")[0] + f":{a}{mt.group(3)}{b}"
    return None if new == mt.group(0) else new     # unmoved endpoints: HEAD carrying it proves nothing


def cite_re(leaf):
    return re.compile(r"(?<![A-Za-z0-9_./])((?:[A-Za-z0-9_.]+/)*)" + re.escape(leaf) + r":(\d+)(?:([–-])(\d+))?" + TAIL)


# The SHORT form `Leaf:N` (no `.lean`, no directory), also written `` `Leaf`:N `` and `` `Leaf` :N ``: 394 live cites
# in Salt/ at main b9943609 (math's census, row 111), 60 of them stale before cut 1 and cut 2 fixed them by hand,
# because this tool read only `Leaf.lean:N`. Read only for a leaf ONE tracked `.lean` file has (no prefix can
# disambiguate it). Group 1 is the (always empty) prefix, so `resolve` reads both forms alike.
def short_re(leaf):
    stem = leaf[:-len(".lean")]
    return re.compile(r"(?<![A-Za-z0-9_./])()" + re.escape(stem) + r"(?:` ?)?:(\d+)(?:([–-])(\d+))?" + TAIL)


# The PARENTHESISED form `` `Leaf.decl` (:N) `` (also `` `Leaf.lean` (:N) `` and `` `Leaf` (:N) ``): a docstring names the
# declaration and then its line. 109 such cites in Salt/ at main 2faeb4e7, 52 of them stale (math's census, row 194),
# and salt #700 moved five more past a green gate (h2c's read). The match stops before `)`, so `resolve` rewrites
# `` `Leaf.decl` (:N `` by its text up to the colon, as for the other forms. Group 1 is the (always empty) prefix.
# Two more shapes of it: the number in its own backticks, `` `Leaf.decl` (`:N`) `` (34 such cites in Salt/ at main
# 616ce8bd, 21 of them off their declaration), and the parenthesis inside the backticks, `` `Leaf.decl (:N)` `` (7
# cites, 2 off). This tool read neither, so no edit ever moved them. The second needs a declaration name.
def paren_re(leaf):
    stem = leaf[:-len(".lean")]
    return re.compile(r"(?<![A-Za-z0-9_./])()`" + re.escape(stem)
                      + r"(?:(?:\.[^`\s]+)?` \(`?|\.[^`\s]+ \()" + r":(\d+)(?:([–-])(\d+))?" + TAIL)


@functools.lru_cache(maxsize=None)             # re keeps 512 patterns; an edit of 571 files needs 1,713
def cite_res(leaf):
    return (cite_re(leaf), short_re(leaf), paren_re(leaf))


def cites_in(leaf, text):
    """Every match in `text` of the three forms of `cite_res`, form by form. A form is searched only if a literal that each of
    its matches holds stands in the text: a search walks the whole page, and most pages carry a leaf's stem and no cite of it
    (47 of the 56 s of one census of this tree, 2026-12-23)."""
    stem = leaf[:-len(".lean")]
    full, short, paren = cite_res(leaf)
    if leaf + ":" in text:
        yield from full.finditer(text)
    if any(stem + c in text for c in (":", "`:", "` :")):
        yield from short.finditer(text)
    if "`" + stem in text:
        yield from paren.finditer(text)


def span_class(m, nb, lo, hi, ranged):
    """(class, new numbers) for ONE line or range `lo`(–`hi`) of a file with line map `m` and `nb` base lines."""
    nums = [lo] + ([hi] if ranged else [])
    span = [m.get(n) for n in range(lo, hi + 1)]
    new = [m.get(n) for n in nums]
    if hi > nb:
        return "PRE-STALE", None                    # past the base file's end: not this edit's
    if any(x is None for x in span) or (span and span[-1] - span[0] != hi - lo):
        if ranged and new == nums:                  # both endpoints map to THEMSELVES: the interior kept its count,
            return "INTERIOR", new                  # and the only image is the old cite (paper on salt #462)
        return "REPORTED", None                     # an edited, deleted or inserted line inside
    return ("KEPT" if new == nums else "RE-KEYED"), new


def resolve(m, nb, mt):
    """(class, rewritten cite or None) for a cite match `mt` into a file with line map `m` and `nb` base lines.
    A list cite is classed by its worst member (REPORTED, then PRE-STALE) and rewritten whole."""
    lo = int(mt.group(2)); hi = int(mt.group(4)) if mt.group(4) else lo
    parts = [(mt.group(0).split(":")[0] + ":", lo, hi, mt.group(3))]
    tail = mt.group(5) if mt.re.groups >= 5 else ""
    for mm in MEMBER.finditer(tail or ""):
        a = int(mm.group(2)); b = int(mm.group(4)) if mm.group(4) else a
        parts.append((mm.group(1), a, b, mm.group(3)))
    out, classes = [], []
    for lead, a, b, sep in parts:
        c, new = span_class(m, nb, a, b, sep is not None)
        classes.append(c)
        if new is not None:
            out.append(lead + str(new[0]) + (f"{sep}{new[1]}" if sep else ""))
    if "REPORTED" in classes:
        return "REPORTED", None
    if "PRE-STALE" in classes:
        return "PRE-STALE", None
    if all(c == "KEPT" for c in classes):
        return "KEPT", mt.group(0)
    if "INTERIOR" in classes:                       # beside a member that MOVED, the whole list is read by hand
        return ("INTERIOR", mt.group(0)) if all(c in ("KEPT", "INTERIOR") for c in classes) else ("REPORTED", None)
    return "RE-KEYED", "".join(out)


def self_token(mt):
    """The whole name in a SELF_RE match, as written (`Other.alpha`)."""
    return mt.group(0)[1:].split("`", 1)[0]


def self_texts(text, tok):
    """Counter of the SELF_RE texts of the name `tok` in `text`, a list that runs on taken whole (`foo` (:4, 9)): the texts
    whose counts say whether HEAD writes a number beside the name that BASE did not."""
    out = Counter()
    for m in SELF_RE.finditer(text):
        if self_token(m) == tok:
            at = m.end()
            while (rm := RUNTAIL.match(text, at) or MEMBER.match(text, at)):
                at = rm.end()
            out[text[m.start():at]] += 1
    return out


def self_blank(line, kh, at_head, own=lambda tok: True):
    """`line` with the number of every single SELF cite of a name the file declares exactly ONCE at HEAD (`kh`) written
    as `@`: in a BASE line whatever the number is (a repair may replace any number), in a HEAD line (`at_head`) only
    when the number IS that declaration's keyword line. A range, a list, a name declared twice or not at all, and a
    HEAD number that is not the keyword line stand as written, and so does a name `own` says is another file's. So a BASE line and a HEAD line blank to the same text
    exactly when they differ at most in self cites that HEAD carries on their declarations."""
    def sub(mt):
        k = kh.get(self_last(mt), [])
        if (mt.group(3) or mt.group(5) or RUNON_LINE.match(line, mt.end()) or len(k) != 1
                or (at_head and int(mt.group(2)) != k[0]) or not own(self_token(mt))):
            return mt.group(0)
        return mt.group(0).rsplit(":", 1)[0] + ":@"
    return SELF_RE.sub(sub, line)


def nested_map(root, base, head, edited, maps, nbase, leaves, kws=None, repaired=None, mine=lambda tok, src: True):
    """Extend `maps` (in place) through NESTED re-keys and return the (file, base line) pairs so mapped.
    A line that is still unmapped maps as REPAIRED (its pair is added to the set `repaired`, when one is given) if its
    head line is its base line with every self cite `name` (:N) standing ON the keyword line of the one declaration
    of that name at HEAD, whatever number it carried at BASE (`self_blank`): a cite repaired by hand to the line of
    the declaration it names leaves its sentence the line that was read. A hand number that is not that keyword line
    is an edit, as before (LOW 1 stands).

    A base line in a `replace` block maps to a head line when the head line equals the base line with every
    cite in it rewritten as this tool rewrites it (KEPT or RE-KEYED by `resolve`). So a line that changed ONLY
    because this tool re-keyed a cite inside it (h2c's case: XCeil moved, TierSBand's cite of XCeil re-keyed,
    FlatDoorAllGradesBand cites a TierSBand range around it) keeps its number, and a range around it is not
    REPORTED. Any other change, including a nested cite edited to a number the tool would not write, leaves the
    line unmapped (LOW 1 stands). Iterated to a fixed point, since a rewrite reads the other files' maps."""
    pats = {f: cite_res(f.rsplit("/", 1)[-1]) for f in edited}

    def rekeyed(line, owner=None):
        if kws and owner in kws:                    # a SELF cite of the line's own file, re-keyed by name (`self_rekey`)
            def sub_self(mt):
                if RUNON_LINE.match(mt.string, mt.end()):
                    return mt.group(0)              # a list that runs on: `census` does not read it
                if self_token(mt).startswith(owner.rsplit("/", 1)[-1][:-len("lean")]) or not mine(self_token(mt), owner):
                    return mt.group(0)              # the file's own stem (`paren_re` re-keys it below), or another file's name
                at_head = self_rekey(mt, *kws[owner])
                return mt.group(0).rsplit(":", 1)[0] + f":{at_head[0]}" if at_head and len(at_head) == 1 else mt.group(0)
            line = SELF_RE.sub(sub_self, line)
        for f in edited:
            leaf = f.rsplit("/", 1)[-1]

            def sub(mt, f=f, leaf=leaf):
                pre = mt.group(1)
                if (pre and not f.endswith(pre + leaf)) or (not pre and leaves[leaf] > 1):
                    return mt.group(0)
                c, rep = resolve(maps[f], nbase[f], mt)
                return rep if c in ("KEPT", "RE-KEYED") else mt.group(0)
            if leaf[:-len(".lean")] not in line:          # each form of `cite_res` carries the stem as written
                continue
            for pat in pats[f]:
                line = pat.sub(sub, line)
        return line

    texts = {f: (show(root, base, f).split("\n"), show(root, head, f).split("\n")) for f in edited}
    blocks = {f: [op for op in difflib.SequenceMatcher(None, *texts[f], autojunk=False).get_opcodes()
                  if op[0] == "replace"] for f in edited}
    via, grew = set(), True
    have = {f: set(maps[f].values()) for f in edited}       # a head line is one base line's, never two's
    while grew:
        grew = False
        for f in edited:
            a, b = texts[f]
            for _, i1, i2, j1, j2 in blocks[f]:
                ra = [rekeyed(x, f) for x in a[i1:i2]]
                for tag, p1, p2, q1, _ in difflib.SequenceMatcher(None, ra, b[j1:j2], autojunk=False).get_opcodes():
                    if tag != "equal":
                        continue
                    for k in range(p2 - p1):
                        n = i1 + p1 + k + 1
                        if n not in maps[f] and ra[p1 + k] != a[i1 + p1 + k] and j1 + q1 + k + 1 not in have[f]:
                            maps[f][n] = j1 + q1 + k + 1
                            have[f].add(maps[f][n])
                            via.add((f, n))
                            grew = True
                if not kws or f not in kws:
                    continue
                own = lambda tok, f=f: mine(tok, f)
                sa = [self_blank(x, kws[f][1], False, own) for x in ra]
                sb = [self_blank(x, kws[f][1], True, own) for x in b[j1:j2]]
                for tag, p1, p2, q1, _ in difflib.SequenceMatcher(None, sa, sb, autojunk=False).get_opcodes():
                    if tag != "equal":
                        continue
                    for k in range(p2 - p1):
                        n = i1 + p1 + k + 1
                        if n not in maps[f] and ra[p1 + k] != b[j1 + q1 + k] and j1 + q1 + k + 1 not in have[f]:
                            maps[f][n] = j1 + q1 + k + 1
                            have[f].add(maps[f][n])
                            if repaired is not None:
                                repaired.add((f, n))
                            grew = True
    return via


def census(root, base, head, published=PUBLISHED):
    out = git(root, "diff", "--name-status", "-M", base, head)   # -M: rename detection whatever the config
    edited = [ln.split("\t")[1] for ln in out.splitlines()
              if ln.startswith("M\t") and ln.endswith(".lean")]
    # a renamed .lean target: every cite of its OLD path is REPORTED (never skipped)
    renamed = [ln.split("\t")[1] for ln in out.splitlines()
               if ln[:1] in ("R", "D") and ln.split("\t")[1].endswith(".lean")]   # renamed or deleted
    files = git(root, "ls-tree", "-r", "--name-only", base).split()
    leaves = Counter(f.rsplit("/", 1)[-1] for f in files if f.endswith(".lean"))
    stems = {lf[:-len(".lean")] for lf in leaves}
    lean_files, by_stem, names = [x for x in files if x.endswith(".lean")], {}, {}
    real, code, owns = set(), {}, {}                  # names checked against the code, its declarations by file, `mine`
    for x in lean_files:
        by_stem.setdefault(x.rsplit("/", 1)[-1][:-len(".lean")], []).append(x)

    def whose(name, f, src):                          # the file a bare member's NAME gives (`member_file`); the declared
        if "at base" not in names:                    # names are read once, and only if a member carries a name
            names["at base"] = declared_names(root, base)
        last = name.lstrip("…").rstrip(".").rsplit(".", 1)[-1]
        if last in names["at base"] and last not in real:      # the grep reads lines, so a QUOTED declaration is in it
            real.add(last)
            names["at base"][last] = {x for x in names["at base"][last] if last in decls_of(x)}
        return member_file(name, f, src, names["at base"], lean_files, by_stem)

    def decls_of(x):
        if x not in code:
            code[x] = decl_lines(show(root, base, x))
        return code[x]

    def mine(tok, src):                               # is `tok` a name of `src` itself? (a bare name is)
        if "." not in tok.lstrip("…").rstrip("."):
            return True
        if (tok, src) not in owns:
            owns[tok, src] = whose(tok, None, src)[0] == src
        return owns[tok, src]
    maps = {f: line_map(show(root, base, f), show(root, head, f)) for f in edited}
    nbase = {f: show(root, base, f).count("\n") + 1 for f in edited + renamed}
    for f in renamed:
        maps[f] = {}
    kws = {f: (decl_lines(show(root, base, f)), decl_lines(show(root, head, f))) for f in edited}   # for the SELF cites
    fixed = set()
    via = nested_map(root, base, head, edited, maps, nbase, leaves, kws, fixed, mine)
    rows, cls, bare, seen = [], Counter(), [], {}
    pins = declared_pins(root, base)
    foreign = declared_foreign(root, base)
    notpin = declared_not_pins(root, base)
    for page in sorted((set(pins) | set(foreign) | set(notpin)) - set(files)):   # a row for a page BASE lacks is stale: say so (h2c on #634)
        cls["REPORTED"] += 1
        rows.append(dict(src=PINS_FILE, target=page, cite=page, cls="REPORTED", new=None,
                         why="declared pin's page is absent at BASE: fix or remove the row", nested=False, runon=False,
                         pin=True))
    for src in files:
        if src in GENERATED or src == SELF or not src.endswith(TEXT):
            continue
        text = show(root, base, src)
        if text is None:
            continue
        road = pin_road(root, base, src, text, published)
        scope, broken, head_src = None, None, None
        if src in pins and not road:
            try:
                scope = pin_scope(text, pins[src][0], pins[src][1])
            except ValueError as e:
                broken = f"declared pin broken ({PINS_FILE}): {e}; read the page again"
        for fc in sorted(foreign.get(src, ())):           # a foreign row must name a cite the page carries at BASE
            if not occ_re(fc).search(text):
                cls["REPORTED"] += 1
                rows.append(dict(src=PINS_FILE, target=src, cite=fc, cls="REPORTED", new=None,
                                 why="declared foreign cite stands nowhere on its page at BASE: fix or remove the row",
                                 nested=False, runon=False, pin=True))

        def cites():                                      # (target file, match, HEAD's keyword lines if a SELF cite)
            for f in edited + renamed:
                leaf = f.rsplit("/", 1)[-1]
                if leaf[:-len(".lean")] not in text:      # each form of `cite_res` carries the stem as written
                    continue
                for mt in cites_in(leaf, text):
                    if not mt.group(1) or f.endswith(mt.group(1) + leaf):
                        yield f, mt, None
            if src in kws:                                # SELF cites, after the forms above have filled `seen`: a
                taken = {s for s, _ in seen.get(src, ())}   # `Stem.decl` (:N) of this file's own stem is theirs
                for mt in SELF_RE.finditer(text):
                    at_head = self_rekey(mt, *kws[src])
                    if self_last(mt) not in kws[src][0] or mt.start() in taken:
                        continue
                    if not mine(self_token(mt), src):
                        continue                          # a file token, or a name another file's stem qualifies
                    if at_head is None or RUNON.match(text, mt.end()):
                        cls["SELF-OFF"] += 1              # off its declaration at BASE, or a range or a list: not read
                        continue
                    yield src, mt, at_head
        for f, mt, at_head in cites():
            leaf, pre = f.rsplit("/", 1)[-1], mt.group(1)
            seen.setdefault(src, []).append((mt.start(), mt.end()))   # every cite this run MATCHES, whatever its class
            if mt.group(0) in foreign.get(src, ()):   # declared another project's file: never a cite of this tree
                cls["FOREIGN"] += 1
                rows.append(dict(src=src, target=f, cite=mt.group(0), cls="FOREIGN", new=None,
                                 why=f"declared foreign ({PINS_FILE}): not a cite of the current tree", nested=False,
                                 runon=False))
                continue
            if road:
                cls["PINNED"] += 1
                rows.append(dict(src=src, target=f, cite=mt.group(0), cls="PINNED", new=None, road=road))
                continue
            if broken:
                cls["REPORTED"] += 1
                rows.append(dict(src=src, target=f, cite=mt.group(0), cls="REPORTED", new=None, why=broken,
                                 nested=False, runon=False, pin=True))
                continue
            if scope and text.count("\n", 0, mt.start()) + 1 in scope:
                cls["PINNED"] += 1
                rows.append(dict(src=src, target=f, cite=mt.group(0), cls="PINNED", new=None,
                                 road=f"declared pin ({pins[src][2]})"))
                continue
            if at_head is None and not pre and leaves[leaf] > 1:
                cls["AMBIGUOUS"] += 1
                c, rep = resolve(maps[f], nbase[f], mt)
                if c in ("RE-KEYED", "REPORTED"):     # printed, never rewritten, never counted stale
                    rows.append(dict(src=src, target=f, cite=mt.group(0), cls="AMBIGUOUS", new=rep,
                                     why=f"bare leaf shared by {leaves[leaf]} files; IF it means {f}: {c}; "
                                         f"write the path and it is read", nested=False, runon=False))
                if c in ("KEPT", "RE-KEYED", "INTERIOR"):   # its members, read on THIS candidate file like its own
                    if head_src is None:                    # number (owning them and reading none left a moved
                        head_src = show(root, head, src)    # member on no file: the second read of salt #876)
                    for at, mem, mc, newm in bare_members(maps[f], nbase[f], text, mt, head_src, rep, stems):
                        bare.append(dict(src=src, target=f, cite=f"{mt.group(0)} … {mem}", cls="BARE", new=newm,
                                         why=f"a bare member after a cite of a bare leaf shared by {leaves[leaf]} files; "
                                             f"IF it means {f}: {mc}; write the path, and key the member by its "
                                             "name or its writing commit", nested=False, runon=False, at=at,
                                         owner=mt.end()))
                continue
            if at_head is not None:                   # a SELF cite: keyed by its NAME, never by the line map
                if head_src is None:
                    head_src = show(root, head, src)
                why = None
                if len(at_head) == 1:                 # the one declaration of that name at HEAD: its keyword line
                    c = "KEPT" if at_head[0] == int(mt.group(2)) else "RE-KEYED"
                    rep = mt.group(0).rsplit(":", 1)[0] + f":{at_head[0]}"
                else:                                 # gone, or repeated: no line to give. If HEAD's file dropped
                    tok = self_token(mt)              # the cite too, it is not stale; a NEW number beside the name is
                    was, now = (self_texts(t or "", tok) for t in (text, head_src))   # ... a hand re-key to no line: each
                    c = ("REPORTED" if now[mt.group(0)] or any(now[k] > was[k] for k in now)   # number is counted, never
                         else "GONE")                 # their sum (an old off number dropped beside it hid a fresh one)
                    rep = None
                    why = (f"`{self_last(mt)}`, the declaration this cite names, is "
                           + ("gone from this file" if not at_head else f"declared {len(at_head)} times in this file")
                           + " at HEAD" + (": read by hand" if c == "REPORTED"
                                           else ", and HEAD's file no longer carries the cite: not stale"))
                    if c == "GONE":                   # its sentence is not read again: what of the moved members in it?
                        stands, owed = gone_members(maps[f], nbase[f], text, mt, head_src or "", stems, seen.get(src, ()))
                        if stands:
                            c, why = "REPORTED", (f"`{self_last(mt)}` is gone from this file with this cite, but a bare member of "
                                                  "the cite's sentence still stands and this edit moved or edited its line ("
                                                  + ", ".join(stands) + "): key the member by its name or its writing commit")
                        for at, mem, newm in owed if not stands else ():
                            bare.append(dict(src=src, target=f, cite=f"{mt.group(0)} … {mem}", cls="BARE", new=newm,
                                             why="a bare member of a self cite that went with its declaration: by counts it does "
                                                 "not stand as written, and HEAD does not carry its re-key more often than BASE "
                                                 "did: its sentence went too, or it was re-keyed by hand to another number",
                                             nested=False, runon=False, at=at, owner=mt.end()))
                cls[c] += 1
                rows.append(dict(src=src, target=f, cite=mt.group(0), cls=c, new=rep, nested=False, runon=False,
                                 img=None, alone=True, **({"why": why} if why else {})))
                if c in ("KEPT", "RE-KEYED"):
                    for at, mem, mf, newm, stands, bwhy in bare_by_name(f, src, maps, nbase, text, mt, head_src, rep,
                                                                        stems, whose):
                        bare.append(dict(src=src, target=mf, cite=f"{mt.group(0)} … {mem}", cls="BARE", new=newm,
                                         why=bwhy, stands=stands, nested=False, runon=False, at=at, owner=mt.end()))
                continue
            c, rep = resolve(maps[f], nbase[f], mt)
            runon = bool(RUNON.match(text, mt.end()))
            if c == "KEPT" and runon:
                c, rep, why = runon_kept(maps[f], nbase[f], mt, text, show(root, head, src))
                if why:
                    cls[c] += 1
                    rows.append(dict(src=src, target=f, cite=mt.group(0), cls=c, new=rep, why=why,
                                     nested=False, runon=False))
                    continue
            lo = int(mt.group(2)); hi = int(mt.group(4)) if mt.group(4) else lo
            img = hand_image(maps[f], mt) if c == "REPORTED" and not runon else None
            nest = c in ("KEPT", "RE-KEYED") and any((f, n) in via for n in range(lo, hi + 1))
            rpd = c in ("KEPT", "RE-KEYED") and any((f, n) in fixed for n in range(lo, hi + 1))
            cls[c] += 1
            cls["NESTED"] += nest
            cls["REPAIRED"] += rpd
            rows.append(dict(src=src, target=f, cite=mt.group(0), cls=c, new=rep, nested=nest, runon=runon, img=img,
                             repaired=rpd))
            if c == "REPORTED":                       # for mark_gone: (place in BASE, member, its re-key or None)
                rows[-1]["bare"] = [(mt.end() + bm.start(), bm.group(0), newm) for bm, _, newm
                                    in bare_moved(maps[f], nbase[f], text, mt, stems)[1]]
            if c in ("KEPT", "RE-KEYED", "INTERIOR"):
                if head_src is None:
                    head_src = show(root, head, src)
                for at, mem, mf, newm, stands, why in bare_by_name(f, src, maps, nbase, text, mt, head_src, rep,
                                                                   stems, whose):
                    bare.append(dict(src=src, target=mf, cite=f"{mt.group(0)} … {mem}", cls="BARE", new=newm,
                                     why=why, stands=stands, nested=False, runon=False, at=at, owner=mt.end()))
    for r in rows:                                    # a `:N` inside a matched cite is that cite's OWN number, so it is no
        if r.get("bare"):                             # member of a REPORTED cite before it: standing at HEAD, it held the
            r["bare"] = [x for x in r["bare"]         # cite REPORTED after HEAD dropped it (`mark_gone` (3)), rc 1
                         if not any(s <= x[0] < e for s, e in seen.get(r["src"], ()))]
    mark_done(root, base, head, rows, cls)
    mark_hand(root, base, head, rows, cls)
    mark_gone(root, base, head, rows, cls, renamed)
    # WHOSE MEMBER. The bare region stops at the next NAMED cite only, so it runs through a later cite of another form
    # (the parenthesised one above all), and a number came out under a cite it does not belong to. A `:N` belongs to the
    # LAST cite this run matched that starts before it, in the same citing file (`seen`: every match, whatever its class):
    # (a) a `:N` inside a matched cite is that cite's OWN number and no member of the cite before it; that cite's row
    # carries it, or it is PINNED, or it is an AMBIGUOUS cite whose line this edit kept. (b) a member AFTER a later
    # matched cite is that cite's, so it is printed only if THAT cite lists it: once, and not at all when that cite's
    # file keeps the line (before: printed under the farther cite with the farther file's re-key), or when that cite
    # reads no members (REPORTED, PINNED or a run-on list: its own row or its pin carries the sentence).
    # (b) holds the older rule "printed once, under the nearest cite that lists it": every lister is a matched cite.
    # A cite this run does not match at all (its file is not edited) owns nothing here: the row stays (LIMITS).
    bare = [r for r in bare
            if not any(s <= r["at"] < e or r["owner"] < e <= r["at"] for s, e in seen.get(r["src"], ()))]
    cls["BARE"] += len(bare)
    rows += bare

    def uncount(r):                                   # NESTED and REPAIRED count KEPT or RE-KEYED rows only
        for k, name in (("nested", "NESTED"), ("repaired", "REPAIRED")):
            if r.get(k):
                cls[name] -= 1
                r[k] = False
    for r in rows:
        # a list that goes on in a form this tool does not read (`:N,K` / `:N/:K`): re-keying only the members it
        # reads would leave the rest unmoved and look clean (paper on salt #626). After mark_done, so a list
        # already fixed by hand still reads DONE.
        if r["cls"] == "RE-KEYED" and r["runon"]:
            r.update(cls="REPORTED", new=None, why="the list runs on past the members this tool reads")
            uncount(r)
            cls["RE-KEYED"] -= 1
            cls["REPORTED"] += 1
    # THE PIN QUESTION. A `.md` page that names a tree may be stating the tree its line numbers belong to; re-keying it
    # would make its numbers wrong against that tree. A cite this run would re-key on such a page is REPORTED unless
    # the pins file already holds a row for the page: a pin (then only the cites outside its scope reach here) or a
    # `not-a-pin` row (read and ruled out). After mark_done, so a cite already carried at HEAD still reads DONE.
    tree_at = {}
    for r in rows:
        src = r["src"]
        if r["cls"] != "RE-KEYED" or not src.endswith(".md") or src in pins or src in notpin:
            continue
        if src not in tree_at:
            tree_at[src] = tree_line(show(root, base, src))
        if tree_at[src]:
            n, ln = tree_at[src]
            r.update(cls="REPORTED", new=None,
                     why=f"this page names a tree (line {n}: {ln[:90]}): pin it or say why not ({PINS_FILE})", pin=True)
            uncount(r)
            cls["RE-KEYED"] -= 1
            cls["REPORTED"] += 1
    mark_read(root, base, head, rows, cls)            # last, so that it sees every stale row. It takes no pin question: that
    return edited, rows, cls                          # is about the page, and a row of the pins file answers it


def mark_hand(root, base, head, rows, cls):
    """A REPORTED range with an endpoint image is HAND when HEAD carries the image in its place. Counted like
    mark_done, per GROUP of such cites sharing a text (old or image) in one citing file, so a CHAIN of hand re-keys
    (one range's image is the next one's old text) reads HAND, and a wrong hand number elsewhere spoils only its own
    group."""
    by = {}
    for r in rows:
        if r["cls"] == "REPORTED" and r.get("img"):
            by.setdefault(r["src"], []).append(r)
    for src, rs in by.items():
        b, h = show(root, base, src), show(root, head, src)
        if b is None or h is None:
            continue
        parent = {}

        def find(x):
            while parent.setdefault(x, x) != x:
                x = parent[x]
            return x
        for r in rs:
            parent[find(r["cite"])] = find(r["img"])
        groups = {}
        for r in rs:
            groups.setdefault(find(r["cite"]), []).append(r)
        for g in groups.values():
            keys = {r["cite"] for r in g} | {r["img"] for r in g}
            want = {k: len(occ_re(k).findall(b)) for k in keys}
            for r in g:
                want[r["cite"]] -= 1
                want[r["img"]] += 1
            if all(len(occ_re(k).findall(h)) == want[k] for k in keys):
                for r in g:
                    r.update(cls="HAND", new=r["img"], why="a range whose interior this edit changed; HEAD already "
                             "carries its exact endpoint image (a hand re-key): read it, not stale")
                cls["REPORTED"] -= len(g)
                cls["HAND"] += len(g)


def target_cites(text, f):
    """Every cite text in `text` that names the target `f`, as `census` reads them (same patterns, same prefix rule)."""
    leaf = f.rsplit("/", 1)[-1]
    return [m.group(0) for m in cites_in(leaf, text)
            if not (m.group(1) and not f.endswith(m.group(1) + leaf))]


def mark_gone(root, base, head, rows, cls, renamed=()):
    """A REPORTED cite is GONE when the citing file no longer carries it at HEAD. Cites are read at BASE, so without
    this a sentence the edit DELETES (or a number dropped for a name) is REPORTED whatever HEAD says, and can only be
    cured by an earlier PR (math's batch 23: CenterCore's deleted prose cited two root lines the batch edits).
    Two conditions per citing file and target, and a third per citing file, all on HEAD's citing text:
      (1) the row's exact cite text occurs 0 times in it (one of two identical cites removed is not decided: counts
          cannot say which went, as in mark_hand);
      (2) every cite of that target it carries was written at BASE or vouched for by this tool's own checks: a base
          cite text, the re-key of a row read DONE (HEAD carries it, by mark_done's counts), the endpoint image of a
          row read HAND (by mark_hand's counts). So a number REPLACED by hand (`:10` to `:11`) is not a removal and
          stays REPORTED, and so does a removal beside a cite written FRESH into the same target, which nobody
          checked. A number this tool only WOULD write is fresh too: the re-key of an AMBIGUOUS row (printed, never
          rewritten), the re-key a RE-KEYED row is still owed (under --apply the run would exit 0 over a tree its own
          next census reads stale), a range image HEAD carries more often than one hand re-key explains (a non-author
          re-read of salt #831), and the re-key of a row read DONE line by line (`by_line`: HEAD carries that number
          more often than the re-keys explain, and one of the extra ones may be this cite mended wrong; evidence's
          read of a122cffe; so a cite that is truly gone stays REPORTED beside such a group, the safe side).
    Then, per citing file, (3): no bare member of a cleared cite's sentence (a later `:N`, as BARE reads it) whose
    line this edit moved or edited still stands. A cleared cite's sentence is not read again, so the cite dropped
    and the member kept would leave a moved number unread. Decided by counts, like (1): if HEAD carries the
    member text more often than BASE did less the cleared cites that carried it, none of those cites is cleared.
    A `:N` inside a LATER cite this run matched is that cite's own number and no member here (`census` drops it:
    standing at HEAD, as its own cite's number must, it held the cleared cite REPORTED). A member AFTER a later cite
    still counts as this cite's (conservative: the nearest cite is a guess, and a wrong guess here would clear a hold).
    And (4), printing only: a moved member of a cleared cite that no longer stands as written is appended as a BARE
    row unless HEAD carries its re-key more often than BASE did (the comment at its loop says why).
    A citing file DELETED at HEAD is left REPORTED: a rename reads the same from here. Rows REPORTED for a broken pin
    or a run-on KEPT head (they carry a `why`) are not this class's, and neither is ANY row whose list runs on: the
    head text gone says nothing of the members this tool never read, one of which may have moved and still stand as
    words (the hand read salt #626 and #627 forced). Nor is any cite into a RENAMED or deleted target
    (`renamed`): its hand fix is a cite of the NEW path, which condition (2) cannot see, since it reads cites of the
    old one (math's read of salt #831: `R.lean:10` rewritten to a wrong `R2.lean:33` read GONE, rc 0)."""
    by, texts, clear = {}, {}, {}
    for r in rows:
        if r["cls"] == "REPORTED" and not r.get("why") and r["src"] != PINS_FILE and r["target"] not in renamed:
            by.setdefault((r["src"], r["target"]), []).append(r)
    for (src, f), rs in by.items():
        if src not in texts:
            texts[src] = (show(root, base, src), show(root, head, src))
        b, h = texts[src]
        if b is None or h is None:
            continue
        gone = [r for r in rs if not occ_re(r["cite"]).findall(h)]
        for r in gone:
            if r.get("runon"):
                r["why"] = ("HEAD's citing file no longer carries this cite, but at BASE the list runs on past the "
                            "members this tool reads, and one of those may still stand: not cleared as GONE")
        gone = [r for r in gone if not r.get("runon")]
        if not gone:
            continue
        allowed = set(target_cites(b, f))
        for r in rows:
            if r["src"] == src and r.get("target") == f:
                allowed |= {x for x in ((r.get("new") if r["cls"] == "DONE" and not r.get("by_line") else None),
                                        (r.get("img") if r["cls"] == "HAND" else None)) if x}
        if any(t not in allowed for t in target_cites(h, f)):
            continue
        clear.setdefault(src, []).extend(gone)
    for src, rs in clear.items():
        b, h = texts[src]
        nb, nh = (Counter(x.group(0) for x in BARE.finditer(t)) for t in (b, h))
        carried = Counter(t for _, t in {(at, t) for r in rs for at, t, _ in r.get("bare") or ()})
        for r in rs:
            stands = sorted({(t, newm) for _, t, newm in r.get("bare") or () if nh[t] > max(nb[t] - carried[t], 0)})
            if stands:
                r["why"] = ("HEAD's citing file no longer carries this cite, but a bare member of its sentence still "
                            "stands there and this edit moved or edited its line ("
                            + ", ".join(f"{t} -> {newm or 'read by hand'}" for t, newm in stands)
                            + f", IF it means {r['target']}): not cleared as GONE; key the member by its name or its "
                            "writing commit")
                continue
            r.update(cls="GONE", why="its cited line was edited, and HEAD's citing file no longer carries this cite "
                     "(sentence deleted or number dropped) nor any cite of the target that BASE did not carry and "
                     "this tool did not vouch for: not stale")
            cls["REPORTED"] -= 1
            cls["GONE"] += 1
        # (4) the moved members of the cites just cleared. None stands as written (3), so each went with its sentence
        # or was re-keyed by hand, and a cleared cite's sentence is never read again: a member re-keyed to a WRONG
        # number would pass unprinted, where after a KEPT cite the same member is a BARE row (a non-author read of
        # salt #875). By counts, like (3): the members that map to one number are vouched for only when HEAD carries
        # that number at least that many times more often than BASE did; the rest are printed, never stale. A `:N`
        # that is another cite's own number (`A.x` (:10) and `A.y` (:20): the region runs through the second cite)
        # is that cite's, not a member: `census` dropped it from `bare` before (3) read it.
        seen, owed = set(), {}
        for r in rs:
            if r["cls"] == "GONE":
                for at, t, newm in r.get("bare") or ():
                    if (at, t) not in seen:
                        seen.add((at, t))
                        owed.setdefault(newm, []).append((r, t))
        for newm, ms in owed.items():
            if newm and nh[newm] - nb[newm] >= len(ms):
                continue
            for r, t in ms:
                cls["BARE"] += 1
                rows.append(dict(src=src, target=r["target"], cite=f"{r['cite']} … {t}", cls="BARE", new=newm,
                                 why="a bare member after a cite HEAD's citing file no longer carries (GONE): by "
                                     "counts it does not stand there as written, and HEAD does not carry "
                                     + (f"its re-key {newm} more often than BASE did" if newm
                                        else "a re-key this tool can name (its line was edited)")
                                     + f"; IF it means {r['target']}: its sentence went with the cite, or the member "
                                     "was re-keyed by hand to another number, or it stands in a form or a place the "
                                     "counts do not see: read it there",
                                 nested=False, runon=False))


def line_key(line):
    """What a line of BASE is found again by at HEAD: the first cell of a table row, else its text, flattened, with every
    `:N` masked."""
    cells = line.strip().split("|")
    return "| " + flat(cells[1]) if cells[0] == "" and len(cells) > 2 else MASK.sub(":#", flat(line))


def stands_moved(b, h, kinds, alone, targets, moves):
    """Line by line: every line of BASE that carries an old cite of the group is one line there and one line at HEAD
    (line_key), carries each new cite where the old one stood, and no other cite of the `targets` that it lacked at BASE,
    but for the re-keys of its other cites (`moves`, every re-key of the citing file): a cite mended wrong beside a fresh
    right one, or left in another spelling, answers False. `kinds` counts the re-keys (old, new) of the group; a cite that
    the lines do not account for (one wrapped over two lines) answers False. So does a line whose cites of the group stand as
    they stood at BASE, the same numbers in the same order: nobody mended it, though two cites that trade numbers make it look so.
    LIMITS: a row renamed with a wrong number, while a new row takes its old name, passes. A SWAP passes: two cites that
    moved and carry each other's new number, in one line that somebody changed or in two of which a new row makes up the
    count, because numbers are compared and not which cite carries which (the counts of `mark_done` have the same limit). Stale though right (the safe
    side): a cite in a table row's own first cell; a new row that cites the middle number of a chain; a row that cites an
    EDITED line too, mended by hand to a number that BASE's row lacks; a line whose two cites traded numbers and were mended,
    and whose sentence was then turned round, so that the numbers stand in their old order."""
    at_b, at_h = {}, {}
    for text, at in ((b, at_b), (h, at_h)):
        for line in text.split("\n"):
            at.setdefault(line_key(line), []).append(line)
    n = lambda k, line: len(occ_re(k, k in alone).findall(line))
    met, olds = Counter(), {old for old, _ in kinds}
    texts = {k for kind in kinds for k in kind}
    order = lambda line: [k for _, k in sorted((m.start(), k) for k in texts for m in occ_re(k, k in alone).finditer(line))]
    for key, lines in at_b.items():
        want = Counter()
        for old, new in kinds:
            c = sum(n(old, line) for line in lines)
            if c:
                want[new] += c
                met[old, new] += c
        if not want:
            continue
        there = at_h.get(key, [])
        if len(lines) != 1 or len(there) != 1:
            return False
        if order(lines[0]) == order(there[0]):
            return False
        if any(n(new, there[0]) < c + (0 if new in olds else n(new, lines[0])) for new, c in want.items()):
            return False
        own = {new for old, new in moves if occ_re(old).search(lines[0])}
        if any(set(target_cites(there[0], f)) - set(target_cites(lines[0], f)) - own for f in targets):
            return False
    return met == kinds


def mark_done(root, base, head, rows, cls):
    """A RE-KEYED cite is DONE when HEAD already carries its re-key. Decided per GROUP of re-keys that share a
    cite text (old or new) inside one citing file, never per file (paper's follow-up on salt #626: per file, one
    stale short cite in flags.md turned 13 hand-fixed cites back to RE-KEYED, and --apply could then only
    REPORT them). For a group, the DONE set is the LARGEST subset S whose predicted counts (BASE, with exactly
    the re-keys in S applied) equal HEAD's counts of every text in the group, counted per distinct re-key (seven
    copies of one re-key are one choice of 0..7, not 128 subsets); a CHAIN (one cite's new number is another's
    old) is why counts are compared, not "is the old cite gone?". If two count vectors of that size fit, none is
    DONE; past SEARCH_MAX vectors, the group is DONE only when all of it fits (the old rule).
    A NEW LINE MAY CARRY THE NEW NUMBER (2026-12-23: two new rows of RESULTS.md cite the audit block that nine moved rows
    cite; eleven for nine fits no vector). Then the whole group is DONE when the old cites are gone as predicted and
    every line that carried one stands at HEAD with the new one (`stands_moved`).
    LIMIT of the counts: they do not say WHICH line carries a number. Where they fit, one moved line mended by hand to a
    wrong number is not seen if exactly one new line carries the right one."""
    by = {}
    for r in rows:
        if r["cls"] == "RE-KEYED":
            by.setdefault(r["src"], []).append(r)
    for src, rs in by.items():
        b, h = show(root, base, src), show(root, head, src)
        if b is None or h is None:
            continue
        for grp in _groups(rs):
            keys = {r["cite"] for r in grp} | {r["new"] for r in grp}
            alone = {k for r in grp if r.get("alone") for k in (r["cite"], r["new"])}    # SELF cites: see occ_re
            nb = {k: len(occ_re(k, k in alone).findall(b)) for k in keys}
            nh = {k: len(occ_re(k, k in alone).findall(h)) for k in keys}

            kinds = Counter((r["cite"], r["new"]) for r in grp)
            ks = list(kinds)

            def fits(vec):
                want = dict(nb)
                for (old, nw), n in zip(ks, vec):
                    want[old] -= n
                    want[nw] += n
                return want == nh and want != nb

            space = 1
            for k in ks:
                space *= kinds[k] + 1
            if space <= SEARCH_MAX:
                fit = [v for v in product(*(range(kinds[k] + 1) for k in ks)) if fits(v)]
                top = max((sum(v) for v in fit), default=0)
                best = [v for v in fit if sum(v) == top]
                vec = best[0] if len(best) == 1 else None
            else:
                vec = tuple(kinds[k] for k in ks) if fits(tuple(kinds[k] for k in ks)) else None
            by_line = False
            if vec is None:
                olds, want = {old for old, _ in ks}, dict(nb)
                for (old, nw), c in kinds.items():
                    want[old] -= c
                    want[nw] += c
                if (all(nh[k] == want[k] if k in olds else nh[k] >= want[k] for k in keys)
                        and stands_moved(b, h, kinds, alone, {r["target"] for r in grp}, {(r["cite"], r["new"]) for r in rs})):
                    vec, by_line = tuple(kinds[k] for k in ks), True
            take = dict(zip(ks, vec)) if vec else {}
            for r in grp:
                k = (r["cite"], r["new"])
                if take.get(k, 0) > 0:
                    take[k] -= 1
                    r["cls"], r["by_line"] = "DONE", by_line
                    cls["RE-KEYED"] -= 1
                    cls["DONE"] += 1


SEARCH_MAX = 4096       # count vectors tried per group; past it, a group is DONE only all at once


def _groups(rs):
    """Partition re-keys into groups linked by a shared cite text (old or new)."""
    parent = list(range(len(rs)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    seen = {}
    for i, r in enumerate(rs):
        for k in (r["cite"], r["new"]):
            if k in seen:
                parent[find(i)] = find(seen[k])
            else:
                seen[k] = i
    out = {}
    for i, r in enumerate(rs):
        out.setdefault(find(i), []).append(r)
    return list(out.values())


def apply(root, base, head, rows, log=None):
    """Rewrite RE-KEYED cites in the working tree, matched by occurrence order per (src, cite), all at
    once per file, so a chain of re-keys never rewrites a cite twice."""
    by_src = {}
    for r in rows:
        if r["cls"] == "RE-KEYED":
            by_src.setdefault(r["src"], []).append(r)
    unapplied = 0
    for src, rs in by_src.items():
        p = os.path.join(root, src)
        cur = open(p, encoding="utf-8").read()
        btext = show(root, base, src)
        spans, applied_subs, alone = [], {}, {r["cite"] for r in rs if r.get("alone")}
        for cite in sorted({r["cite"] for r in rs}):
            want = [r for r in rs if r["cite"] == cite]
            occ = occ_re(cite, bool(want[0].get("alone")))
            hits = list(occ.finditer(cur))
            nb, nh = len(occ.findall(btext)), len(hits)
            if nb != nh or len(want) != nb or len({r["new"] for r in want}) != 1:
                for r in want:
                    r["cls"], r["nested"], r["repaired"] = "REPORTED", False, False     # those two count KEPT and RE-KEYED
                    r["why"] = f"occurrences base {nb} / head {nh} differ"
                unapplied += len(want)
                continue
            spans += [(m.start(), m.end(), want[0]["new"]) for m in hits]
            applied_subs[cite] = want[0]["new"]
        spans.sort()
        if log is not None and spans:
            log[src] = (cur, applied_subs, alone)
        out, at = [], 0
        for st, en, new in spans:
            assert st >= at, "overlapping cites"
            out += [cur[at:st], new]; at = en
        open(p, "w", encoding="utf-8").write("".join(out) + cur[at:])
    return unapplied


def _cpl():
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import check_prose_lean
    return check_prose_lean


def claim_shas(cpl, rel, text):
    """{claim-sha12: sentence} for one file, read exactly as check_prose_lean.scan reads it."""
    if rel.endswith(".lean"):
        items, kw = [ds for ds, _ in cpl.docstring_items(text)], dict(headline=True, docstring=True)
    elif rel.endswith((".md", ".tex")):
        items, kw = cpl.prose_of(rel, text), dict(headline=cpl.is_headline(rel))
    else:
        return {}
    return {cpl.sha12(sn): sn for p in items for sn, _, _ in cpl.claim_sentences(p, **kw)}


def substitute(text, subs, alone=()):
    """Every cite in subs replaced by its new value in ONE pass (a chain is never rewritten twice), on `occ_re`'s rule:
    a cite of the set `alone` is not replaced where it heads a list that runs on."""
    if not subs:
        return text
    alt = "|".join(re.escape(c) + (ALONE if c in alone else "") for c in sorted(subs, key=len, reverse=True))
    rx = re.compile(r"(?<![A-Za-z0-9_./])(?:" + alt + r")(?![0-9]|[–-][0-9]|,\s*:[0-9]|/[0-9])")   # occ_re's lookahead
    return rx.sub(lambda m: subs[m.group(0)], text)


def rehash_records(root, base, log):
    """Re-hash the .prose-lean-reads records whose sentences only the applied re-keys changed (see RECORDS).
    -> (rehashed, stale, baseline_hits): lists of (id-or-sha, path, detail)."""
    rehashed, stale, bhits = [], [], []
    if not log:
        return rehashed, stale, bhits
    cpl = _cpl()
    moved = {}                                   # path -> {old sha: (old sentence, sentence with the re-keys)}
    after = {}
    for src, (_, subs, alone) in log.items():
        b = claim_shas(cpl, src, show(root, base, src) or "")    # the sentence as the reader READ it, at BASE
        a = claim_shas(cpl, src, open(os.path.join(root, src), encoding="utf-8").read())
        after[src] = a
        moved[src] = {sh: (sn, substitute(sn, subs, alone)) for sh, sn in b.items() if sh not in a}
    rp = os.path.join(root, cpl.READS_FILE)
    if os.path.exists(rp):
        lines = open(rp, encoding="utf-8").read().split("\n")
        for i, line in enumerate(lines):
            c = line.split("\t")
            if len(c) != 8 or c[1] not in moved or c[2] not in moved[c[1]]:
                continue
            old, new = moved[c[1]][c[2]]
            nsh = cpl.sha12(new)
            if new != old and after[c[1]].get(nsh) == new:
                rehashed.append((c[0], c[1], f"{c[2]} -> {nsh}"))
                c[2] = nsh
                lines[i] = "\t".join(c)
            else:
                stale.append((c[0], c[1], f"{c[2]}: the sentence changed beyond the re-keys, or the splitter cut it "
                              "differently: re-hash by hand after a read"))
        if rehashed:
            open(rp, "w", encoding="utf-8").write("\n".join(lines))
    bp = os.path.join(root, cpl.BASELINE_FILE)
    if os.path.exists(bp):
        for line in open(bp, encoding="utf-8").read().split("\n"):
            c = line.split("\t")
            if len(c) >= 2 and c[1] in moved and c[0] in moved[c[1]]:
                bhits.append((c[0], c[1], "a baselined sentence moved by a re-key: the ratchet refuses a re-hashed "
                              "baseline row, so give it a record (read by hand)"))
    return rehashed, stale, bhits


def report(edited, rows, cls, applied):
    print(f"rekey_cites: edited {len(edited)} .lean file(s); cites KEPT {cls['KEPT']} · DONE at HEAD {cls['DONE']} · "
          f"RE-KEYED {cls['RE-KEYED']}{' (applied)' if applied else ''} · REPORTED {cls['REPORTED']} · "
          f"PRE-STALE (past the base file's end, not this edit's) {cls['PRE-STALE']} · "
          f"AMBIGUOUS (bare leaf, not read) {cls['AMBIGUOUS']} · "
          f"PINNED (an archived manuscript's or a declared pin's, never re-keyed) {cls['PINNED']} · "
          f"FOREIGN (declared another project's file or another commit's tree: never read as a cite of this tree) {cls['FOREIGN']} · "
          f"NESTED (KEPT/RE-KEYED through a nested re-key) {cls['NESTED']} · "
          f"REPAIRED (KEPT/RE-KEYED through a line whose only change is a self cite repaired to the keyword line) "
          f"{cls['REPAIRED']} · "
          f"BARE (a later `:N` in the cite's sentence that this edit moved: printed, never rewritten) {cls['BARE']} · "
          f"HAND (a REPORTED range HEAD already carries at its endpoint image: printed, not stale) {cls['HAND']} · "
          f"INTERIOR (a range edited inside whose endpoints did not move: printed, read by hand, not stale) "
          f"{cls['INTERIOR']} · "
          f"READ (a stale cite that a row of {READS_FILE} added here says a non-author has read: printed, not stale) "
          f"{cls['READ']} · SPENT (rows of {READS_FILE} that stand at BASE already: they take nothing) {cls['SPENT']} · "
          f"SELF-OFF (a `name` (:N) of the file's own declaration that was not on its keyword line at BASE, or is a range "
          f"or a list: not read, not printed) {cls['SELF-OFF']} · "
          f"GONE (a cite of an edited line that HEAD's citing file no longer carries: printed, not stale) {cls['GONE']}")
    pins = sorted({(r["src"], r["road"]) for r in rows if r["cls"] == "PINNED"})
    if pins:
        print(f"  PINNED files ({len(pins)}): " + ", ".join(f"{s} [{w}]" for s, w in pins))
    for s, w in pins:
        if w not in ("declared",) and not w.startswith("declared pin"):   # a .rekey-pins row IS a declaration
            print(f"  UNDECLARED {s}: pinned by its {w}; add it to PUBLISHED")
    fgn = sorted({(r["src"], r["cite"]) for r in rows if r["cls"] == "FOREIGN"})
    if fgn:
        print(f"  FOREIGN cites ({len(fgn)}): " + ", ".join(f"{s}: {c}" for s, c in fgn))
    for r in rows:
        if r["cls"] in ("RE-KEYED", "REPORTED", "PRE-STALE", "AMBIGUOUS", "BARE", "HAND", "INTERIOR", "GONE", "READ"):
            print(f"  {r['cls']:9s} {r['src']}: {r['cite']} -> {r['new'] or ('(stands as written)' if r.get('stands') else '(not cited at HEAD)' if r['cls'] == 'GONE' else '(read by hand)' if r.get('why') else '(no head line: read by hand)')}"
                  + (f"  [{r['why']}]" if r.get("why") else ""))
    print(LIMITS)


def main_rc(root, args, applied=False, published=PUBLISHED):
    base, head = args[0], (args[1] if len(args) > 1 else "HEAD")
    bad = refusals(root, base, head, published)
    if bad:
        print(f"rekey_cites: REFUSED: {base}..{head} edits {len(bad)} published manuscript(s), which stay "
              "byte-identical (their locators cite an archived snapshot; a correction goes to their ERRATA): "
              + ", ".join(bad))
        return 3
    edited, rows, cls = census(root, base, head, published)
    recs = None
    if applied:
        log = {}
        apply(root, base, head, rows, log)
        cls = Counter(r["cls"] for r in rows) + Counter({"AMBIGUOUS": cls["AMBIGUOUS"], "SELF-OFF": cls["SELF-OFF"],
                                                         "SPENT": cls["SPENT"],
                                                         "NESTED": sum(bool(r.get("nested")) for r in rows),
                                                         "REPAIRED": sum(bool(r.get("repaired")) for r in rows)})
        recs = LAST["recs"] = rehash_records(root, base, log)
    stale = cls["REPORTED"] + (0 if applied else cls["RE-KEYED"])   # PRE-STALE is printed, not counted
    if recs is not None:
        stale += len(recs[1]) + len(recs[2])
    if stale:
        stale_rows = [r for r in rows if r["cls"] == "REPORTED" or (not applied and r["cls"] == "RE-KEYED")]
        if stale_rows:
            r0 = stale_rows[0]
            tgt0 = r0["new"] or "(edited line: check by hand)"
            print(f"FAIL {r0['src']}: stale Lean line cite {r0['cite']} -> {tgt0} "
                  f"({stale} stale cite(s) total: {cls['RE-KEYED']} auto-rekeyable, {cls['REPORTED']} edited).")
        else:
            print(f"FAIL: {stale} stale read/baseline record(s) after re-keying in {base}..{head}.")
        steps = []
        if not applied and cls["RE-KEYED"]:
            steps.append(f"run `python3 scripts/rekey_cites.py --apply {base} {head}` to update shifted line numbers")
        if cls["REPORTED"]:
            steps.append(f"check each REPORTED cite by hand or add a non-author row via `--draft-reads {base} {head}` to {READS_FILE}")
        if recs is not None and (recs[1] or recs[2]):
            steps.append(f"update the RECORD-STALE/BASELINE-HIT rows listed below")
        print("Next step: " + "; ".join(steps) + ".")
    report(edited, rows, cls, applied)
    if recs is not None:
        rh, st, bh = recs
        print(f"  records: RE-HASHED {len(rh)} (only the re-keys changed the read sentence) · RECORD-STALE {len(st)} · "
              f"BASELINE-HIT {len(bh)}")
        for tag, xs in (("RE-HASHED", rh), ("RECORD-STALE", st), ("BASELINE-HIT", bh)):
            for k, p, why in xs:
                print(f"  {tag:12s} {p}: {k} {why}")
    LAST["stale"], LAST["cls"], LAST["rows"] = stale, cls, rows
    if stale:
        print(f"  A cite that is right although it is listed above: have somebody else read it, and add its row to {READS_FILE} "
              "(`--draft-reads` prints the rows; the rules are in this script's docstring, A READ CITE).")
    return 1 if stale else 0


def main(argv):
    if "--self-test" in argv:
        return self_test()
    args = [a for a in argv if not a.startswith("--")]
    if not 1 <= len(args) <= 2:
        print(__doc__)
        return 2
    root = git(".", "rev-parse", "--show-toplevel").strip()
    if "--draft-reads" in argv:
        head = args[1] if len(args) > 1 else "HEAD"
        print("\n".join(draft_reads(root, args[0], head, census(root, args[0], head)[1])))
        return 0
    return main_rc(root, args, "--apply" in argv)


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


def _two_files(cite_repo, sb, sh, ob, oh, page="see S.lean:2\n", apply_first=False):
    """[the class of every row of m.md and of S.lean] for S.lean and Other.lean at BASE and HEAD (the self-test's)."""
    import contextlib
    import io
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        cite_repo(d, {"Salt/S.lean": (sb, sh), "Salt/Other.lean": (ob, oh)}, {"m.md": page}, {"m.md": page})
        base = "HEAD~1"
        if apply_first:
            with contextlib.redirect_stdout(io.StringIO()):
                main_rc(d, ["HEAD~1", "HEAD"], applied=True)
            git(d, "commit", "-q", "-am", "applied")
            base = "HEAD~2"
        _, rows, cls = census(d, base, "HEAD")
        return {(r["src"], r["cite"]): r["cls"] for r in rows if r["cls"] != "BARE"}, rows, cls


def _quoted_member(cite_repo):
    """[the file of the one BARE member `alpha` :3], when a THIRD file quotes the declaration in a comment at BASE."""
    import tempfile
    T = "theorem alpha : True := trivial\n"
    with tempfile.TemporaryDirectory() as d:
        foo = "theorem foo : True := trivial\ns2\n"
        q = "/-\n" + T + "-/\n"
        cit = {"m.md": "`S.foo` (:1) and `alpha` :3\n"}
        cite_repo(d, {"Salt/S.lean": (foo, "top\n" + foo), "Salt/Other.lean": ("o1\no2\n" + T, "top\no1\no2\n" + T),
                      "Salt/Q.lean": (q, q + "q\n")}, cit, cit)
        _, rows, _ = census(d, "HEAD~1", "HEAD")
        return [x["target"] for x in rows if x["cls"] == "BARE"]


def _repaired_count(cite_repo):
    """[REPAIRED on a page that names a tree, REPAIRED on one that does not]: one self cite repaired by hand, moved."""
    sb = "r1\n/-- `alpha` (:3) -/\nr3\nr4\ntheorem alpha : True := trivial\n"
    sh = "top\n" + sb.replace("(:3)", "(:6)")
    return [_two_files(cite_repo, sb, sh, "o\n", "o\n", pg + "see S.lean:2\n")[2]["REPAIRED"]
            for pg in ("HEAD = `abc1234`\n", "")]


def _forms_self_test(check):
    """`cites_in` against the plain search of each form, on every written shape alone on its page (so that no other shape's
    literal lets the search run) and on a page that names the stem and cites nothing."""
    shapes = ("Salt/A/Foo.lean:3", "Foo.lean:3-5", "Foo:3", "`Foo`:3", "`Foo` :3", "`Foo.decl` (:3)", "`Foo.lean` (:3)", "`Foo` (:3)",
              "`Foo.decl` (`:3`)", "`Foo.decl (:3)`")
    got = {x: [m.group(0) for m in cites_in("Foo.lean", f"see {x}, and on\n")] for x in shapes}
    want = {x: [m.group(0) for pat in cite_res("Foo.lean") for m in pat.finditer(f"see {x}, and on\n")] for x in shapes}
    for x in shapes:
        check(f"FORMS: {x} is found as the plain search finds it", got[x] == want[x] and len(got[x]) == 1)
    page = "see " + ", ".join(reversed(shapes)) + "\n"
    check("FORMS: all on one page, in the order of the forms", [m.start() for m in cites_in("Foo.lean", page)]
          == [m.start() for pat in cite_res("Foo.lean") for m in pat.finditer(page)])
    check("FORMS: a page that names the stem and cites nothing gives none", not list(cites_in("Foo.lean", "Foo and Foo.lean, 3\n")))


def _reader_self_test(check):
    """`show` against `git show` in text mode, the form it replaced, file by file and across what can move under the process."""
    import tempfile

    def plain(root, rev, path):
        r = subprocess.run(["git", "-C", root, "show", f"{rev}:{path}"], capture_output=True, text=True, encoding="utf-8",
                           errors="replace")
        return r.stdout if r.returncode == 0 else None
    odd = {"plain.md": b"one\ntwo\n", "no end.md": b"a name with a space, no last newline", "empty.md": b"",
           "crlf.md": b"a\r\nb\rc\n", "bytes.md": b"\xff\xfe then \xc3\xa9\n", "header.md": b"0" * 40 + b" blob 3\nabc\n",
           "d/deep.md": "a name: caf\u00e9\n".encode()}
    with tempfile.TemporaryDirectory() as d, tempfile.TemporaryDirectory() as e:
        for x, files in ((d, odd), (e, {"plain.md": b"another repository\n"})):
            git(x, "init", "-q"); git(x, "config", "user.email", "t@t"); git(x, "config", "user.name", "t")
            git(x, "config", "core.autocrlf", "false")
            for f, raw in files.items():
                os.makedirs(os.path.dirname(os.path.join(x, f)), exist_ok=True)
                with open(os.path.join(x, f), "wb") as fh:
                    fh.write(raw)
            git(x, "add", "-A"); git(x, "commit", "-q", "-m", "base")
        for f in odd:
            check(f"READER: `{f}` reads as `git show` reads it", show(d, "HEAD", f) == plain(d, "HEAD", f) is not None)
        check("READER: two reads in a row are not run together",
              [show(d, "HEAD", f) for f in ("no end.md", "empty.md", "plain.md")][1:] == ["", "one\ntwo\n"])
        check("READER: a file that is not there is None, and the next read is right",
              show(d, "HEAD", "no.md") is None and show(d, "HEAD", "plain.md") == "one\ntwo\n")
        check("READER: a rev that is not there is None", show(d, "no-such-rev", "plain.md") is None)
        check("READER: a directory is None, and the next read is right",
              show(d, "HEAD", "d") is None and show(d, "HEAD", "plain.md") == "one\ntwo\n")
        check("READER: another repository is read from itself", show(e, "HEAD", "plain.md") == "another repository\n"
              and show(d, "HEAD", "plain.md") == "one\ntwo\n")
        for name, raw in (("Shown.lean", b"theorem shown : True"), ("Marked.lean", b"theorem marked : True"), ("Nul.lean", b"-- \0\ntheorem behind : True")):
            with open(os.path.join(e, name), "wb") as fh:
                fh.write(raw + b"\n")
        with open(os.path.join(e, ".git", "info", "attributes"), "w") as fh:
            fh.write("Marked.lean -diff\n")
        git(e, "add", "-A"); git(e, "commit", "-q", "-m", "three declarations")
        check("READER: a file that git takes for binary still gives its declarations", declared_names(e, "HEAD")
              == {"shown": {"Shown.lean"}, "marked": {"Marked.lean"}, "behind": {"Nul.lean"}})
        kept = _READER[1].pid
        with open(os.path.join(d, "plain.md"), "wb") as fh:
            fh.write(b"moved\n")
        git(d, "commit", "-q", "-am", "head")
        check("READER: a commit made after the process started is seen, at HEAD and at HEAD~1",
              (show(d, "HEAD", "plain.md"), show(d, "HEAD~1", "plain.md")) == ("moved\n", "one\ntwo\n"))
        check("READER: ... by the same process", _READER[1].pid == kept)
        _READER[1].kill(); _READER[1].wait()
        check("READER: a process that died is started again", show(d, "HEAD", "plain.md") == "moved\n")
        with open(os.path.join(d, "long.md"), "wb") as fh:
            fh.write("".join(hashlib.sha256(b"%d" % i).hexdigest() + "\n" for i in range(6000)).encode())
        git(d, "add", "-A"); git(d, "commit", "-q", "-m", "a long file")
        check("READER: a long file is read to its end", show(d, "HEAD", "long.md") == plain(d, "HEAD", "long.md") is not None)
        blob = git(d, "rev-parse", "HEAD:long.md").strip()
        at = os.path.join(d, ".git", "objects", blob[:2], blob[2:])
        os.chmod(at, 0o644)
        os.truncate(at, os.path.getsize(at) // 2)
        try:
            said = f"a text of {len(show(d, 'HEAD', 'long.md') or '')} letters"
        except RuntimeError as x:
            said = str(x)
        check("READER: a damaged file raises, and is never a page cut short", "cat-file --batch ended" in said)
        _READER[1].wait(timeout=30)
        check("READER: ... and the next read is right", show(d, "HEAD", "plain.md") == "moved\n")


def _reads_self_test(check):
    """A READ CITE: every row that is taken, every row that is refused (each in a file of its own), and what is SPENT."""
    import contextlib
    import io
    import tempfile
    W = "Salt/W.lean"
    old = [f"r{i}" for i in range(1, 41)]
    old[14] = ""                                                     # row 15 is blank
    new = [{"r10": "r10 EDITED", "r20": "r20 EDITED", "r25": "r25 EDITED"}.get(x, x) for x in old]
    new.insert(34, "inserted")                                       # rows 35.. move down by one
    one, moved = "see W.lean:20 here\n", "see W.lean:39 here\n"      # an edited line; a line that moved to 40
    # page: (text at BASE, text at HEAD); the first block is right at HEAD, the second is what a refused row names
    good = {"same.md": ("see W.lean:10 here\n",) * 2,                 # reworded in place, the cite stands
            "mend.md": (one, "see W.lean:21 here\n"),                # mended by hand beside a reworded line
            "wrong.md": ("see W.lean:38 here\n", "see W.lean:12 here\n"),    # wrong at BASE; this tool would re-key it to 39
            "stay.md": ("see W.lean:36 here\n",) * 2,                 # wrong at BASE by one, right at HEAD
            "drop.md": ("a\nsee W.lean:37 here\n", "a\nsee `W.thm` here\n"),     # the number is dropped for a name
            "run.md": ("see W.lean:5/:10 here\n",) * 2,               # a list that runs on
            "two.md": ("W.lean:10 a\n\nW.lean:10 b\n",) * 2,            # one text, two cites, two rows
            "list.md": ("see W.lean:5, :25 here\n",) * 2,             # a list this tool reads whole
            "move.md": (moved, "see V.lean:3 here\n"),                # it names a line of another file now
            "t.py": ("x = 'W.lean:0-3'\n",) * 2}                      # a self-test's string
    poor = {"kept.md": ("see W.lean:5 here\n",) * 2, "both.md": (one, one + "and W.lean:21 there\n"),
            "away.md": (one, "see W.lean:21 here\n"), "past.md": (one, "see W.lean:99 here\n"),
            "blank.md": (one, "see W.lean:15 here\n"), "share.md": (moved, "see A.lean:3 here\n"),
            "nofile.md": (moved, "see Nope.lean:3 here\n"), "none.md": (one, "see W.lean:21 here\n"),
            "few.md": ("x W.lean:21 y\n" + moved, "x W.lean:21 y\nsee W here\n"), "broken.md": (one, one),
            "back.md": (one, "see W.lean:22-21 here\n"), "dir.md": (moved, "see Chowla/W.lean:21 here\n"),
            "zero.md": (one, "see W.lean:0 here\n"), "dup.md": ("W.lean:10 a\n\nW.lean:10 b\n",) * 2,
            "done.md": ("x W.lean:36 y\n" + moved, "x W.lean:37 y\nsee W here\n"),            # 36 -> 37 is this tool's own
            "hand.md": ("x W.lean:33–36 y\n" + moved, "x W.lean:33–37 y\nsee W here\n"),      # 33–37 is an endpoint image
            "wrap.md": ("The bound foo is at\n" + one, "The bound bar is FALSE at\n" + one),    # the line above, after the read
            "none2.md": (moved, "see V.lean:3 here\n"),                  # NONE, on a line that cites another file now
            **{f"r{i}.md": (one, one) for i in range(1, 15)}}
    sh, V = read_sha, "v1\nv2\nv3\n"
    text = lambda ls: "\n".join(ls) + "\n"
    row = lambda i, page, was, now, line, tgt, who="author-a\treader-b\t2026-12-22": "\t".join((i, page, was, now, line, tgt, who)) + "\n"
    s20 = (sh(one), sh("r20 EDITED"))
    taken = (row("g1", "same.md", "W.lean:10", "SAME", sh("see W.lean:10 here"), sh("r10 EDITED"))
             + row("g2", "mend.md", "W.lean:20", "W.lean:21", sh("see W.lean:21 here"), sh("r21"))
             + row("g3", "wrong.md", "W.lean:38", "W.lean:12", sh("see W.lean:12 here"), sh("r12"))
             + row("g4", "stay.md", "W.lean:36", "SAME", sh("see W.lean:36 here"), sh("r35"))
             + row("g5", "drop.md", "W.lean:37", "NONE", sh("a\nsee `W.thm` here"), "-")
             + row("g6", "run.md", "W.lean:5", "SAME", sh("see W.lean:5/:10 here"), sh("r5 r10 EDITED"))
             + row("g7", "two.md", "W.lean:10", "SAME", sh("W.lean:10 a"), sh("r10 EDITED"))
             + row("g8", "two.md", "W.lean:10", "SAME", sh("W.lean:10 b"), sh("r10 EDITED"))
             + row("g9", "list.md", "W.lean:5, :25", "SAME", sh("see W.lean:5, :25 here"), sh("r5 r25 EDITED"))
             + row("g10", "move.md", "W.lean:39", "V.lean:3", sh("see V.lean:3 here"), sh("v3"))
             + row("g11", "t.py", "W.lean:0-3", "QUOTE", sh("x = 'W.lean:0-3'"), "-"))
    # id: (row, a phrase its refusal must carry). Every row is right but for the one thing its phrase names.
    refused = {
        "b1": (row("b1", "r1.md", "W.lean:20", "SAME", *s20, "Ann\tann\t2026-12-22"), "the reader 'ann' is the author"),
        "b2": (row("b2", "r2.md", "W.lean:20", "SAME", *s20, "author-a\treader-b\tyesterday"), "is not YYYY-MM-DD"),
        "b3": (row("b3", "r3.md", "W.lean:20", "SAME", *s20, "author-a\treader-b"), "this row has 8"),
        "b4": (row("b4", "r4.md", "W.lean:20", "SAME", *s20, "author-a\t?\t2026-12-22"), "must each name somebody"),
        "b5": (row("b5", "kept.md", "W.lean:5", "SAME", sh("see W.lean:5 here"), sh("r5")), "no stale cite `W.lean:5`"),
        "b6": (row("b6", "r6.md", "W.lean:20", "SAME", sh("see W.lean:20 there"), s20[1]), "stands on no line that hashes"),
        "b7": (row("b7", "r7.md", "W.lean:20", "SAME", s20[0], sh("r20")), "read it again"),
        "b8": (row("b8", "both.md", "W.lean:20", "W.lean:21", sh("see W.lean:20 here\nand W.lean:21 there"), sh("r21")), "still carries `W.lean:20`"),
        "b9": (row("b9", "away.md", "W.lean:20", "W.lean:22", s20[0], sh("r22")), "does not carry `W.lean:22`"),
        "b10": (row("b10", "past.md", "W.lean:20", "W.lean:99", s20[0], sh("")), "has 41 lines at HEAD"),
        "b11": (row("b11", "blank.md", "W.lean:20", "W.lean:15", s20[0], sh("")), "is blank at HEAD"),
        "b12": (row("b12", "share.md", "W.lean:39", "A.lean:3", sh("see A.lean:3 here"), sh("v3")), "names 2 files"),
        "b13": (row("b13", "nofile.md", "W.lean:39", "Nope.lean:3", sh("see Nope.lean:3 here"), sh("v3")), "names no tracked"),
        "b14": (row("b14", "none.md", "W.lean:20", "NONE", s20[0], "-"), "carries a cite BASE did not: `W.lean:21`"),
        "b15": (row("b15", "few.md", "W.lean:39", "W.lean:21", sh("x W.lean:21 y\nsee W here"), sh("r21")), "fewer times than"),
        "b16": (row("b16", "r8.md", "W.lean:20", "QUOTE", s20[0], "-"), "QUOTE is for a string of a .py file"),
        "b17": (row("b17", "r9.md", "W.lean:20", "NONE", s20[0], s20[1]), "names no line, so its target cell"),
        "b18": (row("b18", "same.md", "W.lean:10", "SAME", sh("see W.lean:10 here"), sh("r10 EDITED")), "no stale cite `W.lean:10`"),
        "b19": (row("b19", "gone.md", "W.lean:20", "SAME", *s20), "absent at BASE"),
        "b20": (row("b20", "broken.md", "W.lean:20", "SAME", *s20), "no stale cite `W.lean:20`"),
        "b21": (row("b21", "r10.md", "W.lean:20", "NONE", sh("another line"), "-"), "no line of the page hashes"),
        "b22": (row("b22", "back.md", "W.lean:20", "W.lean:22-21", s20[0], sh("r21")), "no line or range 22–21"),
        "b23": (row("b23", "r11.md", "W.lean:20", "SAME", *s20) + row("b23", "r12.md", "W.lean:20", "SAME", *s20), "stands on 2 lines"),
        "b24": (row("b24", "dir.md", "W.lean:39", "Chowla/W.lean:21", sh("see Chowla/W.lean:21 here"), sh("r21")), "names no tracked"),
        "b25": (row("b25", "zero.md", "W.lean:20", "W.lean:0", s20[0], sh("")), "no line or range 0–0"),
        "b26": (row("b26", "r13.md", "W.lean:20", "SAME", *s20, "-\treader-b\t2026-12-22"), "must each name somebody"),
        "b27": (row("ok", "dup.md", "W.lean:10", "SAME", sh("W.lean:10 a"), sh("r10 EDITED"))
                + row("b27", "dup.md", "W.lean:10", "SAME", sh("W.lean:10 a"), sh("r10 EDITED")), "or other rows took them all"),
        "b31": (row("b31", "wrap.md", "W.lean:20", "SAME", sh("The bound foo is at\nsee W.lean:20 here"), s20[1]),
                "stands on no line that hashes"),
        "b32": (row("b32", "none2.md", "W.lean:39", "NONE", sh("see V.lean:3 here"), "-"), "carries a cite BASE did not: `V.lean:3`"),
        "b30": (row("b30", "r14.md", "W.lean:20", "?", "?", "?"), "a `?` of the draft is left in it"),
        "b28": (row("b28", "done.md", "W.lean:39", "W.lean:37", sh("x W.lean:37 y\nsee W here"), sh("r36")), "fewer times than"),
        "b29": (row("b29", "hand.md", "W.lean:39", "W.lean:33–37", sh("x W.lean:33–37 y\nsee W here"), sh("r33 r34 inserted r35 r36")),
                "fewer times than")}

    def printed(fn):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = fn()
        return rc, buf.getvalue()

    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)

        def put(msg, files):
            for q, t in files.items():
                os.makedirs(os.path.dirname(os.path.join(d, q)), exist_ok=True)
                open(os.path.join(d, q), "w", encoding="utf-8").write(t)
            g("add", "-A"); g("commit", "-q", "--allow-empty", "-m", msg)
            return g("rev-parse", "HEAD").strip()
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        spent = "# a comment\n\n" + row("s1", "r5.md", "W.lean:20", "SAME", *s20) + "s2\ta broken row that BASE holds\n"
        base = put("base", {W: text(old), "Salt/V.lean": V, "Salt/One/A.lean": V, "Salt/Two/A.lean": V, READS_FILE: spent,
                            **{q: t[0] for q, t in good.items()}})
        head = put("the edit", {W: text(new), **{q: t[1] for q, t in good.items()}})
        rc0, out0 = printed(lambda: main_rc(d, [base, head]))
        n = len(good) + 1                                            # two.md carries two cites
        check("READ: the plant: without a row all eleven cites are stale, rc 1, and the run says where a read goes; the two rows "
              "that BASE holds are SPENT, the broken one too, and take nothing",
              rc0 == 1 and LAST["stale"] == n == 11 and LAST["cls"]["RE-KEYED"] == 4 and LAST["cls"]["SPENT"] == 2
              and LAST["cls"]["READ"] == 0 and "--draft-reads" in out0)
        drafted = draft_reads(d, base, head, LAST["rows"])
        put("the draft as printed", {READS_FILE: spent + "\n".join(drafted) + "\n"})
        rcq = printed(lambda: main_rc(d, [base, "HEAD"]))[0]
        check("READ: a drafted row is no read: eleven rows are printed, and each is refused until it names two people and a day",
              len(drafted) == 11 and rcq == 1 and LAST["cls"]["READ"] == 0 and LAST["stale"] == 22)
        named = [x.rsplit("\t", 3)[0] + "\tauthor-a\treader-b\t2026-12-22" for x in drafted]
        put("the draft, named", {READS_FILE: spent + "\n".join(named) + "\n"})
        printed(lambda: main_rc(d, [base, "HEAD"]))
        check("READ: ... the draft finds nine of them whole (the texts that stand, and the one new number of a page); the "
              "other two (drop.md, move.md), whose place it cannot tell, keep a `?` and are refused",
              LAST["cls"]["READ"] == 9 and sum("\t?\t" in x for x in named) == 2 and LAST["stale"] == 4)
        put("the reads", {READS_FILE: spent + taken})
        rc1, out1 = printed(lambda: main_rc(d, [base, "HEAD"]))
        got = sorted((r["src"], r["cite"], r["new"]) for r in LAST["rows"] if r["cls"] == "READ")
        check("READ: a cite that stands, a mended one, a wrong one put right, a dropped number, a list, a run-on list, two cites of "
              "one text, a cite of another file and a string of a .py file are taken: rc 0, eleven READ rows",
              rc1 == 0 and LAST["stale"] == 0 and LAST["cls"]["READ"] == 11 and len(got) == 11
              and ("mend.md", "W.lean:20", "W.lean:21") in got and ("drop.md", "W.lean:37", "(no number)") in got)
        check("READ: each is printed with its reader, and the summary carries both counts",
              out1.count("\n  READ ") == 11 and "[read by reader-b, 2026-12-22; author author-a; .rekey-reads g1]" in out1
              and "printed, not stale) 11 · SPENT" in out1 and "take nothing) 2 ·" in out1 and "--draft-reads" not in out1)
        rca, _ = printed(lambda: main_rc(d, [base, "HEAD"], True))
        check("READ: --apply rewrites no cite that a reader has read (stay.md stands, though its line moved)",
              rca == 0 and LAST["cls"]["SPENT"] == 2 and not g("status", "--porcelain").strip())
        # one more edit: the reads are at BASE now, and the lines they were of change again
        again = put("a later edit", {W: text(new).replace("r10 EDITED", "r10 EDITED TWICE")})
        rc2, _ = printed(lambda: main_rc(d, [again + "~1", again]))
        check("READ: a read does not cover a later edit: its row is at BASE now, SPENT, and the five cites "
              "into the file (the .py string too) are stale again",
              rc2 == 1 and LAST["cls"]["READ"] == 0 and LAST["cls"]["SPENT"] == 13 and LAST["stale"] == 5)
        printed(lambda: main_rc(d, [base, again]))
        check("READ: ... and in the diff that still adds the rows, an edit after the read undoes it: the target's hash moved "
              "(same.md, run.md, two.md twice: four cites and four refused rows)",
              LAST["cls"]["READ"] == 7 and LAST["stale"] == 8)

    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        for k, msg in enumerate(("base", "head")):
            fs = {W: text((old, new)[k]), "Salt/V.lean": V, "Salt/One/A.lean": V, "Salt/Two/A.lean": V,
                  "same.md": good["same.md"][k], **{q: t[k] for q, t in poor.items()},
                  PINS_FILE: "broken.md\ta phrase it does not hold\tpage\tnumbers\n"}
            if k:
                fs[READS_FILE] = taken.split("\n")[0] + "\n" + "".join(r for r, _ in refused.values())
                fs["gone.md"] = one
            for q, t in fs.items():
                os.makedirs(os.path.dirname(os.path.join(d, q)), exist_ok=True)
                open(os.path.join(d, q), "w", encoding="utf-8").write(t)
            g("add", "-A"); g("commit", "-q", "-m", msg)
        rcb = printed(lambda: main_rc(d, ["HEAD~1", "HEAD"]))[0]
        rows, why = LAST["rows"], {}
        for r in rows:
            if r["src"] == READS_FILE:
                why.setdefault(r["cite"], []).append(r["why"])
        for i, (_, phrase) in refused.items():
            check(f"READ refused: {i}: {phrase}", len(why.get(i, ())) == (2 if i == "b23" else 1) and all(phrase in w for w in why[i]))
        check("READ refused: CONTROL: the two right rows of that file are taken, no other cite is, and rc is 1",
              [r["src"] for r in rows if r["cls"] == "READ"] == ["dup.md", "same.md"] and rcb == 1)
    at = lambda t: carried(t, "W.lean:20")[0][1]
    para, table = "one\nThe bound foo is at\nsee W.lean:20 here\nand so on\nfar\n", "| a | W.lean:20 |\n| b | x |\n"
    check("READ: a read is bound to the line above its cite and the line below, and to no line farther; a blank line ends it, "
          "and a table row stands alone",
          at(para) != at(para.replace("foo", "bar")) and at(para) != at(para.replace("so on", "no more"))
          and at(para) == at(para.replace("one", "two").replace("far", "near"))
          and at("x\n\nW.lean:20\n\ny\n") == at("W.lean:20\n") == read_sha("W.lean:20")
          and at(table) == at(table.replace("b", "c")) != at(table.replace("| a", "| c")))
    check("READ: a neighbour's re-key does not undo a read (every `:N` is masked: a range, a list, a run-on list), and a "
          "changed word does",
          sh("see W.lean:10 and V.lean:3–7, :9 (`:12`)") == sh("see W.lean:10 and\n V.lean:4–8, :11 (`:13`)")
          and sh("X.lean:5/7/:9 a") == sh("X.lean:6/8/:10 a") and sh("a W.lean:3") != sh("b W.lean:3"))
    check("READ: DECLARED: the gate cannot tell whether the reader read it (LIMITS says so)",
          "never that the line is the right one or that the reader read it" in LIMITS)


def _self_test_inner():
    import tempfile
    ok = True

    def check(what, cond):
        nonlocal ok
        print(f"  {'ok ' if cond else 'BAD'} {what}")
        ok = ok and cond

    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        tgt = "".join(f"line {i}\n" for i in range(1, 11))
        open(os.path.join(d, "Salt/A.lean"), "w").write(tgt)
        open(os.path.join(d, "Salt/B.lean"), "w").write("see Salt/A.lean:3 and A.lean:8–9 and A.lean:5\n"
                                                         "both forms: A.lean:8 then A.lean:8–9\n")
        open(os.path.join(d, "note.md"), "w").write("A.lean:10 · Salt/A.lean:1 · BA.lean:3\n")
        open(os.path.join(d, "Salt/BA.lean"), "w").write("x\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        # head: two lines inserted above line 3, line 5 edited
        lines = tgt.split("\n")
        lines = lines[:2] + ["new a", "new b"] + lines[2:]
        lines[6] = "line 5 CHANGED"
        open(os.path.join(d, "Salt/A.lean"), "w").write("\n".join(lines))
        g("commit", "-q", "-am", "head")
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        by = {r["cite"]: r for r in rows}
        check("a shifted cite is RE-KEYED to its new line", by["Salt/A.lean:3"]["new"] == "Salt/A.lean:5")
        check("a shifted range is RE-KEYED end to end", by["A.lean:8–9"]["new"] == "A.lean:10–11")
        check("a cite of a CHANGED line is REPORTED, never rewritten", by["A.lean:5"]["cls"] == "REPORTED")
        check("a line above the edit is KEPT", by["Salt/A.lean:1"]["cls"] == "KEPT")
        check("a later line in a second file is RE-KEYED", by["A.lean:10"]["new"] == "A.lean:12")
        un = apply(d, "HEAD~1", "HEAD", rows)
        b = open(os.path.join(d, "Salt/B.lean")).read()
        check("--apply rewrites the moved cites", "Salt/A.lean:5 and A.lean:10–11" in b)
        check("--apply leaves the REPORTED cite as written", "and A.lean:5\n" in b)
        check("nothing unapplied", un == 0)
        check("a bare cite and a range starting at the same line are re-keyed apart",
              "both forms: A.lean:10 then A.lean:10–11" in b)
        check("a longer leaf sharing the suffix (BA.lean:3) is not read",
              not any(r["src"] == "note.md" and r["cite"].endswith("A.lean:3") for r in rows))
        check("... and not rewritten", "BA.lean:3\n" in open(os.path.join(d, "note.md")).read())
        new = open(os.path.join(d, "Salt/A.lean")).read().split("\n")
        check("the re-keyed line's text equals the base line's (content check)", new[4] == "line 3")
        g("commit", "-q", "-am", "rekeyed")
        _, rows3, cls3 = census(d, "HEAD~2", "HEAD")
        check("after the re-key is committed, the census reads it DONE, not RE-KEYED",
              cls3["RE-KEYED"] == 0 and cls3["DONE"] == cls["RE-KEYED"] and cls3["REPORTED"] == cls["REPORTED"])
        # an insertion directly after a cited line moves nothing at or above it
        g("checkout", "-q", "--", "."); g("reset", "-q", "--hard", "HEAD~2")
        t2 = tgt.split("\n"); t2 = t2[:3] + ["inserted after 3"] + t2[3:]
        open(os.path.join(d, "Salt/A.lean"), "w").write("\n".join(t2))
        g("commit", "-q", "-am", "head2")
        _, rows2, _ = census(d, "HEAD~1", "HEAD")
        by2 = {r["cite"]: r for r in rows2}
        check("an insertion AFTER a cited line keeps it (no off-by-one)", by2["Salt/A.lean:3"]["cls"] == "KEPT")
        check("... and moves the line below it", by2["A.lean:5"]["new"] == "A.lean:6")
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        g("config", "diff.renames", "false")          # the census must not depend on this (paper LOW 3)
        os.makedirs(os.path.join(d, "Salt"))
        ten = "".join(f"line {i}\n" for i in range(1, 11))
        for n in ("C", "E", "R"):
            open(os.path.join(d, f"Salt/{n}.lean"), "w").write(ten)
        open(os.path.join(d, "cites.md"), "w").write(
            "C.lean:3–6 · E.lean:3–6 · R.lean:2 · C.lean:99\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        c = ten.split("\n"); c[4] = "line 5 EDITED"                      # interior edit of 3–6
        open(os.path.join(d, "Salt/C.lean"), "w").write("\n".join(c))
        e = ten.split("\n"); e = e[:4] + ["inserted"] + e[4:]             # interior insertion in 3–6
        open(os.path.join(d, "Salt/E.lean"), "w").write("\n".join(e))
        g("mv", "Salt/R.lean", "Salt/R2.lean")                              # a renamed target
        g("commit", "-q", "-am", "head")
        _, rows4, cls4 = census(d, "HEAD~1", "HEAD")
        b4 = {r["cite"]: r for r in rows4}
        check("a range whose INTERIOR line was edited in place is never KEPT: INTERIOR, printed (paper LOW 1; #462)",
              b4.get("C.lean:3–6", {}).get("cls") == "INTERIOR")
        check("a range that gained an INTERIOR line is REPORTED (paper LOW 1)",
              b4.get("E.lean:3–6", {}).get("cls") == "REPORTED")
        check("a cite into a RENAMED target is REPORTED, never skipped (paper LOW 2)",
              b4.get("R.lean:2", {}).get("cls") == "REPORTED")
        check("a cite past the base file's end is PRE-STALE, not this edit's",
              b4.get("C.lean:99", {}).get("cls") == "PRE-STALE")
    # a NESTED re-key (h2c, salt #567's XCeil cut): an edit moves X, this tool re-keys Y's cite of X, and Z
    # cites a range of Y around that line. The range is as read, so it is KEPT; the same line edited to any
    # OTHER number (W) is a real interior edit and stays REPORTED (LOW 1).
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        ten = "".join(f"line {i}\n" for i in range(1, 11))
        open(os.path.join(d, "Salt/X.lean"), "w").write(ten)
        for n, c in (("Y", "X.lean:8"), ("W", "X.lean:9")):
            y = [f"{n} {i}" for i in range(1, 11)]; y[4] = f"-- see {c}"
            open(os.path.join(d, f"Salt/{n}.lean"), "w").write("\n".join(y) + "\n")
        open(os.path.join(d, "z.md"), "w").write("Y.lean:3–7 · W.lean:3–7 · Y.lean:5\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/X.lean"), "w").write("a\nb\n" + ten)        # X moves by two
        g("commit", "-q", "-am", "move X")
        _, r7, _ = census(d, "HEAD~1", "HEAD")
        apply(d, "HEAD~1", "HEAD", r7)                                         # Y: X.lean:10 · W: X.lean:11
        w = open(os.path.join(d, "Salt/W.lean")).read().replace("X.lean:11", "X.lean:12")
        open(os.path.join(d, "Salt/W.lean"), "w").write(w)                     # W: a hand edit, not the tool's
        g("commit", "-q", "-am", "rekeyed")
        _, rows7, cls7 = census(d, "HEAD~2", "HEAD")
        k7 = {(r["src"], r["cite"]): r for r in rows7}
        check("a range whose interior line changed ONLY by this tool's re-key is KEPT (h2c, #567)",
              k7.get(("z.md", "Y.lean:3–7"), {}).get("cls") == "KEPT")
        check("... and so is a cite of that line itself",
              k7.get(("z.md", "Y.lean:5"), {}).get("cls") == "KEPT")
        check("... counted apart, so the verdict says it", cls7["NESTED"] == 2)
        y = open(os.path.join(d, "Salt/Y.lean")).read()
        open(os.path.join(d, "Salt/Y.lean"), "w").write("top\n" + y)           # now Y moves too: its nested cites re-key
        g("commit", "-q", "-am", "Y moves")
        _, r8, c8 = census(d, "HEAD~3", "HEAD")
        rd = [c for c in (x.split("\t") for x in draft_reads(d, "HEAD~3", "HEAD", r8)) if c[2] == "Y.lean:5"]
        open(os.path.join(d, READS_FILE), "w").write("\t".join(rd[0][:6] + ["author-a", "reader-b", "2026-12-22"]) + "\n")
        g("add", "-A"); g("commit", "-q", "-m", "a read")
        _, r9, c9 = census(d, "HEAD~4", "HEAD")
        check("... and a nested re-key that a reader has read is READ and leaves that count (KEPT or RE-KEYED cites only)",
              (c8["NESTED"], c8["READ"], c9["NESTED"], c9["READ"]) == (2, 0, 1, 1))
        g("reset", "-q", "--hard", "HEAD~2")
        check("the same line edited to ANOTHER number is never KEPT: INTERIOR, printed (LOW 1 stands; #462)",
              k7.get(("z.md", "W.lean:3–7"), {}).get("cls") == "INTERIOR")
        check("... and the wrong hand number itself still reads stale, on its own row",
              k7.get(("Salt/W.lean", "X.lean:9"), {}).get("cls") in ("RE-KEYED", "REPORTED")
              and main_rc(d, ["HEAD~2", "HEAD"]) == 1)
        check("... and the nested cite itself reads DONE in Y",
              k7.get(("Salt/Y.lean", "X.lean:8"), {}).get("cls") == "DONE")
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        ten = "".join(f"line {i}\n" for i in range(1, 11))
        open(os.path.join(d, "Salt/P.lean"), "w").write(ten)
        body = "see P.lean:7.\n"
        open(os.path.join(d, "pinned.tex"), "w").write(body + "file:line citations refer to\nthe archived snapshot.\n")
        open(os.path.join(d, "live.tex"), "w").write(body)
        g("add", "-A"); g("commit", "-q", "-m", "base")
        t = ten.split("\n"); t = ["inserted"] + t
        open(os.path.join(d, "Salt/P.lean"), "w").write("\n".join(t))
        g("commit", "-q", "-am", "head")
        _, rows5, cls5 = census(d, "HEAD~1", "HEAD")
        k5 = {(r["src"], r["cite"]): r for r in rows5}
        check("a manuscript pinned to an archive (clause hard-wrapped) is PINNED, not re-keyed",
              k5.get(("pinned.tex", "P.lean:7"), {}).get("cls") == "PINNED" and cls5["PINNED"] == 1)
        check("... and its control, the same text without the clause, is RE-KEYED",
              k5.get(("live.tex", "P.lean:7"), {}).get("new") == "P.lean:8")
        apply(d, "HEAD~1", "HEAD", rows5)
        check("--apply leaves the pinned manuscript byte-identical",
              open(os.path.join(d, "pinned.tex")).read().startswith(body))
        # a DECLARED published manuscript is pinned whatever its words (the helm's scope of condition 5)
        open(os.path.join(d, "kept.tex"), "w").write(body)
        g("add", "-A"); g("commit", "-q", "-m", "kept")
        t = ["inserted again"] + open(os.path.join(d, "Salt/P.lean")).read().split("\n")
        open(os.path.join(d, "Salt/P.lean"), "w").write("\n".join(t))
        g("commit", "-q", "-am", "head3")
        _, rows6, _ = census(d, "HEAD~1", "HEAD", published=("kept.tex",))
        k6 = {(r["src"], r["cite"]): r for r in rows6}
        check("a DECLARED published manuscript is PINNED though it carries no clause",
              k6.get(("kept.tex", "P.lean:7"), {}).get("cls") == "PINNED")
        check("... and the same text undeclared is RE-KEYED (control)",
              k6.get(("live.tex", "P.lean:8"), {}).get("new") == "P.lean:9")
        check("a diff that does not touch a published manuscript is not refused",
              refusals(d, "HEAD~1", "HEAD", published=("kept.tex",)) == [])
        open(os.path.join(d, "kept.tex"), "w").write("see P.lean:9.\n")
        g("commit", "-q", "-am", "edits the manuscript")
        check("a diff that EDITS a published manuscript is REFUSED, naming it",
              refusals(d, "HEAD~2", "HEAD", published=("kept.tex",)) == ["kept.tex"])
        check("... and main() exits 3 on it",
              main_rc(d, ["HEAD~2", "HEAD"], published=("kept.tex",)) == 3)
        # paper's flagship-shaped fixture: an undeclared main.tex kept as submitted by its sibling ERRATA
        os.makedirs(os.path.join(d, "pap"))
        open(os.path.join(d, "pap/main.tex"), "w").write("see P.lean:9.\n")
        open(os.path.join(d, "pap/ERRATA.md"), "w").write("The manuscript itself is kept as\nsubmitted.\n")
        g("add", "-A"); g("commit", "-q", "-m", "flagship-shaped")
        t = ["inserted thrice"] + open(os.path.join(d, "Salt/P.lean")).read().split("\n")
        open(os.path.join(d, "Salt/P.lean"), "w").write("\n".join(t))
        g("commit", "-q", "-am", "head4")
        _, rows7, _ = census(d, "HEAD~1", "HEAD", published=())
        k7 = {(r["src"], r["cite"]): r for r in rows7}
        check("an undeclared main.tex whose ERRATA keeps it as submitted is PINNED by its ERRATA",
              k7.get(("pap/main.tex", "P.lean:9"), {}).get("road") == "ERRATA")
        check("a non-.tex file QUOTING the clause (this tool) is not pinned",
              pin_road(d, "HEAD", "tool.py", "x = 'citations refer to the archived snapshot'", ()) is None)
    # the live repo: every manuscript a word road pins is DECLARED (derived from the tree's bytes)
    here = git(os.path.dirname(os.path.abspath(__file__)), "rev-parse", "--show-toplevel").strip()
    roads = {f: pin_road(here, "HEAD", f, show(here, "HEAD", f), ())
             for f in git(here, "ls-tree", "-r", "--name-only", "HEAD").split() if f.endswith(TEXT)}
    word = sorted(f for f, w in roads.items() if w)
    check(f"in this repo, the {len(word)} manuscript(s) a word road pins are all DECLARED, and the list "
          "names no file the tree lacks", word and set(word) <= set(PUBLISHED) and set(PUBLISHED) <= set(roads))
    # the live repo: the tree needles see every page this repository has ALREADY ruled a pin (the pins file at HEAD).
    # A pinned page the needles cannot see is a shape the pin question would miss on the next page written like it:
    # add a needle for it. (Whole-page: a needle hit anywhere on the page counts, not only on the pin phrase's line.)
    lp = declared_pins(here, "HEAD")
    blind = sorted(p for p in lp if show(here, "HEAD", p) is not None and not tree_line(show(here, "HEAD", p)))
    check(f"in this repo, the tree needles see each of the {len(lp)} pinned page(s) (not seen: {', '.join(blind) or 'none'})",
          bool(lp) and not blind)
    # CHAINS: one cite's new number is another's old one (paper-free find, 10-27, a 168-cite batch)
    for direction, edit in (("down", lambda t: t[1:]), ("up", lambda t: ["ins"] + t)):
        with tempfile.TemporaryDirectory() as d:
            g = lambda *a: git(d, *a)
            g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
            os.makedirs(os.path.join(d, "Salt"))
            ten = "".join(f"line {i}\n" for i in range(1, 11))
            open(os.path.join(d, "Salt/C.lean"), "w").write(ten)
            open(os.path.join(d, "c.md"), "w").write("C.lean:5 and C.lean:6 and C.lean:7\n")
            g("add", "-A"); g("commit", "-q", "-m", "base")
            open(os.path.join(d, "Salt/C.lean"), "w").write("\n".join(edit(ten.split("\n"))))
            g("commit", "-q", "-am", "head")
            _, rows8, _ = census(d, "HEAD~1", "HEAD")
            un = apply(d, "HEAD~1", "HEAD", rows8)
            want = ("C.lean:4 and C.lean:5 and C.lean:6\n" if direction == "down"
                    else "C.lean:6 and C.lean:7 and C.lean:8\n")
            check(f"a CHAIN of re-keys ({direction}) is applied whole, nothing unapplied",
                  un == 0 and open(os.path.join(d, "c.md")).read() == want)
            g("commit", "-q", "-am", "rekeyed")
            _, _, cls9 = census(d, "HEAD~2", "HEAD")
            check(f"... and after the commit every link of the chain ({direction}) reads DONE",
                  cls9["DONE"] == 3 and cls9["RE-KEYED"] == 0 and cls9["REPORTED"] == 0)
    # A NEW ROW BESIDE MOVED ONES may carry the number that they moved to; each moved row is then looked up by itself
    moved = "| a | T.lean:5 |\n| b | T.lean:5 |\n"
    for label, page, done, stale in (
            ("a new row cites the line that two moved rows cite: both read DONE",
             "| a | T.lean:7 |\n| new | T.lean:7 |\n| b | T.lean:7 |\n", 2, 0),
            ("... and with a moved row reworded beside its cite",
             "| a | T.lean:7, other words |\n| new | T.lean:7 |\n| b | T.lean:7 |\n", 2, 0),
            ("... a new row written with the OLD number: the two do not read DONE",
             "| a | T.lean:7 |\n| new | T.lean:5 |\n| new2 | T.lean:7 |\n| b | T.lean:7 |\n", 0, 2),
            ("... a moved row mended to a WRONG number is not hidden by two new rows with the right one",
             "| a | T.lean:7 |\n| new | T.lean:7 |\n| new2 | T.lean:7 |\n| b | T.lean:9 |\n", 0, 2),
            ("... a moved row that is gone is not made up for by new rows",
             "| a | T.lean:7 |\n| new | T.lean:7 |\n| new2 | T.lean:7 |\n", 0, 2),
            ("... nor is one that stands and has dropped its cite",
             "| a | T.lean:7 |\n| new | T.lean:7 |\n| new2 | T.lean:7 |\n| b | no cite |\n", 0, 2),
            ("... a moved row that stands twice at HEAD is not looked up: neither reads DONE",
             "| a | T.lean:7 |\n| a | T.lean:9 |\n| new | T.lean:7 |\n| b | T.lean:7 |\n", 0, 2)):
        with tempfile.TemporaryDirectory() as d:
            g = lambda *a: git(d, *a)
            g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
            os.makedirs(os.path.join(d, "Salt"))
            ten = "".join(f"line {i}\n" for i in range(1, 11))
            open(os.path.join(d, "Salt/T.lean"), "w").write(ten)
            open(os.path.join(d, "t.md"), "w").write(moved)
            g("add", "-A"); g("commit", "-q", "-m", "base")
            open(os.path.join(d, "Salt/T.lean"), "w").write("x\ny\n" + ten)
            open(os.path.join(d, "t.md"), "w").write(page)
            g("commit", "-q", "-am", "head")
            _, _, c10 = census(d, "HEAD~1", "HEAD")
            check(f"{label} (DONE {c10['DONE']}, RE-KEYED {c10['RE-KEYED']})", c10["DONE"] == done and c10["RE-KEYED"] == stale)
    # ... and what that rule must not hide (evidence's read of a122cffe, 2026-12-23): line 5 moves to 7, a new row has 7 too, and
    # another cite of the same file is mended by hand to a wrong number
    one, two = "| a | T.lean:5 |\n", "| a | T.lean:5 |\n| c | T.lean:3 |\n"
    for label, base, page, edited, want in (
            ("a cite of an EDITED line mended to the moved row's number stays REPORTED",
             two, "| a | T.lean:7 |\n| c | T.lean:7 |\n", True, (1, 0, 1, 0)),
            ("... and beside two moved rows",
             moved + "| c | T.lean:3 |\n", "| a | T.lean:7 |\n| b | T.lean:7 |\n| c | T.lean:7 |\n", True, (2, 0, 1, 0)),
            ("a moved cite mended wrong beside a fresh right one, in one row, does not read DONE",
             one, "| a | T.lean:9, and T.lean:7 |\n| new | T.lean:7 |\n", False, (0, 1, 0, 0)),
            ("... nor with the old number left in another spelling",
             one, "| a | T.lean:7, Salt/T.lean:5 |\n| new | T.lean:7 |\n", False, (0, 1, 0, 0)),
            ("a row that cites two moved lines, both re-keyed, and a new row with one of the numbers: both read DONE",
             "| a | T.lean:5 and T.lean:1 |\n", "| a | T.lean:7 and T.lean:3 |\n| new | T.lean:7 |\n", False, (2, 0, 0, 0)),
            ("... and with the second one mended wrong: neither",
             "| a | T.lean:5 and T.lean:1 |\n", "| a | T.lean:7 and T.lean:9 |\n| new | T.lean:7 |\n", False, (0, 2, 0, 0)),
            ("... a moved row that also got ANOTHER moved row's new number: it does not read DONE, the other one does",
             "| a | T.lean:5 |\n| b | T.lean:1 |\n", "| a | T.lean:7, T.lean:3 |\n| b | T.lean:3 |\n| new | T.lean:7 |\n", False, (1, 1, 0, 0)),
            ("... a cite of the edited line that is really gone, and no new row: still GONE",
             two, "| a | T.lean:7 |\n| c | no cite |\n", True, (1, 0, 0, 1)),
            ("a row with a moved cite and one of a line that did not move (two lines go in above line 3), and a new row",
             "| a | T.lean:5 and T.lean:1 |\n", "| a | T.lean:7 and T.lean:1 |\n| new | T.lean:7 |\n", None, (1, 0, 0, 0))):
        with tempfile.TemporaryDirectory() as d:
            g = lambda *a: git(d, *a)
            g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
            os.makedirs(os.path.join(d, "Salt"))
            ten = "".join(f"line {i} of the file, long enough\n" for i in range(1, 11))
            open(os.path.join(d, "Salt/T.lean"), "w").write(ten)
            open(os.path.join(d, "t.md"), "w").write(base)
            g("add", "-A"); g("commit", "-q", "-m", "base")
            there = ten.replace("line 3 of the file, long enough", "line three, written anew") if edited else ten
            cut = there.index("line 3 ") if edited is None else 0
            open(os.path.join(d, "Salt/T.lean"), "w").write(there[:cut] + "x\ny\n" + there[cut:])
            open(os.path.join(d, "t.md"), "w").write(page)
            g("commit", "-q", "-am", "head")
            _, _, c11 = census(d, "HEAD~1", "HEAD")
            got = tuple(c11[k] for k in ("DONE", "RE-KEYED", "REPORTED", "GONE"))
            check(f"{label} (DONE, RE-KEYED, REPORTED, GONE = {got})", got == want)
    # ... nor may it take a line that nobody mended for a mended one. Two cites of W trade numbers here (h2c's scenario, salt
    # #1073: Y's line is mapped in Y's own nested pass), so the untouched line carries both new numbers already
    for label, base, page, want in (
            ("a page that nobody touched, whose two cites trade numbers, does not read DONE",
             "W.lean:2, then W.lean:3\n", "W.lean:2, then W.lean:3\n", (0, 2)),
            ("... nor with a word of its line changed and the cites left as they were",
             "| a | W.lean:2, then W.lean:3 |\n", "| a | W.lean:2, and then W.lean:3 |\n", (0, 2)),
            ("... and with the two numbers traded by hand it does",
             "| a | W.lean:2, then W.lean:3 |\n", "| a | W.lean:3, then W.lean:2 |\n", (2, 0))):
        with tempfile.TemporaryDirectory() as d:
            g = lambda *a: git(d, *a)
            g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
            os.makedirs(os.path.join(d, "Salt"))
            xb = "".join(f"x{i}\n" for i in range(1, 13))
            for tree in ({"Salt/X.lean": xb, "Salt/Y.lean": "y1\ny2\nref X.lean:5\ny4\n",
                          "Salt/W.lean": "w1\nsee X.lean:5\nmid Y.lean:3\nsee X.lean:5\nw5\n", "m.md": base},
                         {"Salt/X.lean": "n1\nn2\nn3\nn4\n" + xb, "Salt/Y.lean": "top\ny1\ny2\nref X.lean:9\ny4\n",
                          "Salt/W.lean": "w1\nmid Y.lean:4\nsee X.lean:9\nw5\n", "m.md": page}):
                for f, text in tree.items():
                    open(os.path.join(d, f), "w").write(text)
                g("add", "-A"); g("commit", "-q", "-m", "c")
            _, rows12, _ = census(d, "HEAD~1", "HEAD")
            got = tuple(sum(r["src"] == "m.md" and r["cls"] == k for r in rows12) for k in ("DONE", "RE-KEYED"))
            check(f"{label} (DONE, RE-KEYED = {got})", got == want)
    # RECORDS: a re-key inside a read sentence re-hashes its record (paper's root, 10-27: three PRs went red on it)
    cpl = _cpl()
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        lean = "theorem foo : True := trivial\n" + "".join(f"-- line {i}\n" for i in range(2, 11))
        open(os.path.join(d, "Salt/A.lean"), "w").write(lean)
        readme = ("# T\n\nWe proved foo at Salt/A.lean:3 and Salt/A.lean:4.\n\n"
                  "We proved foo again, see Salt/A.lean:2.\n\nWe proved foo with no cite.\n\n"
                  "We proved foo by Salt/A.lean:6 at once.\n\nWe proved foo near Salt/A.lean:8.\n")
        open(os.path.join(d, "README.md"), "w").write(readme)
        g("add", "-A"); g("commit", "-q", "-m", "pre")
        sent = claim_shas(cpl, "README.md", readme)
        by_text = {v: k for k, v in sent.items()}
        s1 = "We proved foo at Salt/A.lean:3 and Salt/A.lean:4."
        s2 = "We proved foo with no cite."
        _, stmt = cpl.decl_statement(cpl.aan.Repo(d), "Salt/A.lean::foo")
        ss = cpl.sha12(stmt)
        recs = [f"r1\tREADME.md\t{by_text[s1]}\tSalt/A.lean::foo\t{ss}\tmath\tpaper\t2026-10-27",
                f"r2\tREADME.md\t{by_text[s2]}\tSalt/A.lean::foo\t{ss}\tmath\tpaper\t2026-10-27",
                f"r3\tREADME.md\t000000000000\tSalt/A.lean::foo\t{ss}\tmath\tpaper\t2026-10-27",
                f"r4\tREADME.md\t{by_text['We proved foo by Salt/A.lean:6 at once.']}\tSalt/A.lean::foo\t{ss}\tmath\tpaper\t2026-10-27",
                f"r5\tREADME.md\t{by_text['We proved foo near Salt/A.lean:8.']}\tSalt/A.lean::foo\t{ss}\tmath\tpaper\t2026-10-27"]
        reads0 = "\n".join(recs) + "\n"
        base0 = f"{by_text['We proved foo again, see Salt/A.lean:2.']}\tREADME.md\tclaim\n"
        open(os.path.join(d, ".prose-lean-reads"), "w").write(reads0)
        open(os.path.join(d, ".prose-lean-baseline"), "w").write(base0)
        g("add", "-A"); g("commit", "-q", "-m", "base")
        t = lean.split("\n"); t = t[:1] + ["-- inserted"] + t[1:]          # every line below 1 moves down one
        open(os.path.join(d, "Salt/A.lean"), "w").write("\n".join(t))
        open(os.path.join(d, "README.md"), "w").write(readme.replace("at once.", "right away.")   # a WORD changes
                                                       .replace("Salt/A.lean:8.", "Salt/A.lean:10."))  # a hand cite
        g("commit", "-q", "-am", "head")
        rc = main_rc(d, ["HEAD~1", "HEAD"], applied=True, published=())
        reads1 = open(os.path.join(d, ".prose-lean-reads")).read().split("\n")
        new1 = "We proved foo at Salt/A.lean:4 and Salt/A.lean:5."
        check("--apply re-keys a CHAIN inside one read sentence (3->4, 4->5)",
              new1 in open(os.path.join(d, "README.md")).read())
        check("... and re-hashes its record to the rewritten sentence's hash",
              reads1[0].split("\t")[2] == cpl.sha12(new1) != by_text[s1])
        check("... changing only claim-sha12 (id, declaration, readers, date stand)",
              reads1[0].split("\t")[:2] + reads1[0].split("\t")[3:] == recs[0].split("\t")[:2] + recs[0].split("\t")[3:])
        check("a record whose sentence carries no moved cite is byte-unchanged", reads1[1] == recs[1])
        check("a record already stale BEFORE the apply is not rewritten (not this re-key's)", reads1[2] == recs[2])
        check("a sentence whose only change is an applied re-key PLUS one changed word is NOT re-hashed (r4)",
              reads1[3] == recs[3])
        check("a sentence whose cite changed by a re-key this run did NOT apply is NOT re-hashed (r5)",
              reads1[4] == recs[4])
        check("... both are REPORTED as RECORD-STALE, by id", sorted(k for k, _, _ in LAST["recs"][1]) == ["r4", "r5"])
        check("a BASELINE row hit by a re-key is left as written (the ratchet refuses a re-hash) ...",
              open(os.path.join(d, ".prose-lean-baseline")).read() == base0)
        check("... and counted: the stale total is REPORTED + RECORD-STALE + BASELINE-HIT (1 here), and the run exits 1",
              len(LAST["recs"][2]) == 1 and rc == 1 and
              LAST["stale"] == LAST["cls"]["REPORTED"] + len(LAST["recs"][1]) + len(LAST["recs"][2]))
        found = cpl.scan(d)[0]
        stale_ids = sorted(m.split(":")[0] for _, _, c, m in found if c == "STALE-CLAIM")
        check("end to end: check_prose_lean reads r1 green after the apply (r3 stale at BASE, r4 r5 left for a reader)",
              stale_ids == ["r3", "r4", "r5"])
    # a LIST cite (salt #570: `XCeil.lean:152, :135` had its first member re-keyed and its second left stale): the
    # list is one cite, re-keyed whole; a plain cite of the list's first line is a separate cite; a list whose later
    # member's line was edited is REPORTED as a whole.
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        ten = "".join(f"line {i}\n" for i in range(1, 11))
        open(os.path.join(d, "Salt/L.lean"), "w").write(ten)
        open(os.path.join(d, "Salt/E.lean"), "w").write(ten)
        open(os.path.join(d, "a.md"), "w").write(
            "L.lean:3, :8 · L.lean:2-3, :9 · L.lean:3 · E.lean:2, :7\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/L.lean"), "w").write("a\nb\n" + ten)          # L moves by two
        open(os.path.join(d, "Salt/E.lean"), "w").write(ten.replace("line 7\n", "LINE SEVEN\n"))
        g("commit", "-q", "-am", "edit")
        _, r8, c8 = census(d, "HEAD~1", "HEAD")
        k8 = {r["cite"]: r for r in r8 if r["src"] == "a.md"}
        check("a list cite is ONE cite, re-keyed whole (every member)",
              k8.get("L.lean:3, :8", {}).get("new") == "L.lean:5, :10")
        check("... a ranged list too", k8.get("L.lean:2-3, :9", {}).get("new") == "L.lean:4-5, :11")
        check("... and a plain cite of the list's first line is its own cite",
              k8.get("L.lean:3", {}).get("new") == "L.lean:5")
        check("a list whose LATER member's line was edited is REPORTED as a whole",
              k8.get("E.lean:2, :7", {}).get("cls") == "REPORTED")
        apply(d, "HEAD~1", "HEAD", r8)
        check("--apply rewrites every member, and the plain cite apart",
              open(os.path.join(d, "a.md")).read() ==
              "L.lean:5, :10 · L.lean:4-5, :11 · L.lean:5 · E.lean:2, :7\n")
        g("commit", "-q", "-am", "rekeyed")
        _, r9, c9 = census(d, "HEAD~2", "HEAD")
        k9 = {r["cite"]: r["cls"] for r in r9 if r["src"] == "a.md"}
        check("... and after the apply the list cites read DONE",
              k9.get("L.lean:3, :8") == "DONE" and k9.get("L.lean:2-3, :9") == "DONE")
        check("the record re-hash (substitute) also leaves a plain cite's twin at the head of a list alone",
              substitute("X.lean:5, :7 and X.lean:5", {"X.lean:5": "X.lean:6"}) == "X.lean:5, :7 and X.lean:6")
    # a SLASH list (paper's LOW on salt #572: flags.md's `PriceTwo.lean:391/316` had its `/316` neither re-keyed
    # nor REPORTED): `Leaf.lean:N/M` is the same one cite as `Leaf.lean:N, :M`.
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        ten = "".join(f"line {i}\n" for i in range(1, 11))
        open(os.path.join(d, "Salt/L.lean"), "w").write(ten)
        open(os.path.join(d, "Salt/E.lean"), "w").write(ten)
        open(os.path.join(d, "a.md"), "w").write(
            "L.lean:3/8 · L.lean:2-3/9/4 · L.lean:3 · E.lean:2/7\n")
        os.makedirs(os.path.join(d, "scripts"))
        open(os.path.join(d, "scripts/rekey_cites.py"), "w").write("# a quoted example: `L.lean:3, :8`\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/L.lean"), "w").write("a\nb\n" + ten)          # L moves by two
        open(os.path.join(d, "Salt/E.lean"), "w").write(ten.replace("line 7\n", "LINE SEVEN\n"))
        g("commit", "-q", "-am", "edit")
        _, rs, _ = census(d, "HEAD~1", "HEAD")
        ks = {r["cite"]: r for r in rs if r["src"] == "a.md"}
        check("a slash list is ONE cite, re-keyed whole (every member)",
              ks.get("L.lean:3/8", {}).get("new") == "L.lean:5/10")
        check("... a ranged head and three members", ks.get("L.lean:2-3/9/4", {}).get("new") == "L.lean:4-5/11/6")
        check("this tool's own source is not read: its cites are quotations (salt #570's carry)",
              not any(r["src"] == "scripts/rekey_cites.py" for r in rs)
              and "L.lean:3, :8" in open(os.path.join(d, "scripts/rekey_cites.py")).read())
        check("... and a plain cite of the slash list's first line is its own cite",
              ks.get("L.lean:3", {}).get("new") == "L.lean:5")
        check("a slash list whose LATER member's line was edited is REPORTED as a whole",
              ks.get("E.lean:2/7", {}).get("cls") == "REPORTED")
        apply(d, "HEAD~1", "HEAD", rs)
        check("--apply rewrites every slash member, and the plain cite apart",
              open(os.path.join(d, "a.md")).read() ==
              "L.lean:5/10 · L.lean:4-5/11/6 · L.lean:5 · E.lean:2/7\n")
        check("the record re-hash (substitute) leaves a plain cite's twin at the head of a slash list alone",
              substitute("X.lean:5/7 and X.lean:5", {"X.lean:5": "X.lean:6"}) == "X.lean:5/7 and X.lean:6")
    with tempfile.TemporaryDirectory() as d:                                 # the SHORT form (row 111)
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt/X")); os.makedirs(os.path.join(d, "Salt/Y"))
        ten = "".join(f"line {i}\n" for i in range(1, 11))
        for n in ("Salt/S.lean", "Salt/X/D.lean", "Salt/Y/D.lean"):
            open(os.path.join(d, n), "w").write(ten)
        open(os.path.join(d, "Salt/T.lean"), "w").write(
            "S:3 · `S`:4 · `S` :5 · `S:6` · S:2–3 · S:3, :8 · S.lean:3 · S:5 · BS:3 · S:99 · D:3 · S :3\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/S.lean"), "w").write("a\nb\n" + ten.replace("line 5\n", "LINE FIVE\n"))
        open(os.path.join(d, "Salt/X/D.lean"), "w").write("a\n" + ten)
        g("commit", "-q", "-am", "edit")
        _, rs, cls = census(d, "HEAD~1", "HEAD")
        ks = {r["cite"]: r for r in rs if r["src"] == "Salt/T.lean"}
        check("short form `S:3` is RE-KEYED", ks.get("S:3", {}).get("new") == "S:5")
        check("... and `` `S`:4 `` and `` `S` :5 `` are read (the second REPORTED: its line was edited)",
              ks.get("S`:4", {}).get("new") == "S`:6" and ks.get("S` :5", {}).get("cls") == "REPORTED")
        check("... and a short cite inside backticks, a range, a list",
              ks.get("S:6", {}).get("new") == "S:8" and ks.get("S:2–3", {}).get("new") == "S:4–5"
              and ks.get("S:3, :8", {}).get("new") == "S:5, :10")
        check("... the long form is still read once, apart", ks.get("S.lean:3", {}).get("new") == "S.lean:5")
        check("... a longer leaf (BS:3) and a spaced `S :3` are not read",
              not any(c.startswith(("BS", "S :")) for c in ks))
        check("... past the end is PRE-STALE", ks.get("S:99", {}).get("cls") == "PRE-STALE")
        check("... a short leaf two files share (D) is AMBIGUOUS, never rewritten",
              ks.get("D:3", {}).get("cls", "AMBIGUOUS") == "AMBIGUOUS" and cls["AMBIGUOUS"] >= 1)
        apply(d, "HEAD~1", "HEAD", rs)
        check("--apply rewrites the short cites and leaves the REPORTED one as written",
              open(os.path.join(d, "Salt/T.lean")).read() ==
              "S:5 · `S`:6 · `S` :5 · `S:8` · S:4–5 · S:5, :10 · S.lean:5 · S:5 · BS:3 · S:99 · D:3 · S :3\n")
    with tempfile.TemporaryDirectory() as d:                                 # the PARENTHESISED form (row 194)
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt/X")); os.makedirs(os.path.join(d, "Salt/Y"))
        ten = "".join(f"line {i}\n" for i in range(1, 11))
        for n in ("Salt/P.lean", "Salt/X/D.lean", "Salt/Y/D.lean"):
            open(os.path.join(d, n), "w").write(ten)
        open(os.path.join(d, "Salt/U.lean"), "w").write(
            "`P.thm` (:3) · `P.ns.thm'` (:4) · `P.lean` (:2–3) · `P` (:6) · `P.thm` (:5) · `P.thm` (:99) "
            "· `D.thm` (:3) · `BP.thm` (:3) · P.thm (:3) · `P.thm` (:3, :8)\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/P.lean"), "w").write("a\nb\n" + ten.replace("line 5\n", "LINE FIVE\n"))
        open(os.path.join(d, "Salt/X/D.lean"), "w").write("a\n" + ten)
        g("commit", "-q", "-am", "edit")
        _, rs, cls = census(d, "HEAD~1", "HEAD")
        kp = {r["cite"]: r for r in rs if r["src"] == "Salt/U.lean"}
        check("parenthesised `P.thm` (:3) is RE-KEYED", kp.get("`P.thm` (:3", {}).get("new") == "`P.thm` (:5")
        check("... a dotted decl name, a `.lean` range, a bare backticked leaf are read",
              kp.get("`P.ns.thm'` (:4", {}).get("new") == "`P.ns.thm'` (:6"
              and kp.get("`P.lean` (:2–3", {}).get("new") == "`P.lean` (:4–5"
              and kp.get("`P` (:6", {}).get("new") == "`P` (:8")
        check("... an edited line is REPORTED, past the end PRE-STALE",
              kp.get("`P.thm` (:5", {}).get("cls") == "REPORTED" and kp.get("`P.thm` (:99", {}).get("cls") == "PRE-STALE")
        check("... a list inside the parentheses is read whole", kp.get("`P.thm` (:3, :8", {}).get("new") == "`P.thm` (:5, :10")
        check("... a shared leaf (D) is never rewritten; a longer leaf and an unbackticked cite are not read",
              kp.get("`D.thm` (:3", {}).get("cls", "AMBIGUOUS") == "AMBIGUOUS"
              and not any(c.startswith(("`BP", "P.thm")) for c in kp))
        apply(d, "HEAD~1", "HEAD", rs)
        check("--apply rewrites the parenthesised cites and leaves the REPORTED one as written",
              open(os.path.join(d, "Salt/U.lean")).read() ==
              "`P.thm` (:5) · `P.ns.thm'` (:6) · `P.lean` (:4–5) · `P` (:8) · `P.thm` (:5) · `P.thm` (:99) "
              "· `D.thm` (:3) · `BP.thm` (:3) · P.thm (:3) · `P.thm` (:5, :10)\n")
    with tempfile.TemporaryDirectory() as d:          # the two parenthesised shapes paren_re did not read (row 594)
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        ten = "".join(f"line {i}\n" for i in range(1, 11))
        open(os.path.join(d, "Salt/Q.lean"), "w").write(ten)
        base_u = ("`Q.thm` (`:3`) · `Q.ins (:4)` · `Q.alt` (`:5`) · `Q.ns.x (:6–7)` · `Q.two`  (:8) · Q.bare (:8) "
                  "· `Q (:9)` · `Q.sp ace (:9)` · `Q.sp ace` (:9) · `Q.sp ace` (`:9`)\n")
        open(os.path.join(d, "Salt/V.lean"), "w").write(base_u)
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/Q.lean"), "w").write("a\nb\n" + ten.replace("line 5\n", "LINE FIVE\n"))
        g("commit", "-q", "-am", "edit")
        _, rs, cls = census(d, "HEAD~1", "HEAD")
        kq = {r["cite"]: r for r in rs if r["src"] == "Salt/V.lean"}
        check("the number in its own backticks, `Q.thm` (`:3`), is RE-KEYED",
              kq.get("`Q.thm` (`:3", {}).get("new") == "`Q.thm` (`:5")
        check("the parenthesis inside the backticks, `Q.ins (:4)`, is RE-KEYED, and a range in that shape end to end",
              kq.get("`Q.ins (:4", {}).get("new") == "`Q.ins (:6"
              and kq.get("`Q.ns.x (:6–7", {}).get("new") == "`Q.ns.x (:8–9")
        check("... an edited line in the backticked-number shape is REPORTED",
              kq.get("`Q.alt` (`:5", {}).get("cls") == "REPORTED")
        check("... two spaces before the parenthesis, an unbackticked cite, a bare leaf inside the backticks and a "
              "space inside the declaration are not read",
              not any(c.startswith(("`Q.two", "Q.bare", "`Q (", "`Q.sp")) for c in kq))
        apply(d, "HEAD~1", "HEAD", rs)
        check("--apply rewrites both shapes, keeps each backtick where it stood, and leaves the REPORTED one as written",
              open(os.path.join(d, "Salt/V.lean")).read() ==
              "`Q.thm` (`:5`) · `Q.ins (:6)` · `Q.alt` (`:5`) · `Q.ns.x (:8–9)` · `Q.two`  (:8) · Q.bare (:8) "
              "· `Q (:9)` · `Q.sp ace (:9)` · `Q.sp ace` (:9) · `Q.sp ace` (`:9`)\n")
    with tempfile.TemporaryDirectory() as d:                     # DONE per group · a run-on list (salt #626's read)
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        ten = "".join(f"line {i}\n" for i in range(1, 11))
        open(os.path.join(d, "Salt/X.lean"), "w").write(ten)
        open(os.path.join(d, "chain.md"), "w").write("a X.lean:3 b X.lean:5\n")
        open(os.path.join(d, "mixed.md"), "w").write("X.lean:1 · X.lean:2 · X.lean:7\n")
        open(os.path.join(d, "copies.md"), "w").write("X.lean:6\n" * 7)
        open(os.path.join(d, "runon.md"), "w").write("X.lean:7,9 · X.lean:8/:9 · X.lean:6, 9\n")
        open(os.path.join(d, "runfix.md"), "w").write("X.lean:7,9\n")
        open(os.path.join(d, "keptrun.md"), "w").write("Y.lean:1,9 · Y.lean:2/:3 · Y.lean:1, 99\n")
        open(os.path.join(d, "keptfix.md"), "w").write("Y.lean:1,9\n")
        open(os.path.join(d, "Salt/Y.lean"), "w").write(ten)
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/X.lean"), "w").write("p\nq\n" + ten)                 # X moves by two
        open(os.path.join(d, "chain.md"), "w").write("a X.lean:5 b X.lean:5\n")         # 3→5 by hand; 5→7 owed
        open(os.path.join(d, "mixed.md"), "w").write("X.lean:3 · X.lean:4 · X.lean:7\n")  # 1→3 · 2→4 by hand; 7→9 owed
        open(os.path.join(d, "copies.md"), "w").write("X.lean:8\n" * 5 + "X.lean:6\n" * 2)  # 5 of 7 by hand
        open(os.path.join(d, "runfix.md"), "w").write("X.lean:9,11\n")                  # a run-on list fixed by hand
        open(os.path.join(d, "keptfix.md"), "w").write("Y.lean:1,11\n")                 # a kept head, its unread member fixed by hand
        open(os.path.join(d, "Salt/Y.lean"), "w").write(ten.replace("line 5\n", "line 5\nr\ns\n"))   # Y: 6.. move by two
        g("commit", "-q", "-am", "edit")
        _, rs, _ = census(d, "HEAD~1", "HEAD")
        per = lambda src: [(r["cite"], r["cls"]) for r in rs if r["src"] == src]
        check("a hand fix beside a stale cite in one file is DONE, the stale one RE-KEYED (per group, not per file)",
              sorted(per("mixed.md")) == [("X.lean:1", "DONE"), ("X.lean:2", "DONE"), ("X.lean:7", "RE-KEYED")])
        check("a chain: the hand-fixed link is DONE, the owed link is not",
              sorted(per("chain.md")) == [("X.lean:3", "DONE"), ("X.lean:5", "RE-KEYED")])
        check("seven copies, five fixed by hand: exactly five DONE",
              [c for _, c in per("copies.md")].count("DONE") == 5)
        check("a list that runs on (`:7,9`, `:8/:9`, `:6, 9`) is REPORTED, never a clean RE-KEYED",
              sorted(per("runon.md")) == [("X.lean:6", "REPORTED"), ("X.lean:7", "REPORTED"), ("X.lean:8", "REPORTED")])
        check("... and one already fixed by hand reads DONE", per("runfix.md") == [("X.lean:7", "DONE")])
        check("a run-on list whose READ member is kept but an unread one moved is REPORTED (paper on #627)",
              [c for k, c in per("keptrun.md") if k == "Y.lean:1"][:1] == ["REPORTED"] and ("Y.lean:2", "KEPT") in per("keptrun.md"))
        check("... an unread member past the end is REPORTED too, never KEPT",
              [c for k, c in per("keptrun.md") if k == "Y.lean:1"] == ["REPORTED", "REPORTED"])
        check("... and one whose unread member was re-keyed by hand reads DONE", per("keptfix.md") == [("Y.lean:1", "DONE")])
        apply(d, "HEAD~1", "HEAD", rs)
        check("--apply rewrites the owed cite beside the hand fixes, and nothing else",
              open(os.path.join(d, "mixed.md")).read() == "X.lean:3 · X.lean:4 · X.lean:9\n"
              and open(os.path.join(d, "runon.md")).read() == "X.lean:7,9 · X.lean:8/:9 · X.lean:6, 9\n")
        check("... and the chain's owed link, whose text the hand fix doubled, is REPORTED, never guessed",
              open(os.path.join(d, "chain.md")).read() == "a X.lean:5 b X.lean:5\n"
              and [r["cls"] for r in rs if r["src"] == "chain.md" and r["cite"] == "X.lean:5"] == ["REPORTED"])
    # A MOVED line (salt #629): a body moved ABOVE its docstring makes the differ match the body and leave
    # the docstring on opposite sides, so the cited docstring line had no head line though its bytes were there.
    # A line whose text is unique in both files and not trivial maps to its one head line; a duplicated or a
    # trivial line, and an edited one, still have none.
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        body = [f"  step {k} of the shared body, long enough" for k in range(1, 7)]
        base = (["header line of the file"] + ["/-- the docstring's own unique sentence -/", "  rfl", "theorem moved_t :", "  a duplicated line, long enough to move",
                 "  a duplicated line, long enough to move"] + body + ["  ·", "tail line of the file", "the edited line, before"])
        head = (["header line of the file", "lemma new_core :"] + body
                + ["/-- the docstring's own unique sentence -/", "  rfl", "theorem moved_t :", "  a duplicated line, long enough to move", "  exact new_core",
                   "  a duplicated line, long enough to move", "  ·", "tail line of the file", "the edited line, AFTER"])
        open(os.path.join(d, "Salt/M.lean"), "w").write("\n".join(base) + "\n")
        open(os.path.join(d, "mv.md"), "w").write("doc M.lean:2 · thm M.lean:4 · short M.lean:3 · dup M.lean:5 · ed M.lean:15\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/M.lean"), "w").write("\n".join(head) + "\n")
        g("commit", "-q", "-am", "head")
        _, rm, _ = census(d, "HEAD~1", "HEAD")
        bym = {r["cite"]: r for r in rm if r["src"] == "mv.md"}
        check("a MOVED line unique in both files is RE-KEYED to its one head line (salt #629)",
              bym["M.lean:2"]["cls"] == "RE-KEYED" and bym["M.lean:2"]["new"] == "M.lean:9"
              and bym["M.lean:4"]["new"] == "M.lean:11")
        check("... a moved line whose text occurs twice stays REPORTED, never guessed",
              bym["M.lean:5"]["cls"] == "REPORTED")
        check("... a moved SHORT line (unique, under MOVE_MIN) stays REPORTED", bym["M.lean:3"]["cls"] == "REPORTED")
        check("... an EDITED line stays REPORTED (paper LOW 1 stands)", bym["M.lean:15"]["cls"] == "REPORTED")
        open(os.path.join(d, "mv.md"), "w").write("doc M.lean:9 · thm M.lean:11 · short M.lean:3 · dup M.lean:5 · ed M.lean:15\n")
        g("commit", "-q", "-am", "hand")
        _, rm2, _ = census(d, "HEAD~2", "HEAD")
        check("... and the moved cite fixed by hand at HEAD reads DONE",
              sorted(r["cls"] for r in rm2 if r["src"] == "mv.md" and r["cite"] in ("M.lean:2", "M.lean:4")) == ["DONE", "DONE"])
    # DECLARED PINS (the helm's XF ruling, 11-05): a page whose own sentence states which tree its line numbers
    # belong to is pinned under that sentence, by a `.rekey-pins` row (page, phrase occurring exactly once
    # whitespace-flattened, scope page | below | next-block, tier). A cite in scope is PINNED, never re-keyed;
    # a cite outside scope, or on a page that names a sha for something else (ERRATA's case), is read as usual;
    # a phrase absent or repeated is a broken pin: every cite on that page is REPORTED, never silently re-keyed.
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt")); os.makedirs(os.path.join(d, "docs"))
        open(os.path.join(d, "Salt/P.lean"), "w").write("".join(f"line {i}\n" for i in range(1, 11)))
        pages = {
            "docs/whole.md": "Repo numbers are as of HEAD = abc,\n2026-08-03.\nsee P.lean:5\n",
            "docs/below.md": "intro P.lean:5\nEvery pin below was re-verified at 8/11\nlater P.lean:6\n",
            "docs/block.md": "pre P.lean:5\nline numbers current at HEAD:\n\n| a | P.lean:6 |\n| b | P.lean:7 |\n\nafter P.lean:8\n",
            "docs/errata.md": "Statements are as of salt 4844dbc6.\ncite P.lean:5\n",
            "docs/broken.md": "no phrase here\ncite P.lean:5\n",
            "docs/twice.md": "X-PIN once\nX-PIN twice\ncite P.lean:5\n",
        }
        for k, v in pages.items():
            open(os.path.join(d, k), "w").write(v)
        open(os.path.join(d, PINS_FILE), "w").write(
            "# page\tphrase\tscope\ttier\n"
            "docs/whole.md\tRepo numbers are as of HEAD = abc, 2026-08-03\tpage\tnumbers\n"
            "docs/below.md\tEvery pin below was re-verified at 8/11\tbelow\tnumbers\n"
            "docs/block.md\tline numbers current at HEAD:\tnext-block\tnumbers\n"
            "docs/broken.md\tRepo numbers are as of HEAD = zzz\tpage\tnumbers\n"
            "docs/twice.md\tX-PIN\tpage\tread-at\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/P.lean"), "w").write("new top\n" + "".join(f"line {i}\n" for i in range(1, 11)))
        g("commit", "-q", "-am", "head")
        _, rp, cp = census(d, "HEAD~1", "HEAD")
        per = lambda src: sorted((r["cite"], r["cls"]) for r in rp if r["src"] == src)
        check("a cite on a page whose own sentence pins its numbers (scope page) is PINNED, never re-keyed",
              per("docs/whole.md") == [("P.lean:5", "PINNED")])
        check("... scope below: the cite above the phrase is RE-KEYED, the one below PINNED",
              per("docs/below.md") == [("P.lean:5", "RE-KEYED"), ("P.lean:6", "PINNED")])
        check("... scope next-block: the table's two cites PINNED, the lines before and after RE-KEYED",
              per("docs/block.md") == [("P.lean:5", "RE-KEYED"), ("P.lean:6", "PINNED"), ("P.lean:7", "PINNED"),
                                       ("P.lean:8", "RE-KEYED")])
        check("... a page naming a sha for its STATEMENTS, with no row, is read as usual (ERRATA's case)",
              per("docs/errata.md") == [("P.lean:5", "RE-KEYED")])
        check("... a row whose phrase is ABSENT makes the page's cites REPORTED, never silently re-keyed",
              per("docs/broken.md") == [("P.lean:5", "REPORTED")])
        check("... and one whose phrase occurs TWICE likewise", per("docs/twice.md") == [("P.lean:5", "REPORTED")])
        apply(d, "HEAD~1", "HEAD", rp)
        check("--apply leaves every pinned cite as written",
              open(os.path.join(d, "docs/whole.md")).read() == pages["docs/whole.md"]
              and "| a | P.lean:6 |\n| b | P.lean:7 |" in open(os.path.join(d, "docs/block.md")).read()
              and "pre P.lean:6\n" in open(os.path.join(d, "docs/block.md")).read())
    # ... and the rows are read at BASE: a pin row ADDED in the same diff as the move does not bind yet (paper's
    # read of salt #634: no arm held this, and a mutant reading the rows at HEAD survived).
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt")); os.makedirs(os.path.join(d, "docs"))
        open(os.path.join(d, "Salt/P.lean"), "w").write("".join(f"line {i}\n" for i in range(1, 11)))
        open(os.path.join(d, "docs/late.md"), "w").write("Repo numbers are as of HEAD = abc.\nsee P.lean:5\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/P.lean"), "w").write("new top\n" + "".join(f"line {i}\n" for i in range(1, 11)))
        open(os.path.join(d, PINS_FILE), "w").write("docs/late.md\tRepo numbers are as of HEAD = abc.\tpage\tnumbers\n")
        g("add", "-A"); g("commit", "-q", "-m", "head")
        _, rl, _ = census(d, "HEAD~1", "HEAD")
        # (Until the pin question this cite read RE-KEYED here: the page was re-keyed once before its own pin bound.
        # The page names a tree and has no row at BASE, so the cite is now REPORTED; a row read at HEAD would say PINNED.)
        check("a pin row ADDED in the same diff does not bind yet (rows are read at BASE): the cite is REPORTED, not PINNED",
              [(r["cite"], r["cls"]) for r in rl if r["src"] == "docs/late.md"] == [("P.lean:5", "REPORTED")])
        open(os.path.join(d, PINS_FILE), "a").write("docs/gone.md\tany phrase\tpage\tnumbers\n")
        g("commit", "-q", "-am", "a row for a page the tree lacks")
        g("commit", "-q", "--allow-empty", "-m", "noop2")
        _, ro, co = census(d, "HEAD~1", "HEAD")
        check("a pin row whose page is ABSENT at BASE is REPORTED, never silent (h2c on #634)",
              [(r["src"], r["cite"], r["cls"]) for r in ro if r["src"] == PINS_FILE] == [(PINS_FILE, "docs/gone.md", "REPORTED")])
        import io, contextlib
        g("commit", "-q", "--allow-empty", "-m", "noop")
        open(os.path.join(d, "Salt/P.lean"), "w").write("top 2\nnew top\n" + "".join(f"line {i}\n" for i in range(1, 11)))
        g("commit", "-q", "-am", "move again")
        e2, r2, c2 = census(d, "HEAD~1", "HEAD")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            report(e2, r2, c2, False)
        check("... and once the row is at BASE the cite is PINNED, and the report never calls a declared pin UNDECLARED",
              [(r["cite"], r["cls"]) for r in r2 if r["src"] == "docs/late.md"] == [("P.lean:5", "PINNED")]
              and "UNDECLARED" not in buf.getvalue() and "declared pin (numbers)" in buf.getvalue())
    # FOREIGN CITES: a cite of ANOTHER PROJECT'S file can parse as a path of this repository (a survey page quotes
    # another repository's `BV/Defs.lean:368`, and this repository has a `Salt/BV/Defs.lean`). While the file here is
    # shorter than the foreign number the cite reads PRE-STALE; once the file grows past it, an edit above that line
    # RE-KEYS another project's line number. A `.rekey-pins` row of tier `foreign` (page, the cite's exact text, scope
    # `cite`) declares it: every occurrence of that cite on that page is FOREIGN, never rewritten and never stale; the
    # page's other cites are read as usual; a row whose cite stands nowhere on its page is REPORTED.
    with tempfile.TemporaryDirectory() as d:
        import io, contextlib
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt/BV")); os.makedirs(os.path.join(d, "docs"))
        open(os.path.join(d, "Salt/BV/P.lean"), "w").write("".join(f"line {i}\n" for i in range(1, 21)))
        pages = {
            "docs/undeclared.md": "their `BV/P.lean:12 theorem X` and ours BV/P.lean:5\n",
            "docs/declared.md": "their `BV/P.lean:12 theorem X` (again: BV/P.lean:12) and ours BV/P.lean:5\n",
            "docs/absent.md": "ours BV/P.lean:5, and a longer number that is not the row's cite: BV/P.lean:777\n",
        }
        for k, v in pages.items():
            open(os.path.join(d, k), "w").write(v)
        open(os.path.join(d, PINS_FILE), "w").write(
            "# page\tphrase\tscope\ttier\n"
            "docs/declared.md\tBV/P.lean:12\tcite\tforeign\n"
            "docs/absent.md\tBV/P.lean:77\tcite\tforeign\n"
            "docs/gone.md\tBV/P.lean:12\tcite\tforeign\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/BV/P.lean"), "w").write("new top\n" + "".join(f"line {i}\n" for i in range(1, 21)))
        g("commit", "-q", "-am", "head")
        ef, rf, cf = census(d, "HEAD~1", "HEAD")
        per = lambda src: sorted((r["cite"], r["cls"]) for r in rf if r["src"] == src)
        check("FOREIGN, the control: with no row, another project's cite that fits the file here is RE-KEYED like any cite",
              per("docs/undeclared.md") == [("BV/P.lean:12", "RE-KEYED"), ("BV/P.lean:5", "RE-KEYED")])
        check("FOREIGN: a cite a `foreign` row declares is FOREIGN at every occurrence; the page's other cites are read "
              "as usual", per("docs/declared.md") == [("BV/P.lean:12", "FOREIGN"), ("BV/P.lean:12", "FOREIGN"),
                                                       ("BV/P.lean:5", "RE-KEYED")] and cf["FOREIGN"] == 2)
        check("FOREIGN: a row whose cite stands nowhere on its page (a longer number is not it) is REPORTED, and that "
              "page is read as usual",
              [(r["cite"], r["cls"]) for r in rf if r["src"] == PINS_FILE and r["target"] == "docs/absent.md"]
              == [("BV/P.lean:77", "REPORTED")]
              and per("docs/absent.md") == [("BV/P.lean:5", "RE-KEYED"), ("BV/P.lean:777", "PRE-STALE")])
        check("FOREIGN: a row whose page is absent at BASE is REPORTED",
              [(r["cite"], r["cls"]) for r in rf if r["src"] == PINS_FILE and r["target"] == "docs/gone.md"]
              == [("docs/gone.md", "REPORTED")])
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            report(ef, rf, cf, False)
        check("FOREIGN: the report counts the class and names each declared cite with its page",
              "never read as a cite of this tree) 2 ·" in buf.getvalue()
              and "  FOREIGN cites (1): docs/declared.md: BV/P.lean:12\n" in buf.getvalue())
        apply(d, "HEAD~1", "HEAD", rf)
        check("FOREIGN: --apply leaves the declared cite as written and re-keys the cite beside it",
              open(os.path.join(d, "docs/declared.md")).read()
              == pages["docs/declared.md"].replace("BV/P.lean:5", "BV/P.lean:6"))
    # ... and a foreign row is read at BASE like a pin row: one ADDED in the same diff does not bind yet.
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt/BV")); os.makedirs(os.path.join(d, "docs"))
        open(os.path.join(d, "Salt/BV/P.lean"), "w").write("".join(f"line {i}\n" for i in range(1, 21)))
        open(os.path.join(d, "docs/late.md"), "w").write("their BV/P.lean:12\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/BV/P.lean"), "w").write("new top\n" + "".join(f"line {i}\n" for i in range(1, 21)))
        open(os.path.join(d, PINS_FILE), "w").write("docs/late.md\tBV/P.lean:12\tcite\tforeign\n")
        g("add", "-A"); g("commit", "-q", "-m", "head")
        _, rl2, _ = census(d, "HEAD~1", "HEAD")
        check("FOREIGN: a row ADDED in the same diff does not bind yet (rows are read at BASE)",
              [(r["cite"], r["cls"]) for r in rl2 if r["src"] == "docs/late.md"] == [("BV/P.lean:12", "RE-KEYED")])
        open(os.path.join(d, "Salt/BV/P.lean"), "w").write("top 2\nnew top\n" + "".join(f"line {i}\n" for i in range(1, 21)))
        g("commit", "-q", "-am", "move again")
        _, rl3, _ = census(d, "HEAD~1", "HEAD")
        check("FOREIGN: ... and once the row is at BASE the cite is FOREIGN",
              [(r["cite"], r["cls"]) for r in rl3 if r["src"] == "docs/late.md"] == [("BV/P.lean:12", "FOREIGN")])
    # THE PIN QUESTION, ASKED BY THE TOOL. A `.md` page that NAMES A TREE (a line the tree needles hit: `HEAD = <sha>`,
    # `read at main <sha>`, `as of commit`, `working tree`, ...) may be stating the tree its line numbers belong to. The
    # pins file used to be only as good as the last hand sweep: pages of that shape were re-keyed for weeks before a
    # sweep found them. Now a cite this run would RE-KEY on such a page, when the page has NO row in the pins file, is
    # REPORTED with the line quoted: pin the page, or record that it was read and is not a pin (tier `not-a-pin`).
    with tempfile.TemporaryDirectory() as d:
        import io, contextlib
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt")); os.makedirs(os.path.join(d, "docs"))
        open(os.path.join(d, "Salt/P.lean"), "w").write("".join(f"line {i}\n" for i in range(1, 11)))
        head_line = "scout: read-only, HEAD = `abc1234` (clean)\n"
        pages = {
            "docs/names.md": head_line + "see P.lean:8\n",
            "docs/pinned.md": head_line + "see P.lean:8\n",
            "docs/ruled.md": head_line + "see P.lean:8\n",
            "docs/plain.md": "a page that names no tree\nsee P.lean:8\n",
            "docs/wrapped.md": "every number below was read at salt\nmain `abc1234`, by hand\nsee P.lean:8\n",
            "docs/unmoved.md": head_line + "see P.lean:2\n",
            "docs/names.txt": head_line + "see P.lean:8\n",
        }
        for k, v in pages.items():
            open(os.path.join(d, k), "w").write(v)
        open(os.path.join(d, PINS_FILE), "w").write(
            "docs/pinned.md\tHEAD = `abc1234`\tpage\tread-at\n"
            "docs/ruled.md\tthe sha dates the scout run; the numbers are kept current\tpage\tnot-a-pin\n"
            "docs/gone.md\tany reason\tpage\tnot-a-pin\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/P.lean"), "w").write(
            "".join(f"line {i}\n" for i in range(1, 7)) + "new middle\n" + "".join(f"line {i}\n" for i in range(7, 11)))
        g("commit", "-q", "-am", "head")
        et, rt, ct = census(d, "HEAD~1", "HEAD")
        per = lambda src: sorted((r["cite"], r["cls"]) for r in rt if r["src"] == src)
        why = lambda src: " ".join(r.get("why") or "" for r in rt if r["src"] == src)
        check("PIN QUESTION, the control: a page that names no tree is RE-KEYED as before",
              per("docs/plain.md") == [("P.lean:8", "RE-KEYED")])
        check("PIN QUESTION: a `.md` page that names a tree and has no row: its moved cite is REPORTED with the line "
              "quoted, never re-keyed", per("docs/names.md") == [("P.lean:8", "REPORTED")]
              and "names a tree (line 1: scout: read-only, HEAD = abc1234 (clean))" in why("docs/names.md"))
        check("PIN QUESTION: ... a tree named across a hard wrap is seen (a needle reads a line joined with the next)",
              per("docs/wrapped.md") == [("P.lean:8", "REPORTED")] and "names a tree (line 1:" in why("docs/wrapped.md"))
        check("PIN QUESTION: ... the same page with a pin row is PINNED",
              per("docs/pinned.md") == [("P.lean:8", "PINNED")])
        check("PIN QUESTION: ... the same page with a `not-a-pin` row is RE-KEYED: it was read and ruled out",
              per("docs/ruled.md") == [("P.lean:8", "RE-KEYED")])
        check("PIN QUESTION: ... a cite this edit did not move is KEPT: only a cite the run would re-key is reported",
              per("docs/unmoved.md") == [("P.lean:2", "KEPT")])
        check("PIN QUESTION: ... a file that is not a `.md` page is read as before",
              per("docs/names.txt") == [("P.lean:8", "RE-KEYED")])
        check("PIN QUESTION: a `not-a-pin` row whose page is absent at BASE is REPORTED",
              [(r["cite"], r["cls"]) for r in rt if r["src"] == PINS_FILE and r["target"] == "docs/gone.md"]
              == [("docs/gone.md", "REPORTED")])
        mine = [c for c in (x.split("\t") for x in draft_reads(d, "HEAD~1", "HEAD", rt)) if c[1] == "docs/names.md"]
        at = carried(open(os.path.join(d, "docs/names.md")).read(), "P.lean:8")[0][1]
        open(os.path.join(d, READS_FILE), "w").write(
            "\t".join(["p1", "docs/names.md", "P.lean:8", "SAME", at, read_sha("line 7"), "author-a", "reader-b", "2026-12-22"]) + "\n")
        g("add", "-A"); g("commit", "-q", "-m", "a read")
        _, rr, cr = census(d, "HEAD~2", "HEAD")
        check("PIN QUESTION: ... no read answers it: the draft prints no row for such a cite, a row written by hand is refused, "
              "and the cite stays REPORTED", not mine and cr["READ"] == 0
              and sorted((r["src"], r["cls"]) for r in rr if r["src"] in ("docs/names.md", READS_FILE))
              == [(READS_FILE, "REPORTED"), ("docs/names.md", "REPORTED")])
        g("reset", "-q", "--hard", "HEAD~1")
        apply(d, "HEAD~1", "HEAD", rt)
        check("PIN QUESTION: --apply leaves the reported page as written and re-keys the ruled-out one",
              open(os.path.join(d, "docs/names.md")).read() == pages["docs/names.md"]
              and open(os.path.join(d, "docs/ruled.md")).read() == pages["docs/ruled.md"].replace("P.lean:8", "P.lean:9"))
    # ... and a `not-a-pin` row is read at BASE like every row: one ADDED in the same diff does not bind yet.
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt")); os.makedirs(os.path.join(d, "docs"))
        open(os.path.join(d, "Salt/P.lean"), "w").write("".join(f"line {i}\n" for i in range(1, 11)))
        open(os.path.join(d, "docs/late.md"), "w").write("scout: HEAD = `abc1234`\nsee P.lean:5\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/P.lean"), "w").write("new top\n" + "".join(f"line {i}\n" for i in range(1, 11)))
        open(os.path.join(d, PINS_FILE), "w").write("docs/late.md\tthe sha dates the run\tpage\tnot-a-pin\n")
        g("add", "-A"); g("commit", "-q", "-m", "head")
        _, rq, _ = census(d, "HEAD~1", "HEAD")
        check("PIN QUESTION: a `not-a-pin` row ADDED in the same diff does not bind yet (rows are read at BASE)",
              [(r["cite"], r["cls"]) for r in rq if r["src"] == "docs/late.md"] == [("P.lean:5", "REPORTED")])
        open(os.path.join(d, "Salt/P.lean"), "w").write("top 2\nnew top\n" + "".join(f"line {i}\n" for i in range(1, 11)))
        g("commit", "-q", "-am", "move again")
        _, rq2, _ = census(d, "HEAD~1", "HEAD")
        check("PIN QUESTION: ... and once the row is at BASE the cite is RE-KEYED",
              [(r["cite"], r["cls"]) for r in rq2 if r["src"] == "docs/late.md"] == [("P.lean:5", "RE-KEYED")])
    # AMBIGUOUS MADE READABLE (h2c's census, 11-05: 27 of 98 shared-leaf cites meant the file a merge moved and
    # went stale unseen). A bare leaf two files share is still not read as a re-key, but when the edited file's
    # map would move or report it, it is PRINTED with that file's class; never rewritten, and the rc is unchanged
    # (failing on it would be ~70 % false reds by that census).
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt/X")); os.makedirs(os.path.join(d, "Salt/Y"))
        body = "".join(f"line {i}\n" for i in range(1, 11))
        open(os.path.join(d, "Salt/X/T.lean"), "w").write(body); open(os.path.join(d, "Salt/Y/T.lean"), "w").write(body)
        open(os.path.join(d, "amb.md"), "w").write("moves T.lean:5 · above T.lean:1 · full Salt/Y/T.lean:5\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        open(os.path.join(d, "Salt/X/T.lean"), "w").write("line 1\nline 2\nnew line\n" + body.split("\n", 2)[2])
        g("commit", "-q", "-am", "head")
        ea, ra, ca = census(d, "HEAD~1", "HEAD")
        am = [r for r in ra if r["src"] == "amb.md" and r["cls"] == "AMBIGUOUS"]
        check("a shared-leaf cite the edited file would MOVE is PRINTED as AMBIGUOUS with that file and its class",
              [(r["cite"], r["target"], r["new"]) for r in am] == [("T.lean:5", "Salt/X/T.lean", "T.lean:6")]
              and "Salt/X/T.lean: RE-KEYED" in am[0]["why"])
        check("... one the edited file would KEEP is counted, not printed", ca["AMBIGUOUS"] == 2 and len(am) == 1)
        check("... and the rc is unchanged by it (nothing stale)",
              ca["REPORTED"] + ca["RE-KEYED"] == 0)
        import io, contextlib
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            report(ea, ra, ca, False)
        check("... and the PRINTED report carries it, with its file (paper on #635: an arm on rows is not one on the print)",
              "  AMBIGUOUS amb.md: T.lean:5 -> T.lean:6" in buf.getvalue()
              and "IF it means Salt/X/T.lean: RE-KEYED" in buf.getvalue())
        apply(d, "HEAD~1", "HEAD", ra)
        check("... --apply never rewrites it", open(os.path.join(d, "amb.md")).read().startswith("moves T.lean:5 "))
    check("LIMITS says a cite already wrong at BASE stays wrong (printed with every verdict)",
          "already WRONG at BASE moves with its line and stays wrong" in LIMITS)
    # BARE members (h2c on salt #636/#641/#642): `:N` later in the cite's sentence, after other words
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        tgt = "".join(f"row {i}\n" for i in range(1, 21))
        open(os.path.join(d, "Salt/R.lean"), "w").write(tgt)
        open(os.path.join(d, "Salt/Q.lean"), "w").write("q\n")
        open(os.path.join(d, "n.md"), "w").write(
            "(R.lean:12 · :15 _gk · :18 _kw)\n"               # #641's line: the head moves, so do both members
            "R.lean:2 (top) and `:16` (below)\n"             # a KEPT head, a moved member (four of #642's nine)
            "R.lean:13 then Q.lean:1 and :17\n"              # :17 is after ANOTHER named cite: Q's, never R's
            "R.lean:14\n"
            "and on the next line :19\n"                     # a member one line down, same paragraph
            "\n"
            "R.lean:3 alone; :20 later\n"                    # a KEPT head after a blank line; :20 on its own line
            "R.lean:4 at 10:15 later\n"                      # a clock is never a member (row 15 moves; paper's LOW 1)
            "R.lean:6 the Lemma :16 here\n"                  # a capitalised word that is no stem does not stop the read
            "R.lean:7 then Q :1 and :17 more\n"              # ... a short-form STEM does: :17 is Q's
            "R.lean:5 · :1 (above the edit)\n")             # a member that did not move: not listed
        g("add", "-A"); g("commit", "-q", "-m", "base")
        t = tgt.split("\n"); t = t[:10] + ["ins a", "ins b"] + t[10:]     # two lines inserted after row 10
        open(os.path.join(d, "Salt/R.lean"), "w").write("\n".join(t))
        g("commit", "-q", "-am", "head")
        _, rows, cls = census(d, "HEAD~1", "HEAD")
        bare = {r["cite"]: r for r in rows if r["cls"] == "BARE"}
        check("BARE: #641's shape lists both members after a moved head",
              bare.get("R.lean:12 … :15", {}).get("new") == ":17" and bare.get("R.lean:12 … :18", {}).get("new") == ":20")
        check("BARE: a moved member after a KEPT head is listed", bare.get("R.lean:2 … :16", {}).get("new") == ":18")
        check("BARE: a member after another named cite is not this cite's", not any(k.endswith(":17") for k in bare))
        check("BARE: a member on the next line of the paragraph is read", bare.get("R.lean:14 … :19", {}).get("new") == ":21")
        check("BARE: a member on the cite's own line after `;` is read", bare.get("R.lean:3 … :20", {}).get("new") == ":22")
        check("BARE: a clock after a cite is never a member (its minute's row moved)",
              not any(k.startswith("R.lean:4 ") for k in bare))
        check("BARE: an unmoved member is not listed", "R.lean:5 … :1" not in bare)
        check("BARE: a word that is no stem (`Lemma :16`) does not stop the read", bare.get("R.lean:6 … :16", {}).get("new") == ":18")
        check("BARE: ... while a stem in the short form (`Q :1`) does", not any(k.startswith("R.lean:7 ") for k in bare))
        check("BARE: exactly the six", cls["BARE"] == 6 == len(bare))
        check("BARE: never rewritten, never counted stale (--apply's rc reads the cites alone)",
              main_rc(d, ["HEAD~1", "HEAD"], applied=True) == 0)
        n = open(os.path.join(d, "n.md")).read()
        check("BARE: --apply leaves every member as written", "· :15 _gk · :18 _kw" in n and "`:16`" in n)
        check("BARE: ... while it re-keys the head cites", "(R.lean:14 · :15" in n)
        g("commit", "-q", "-am", "rekeyed")
        n2 = n.replace(":15 _gk", ":17 _gk").replace("`:16`", "`:18`")
        open(os.path.join(d, "n.md"), "w").write(n2)
        g("commit", "-q", "-am", "member by hand")
        _, rows4, cls4 = census(d, "HEAD~3", "HEAD")
        b4 = {r["cite"] for r in rows4 if r["cls"] == "BARE"}
        check("BARE: a member re-keyed by hand at HEAD reads DONE (not listed)", "R.lean:12 … :15" not in b4
              and "R.lean:2 … :16" not in b4)
        check("BARE: ... and the member after it, not yet fixed, is still listed", "R.lean:12 … :18" in b4)
        open(os.path.join(d, "n.md"), "w").write(n2.replace(":18 _kw", ":20 _kw"))
        g("commit", "-q", "-am", "second member by hand")
        _, rows5, _ = census(d, "HEAD~4", "HEAD")
        check("BARE: a later member fixed after an earlier one reads DONE too",
              "R.lean:12 … :18" not in {r["cite"] for r in rows5 if r["cls"] == "BARE"})

    # HAND (salt #645): a REPORTED range re-keyed by hand to its endpoint image is not stale
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        tgt = "".join(f"r{i}\n" for i in range(1, 41))
        open(os.path.join(d, "Salt/W.lean"), "w").write(tgt)
        open(os.path.join(d, "h.md"), "w").write(
            "a W.lean:5-20 x\nb W.lean:9-15 x\nc W.lean:2-11 x\n"          # three independent ranges round row 10
            "d W.lean:7-22 x\ne W.lean:8-23 x\n")                           # a CHAIN: d's image is e's old text
        g("add", "-A"); g("commit", "-q", "-m", "base")
        t = tgt.split("\n"); t[9] = "r10 EDITED"; t = t[:2] + ["top"] + t[2:]  # +1 after row 2, row 10 edited
        open(os.path.join(d, "Salt/W.lean"), "w").write("\n".join(t))
        g("commit", "-q", "-am", "edit")
        _, r0, c0 = census(d, "HEAD~1", "HEAD")
        check("HAND: unfixed ranges with an edited interior are REPORTED (stale)", c0["REPORTED"] == 5 and c0["HAND"] == 0)
        h = open(os.path.join(d, "h.md")).read()
        h = h.replace("W.lean:5-20", "W.lean:6-21")        # a: the right image
        h = h.replace("W.lean:9-15", "W.lean:10-17")       # b: a WRONG hand number (the image is 10-16)
        h = h.replace("W.lean:7-22", "W.lean:8-23", 1)     # d fixed, e not yet: the chain is ambiguous by counts
        open(os.path.join(d, "h.md"), "w").write(h)
        g("commit", "-q", "-am", "hand")
        _, r1, c1 = census(d, "HEAD~2", "HEAD")
        by = {r["cite"]: r for r in r1}
        check("HAND: the right endpoint image at HEAD reads HAND", by["W.lean:5-20"]["cls"] == "HAND"
              and by["W.lean:5-20"]["new"] == "W.lean:6-21")
        check("HAND: a wrong hand number stays REPORTED", by["W.lean:9-15"]["cls"] == "REPORTED")
        check("HAND: an unfixed range stays REPORTED", by["W.lean:2-11"]["cls"] == "REPORTED")
        check("HAND: a half-fixed CHAIN stays REPORTED (counts cannot say which occurrence moved)",
              by["W.lean:7-22"]["cls"] == by["W.lean:8-23"]["cls"] == "REPORTED")
        check("HAND: counted, not stale", c1["HAND"] == 1 and c1["REPORTED"] == 4)
        h = h.replace("W.lean:10-17", "W.lean:10-16").replace("W.lean:2-11", "W.lean:2-12")
        h = h.replace("e W.lean:8-23", "e W.lean:9-24")
        open(os.path.join(d, "h.md"), "w").write(h)
        g("commit", "-q", "-am", "all by hand")
        _, r2, c2 = census(d, "HEAD~3", "HEAD")
        check("HAND: a fully fixed CHAIN reads HAND, both links", c2["HAND"] == 5 and c2["REPORTED"] == 0)
        check("HAND: every range fixed by hand => rc 0", main_rc(d, ["HEAD~3", "HEAD"]) == 0)
    # paper's LOW 1 on #646: the count must need the OLD cite gone, not only the image present
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        tgt = "".join(f"r{i}\n" for i in range(1, 41))
        open(os.path.join(d, "Salt/W.lean"), "w").write(tgt)
        open(os.path.join(d, "twice.md"), "w").write("a W.lean:5-20 x\nb W.lean:5-20 y\n")
        open(os.path.join(d, "pre.md"), "w").write("c W.lean:9-15 x\nd W.lean:10-16 is unrelated\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        t = tgt.split("\n"); t[9] = "r10 EDITED"; t = t[:2] + ["top"] + t[2:]
        open(os.path.join(d, "Salt/W.lean"), "w").write("\n".join(t))
        open(os.path.join(d, "twice.md"), "w").write("a W.lean:6-21 x\nb W.lean:5-20 y\n")   # ONE of two fixed
        open(os.path.join(d, "pre.md"), "w").write("c W.lean:9-15 x\nd W.lean:10-16 is unrelated\n")  # c NOT fixed
        g("add", "-A"); g("commit", "-q", "-m", "head")
        _, rows6, cls6 = census(d, "HEAD~1", "HEAD")
        tw = [r["cls"] for r in rows6 if r["src"] == "twice.md"]
        check("HAND: one of two identical ranges fixed stays REPORTED, both (paper LOW 1)", tw == ["REPORTED", "REPORTED"])
        pre = [r for r in rows6 if r["src"] == "pre.md" and r["cite"] == "W.lean:9-15"]
        check("HAND: an image already standing at BASE as another cite is not a fix", pre and pre[0]["cls"] == "REPORTED")
        check("HAND: ... so the run stays stale (rc 1)", main_rc(d, ["HEAD~1", "HEAD"]) == 1)

    # INTERIOR (paper on salt #462, AnnHead:424-490): a line edited IN PLACE inside a range whose endpoints do not move
    # leaves the author no number to write (the image IS the old cite), so it must not read stale
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        tgt = "".join(f"r{i}\n" for i in range(1, 41))
        open(os.path.join(d, "Salt/W.lean"), "w").write(tgt)
        open(os.path.join(d, "i.md"), "w").write(
            "a W.lean:5-20 x\n"                       # row 10 edited in place inside: INTERIOR
            "b W.lean:25-30 x\n"                      # untouched: KEPT
            "c W.lean:3, :8-12 x\n"                   # a list whose range member has the edited interior: INTERIOR
            "d W.lean:10 x\n")                        # the edited line itself: REPORTED, as before
        g("add", "-A"); g("commit", "-q", "-m", "base")
        t = tgt.split("\n"); t[9] = "r10 EDITED"
        open(os.path.join(d, "Salt/W.lean"), "w").write("\n".join(t))
        g("commit", "-q", "-am", "edit in place")
        _, ri, ci = census(d, "HEAD~1", "HEAD")
        by = {r["cite"]: r for r in ri}
        check("INTERIOR: an in-place edit inside a range with unmoved endpoints reads INTERIOR",
              by.get("W.lean:5-20", {}).get("cls") == "INTERIOR")
        check("INTERIOR: a list whose range member has such an interior reads INTERIOR",
              by.get("W.lean:3, :8-12", {}).get("cls") == "INTERIOR")
        check("INTERIOR: the edited line cited alone stays REPORTED", by.get("W.lean:10", {}).get("cls") == "REPORTED")
        check("INTERIOR: counted, and the untouched range is KEPT (not printed)", ci["INTERIOR"] == 2 and ci["KEPT"] == 1)
        check("INTERIOR: never rewritten by --apply", by["W.lean:5-20"]["new"] == "W.lean:5-20")
        # and NOT when an endpoint moves: a line inserted inside the range is HAND territory, never INTERIOR
        t2 = list(t); t2 = t2[:12] + ["ins"] + t2[12:]
        open(os.path.join(d, "Salt/W.lean"), "w").write("\n".join(t2))
        g("commit", "-q", "-am", "insert inside")
        _, rj, _ = census(d, "HEAD~2", "HEAD")
        byj = {r["cite"]: r for r in rj}
        check("INTERIOR: a moved endpoint is REPORTED, not INTERIOR", byj.get("W.lean:5-20", {}).get("cls") == "REPORTED")
        # paper's NIT on #652: a deletion AND an insertion inside one range (net count 0, endpoints unmoved)
        t3 = list(t); del t3[11]; t3 = t3[:15] + ["ins"] + t3[15:]
        open(os.path.join(d, "Salt/W.lean"), "w").write("\n".join(t3))
        g("commit", "-q", "-am", "delete and insert inside")
        _, rk, _ = census(d, "HEAD~3", "HEAD")
        byk = {r["cite"]: r for r in rk}
        check("INTERIOR: a deletion plus an insertion inside (net 0, endpoints unmoved) reads INTERIOR",
              byk.get("W.lean:5-20", {}).get("cls") == "INTERIOR")
        check("... and the LIMITS printed beside every verdict name INTERIOR's limit", "INTERIOR" in LIMITS)
    with tempfile.TemporaryDirectory() as d:             # cites are read at BASE: a run with ONLY these is clean
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        tgt = "".join(f"r{i}\n" for i in range(1, 41))
        open(os.path.join(d, "Salt/W.lean"), "w").write(tgt)
        open(os.path.join(d, "i.md"), "w").write("a W.lean:5-20 x\nb W.lean:25-30 x\nc W.lean:3, :8-12 x\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        t = tgt.split("\n"); t[9] = "r10 EDITED"
        open(os.path.join(d, "Salt/W.lean"), "w").write("\n".join(t))
        g("commit", "-q", "-am", "edit in place")
        check("INTERIOR: not stale (rc 0 when nothing else is)", main_rc(d, ["HEAD~1", "HEAD"]) == 0)

    # GONE (math's batch 23, 2026-11-25): a cite of an EDITED line whose citing file no longer carries it at HEAD.
    # Cites are read at BASE, so without this class a deleted sentence (or a number dropped for a name) is REPORTED
    # whatever HEAD says, and the only cure is an earlier PR that removes the cite. Removal passes; replacement does not.
    def gone_repo(d, cites):
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        tgt = "".join(f"r{i}\n" for i in range(1, 41))
        open(os.path.join(d, "Salt/W.lean"), "w").write(tgt)
        for name, text in cites.items():
            open(os.path.join(d, name), "w").write(text)
        g("add", "-A"); g("commit", "-q", "-m", "base")
        t = tgt.split("\n"); t[9] = "r10 EDITED"                  # row 10 edited in place: a cite of it is REPORTED
        open(os.path.join(d, "Salt/W.lean"), "w").write("\n".join(t))
        return g

    def gone_head(d, g, cites):
        for name, text in cites.items():
            if text is None:
                os.remove(os.path.join(d, name))
            else:
                open(os.path.join(d, name), "w").write(text)
        g("add", "-A"); g("commit", "-q", "-m", "head")
        _, rows, cls = census(d, "HEAD~1", "HEAD")
        return rows, cls

    with tempfile.TemporaryDirectory() as d:
        base = {"del.md": "intro\nthe bound is W.lean:10 here\nouter W.lean:30 stays\n",
                "name.md": "see `W.thm` (:10) for the bound\n",
                "repl.md": "the bound is W.lean:10 here\n",
                "two.md": "a W.lean:10 x\nb W.lean:10 y\n",
                "fresh.md": "a W.lean:10 x\n",
                "more.md": "p W.lean:10 x\nq W.lean:20 y\n",
                "swap.md": "p W.lean:10 x\nq W.lean:20 y\n",
                "kept.md": "the bound is W.lean:10 here\n",
                "file.md": "the bound is W.lean:10 here\n"}
        g = gone_repo(d, base)
        rows, cls = gone_head(d, g, {
            "del.md": "intro\nouter W.lean:30 stays\n",                   # the citing sentence deleted
            "name.md": "see `W.thm` for the bound\n",                     # the number dropped, the name kept
            "repl.md": "the bound is W.lean:11 here\n",                   # REPLACED by a hand number: not a removal
            "two.md": "a W.lean:10 x\nb gone y\n",                        # one of two identical cites removed
            "fresh.md": "a gone x\nnew prose cites W.lean:12 now\n",      # removed, and a FRESH cite into W written beside
            "more.md": "nothing left\n",                                  # the stale cite and a KEPT one both removed
            "swap.md": "p W.lean:11 x\n",                                 # KEPT one removed AND the stale one replaced
            "kept.md": "the bound, reworded, is W.lean:10 here\n",        # sentence edited, the cite still there
            "file.md": None})                                             # the citing FILE deleted
        per = lambda s: sorted((r["cite"], r["cls"]) for r in rows if r["src"] == s)
        check("GONE: a cite of an edited line whose sentence HEAD deleted reads GONE",
              ("W.lean:10", "GONE") in per("del.md"))
        check("GONE: ... and the file's other cite is untouched (KEPT)", ("W.lean:30", "KEPT") in per("del.md"))
        check("GONE: the number dropped and the name kept (parenthesised form) reads GONE",
              [c for _, c in per("name.md")] == ["GONE"])
        check("GONE: a number REPLACED by hand stays REPORTED (removal passes, replacement does not)",
              per("repl.md") == [("W.lean:10", "REPORTED")])
        check("GONE: one of two identical cites removed stays REPORTED, both (the text still stands at HEAD)",
              per("two.md") == [("W.lean:10", "REPORTED"), ("W.lean:10", "REPORTED")])
        check("GONE: removed beside a FRESH cite into the same target stays REPORTED (HEAD carries a cite nobody checked)",
              per("fresh.md") == [("W.lean:10", "REPORTED")])
        check("GONE: the stale cite and a KEPT one both removed reads GONE (more removal is still removal)",
              ("W.lean:10", "GONE") in per("more.md"))
        check("GONE: a KEPT cite removed AND the stale one replaced stays REPORTED (a count alone would pass it)",
              ("W.lean:10", "REPORTED") in per("swap.md"))
        check("GONE: a sentence edited with the cite still in it stays REPORTED",
              per("kept.md") == [("W.lean:10", "REPORTED")])
        check("GONE: a DELETED citing file stays REPORTED (a rename looks the same from here: declared limit)",
              per("file.md") == [("W.lean:10", "REPORTED")])
        check("GONE: counted, printed, never stale: 3 GONE and 7 REPORTED here", cls["GONE"] == 3 and cls["REPORTED"] == 7)
        check("... and the LIMITS printed beside every verdict name GONE's limit", "GONE" in LIMITS)
    # math's LOW on salt #831: a cite into a RENAMED (or deleted) target is REPORTED so that a hand reads it; a hand
    # rewrite to the NEW path is invisible to condition (2), which reads cites of the OLD path, so GONE must never
    # take a row whose target was renamed or deleted.
    with tempfile.TemporaryDirectory() as d:
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        os.makedirs(os.path.join(d, "Salt"))
        open(os.path.join(d, "Salt/R.lean"), "w").write("".join(f"r{i}\n" for i in range(1, 41)))
        open(os.path.join(d, "Salt/Q.lean"), "w").write("".join(f"q{i}\n" for i in range(1, 41)))
        open(os.path.join(d, "notes.md"), "w").write("the bound is R.lean:10 here\n")
        open(os.path.join(d, "dead.md"), "w").write("the bound is Q.lean:10 here\n")
        g("add", "-A"); g("commit", "-q", "-m", "base")
        g("mv", "Salt/R.lean", "Salt/R2.lean"); g("rm", "-q", "Salt/Q.lean")
        open(os.path.join(d, "notes.md"), "w").write("the bound is R2.lean:33 here\n")    # a WRONG hand number, new path
        open(os.path.join(d, "dead.md"), "w").write("the bound is gone\n")
        g("add", "-A"); g("commit", "-q", "-m", "head")
        _, rr, cr = census(d, "HEAD~1", "HEAD")
        check("GONE: a cite into a RENAMED target rewritten by hand to the new path stays REPORTED (math's LOW on #831)",
              [(r["cite"], r["cls"]) for r in rr if r["src"] == "notes.md"] == [("R.lean:10", "REPORTED")])
        check("GONE: a cite into a DELETED target stays REPORTED too, whatever the citing file says at HEAD",
              [(r["cite"], r["cls"]) for r in rr if r["src"] == "dead.md"] == [("Q.lean:10", "REPORTED")])
        check("GONE: ... so a rename with a hand-rewritten cite is still stale (rc 1)",
              cr["GONE"] == 0 and main_rc(d, ["HEAD~1", "HEAD"]) == 1)
    with tempfile.TemporaryDirectory() as d:             # a run whose ONLY finding is a removed cite is clean
        g = gone_repo(d, {"del.md": "intro\nthe bound is W.lean:10 here\n", "name.md": "see `W.thm` (:10) for it\n"})
        gone_head(d, g, {"del.md": "intro\n", "name.md": "see `W.thm` for it\n"})
        check("GONE: not stale (rc 0 when nothing else is)", main_rc(d, ["HEAD~1", "HEAD"]) == 0)
    with tempfile.TemporaryDirectory() as d:             # CONTROL: the same base with the cite left standing is rc 1
        g = gone_repo(d, {"del.md": "intro\nthe bound is W.lean:10 here\n"})
        gone_head(d, g, {"del.md": "intro\nthe bound is W.lean:10 here\nmore\n"})
        check("GONE: CONTROL: the same cite left standing at HEAD is stale (rc 1)", main_rc(d, ["HEAD~1", "HEAD"]) == 1)

    # A non-author re-read of the GONE change (salt #831): condition (2) admitted texts this tool's own checks had
    # refused, a run-on list was cleared on its head text, a bare member was left unread after a cleared cite, and no
    # arm read the print. Each input below stands beside a control that differs only in the property it names.
    import io, contextlib
    w40 = "".join(f"r{i}\n" for i in range(1, 41))
    w10 = w40.replace("r10\n", "r10 EDITED\n")               # row 10 edited in place: a cite of it is REPORTED

    def cite_repo(d, lean, base, head):
        """A two-commit repo. `lean` is {path: (base text, head text)}; `base` and `head` are the citing files."""
        g = lambda *a: git(d, *a)
        g("init", "-q"); g("config", "user.email", "t@t"); g("config", "user.name", "t")
        for msg, files in (("base", {**{p: t[0] for p, t in lean.items()}, **base}),
                           ("head", {**{p: t[1] for p, t in lean.items()}, **head})):
            for p, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(d, p)), exist_ok=True)
                open(os.path.join(d, p), "w", encoding="utf-8").write(text)
            g("add", "-A"); g("commit", "-q", "--allow-empty", "-m", msg)

    def printed(fn):
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = fn()
        return rc, buf.getvalue()

    with tempfile.TemporaryDirectory() as d:             # the PRINT of a GONE row (no arm read it)
        g = gone_repo(d, {"del.md": "intro\nthe bound is W.lean:10 here\n", "name.md": "see `W.thm` (:10) for it\n"})
        rows, cls = gone_head(d, g, {"del.md": "intro\n", "name.md": "see `W.thm` for it\n"})
        _, out = printed(lambda: report(["Salt/W.lean"], rows, cls, False))
        check("GONE: the PRINTED report carries each GONE row, with `(not cited at HEAD)` where a new number would stand "
              "(an arm on rows is not one on the print)",
              "  GONE      del.md: W.lean:10 -> (not cited at HEAD)  [its cited line was edited" in out
              and "  GONE      name.md: `W.thm` (:10 -> (not cited at HEAD)  [its cited line was edited" in out)
        check("GONE: ... exactly the two rows, and the printed count says 2",
              out.count("\n  GONE ") == 2 and "printed, not stale) 2\n" in out and cls["GONE"] == 2)
    with tempfile.TemporaryDirectory() as d:             # (2a) a range image mark_hand REFUSED is not a vouched text
        rng = "see W.lean:5-20 here\n"
        cite_repo(d, {"Salt/W.lean": (w40, "top\n" + w10)},                 # +1 above, row 10 edited: 5-20 -> 6-21
                  {"twice.md": rng, "once.md": rng, "other.md": rng, "vouch.md": "a W.lean:5-20 x\nb W.lean:9-15 y\n"},
                  {"twice.md": "see W.lean:6-21 here\nand fresh W.lean:6-21 there\n",   # the image TWICE: not HAND
                   "once.md": "see W.lean:6-21 here\n",                                  # the image once: HAND
                   "other.md": "and fresh W.lean:7-21 there\n",                          # one fresh cite, not the image
                   "vouch.md": "a W.lean:6-21 x\n"})                                     # a: HAND · b: sentence deleted
        _, rows, _ = census(d, "HEAD~1", "HEAD")
        per = lambda s: sorted((r["cite"], r["cls"]) for r in rows if r["src"] == s)
        check("GONE (2a): a range whose image HEAD carries TWICE (HAND refused it) stays REPORTED: a refused image is "
              "not a text this tool vouched for", per("twice.md") == [("W.lean:5-20", "REPORTED")])
        check("GONE (2a): CONTROL: the image carried once reads HAND", per("once.md") == [("W.lean:5-20", "HAND")])
        check("GONE (2a): CONTROL: the cite removed beside one fresh cite that is NOT the image stays REPORTED",
              per("other.md") == [("W.lean:5-20", "REPORTED")])
        check("GONE (2a): CONTROL: an image this tool read HAND is admitted: a second range deleted beside it reads GONE",
              per("vouch.md") == [("W.lean:5-20", "HAND"), ("W.lean:9-15", "GONE")])
    with tempfile.TemporaryDirectory() as d:             # (2b) the number an AMBIGUOUS row would take is never written
        amb = "see Salt/X/W.lean:10 here\nother W.lean:20 stays\n"
        cite_repo(d, {"Salt/X/W.lean": (w40, "p1\np2\n" + w10), "Salt/Y/W.lean": (w40, w40)},   # X: +2, row 10 edited
                  {"amb.md": amb, "amb23.md": amb, "ambdel.md": amb},
                  {"amb.md": "see W.lean:22 here\nother W.lean:20 stays\n",     # a WRONG hand number: 22 is old row 20's place
                   "amb23.md": "see W.lean:23 here\nother W.lean:20 stays\n",   # a wrong hand number no row names
                   "ambdel.md": "gone\nother W.lean:20 stays\n"})               # the sentence deleted, the bare cite as written
        _, rows, _ = census(d, "HEAD~1", "HEAD")
        one = lambda s: [r["cls"] for r in rows if r["src"] == s and r["cite"] == "Salt/X/W.lean:10"]
        check("GONE (2b): a hand number equal to what an AMBIGUOUS cite WOULD re-key to stays REPORTED (an AMBIGUOUS "
              "row is printed, never rewritten: its number is not a text this tool wrote)", one("amb.md") == ["REPORTED"])
        check("GONE (2b): CONTROL: a hand number no row names stays REPORTED", one("amb23.md") == ["REPORTED"])
        check("GONE (2b): CONTROL: the sentence deleted beside the AMBIGUOUS cite left as written reads GONE",
              one("ambdel.md") == ["GONE"])
    app = "p W.lean:10 x\nq W.lean:20 y\n"
    with tempfile.TemporaryDirectory() as d:             # (2c) the number a RE-KEYED row is still OWED
        cite_repo(d, {"Salt/W.lean": (w40, "p1\np2\n" + w10)},              # +2 above, row 10 edited: 20 -> 22
                  {"app.md": app}, {"app.md": "p W.lean:22 x\nq W.lean:20 y\n"})   # a WRONG hand number, = the owed re-key
        _, rows, _ = census(d, "HEAD~1", "HEAD")
        check("GONE (2c): a hand number equal to the re-key another cite is still OWED stays REPORTED (a re-key is "
              "this tool's only once HEAD carries it: DONE)",
              sorted((r["cite"], r["cls"]) for r in rows) == [("W.lean:10", "REPORTED"), ("W.lean:20", "RE-KEYED")])
        rc, _ = printed(lambda: main_rc(d, ["HEAD~1", "HEAD"], applied=True))
        check("GONE (2c): ... so --apply exits 1 on it, never 0 over a tree its own next census reads stale", rc == 1)
    with tempfile.TemporaryDirectory() as d:             # (2c) CONTROLS: the sentence deleted; a re-key HEAD carries
        cite_repo(d, {"Salt/W.lean": (w40, "p1\np2\n" + w10)}, {"app.md": app, "done.md": app},
                  {"app.md": "gone x\nq W.lean:20 y\n", "done.md": "gone x\nq W.lean:22 y\n"})
        _, rows, _ = census(d, "HEAD~1", "HEAD")
        per = lambda s: sorted((r["cite"], r["cls"]) for r in rows if r["src"] == s)
        check("GONE (2c): CONTROL: the sentence deleted beside a cite still owed its re-key reads GONE",
              per("app.md") == [("W.lean:10", "GONE"), ("W.lean:20", "RE-KEYED")])
        check("GONE (2c): CONTROL: a re-key HEAD already carries (DONE) is admitted: the sentence deleted beside it "
              "reads GONE", per("done.md") == [("W.lean:10", "GONE"), ("W.lean:20", "DONE")])
        rc, _ = printed(lambda: main_rc(d, ["HEAD~1", "HEAD"], applied=True))
        check("GONE (2c): CONTROL: ... and --apply on that tree exits 0 and writes the owed re-key",
              rc == 0 and open(os.path.join(d, "app.md")).read() == "gone x\nq W.lean:22 y\n")
    with tempfile.TemporaryDirectory() as d:             # (4) a list that runs on is never GONE
        run = "see W.lean:10, 25 here\n"
        cite_repo(d, {"Salt/W.lean": (w40, w10.replace("r20\n", "r20\nins\n"))},   # row 10 edited; rows 21.. move down one
                  {"run.md": run, "runp.md": run, "runs.md": "see W.lean:10/:25 here\n",
                   "norun.md": "see W.lean:10 then 25 here\n"},
                  {"run.md": "see line 25 here\n",                 # the head cite dropped, the unread member kept as words
                   "runp.md": "see W.lean (:25) here\n",           # ... kept in a form this tool does not read
                   "runs.md": "see line 25 here\n",                # the `/:K` run-on form
                   "norun.md": "see line 25 here\n"})              # CONTROL: `then 25` is prose, not a list running on
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        per = lambda s: sorted((r["cite"], r["cls"]) for r in rows if r["src"] == s)
        check("GONE (4): a cite whose list RUNS ON (`:10, 25`) is never GONE: its unread member moved and still "
              "stands as words", per("run.md") == [("W.lean:10", "REPORTED")])
        check("GONE (4): ... nor when the member is kept as `W.lean (:25)`", per("runp.md") == [("W.lean:10", "REPORTED")])
        check("GONE (4): ... nor in the `/:K` form", per("runs.md") == [("W.lean:10", "REPORTED")])
        check("GONE (4): CONTROL: the same edit where the base list does not run on (`:10 then 25`) reads GONE",
              per("norun.md") == [("W.lean:10", "GONE")])
        _, out = printed(lambda: report(e, rows, cls, False))
        check("GONE (4): the PRINTED row says why it was not cleared",
              "  REPORTED  run.md: W.lean:10 -> (read by hand)  [" in out
              and all("runs on" in (r.get("why") or "") for r in rows if r["src"] in ("run.md", "runp.md", "runs.md")))
    with tempfile.TemporaryDirectory() as d:             # (5) a bare member of the cleared cite's sentence still stands
        bm = "see `W.helper` (:10) and :25 (_main)\n"
        two = bm + "\nalso `W.other` (:10) and :25 (_aux)\n"
        both = "a `W.helper` (:10) and `W.other` (:10) then :25 (_x)\n"    # ONE member, read after both cites
        cite_repo(d, {"Salt/W.lean": (w40, w40.replace("r10\n", ""))},      # row 10 deleted; rows 11.. move up one
                  {"bare.md": bm, "baredel.md": bm, "barefix.md": bm, "bareup.md": "see `W.helper` (:10) and :5 (_main)\n",
                   "baretwo.md": two, "baretwodel.md": two, "bareboth.md": both, "barebothdel.md": both,
                   "barewrong.md": bm, "barewrong2.md": bm, "baretwofix.md": two,
                   "bareelse.md": bm + "\nelsewhere :25 (_aux) stands\n", "bareprose.md": bm, "barehid.md": bm,
                   "bareshare.md": both + "\nelsewhere :25 (_aux) stays\n", "bareglued.md": "see W.lean:10:25 here\n",
                   "shift.md": "p W.lean:10 x\nq W.lean:20 y\n"},
                  {"bare.md": "see `W` — :25 (_main)\n",          # the cite dropped, its moved member kept
                   "baredel.md": "nothing here\n",                # CONTROL: the member went with the sentence
                   "barefix.md": "see `W` — :24 (_main)\n",       # CONTROL: the member no longer stands as written
                   "bareup.md": "see `W` — :5 (_main)\n",         # CONTROL: the member kept is of a line that did not move
                   "baretwo.md": "see `W` — :25 (_main)\n",       # two sentences carried `:25`; one member stands
                   "baretwodel.md": "nothing here\n",             # CONTROL: both went
                   "bareboth.md": "a `W` then :25 (_x)\n",        # one member after two dropped cites, kept
                   "barebothdel.md": "nothing here\n",            # CONTROL: it went (one member is counted once)
                   "barewrong.md": "see `W` — :23 (_main)\n",     # the member re-keyed by hand to a WRONG number (below)
                   "barewrong2.md": "see `W` — :26 (_main)\n",    # ... and above the right one
                   "baretwofix.md": "see `W` — :24 (_main)\n",    # two members moved to :24, one `:24` at HEAD
                   "bareelse.md": "see `W` — :25 (_main)\n",      # LIMITS' blind side: the member stands, a `:25` went elsewhere
                   "bareprose.md": "see `W` — line 25 (_main)\n", # LIMITS' blind side: the member kept as prose
                   "barehid.md": "see `W` — :23 (_main)\n\nfresh :24 (_aux) here\n",   # a wrong re-key, a fresh `:24` elsewhere
                   "bareshare.md": "gone\n\nelsewhere :25 (_aux) stays\n",   # the shared member went, another `:25` stays
                   "bareglued.md": "gone\n",                      # the region read a `:25` the whole-text count refuses
                   "shift.md": "nothing left\n"})                 # (6) a deleted sentence citing an edited AND a shifted line
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        per = lambda s: sorted((r["cite"], r["cls"]) for r in rows if r["src"] == s and r["cls"] != "BARE")
        mem = lambda s: sorted((r["cite"], r["new"]) for r in rows if r["src"] == s and r["cls"] == "BARE")
        check("GONE (5): the cite dropped and a bare member of its sentence kept (`:25`, now row 24) stays REPORTED",
              per("bare.md") == [("`W.helper` (:10", "REPORTED")])
        check("GONE (5): CONTROL: the member gone with the sentence reads GONE", per("baredel.md") == [("`W.helper` (:10", "GONE")])
        check("GONE (5): CONTROL: the member no longer standing as written (`:24` at HEAD) reads GONE",
              per("barefix.md") == [("`W.helper` (:10", "GONE")])
        check("GONE (5): CONTROL: a kept member whose line did not move (`:5`) reads GONE",
              per("bareup.md") == [("`W.helper` (:10", "GONE")])
        check("GONE (5): two cleared cites carried the member and one copy of it stands: neither is decided (counts "
              "cannot say whose went)", per("baretwo.md") == [("`W.helper` (:10", "REPORTED"), ("`W.other` (:10", "REPORTED")])
        check("GONE (5): CONTROL: ... and both members gone reads GONE, both",
              per("baretwodel.md") == [("`W.helper` (:10", "GONE"), ("`W.other` (:10", "GONE")])
        check("GONE (5): ONE member read after two dropped cites and kept holds both",
              per("bareboth.md") == [("`W.helper` (:10", "REPORTED"), ("`W.other` (:10", "REPORTED")])
        check("GONE (5): CONTROL: ... and gone with them it clears both (a member two cites share is counted once)",
              per("barebothdel.md") == [("`W.helper` (:10", "GONE"), ("`W.other` (:10", "GONE")])
        check("GONE (5): a member two cleared cites share is counted ONCE: gone with its sentence while another `:25` "
              "stays elsewhere, both read GONE (a double count would hold them)",
              per("bareshare.md") == [("`W.helper` (:10", "GONE"), ("`W.other` (:10", "GONE")])
        check("GONE (5): a `:25` glued to the cite (`W.lean:10:25`), which the region reads and the whole-text count "
              "refuses, cannot hold a deleted sentence (the count is floored at 0)",
              per("bareglued.md") == [("W.lean:10", "GONE")])
        _, out = printed(lambda: report(e, rows, cls, False))
        check("GONE (5): the PRINTED row names the member that still stands",
              "  REPORTED  bare.md: `W.helper` (:10 -> (read by hand)  [" in out
              and ":25" in ([r.get("why") or "" for r in rows if r["src"] == "bare.md"] + [""])[0])
        # (5b) a moved member of a CLEARED cite that no longer stands as written (a non-author read of salt #875): the
        # cite is cleared whatever number replaced it, so the member is PRINTED as BARE unless HEAD carries its re-key
        check("GONE (5b): the member re-keyed by hand to a WRONG number (`:23`, the right one is `:24`) clears the cite "
              "and is PRINTED as BARE with the number it maps to",
              per("barewrong.md") == [("`W.helper` (:10", "GONE")] and mem("barewrong.md") == [("`W.helper` (:10 … :25", ":24")])
        check("GONE (5b): ... and so is one re-keyed past it (`:26`)",
              per("barewrong2.md") == [("`W.helper` (:10", "GONE")] and mem("barewrong2.md") == [("`W.helper` (:10 … :25", ":24")])
        check("GONE (5b): CONTROL: the member re-keyed RIGHT (`:24` at HEAD, more often than at BASE) prints nothing",
              mem("barefix.md") == [])
        check("GONE (5b): CONTROL: a kept member whose line did not move prints nothing", mem("bareup.md") == [])
        check("GONE (5b): CONTROL: a member that still STANDS holds the cite REPORTED and is named there, not as BARE",
              mem("bare.md") == [] and mem("baretwo.md") == [] and mem("bareboth.md") == [])
        check("GONE (5b): a sentence deleted WHOLE prints its moved member too (counts cannot tell it from a wrong "
              "number: declared in LIMITS)", mem("baredel.md") == [("`W.helper` (:10 … :25", ":24")])
        check("GONE (5b): two members moved to `:24` and ONE `:24` at HEAD: neither is vouched for, both are printed",
              per("baretwofix.md") == [("`W.helper` (:10", "GONE"), ("`W.other` (:10", "GONE")]
              and mem("baretwofix.md") == [("`W.helper` (:10 … :25", ":24"), ("`W.other` (:10 … :25", ":24")])
        check("GONE (5b): a member two cleared cites share is printed ONCE",
              mem("barebothdel.md") == [("`W.helper` (:10 … :25", ":24")]
              and mem("bareshare.md") == [("`W.helper` (:10 … :25", ":24")])
        check("GONE (5b): the two blind sides LIMITS names for the count (the same `:25` removed elsewhere while the "
              "member stands; the member kept as prose `line 25`) still clear the cite, and now PRINT the member",
              all(per(s) == [("`W.helper` (:10", "GONE")] and mem(s) == [("`W.helper` (:10 … :25", ":24")]
                  for s in ("bareelse.md", "bareprose.md")))
        check("GONE (5b): DECLARED blind side: a wrong re-key beside a fresh `:24` written elsewhere prints nothing",
              per("barehid.md") == [("`W.helper` (:10", "GONE")] and mem("barehid.md") == [])
        check("GONE (5b): the PRINTED row says the cite is gone and what to read",
              "  BARE      barewrong.md: `W.helper` (:10 … :25 -> :24  [" in out
              and all("no longer carries" in (r.get("why") or "") for r in rows
                      if r["src"] == "barewrong.md" and r["cls"] == "BARE"))
        check("GONE (5b): the summary's BARE count is the printed BARE rows",
              cls["BARE"] == sum(r["cls"] == "BARE" for r in rows) == out.count("\n  BARE "))
        check("GONE (6): a deleted sentence that also cites a SHIFTED line is cleared only for its edited-line cite: "
              "the shifted one stays RE-KEYED, stale (declared in LIMITS, conservative)",
              per("shift.md") == [("W.lean:10", "GONE"), ("W.lean:20", "RE-KEYED")] and "SHIFTED" in LIMITS)
        check("LIMITS (printed beside every verdict) declares GONE's bare-member heuristic and that a run-on list is "
              "never cleared", "bare member" in LIMITS.split("a GONE cite is", 1)[-1]
              and "runs on" in LIMITS.split("a GONE cite is", 1)[-1])
        check("LIMITS declares that a hand re-key of a cleared cite's member, right or wrong, never holds the run, and "
              "the two blind sides of the row that prints it",
              all(s in LIMITS.split("a GONE cite is", 1)[-1] for s in
                  ("right or wrong", "deleted whole prints", "written elsewhere in the file hides")))
    with tempfile.TemporaryDirectory() as d:             # (5b) alone in a repo: printed, and still not stale
        cite_repo(d, {"Salt/W.lean": (w40, w40.replace("r10\n", ""))},
                  {"barewrong.md": "see `W.helper` (:10) and :25 (_main)\n"}, {"barewrong.md": "see `W` — :23 (_main)\n"})
        rc, out = printed(lambda: main_rc(d, ["HEAD~1", "HEAD"]))
        check("GONE (5b): a wrong hand re-key of a cleared cite's member is printed and the run is not stale (rc 0)",
              rc == 0 and "  BARE      barewrong.md: `W.helper` (:10 … :25 -> :24  [" in out
              and "  GONE      barewrong.md: `W.helper` (:10 -> (not cited at HEAD)" in out)
    with tempfile.TemporaryDirectory() as d:             # (5b) two guards of the print a second non-author read found unarmed
        bm = "see `W.helper` (:10) and :25 (_main)\n"
        cite_repo(d, {"Salt/W.lean": (w40, w40.replace("r10\n", "").replace("r25\n", "r25 edited\n"))},   # row 25 EDITED too
                  {"bareedit.md": bm},
                  {"bareedit.md": "see `W` — :24 (_main)\n"})    # the member re-keyed to where its edited line now sits
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        _, out = printed(lambda: report(e, rows, cls, False))
        check("GONE (5b): a member whose OWN line was edited has no re-key this tool can name: it is always printed "
              "(`read by hand`), whatever number HEAD carries",
              sorted((r["cite"], r["cls"], r["new"]) for r in rows if r["src"] == "bareedit.md")
              == [("`W.helper` (:10", "GONE", None), ("`W.helper` (:10 … :25", "BARE", None)]
              and "  BARE      bareedit.md: `W.helper` (:10 … :25 -> (read by hand)  [" in out
              and "a re-key this tool can name" in out)
    with tempfile.TemporaryDirectory() as d:
        bm = "see `W.helper` (:10) and :25 (_main)\n"
        cite_repo(d, {"Salt/W.lean": (w40, w40.replace("r10\n", ""))},
                  {"barebase.md": bm + "\nelsewhere :24 (_aux) stands\n"},              # an unrelated `:24` already at BASE
                  {"barebase.md": "see `W` — :23 (_main)\n\nelsewhere :24 (_aux) stands\n"})   # a WRONG re-key; that `:24` kept
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        check("GONE (5b): the vouching count is HEAD's SURPLUS over BASE: a `:24` BASE already carried elsewhere does not "
              "vouch for a wrong re-key, which is printed",
              sorted((r["cite"], r["cls"], r["new"]) for r in rows if r["src"] == "barebase.md")
              == [("`W.helper` (:10", "GONE", None), ("`W.helper` (:10 … :25", "BARE", ":24")])
    with tempfile.TemporaryDirectory() as d:             # WHOSE MEMBER: one number, one row (after salt #875)
        own = "see `W.helper` (:5) and `W.other` (:20) here\n"
        k = own.index(":20")
        pre, pre2 = "see `W.helper` (:5) and", "notes `W.other` (:7) and"
        plain, plain2 = (p + " " * (k - len(p)) + ":20 here\n" for p in (pre, pre2))
        files = {"own.md": own,                                                    # a later cite's OWN number
                 "ownlean.md": "see W.lean:5 and `W.other` (:20) here\n",           # ... after a cite in the .lean form
                 "twice.md": "see `W.helper` (:5) and `W.other` (:7) and then :20 here\n",    # one member, two cites before it
                 "before.md": "see `W.helper` (:5) and :30 and `W.other` (:20) here\n",       # a member BEFORE the later cite
                 "after.md": "see `W.helper` (:5) and `W.other` (:20) and then :30 here\n",   # a member AFTER the later cite
                 "plain.md": plain, "plain2.md": plain2,                            # a true member at own.md's very place
                 "other.md": "see `W.helper` (:5) and `V.thing` (:20) here\n",      # the later cite is of ANOTHER edited file
                 "unread.md": "see `W.helper` (:5) and `U.thing` (:20) here\n"}     # ... of a file this edit did not touch
        cite_repo(d, {"Salt/W.lean": (w40, w40.replace("r10\n", "")),               # W loses row 10: rows 11.. move up
                      "Salt/V.lean": (w40, w40.replace("r30\n", "r30 EDITED\n")),   # V is edited, and its row 20 stays
                      "Salt/U.lean": ("u\n", "u\n")}, files, files)
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        _, out = printed(lambda: report(e, rows, cls, False))
        got = lambda s: sorted((r["cite"], r["cls"], r["new"]) for r in rows if r["src"] == s and r["cls"] != "KEPT")
        rk = ("`W.other` (:20", "RE-KEYED", "`W.other` (:19")
        check("WHOSE MEMBER: the plant: the three members stand at one place in their files",
              k == plain.index(":20") == plain2.index(":20") and len(pre) != len(pre2))
        check("WHOSE MEMBER: a later parenthesised cite's own number is that cite's row and no bare member of the cite "
              "before it (printed twice before: once RE-KEYED, once BARE)", got("own.md") == [rk] == got("ownlean.md"))
        check("WHOSE MEMBER: ... CONTROL: a true member at the same place of another file, after the same cite, is printed "
              "(a span is its own citing file's)", got("plain.md") == [("`W.helper` (:5 … :20", "BARE", ":19")])
        check("WHOSE MEMBER: one member after two read cites is printed ONCE, under the nearest",
              got("twice.md") == [("`W.other` (:7 … :20", "BARE", ":19")])
        check("WHOSE MEMBER: ... CONTROL: a member at the same place of another file keeps its own cite (the nearest is "
              "taken per citing file)", got("plain2.md") == [("`W.other` (:7 … :20", "BARE", ":19")]
              and got("plain.md") == [("`W.helper` (:5 … :20", "BARE", ":19")])
        check("WHOSE MEMBER: a member BEFORE the later cite stays the first cite's; the later cite's number does not",
              got("before.md") == [("`W.helper` (:5 … :30", "BARE", ":29"), rk])
        check("WHOSE MEMBER: a member AFTER the later cite is that cite's alone",
              got("after.md") == [rk, ("`W.other` (:20 … :30", "BARE", ":29")])
        check("WHOSE MEMBER: the own number of a cite of ANOTHER edited file is read on that file (KEPT there): no row",
              got("other.md") == [])
        check("WHOSE MEMBER: DECLARED blind side: a later cite of a file this edit did not touch is not read, so its "
              "number still prints as a member of the cite before it (LIMITS says so)",
              got("unread.md") == [("`W.helper` (:5 … :20", "BARE", ":19")] and "did not touch still lends" in LIMITS)
        check("WHOSE MEMBER: the summary's BARE count is the printed BARE rows, and own.md prints none",
              cls["BARE"] == sum(r["cls"] == "BARE" for r in rows) == out.count("\n  BARE ") == 6
              and "  BARE      own.md" not in out)
    with tempfile.TemporaryDirectory() as d:             # NEAREST CITE: a member is the last matched cite's (after salt #876)
        pin = "pinned.md\tPINNED-AT-TREE\tbelow\tnumbers\n"
        files = {"far.md": "see `W.helper` (:5) and `V.thing` (:20) and then :30 here\n",     # V keeps its row 30: V lists nothing
                 "near.md": "see `W.helper` (:5) and `X.thing` (:20) and then :30 here\n",    # X edits its row 30: X lists it
                 "rep.md": "see `W.helper` (:5) and `X.thing` (:30) and then :32 here\n",     # the nearer cite is REPORTED
                 "amb.md": "see `W.helper` (:5) and `A.thing` (:20) here\n",                  # a later AMBIGUOUS cite, its line kept
                 "ambmoved.md": "see `W.helper` (:5) and `A.thing` (:33) here\n",             # ... its line moved
                 "ambmember.md": "see `W.helper` (:5) and `A.thing` (:20) and then :30 here\n",   # a member after an AMBIGUOUS cite
                 "runon.md": "see `W.helper` (:5) and `V.thing` (:20,35) here\n",             # a later cite whose list runs on
                 "pinned.md": "see `W.helper` (:5) and\n(the numbers below are PINNED-AT-TREE)\n`V.thing` (:20) here\n",
                 "unread2.md": "see `W.helper` (:5) and `U.thing` (:20) and then :30 here\n", # a cite this run does not match
                 PINS_FILE: pin}
        cite_repo(d, {"Salt/W.lean": (w40, w40.replace("r10\n", "")),               # W loses row 10: rows 11.. move up
                      "Salt/V.lean": (w40, w40.replace("r35\n", "r35 EDITED\n")),   # V is edited at row 35 only
                      "Salt/X.lean": (w40, w40.replace("r30\n", "r30 EDITED\n")),   # X is edited at row 30 only
                      "Salt/One/A.lean": (w40, w40.replace("r31\n", "")),           # A is a leaf two files share;
                      "Salt/Two/A.lean": (w40, w40),                                # this edit touches one of them
                      "Salt/U.lean": ("u\n", "u\n")}, files, files)
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        _, out = printed(lambda: report(e, rows, cls, False))
        got = lambda s: sorted((r["cite"], r["cls"], r["new"]) for r in rows if r["src"] == s and r["cls"] != "KEPT")
        kept = lambda s: sorted(r["cite"] for r in rows if r["src"] == s and r["cls"] == "KEPT")
        check("NEAREST CITE: the plant: every cite of the nine files is matched as the arm means (KEPT rows by file)",
              kept("far.md") == ["`V.thing` (:20", "`W.helper` (:5"]
              and kept("near.md") == ["`W.helper` (:5", "`X.thing` (:20"]
              and all(kept(s) == ["`W.helper` (:5"] for s in ("rep.md", "amb.md", "ambmoved.md", "ambmember.md",
                                                               "runon.md", "pinned.md", "unread2.md"))
              and cls["AMBIGUOUS"] == 3 and cls["PINNED"] == 1)
        check("NEAREST CITE: a member after two matched cites is the NEARER cite's: when that cite's file keeps the line, "
              "nothing is printed (before: printed under the farther cite, with the farther file's re-key)",
              got("far.md") == [])
        check("NEAREST CITE: ... CONTROL: when the nearer cite's file edits that line, the nearer cite prints it, once",
              got("near.md") == [("`X.thing` (:20 … :30", "BARE", None)])
        check("NEAREST CITE: a member after a nearer cite read REPORTED is not the farther cite's: the REPORTED row "
              "carries the sentence (LIMITS says members after such a cite are not read)",
              got("rep.md") == [("`X.thing` (:30", "REPORTED", None)] and "reads no members" in LIMITS)
        check("NEAREST CITE: the own number of a later AMBIGUOUS cite is that cite's, whether its line is kept (no row) "
              "or moved (its AMBIGUOUS row alone)",
              got("amb.md") == [] and got("ambmoved.md") == [("`A.thing` (:33", "AMBIGUOUS", "`A.thing` (:32")])
        check("NEAREST CITE: a member after an AMBIGUOUS cite is that cite's: no row when its candidate file keeps the line",
              got("ambmember.md") == [])
        check("NEAREST CITE: the own number of a later cite whose list runs on is that cite's (its REPORTED row alone)",
              got("runon.md") == [("`V.thing` (:20", "REPORTED", None)])
        check("NEAREST CITE: the own number of a later PINNED cite (a declared pin below the first cite's line) is that "
              "cite's: its PINNED row alone", got("pinned.md") == [("`V.thing` (:20", "PINNED", None)])
        check("NEAREST CITE: ... CONTROL, the DECLARED blind side: a later cite of a file this edit did not touch is not "
              "matched, so its number and the member after it still print under the cite before it",
              got("unread2.md") == [("`W.helper` (:5 … :20", "BARE", ":19"), ("`W.helper` (:5 … :30", "BARE", ":29")])
        check("NEAREST CITE: the summary's BARE count is the printed BARE rows: one of near.md, two of unread2.md",
              cls["BARE"] == sum(r["cls"] == "BARE" for r in rows) == out.count("\n  BARE ") == 3)
    with tempfile.TemporaryDirectory() as d:             # NEAREST CITE on the GONE path: whose number holds a cleared cite
        base = {"g1.md": "see `W.helper` (:10) and `V.thing` (:20) here\n",                # a later cite's own number stands
                "g2.md": "see `W.helper` (:10) and `V.thing` (:20) and then :30 here\n",   # a member AFTER the later cite stands
                "g3.md": "see `W.helper` (:10) and :30 and `V.thing` (:20) here\n",        # the cleared cite's own member stands
                "g5.md": "see `W.helper` (:10) and `U.thing` (:20) here\n",                # the later cite is not matched
                "g7.md": "see `W.helper` (:10) and `A.thing` (:20) here\n"}                # a later AMBIGUOUS cite, edited by hand
        head = {k: v.replace("`W.helper` (:10)", "`W`") for k, v in base.items()}          # HEAD drops the edited line's cite
        head["g7.md"] = head["g7.md"].replace("(:20)", "(:21)")
        cite_repo(d, {"Salt/W.lean": (w40, w40.replace("r10\n", "")),               # W loses row 10: its cite is REPORTED
                      "Salt/V.lean": (w40, w40.replace("r35\n", "r35 EDITED\n")),   # V is edited at row 35 only
                      "Salt/One/A.lean": (w40, w40.replace("r31\n", "")), "Salt/Two/A.lean": (w40, w40),
                      "Salt/U.lean": ("u\n", "u\n")}, base, head)
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        rc, _ = printed(lambda: main_rc(d, ["HEAD~1", "HEAD"]))
        got = lambda s: sorted((r["cite"], r["cls"], r["new"]) for r in rows if r["src"] == s and r["cls"] != "KEPT")
        gone, held = ("`W.helper` (:10", "GONE", None), ("`W.helper` (:10", "REPORTED", None)
        check("NEAREST CITE (GONE): the plant: HEAD carries none of the five cleared cites, and the run is held (rc 1) by "
              "the three files the arms below name", rc == 1 and cls["REPORTED"] == 3 and cls["GONE"] == 2
              and not any("`W.helper`" in t for t in head.values()))
        check("NEAREST CITE (GONE): a later cite's OWN number, standing at HEAD as it must, does not hold the cleared cite "
              "before it REPORTED (before: rc 1, `a bare member of its sentence still stands`)", got("g1.md") == [gone])
        check("NEAREST CITE (GONE): ... CONTROL: the cleared cite's own member, standing, holds it", got("g3.md") == [held])
        check("NEAREST CITE (GONE): DECLARED conservative: a member AFTER a later cite still holds the cleared cite (the "
              "nearest cite is a guess; LIMITS says so)", got("g2.md") == [held] and "still holds the cleared cite" in LIMITS)
        check("NEAREST CITE (GONE): DECLARED blind side: the number of a later cite this run does not match holds it too",
              got("g5.md") == [held])
        check("NEAREST CITE (GONE): the own number of a later AMBIGUOUS cite, changed by hand at HEAD, is not printed as a "
              "moved member of the cleared cite (before: a BARE row with the cleared cite's re-key)", got("g7.md") == [gone])
    with tempfile.TemporaryDirectory() as d:             # an AMBIGUOUS cite reads its members (the second read of salt #876)
        files = {"am1.md": "see `W.helper` (:5) and `A.thing` (:20) and then :33 here\n",   # the member moves in ONE candidate
                 "am2.md": "see `W.helper` (:5) and `A.thing` (:20) and then :30 here\n",   # ... in neither
                 "am3.md": "see `A.thing` (:20) and then :38 here\n",                       # ... in both, to different lines
                 "am4.md": "see `A.thing` (:36) and then :38 here\n"}                       # the cite's own line is deleted in one
        cite_repo(d, {"Salt/W.lean": (w40, w40.replace("r10\n", "")),               # W loses row 10: rows 11.. move up
                      "Salt/One/A.lean": (w40, w40.replace("r31\n", "")),           # rows 32.. move up by one
                      "Salt/Two/A.lean": (w40, w40.replace("r36\n", "").replace("r37\n", ""))},   # rows 38.. move up by two
                  files, files)
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        _, out = printed(lambda: report(e, rows, cls, False))
        mem = lambda s: sorted((r["target"], r["cite"], r["new"]) for r in rows if r["src"] == s and r["cls"] == "BARE")
        amb = lambda s: sorted((r["target"], r["new"]) for r in rows if r["src"] == s and r["cls"] == "AMBIGUOUS")
        check("AMBIGUOUS MEMBER: the plant: the cite of am4.md is RE-KEYED on one candidate file and REPORTED on the other, "
              "and the other three cites keep their line on both",
              amb("am4.md") == [("Salt/One/A.lean", "`A.thing` (:35"), ("Salt/Two/A.lean", None)]
              and amb("am1.md") == amb("am2.md") == amb("am3.md") == [] and cls["AMBIGUOUS"] == 8)
        check("AMBIGUOUS MEMBER: a member after an AMBIGUOUS cite that MOVED in a candidate file is printed by that cite, "
              "on that file (before: on no file, and before salt #876 under the cite before it)",
              mem("am1.md") == [("Salt/One/A.lean", "`A.thing` (:20 … :33", ":32")])
        check("AMBIGUOUS MEMBER: ... CONTROL: a member no candidate file moved prints nothing", mem("am2.md") == [])
        check("AMBIGUOUS MEMBER: a member that moved in BOTH candidate files prints once per file, each with that file's "
              "own line and `IF it means` that file",
              mem("am3.md") == [("Salt/One/A.lean", "`A.thing` (:20 … :38", ":37"),
                                ("Salt/Two/A.lean", "`A.thing` (:20 … :38", ":36")]
              and "shared by 2 files; IF it means Salt/Two/A.lean" in out)
        check("AMBIGUOUS MEMBER: a candidate file that EDITED the cite's own line reads no members, like any REPORTED cite: "
              "the member prints for the other candidate alone",
              mem("am4.md") == [("Salt/One/A.lean", "`A.thing` (:36 … :38", ":37")])
        check("AMBIGUOUS MEMBER: these rows are BARE rows: counted as printed, and never stale (the run's only stale row "
              "would be a REPORTED one, and there is none)",
              cls["BARE"] == sum(r["cls"] == "BARE" for r in rows) == out.count("\n  BARE ") == 4 and cls["REPORTED"] == 0
              and "an AMBIGUOUS cite reads its members" in LIMITS)
    with tempfile.TemporaryDirectory() as d:             # THE MEMBER'S FILE: a bare member is a line of the file its NAME gives
        rows40 = [f"h{i}" for i in range(1, 41)]

        def lean40(decls):                               # 40 lines, a declaration planted on each given line
            return "\n".join(decls.get(i + 1, t) for i, t in enumerate(rows40)) + "\n"
        hb = lean40({15: "theorem helper_h : True := trivial", 30: "theorem shared : True := trivial"})
        nb_ = lean40({20: "@[simp] theorem Deep.bounded_twin : True := trivial", 30: "lemma shared : True := trivial"})
        ub = lean40({5: "noncomputable def only_in_u := 1"})
        cb = lean40({1: "/-- see H.lean:12 and `local_thing` (:13) here -/", 13: "private theorem local_thing : True := trivial",
                     2: "-- H.lean:12 with `twice`", 3: "-- (:14) here", 14: "theorem twice : True := trivial"})
        d1 = "def dup := 1\ntheorem twice : True := trivial\n"
        files = {"q.md": "see H.lean:12 and the twin `N.bounded_twin`\n(:20) pins it\n",   # the name is of ANOTHER file (V7A.lean:35)
                 "hd.md": "H.lean:12 and `helper_h` (:15) too\n",                  # the cite's own file declares the name
                 "uq.md": "H.lean:12 and `only_in_u` (:5) too\n",                  # ONE file declares it, and this edit moved it THERE
                 "un.md": "H.lean:12 and `nowhere_declared` (:15) too\n",          # no file declares it
                 "many.md": "H.lean:12 and `dup` (:15) too\n",                     # two files declare it, neither the cite's
                 "nn.md": "H.lean:12 · :16 _gk\n",                                 # no backticked name before the member
                 "leaf.md": "H.lean:12 and `N.lean` (:20) too\n",                  # the token is a file
                 "qwins.md": "H.lean:12 and `N.shared` (:30) too\n",               # a qualified name beats the cite's file
                 "hsh.md": "H.lean:12 and `shared` (:30) too\n",                   # ... CONTROL: unqualified, the cite's file has it
                 "qform.md": "H.lean:12 and `U.only_in_u`:5 too\n",                # the form `Stem.decl`:N, read as a member of Stem
                 "done.md": "H.lean:12 and `only_in_u` (:5) done\n"}               # the same member, re-keyed by hand at HEAD
        cite_repo(d, {"Salt/H.lean": (hb, hb.replace("h10\n", "")),                 # H loses row 10: rows 11.. move up by one
                      "Salt/N.lean": (nb_, nb_),                                    # N is not touched
                      "Salt/U.lean": (ub, "top\n" + ub),                            # U gains a first line: every row moves down
                      "Salt/D1.lean": (d1, d1),                                     # D1 and D2 both declare `dup` at BASE;
                      "Salt/D2.lean": ("def dup := 2\n", "def other := 2\n"),       # at HEAD only D1 does (names are read at BASE)
                      "Salt/C.lean": (cb, cb)},                                     # C and D1 both declare `twice`
                  files, {**files, "done.md": files["done.md"].replace("(:5)", "(:6)")})
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        _, out = printed(lambda: report(e, rows, cls, False))
        mem = lambda s: sorted((r["target"], r["cite"], r["new"]) for r in rows if r["src"] == s and r["cls"] == "BARE")
        why = lambda s: " ".join(r.get("why") or "" for r in rows if r["src"] == s and r["cls"] == "BARE")
        check("MEMBER FILE: the plant: each of the thirteen head cites `H.lean:12` is RE-KEYED to 11, H keeps row 5 and moves "
              "rows 13 to 30 up by one, U moves row 5 to 6, D2 loses its `dup`, and N, D1 and C are not edited",
              sorted(e) == ["Salt/D2.lean", "Salt/H.lean", "Salt/U.lean"] and cls["RE-KEYED"] == 13 and cls["REPORTED"] == 0
              and all(r["new"] == "H.lean:11" for r in rows if r["cls"] == "RE-KEYED"))
        check("MEMBER FILE: a member whose NAME is qualified by another file's stem is a line of THAT file, on the next line "
              "of the sentence too: the row names it and offers no number of the cite's file (before: `-> :19`, H's map, "
              "as salt's V7A.lean:35 was offered a ZeroFreeReal.lean number for a NumeralKq.lean line)",
              mem("q.md") == [("Salt/N.lean", "H.lean:12 … :20", None)] and "is declared in Salt/N.lean" in why("q.md")
              and "  BARE      q.md: H.lean:12 … :20 -> (stands as written)  [" in out)
        check("MEMBER FILE: CONTROL: a name the cite's own file declares keeps that file's number",
              mem("hd.md") == [("Salt/H.lean", "H.lean:12 … :15", ":14")] and "is declared in Salt/H.lean" in why("hd.md"))
        check("MEMBER FILE: a name the CITING file declares is a line of the citing file (the `X_L` docstring habit)",
              ("Salt/C.lean", "H.lean:12 … :13", None) in mem("Salt/C.lean")
              and "  BARE      Salt/C.lean: H.lean:12 … :13 -> (stands as written)  [" in out)
        check("MEMBER FILE: ... and the citing file wins over another file that declares the name too; the name may end "
              "the `--` comment line above the member",
              mem("Salt/C.lean") == [("Salt/C.lean", "H.lean:12 … :13", None), ("Salt/C.lean", "H.lean:12 … :14", None)])
        check("MEMBER FILE: a name ONE file declares is a line of that file, and when this edit moved it THERE the row "
              "carries that file's number, though the cite's file keeps the line (before: no row)",
              mem("uq.md") == [("Salt/U.lean", "H.lean:12 … :5", ":6")])
        check("MEMBER FILE: the form `Stem.decl`:N is read as a member of Stem's file (before: no row)",
              mem("qform.md") == [("Salt/U.lean", "H.lean:12 … :5", ":6")])
        check("MEMBER FILE: a name NO file declares prints `file unresolved` and keeps the cite's file as an IF",
              mem("un.md") == [("Salt/H.lean", "H.lean:12 … :15", ":14")] and "file unresolved" in why("un.md")
              and "no tracked .lean file declares `nowhere_declared`" in why("un.md") and "IF it means Salt/H.lean" in why("un.md"))
        check("MEMBER FILE: a name SEVERAL files declare at BASE, none of them the cite's or the citing file, is unresolved "
              "too (at HEAD one file declares it: the names are read where the cites are, at BASE)",
              mem("many.md") == [("Salt/H.lean", "H.lean:12 … :15", ":14")] and "file unresolved" in why("many.md")
              and "2 files declare `dup`" in why("many.md"))
        check("MEMBER FILE: a member with NO backticked name before it reads exactly as before",
              mem("nn.md") == [("Salt/H.lean", "H.lean:12 … :16", ":15")]
              and why("nn.md") == "a bare member after the cite; IF it means Salt/H.lean: RE-KEYED; key it by its name or "
                                  "its writing commit")
        check("MEMBER FILE: a backticked FILE before the member (`N.lean` (:20), N not edited) is that file",
              mem("leaf.md") == [("Salt/N.lean", "H.lean:12 … :20", None)])
        check("MEMBER FILE: a qualified name beats the cite's file when both declare the last component",
              mem("qwins.md") == [("Salt/N.lean", "H.lean:12 … :30", None)])
        check("MEMBER FILE: ... CONTROL: the same name unqualified is the cite's file's, by that rule and not as an "
              "unresolved name (two files declare it)",
              mem("hsh.md") == [("Salt/H.lean", "H.lean:12 … :30", ":29")] and "file unresolved" not in why("hsh.md")
              and "`shared` is declared in Salt/H.lean (the cite's file)" in why("hsh.md"))
        check("MEMBER FILE: a member re-keyed by hand at HEAD to its OWN file's number reads DONE (not listed)",
              mem("done.md") == [])
        check("MEMBER FILE: the summary's BARE count is the printed BARE rows: the twelve above",
              cls["BARE"] == sum(r["cls"] == "BARE" for r in rows) == out.count("\n  BARE ") == 12)
        check("MEMBER FILE: LIMITS says how a member's file is found and what is not resolved",
              "a BARE member's file is the one its NAME gives" in LIMITS and "no head cite of an edited file" in LIMITS)
        check("MEMBER FILE: --apply writes no member (rc 0: the head cites alone are re-keyed)",
              printed(lambda: main_rc(d, ["HEAD~1", "HEAD"], applied=True))[0] == 0
              and open(os.path.join(d, "q.md")).read() == files["q.md"].replace("H.lean:12", "H.lean:11")
              and open(os.path.join(d, "uq.md")).read() == files["uq.md"].replace("H.lean:12", "H.lean:11")
              and open(os.path.join(d, "Salt/C.lean")).read() == cb.replace("H.lean:12", "H.lean:11"))
    with tempfile.TemporaryDirectory() as d:             # THE SELF CITE: `name` (:N) of a declaration of the citing file
        thm = lambda n: f"theorem {n} : True := trivial"
        plan = {1: thm("kept"), 2: "/-- `kept` (:1) stays -/", 3: "/-- `alpha` (:10), at the lever. -/",
                4: "/-- `beta` (:99) is off its declaration -/", 5: "/-- `gamma` (:30–31) is a range -/",
                6: "/-- `delta` (:35) is renamed at HEAD -/", 7: "/-- `eps` (:36) goes with its declaration -/",
                8: "/-- `twice` (:37) is declared twice at HEAD -/", 10: thm("alpha"),
                9: "/-- `dbl` (:21) is declared twice at BASE -/", 21: thm("dbl"), 22: thm("dbl"),
                12: "/-- `zeta` (:25) keeps its name while its statement changes -/", 25: thm("zeta"),
                16: "-- `Other.alpha` (:10) is another file's", 17: "-- `S.alpha` (:10) by this file's own stem",
                20: thm("beta"), 30: thm("gamma"), 35: thm("delta"), 36: thm("eps"), 37: thm("twice"),
                38: "-- far: `alpha` (:10) again", 39: "-- pinned below: numbers at a named commit",
                40: "-- `kept` (:1) in a pinned paragraph"}
        bl = [plan.get(i, f"s{i}") for i in range(1, 41)]
        hl = [x for x in bl if x not in (plan[7], thm("eps"))]              # HEAD: eps and its docstring are deleted,
        hl[hl.index(thm("delta"))] = thm("delta2")                          # delta is renamed (its docstring stays),
        hl[hl.index(thm("alpha")):hl.index(thm("alpha"))] = ["ins a", "ins b"]   # two lines come in above alpha,
        hl.append(thm("twice"))                                             # `twice` is declared a second time,
        zeta_h = "theorem zeta (h : True) : True := h"                      # and zeta's keyword LINE is edited: the
        hl[hl.index(thm("zeta"))] = zeta_h                                  # line map has no head line for it
        z_new = f"`zeta` (:{hl.index(zeta_h) + 1}"
        sb, sh = "\n".join(bl) + "\n", "\n".join(hl) + "\n"
        at = lambda n: hl.index(thm(n)) + 1                                 # a name's keyword line at HEAD, from the text
        tb = "/-- `alpha` (:10) names nothing this file declares -/\nt2\n"
        cit = {"n.md": "the docstring is S.lean:3 here\n",
               ".rekey-pins": "Salt/S.lean\tpinned below: numbers at a named commit\tbelow\tnumbers\n"}
        cite_repo(d, {"Salt/S.lean": (sb, sh), "Salt/T.lean": (tb, tb + "t3\n"),
                      "Salt/Other.lean": (thm("alpha") + "\n", thm("alpha") + "\n")}, cit, cit)
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        _, out = printed(lambda: report(e, rows, cls, False))
        got = lambda s, skip=("KEPT", "BARE", "PINNED"): sorted((r["cite"], r["cls"], r["new"]) for r in rows
                                                                 if r["src"] == s and r["cls"] not in skip)
        why = lambda c: " ".join(r.get("why") or "" for r in rows if r["cite"] == c)
        a_new, s_new = f"`alpha` (:{at('alpha')}", f"`S.alpha` (:{at('alpha')}"
        check("SELF CITE: the plant: alpha moves from 10 to 11, the docstring of eps and eps itself are gone, delta is "
              "renamed, twice is declared twice, and T.lean (edited) declares nothing",
              at("alpha") == 11 and sorted(e) == ["Salt/S.lean", "Salt/T.lean"] and sh.count(thm("twice")) == 2
              and thm("delta") not in sh and thm("eps") not in sh and plan[7] not in sh and plan[7] in sb)
        check("SELF CITE: `name` (:N) on the keyword line of the file's own declaration is RE-KEYED to that declaration's "
              "keyword line at HEAD, every copy (before: read by no run)",
              [x for x in got("Salt/S.lean") if x[0] == "`alpha` (:10"] == [("`alpha` (:10", "RE-KEYED", a_new)] * 2)
        check("SELF CITE: a declaration whose keyword LINE was edited (same name, new statement) keeps its cite on it: "
              "the key is the name, where the line map has no head line for that line",
              ("`zeta` (:25", "RE-KEYED", z_new) in got("Salt/S.lean") and z_new == "`zeta` (:26"
              and 25 not in line_map(sb, sh))
        check("SELF CITE: ... CONTROL: a declaration that did not move is KEPT",
              [(r["cls"], r["new"]) for r in rows if r["src"] == "Salt/S.lean" and r["cite"] == "`kept` (:1"
               and r["cls"] != "PINNED"] == [("KEPT", "`kept` (:1")])
        check("SELF CITE: a number that was NOT on the declaration at BASE, a range, and a name declared twice at BASE are "
              "not read: counted SELF-OFF, no row of their own, and the summary says how many",
              cls["SELF-OFF"] == 3 and not any(r["cite"].startswith(("`beta` (", "`gamma` (", "`dbl` (")) for r in rows)
              and "not read, not printed) 3 · GONE" in out)
        check("SELF CITE: a declaration RENAMED away at HEAD while the cite stands is REPORTED (no line to give)",
              ("`delta` (:35", "REPORTED", None) in got("Salt/S.lean") and "gone from this file at HEAD: read by hand"
              in why("`delta` (:35"))
        drafted = [x.split("\t") for x in draft_reads(d, "HEAD~1", "HEAD", rows)]
        check("SELF CITE: ... --draft-reads prints no row for a self cite by its bare name (no hand could fill it), and one for "
              "the cite by the file's stem", [(x[1], x[2], x[3]) for x in drafted] == [("Salt/S.lean", "`S.alpha` (:10", "SAME")])
        named = ["author-a", "reader-b", "2026-12-22"]
        open(os.path.join(d, READS_FILE), "w").write("".join("\t".join(x) + "\n" for x in (
            ["x1", "Salt/S.lean", "`delta` (:35", "SAME", carried(sh, "`delta` (:35")[0][1], "0" * 12] + named,
            drafted[0][:6] + named)))
        git(d, "add", "-A"); git(d, "commit", "-q", "-m", "a read")
        _, rs, cs = census(d, "HEAD~2", "HEAD")
        no = [(r["cite"], r["cls"], r["why"]) for r in rs if r["src"] == READS_FILE]
        check("SELF CITE: ... a row of the reads file does not take it, though its place hash is right: the row is refused by "
              "that rule and the cite stays REPORTED",
              [r["cls"] for r in rs if r["cite"] == "`delta` (:35"] == ["REPORTED"]
              and [x[:2] for x in no] == [("x1", "REPORTED")] and "a self cite by its bare name, which no read takes" in no[0][2])
        check("SELF CITE: ... CONTROL: the row of the cite by the file's stem is taken, and LIMITS says both",
              cs["READ"] == 1 and [r["cls"] for r in rs if r["cite"] == "`S.alpha` (:10"] == ["READ"]
              and "a SELF cite by its bare name is never taken by a row" in LIMITS)
        git(d, "reset", "-q", "--hard", "HEAD~1")
        check("SELF CITE: ... and one whose cite went with it is GONE: printed, not stale",
              ("`eps` (:36", "GONE", None) in got("Salt/S.lean") and "no longer carries the cite" in why("`eps` (:36"))
        check("SELF CITE: a name declared TWICE at HEAD is REPORTED: the name no longer picks one line",
              ("`twice` (:37", "REPORTED", None) in got("Salt/S.lean") and "declared 2 times in this file at HEAD"
              in why("`twice` (:37"))
        check("SELF CITE: `Stem.decl` (:N) of the file's OWN stem stays the parenthesised cite it was: ONE row, by the "
              "line map", [x for x in got("Salt/S.lean") if "S.alpha" in x[0]] == [("`S.alpha` (:10", "RE-KEYED", s_new)])
        check("SELF CITE: a name another file's stem qualifies (`Other.alpha`) is not this file's, and a file that does "
              "not declare the name reads nothing (T.lean)",
              not any("Other.alpha" in r["cite"] for r in rows) and got("Salt/T.lean", ()) == [])
        check("SELF CITE: a self cite inside a DECLARED PIN's scope is PINNED like any cite",
              [(r["cite"], r["cls"]) for r in rows if r["src"] == "Salt/S.lean" and r["cls"] == "PINNED"]
              == [("`kept` (:1", "PINNED")])
        check("SELF CITE: exactly these rows for S.lean: two RE-KEYED alpha, one zeta, one by the file's stem, two "
              "REPORTED, one GONE; and the one BARE row is the unread range after alpha's cite, on the file's map",
              len(got("Salt/S.lean")) == 7 and cls["REPORTED"] == 2 and cls["GONE"] == 1
              and sorted((r["cite"], r["new"]) for r in rows if r["cls"] == "BARE")
              == [("`alpha` (:10 … :30–31", f":{at('gamma')}–{at('gamma') + 1}")])
        check("SELF CITE: LIMITS says the form is keyed by name and what is not read",
              "a SELF cite `name` (:N)" in LIMITS and "keyed by the NAME" in LIMITS)
        rc, _ = printed(lambda: main_rc(d, ["HEAD~1", "HEAD"], applied=True))
        s_now = open(os.path.join(d, "Salt/S.lean"), encoding="utf-8").read()
        check("SELF CITE: --apply writes the declaration's HEAD line into every read copy and nothing else (rc 1: the "
              "two REPORTED cites hold the run)",
              rc == 1 and LAST["cls"]["SELF-OFF"] == 3
              and s_now == sh.replace("`alpha` (:10", a_new).replace("`S.alpha` (:10", s_new).replace("`zeta` (:25", z_new)
              and decl_lines(s_now)["alpha"] == [at("alpha")])
        git(d, "commit", "-q", "-am", "applied")
        e2, rows2, cls2 = census(d, "HEAD~2", "HEAD")
        by2 = {r["cite"]: r for r in rows2}
        check("SELF CITE: after the commit the re-keys read DONE, and a cite of a docstring LINE that changed only by "
              "this tool's self re-key is KEPT through the nested map (not REPORTED)",
              [r["cls"] for r in rows2 if r["cite"] == "`alpha` (:10"] == ["DONE", "DONE"]
              and by2["S.lean:3"]["cls"] == "KEPT" and by2["S.lean:3"]["nested"])
    with tempfile.TemporaryDirectory() as d:             # A SELF CITE REPAIRED BY HAND: is its line still the line read?
        thm = lambda n: f"theorem {n} : True := trivial"
        plan = {2: "/-- `alpha` (:3) is off its declaration, and a repair writes its keyword line -/",
                4: "/-- `beta` (:3) is off too, and its repair writes a line that is not the keyword line -/",
                6: "/-- `gamma` (:3) is off, and its repair also rewords the sentence -/",
                8: "/-- `twice` (:3) is declared twice, so no line is its line -/",
                9: "/-- `alpha` (:3–4) is a range, which the rule does not read -/",
                11: "/-- `alpha` (:3) is off, and its repair names another declaration -/",
                13: "/-- `alpha` (:10, :4) is a list, which the rule does not read -/",
                10: thm("alpha"), 12: thm("beta"), 14: thm("gamma"), 16: thm("twice"), 18: thm("twice")}
        bl = [plan.get(i, f"r{i}") for i in range(1, 21)]
        kw = lambda n: bl.index(thm(n)) + 1                                 # a keyword line, from the text
        hl = list(bl)
        hl[1] = bl[1].replace("(:3)", f"(:{kw('alpha')})")                  # the repair: the keyword line
        hl[3] = bl[3].replace("(:3)", f"(:{kw('beta') - 1})")               # one line short of it
        hl[5] = bl[5].replace("(:3)", f"(:{kw('gamma')})").replace("the sentence", "the sentence, here")
        hl[7] = bl[7].replace("(:3)", f"(:{kw('twice')})")
        hl[8] = bl[8].replace("(:3–4)", f"(:{kw('alpha')}–{kw('alpha') + 1})")
        hl[10] = bl[10].replace("`alpha` (:3)", f"`gamma` (:{kw('gamma')})")
        hl[12] = bl[12].replace(", :4)", ", :5)")
        cit = {"m.md": "S.lean:2 · S.lean:4 · S.lean:6 · S.lean:8 · S.lean:9 · S.lean:11 · S.lean:13 · S.lean:1–3\n"}
        cite_repo(d, {"Salt/S.lean": ("\n".join(bl) + "\n", "\n".join(hl) + "\n")}, cit, cit)
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        _, out = printed(lambda: report(e, rows, cls, False))
        bm = {r["cite"]: r for r in rows if r["src"] == "m.md"}
        check("SELF REPAIR: the plant: seven docstring lines of S.lean change, each in a self cite that was off its "
              "declaration at BASE (one a range, one a list), and no declaration moves",
              sorted(e) == ["Salt/S.lean"] and [i + 1 for i in range(20) if bl[i] != hl[i]] == [2, 4, 6, 8, 9, 11, 13]
              and kw("alpha") == 10 and cls["SELF-OFF"] == 7)
        check("SELF REPAIR: a cite of a line whose ONLY change is a self cite repaired to the keyword line of the "
              "declaration it names is KEPT (before: REPORTED, an edited line), and so is a range around it",
              bm["S.lean:2"]["cls"] == "KEPT" and bm["S.lean:1–3"]["cls"] == "KEPT")
        check("SELF REPAIR: ... counted apart, so the verdict says it",
              cls["REPAIRED"] == 2 and bm["S.lean:2"].get("repaired") and "REPAIRED (" in out and cls["NESTED"] == 0)
        check("SELF REPAIR: a hand number that is NOT the declaration's keyword line is an edit: REPORTED (LOW 1 stands)",
              bm["S.lean:4"]["cls"] == "REPORTED")
        check("SELF REPAIR: a repair that also changes the sentence is an edit: REPORTED",
              bm["S.lean:6"]["cls"] == "REPORTED")
        check("SELF REPAIR: a name declared twice at HEAD has no line of its own: REPORTED",
              bm["S.lean:8"]["cls"] == "REPORTED")
        check("SELF REPAIR: a self cite that is a RANGE is not read by the rule: its line edited is REPORTED",
              bm["S.lean:9"]["cls"] == "REPORTED")
        check("SELF REPAIR: ... and so is one that is a LIST, though its first number is the keyword line",
              bm["S.lean:13"]["cls"] == "REPORTED")
        check("SELF REPAIR: a repair that changes the NAME with the number is an edit, though the new number is the new "
              "name's keyword line: REPORTED", bm["S.lean:11"]["cls"] == "REPORTED")
        check("SELF REPAIR: LIMITS names the rule", "repaired to the keyword line" in LIMITS)
    with tempfile.TemporaryDirectory() as d:             # ... AND A CITE OF THE REPAIRED LINE THAT A READER HAS READ
        sb = "r1\n/-- `alpha` (:3) -/\nr3\nr4\n" + thm("alpha") + "\n"
        cite_repo(d, {"Salt/S.lean": (sb, "top\n" + sb.replace("(:3)", "(:6)"))}, {"m.md": "see S.lean:2\n"},
                  {"m.md": "see S.lean:2\n"})
        _, r0, c0 = census(d, "HEAD~1", "HEAD")
        rd = [x.split("\t")[:6] + ["author-a", "reader-b", "2026-12-22"] for x in draft_reads(d, "HEAD~1", "HEAD", r0)]
        open(os.path.join(d, READS_FILE), "w").write("".join("\t".join(x) + "\n" for x in rd))
        git(d, "add", "-A"); git(d, "commit", "-q", "-m", "a read")
        _, _, c1 = census(d, "HEAD~2", "HEAD")
        check("SELF REPAIR: a re-key through a repaired line that a reader has read is READ and leaves that count",
              len(rd) == 1 and (c0["REPAIRED"], c0["READ"], c1["REPAIRED"], c1["READ"], c1["REPORTED"]) == (1, 0, 0, 1, 0))
    with tempfile.TemporaryDirectory() as d:             # THE SELF CITE'S GUARDS (paper's read of salt #1018)
        thm = lambda n, k="theorem": f"{k} {n} : True := trivial"
        plan = {2: "/-- `pro` (:20) and `…pro` (:20): a modifier, an elided name -/", 3: "/-- `str` (:21) -/",
                4: "/-- `uni` (:22) -/", 5: "/-- `lst` (:23, :24) is a list -/", 6: "/-- `lst` (:23,24) runs on -/",
                7: "/-- `lst` (:23/:24) runs on with a slash and a colon -/",
                8: "/-- `gon` (:25) loses its declaration, which HEAD quotes -/",
                9: "/-- `quo` (:26) has a quoted copy at BASE already -/", 10: "/- theorem quo : False", 11: "-/",
                12: "/-- `fgn` (:27) is declared foreign -/", 13: "/-- `S.own` (:28) by the file's own stem -/",
                14: 'def txt := "a string with -- and /- in it"', 15: "-- theorem com : False",
                16: "/-- `com` (:29) has a copy behind a line comment -/",
                20: thm("pro", "protected theorem"), 21: "structure str where", 22: "theorem uni.{u} : True := trivial",
                23: thm("lst"), 25: thm("gon"), 26: thm("quo"), 27: thm("fgn"), 28: thm("own"), 29: thm("com")}
        bl = [plan.get(i, f"g{i}") for i in range(1, 41)]   # past the moved numbers, so a second re-key would show
        hl = ["one line above all"] + bl
        hl[hl.index(thm("gon"))] = "/- dropped:\n/- it was -/\n" + thm("gon") + "\n-/"
        sb, sh = "\n".join(bl) + "\n", "\n".join(hl) + "\n"
        bb = "/-- `bro` (:2) on a page whose pin is broken -/\n" + thm("bro") + "\n"
        cit = {"k.md": "S.lean:13 is the line that names its own stem\n",
               ".rekey-pins": "Salt/S.lean\t`fgn` (:27\tcite\tforeign\nSalt/B.lean\ta phrase it lacks\tpage\tnumbers\n"}
        cite_repo(d, {"Salt/S.lean": (sb, sh), "Salt/B.lean": (bb, "top\n" + bb)}, cit, cit)
        e, rows, cls = census(d, "HEAD~1", "HEAD")
        at = lambda n: [i for i, x in enumerate(sh.split("\n"), 1) if x.startswith(n)]
        row = lambda c: sorted((r["cls"], r["new"]) for r in rows if r["cite"] == c and r["cls"] != "BARE")
        check("SELF GUARDS: the plant: every declaration moves down one line but the dropped one, whose statement HEAD "
              "holds inside a nested comment",
              sorted(e) == ["Salt/B.lean", "Salt/S.lean"] and at("protected theorem pro") == [21]
              and at("theorem own") == [32] and at("theorem gon") == [28] and at("theorem quo") == [30])
        check("SELF GUARDS: a declaration under a modifier, a `structure`, and one with a universe list are keyword lines, "
              "and an elided name (`…pro`) is read by its last component",
              row("`pro` (:20") == [("RE-KEYED", "`pro` (:21")] and row("`…pro` (:20") == [("RE-KEYED", "`…pro` (:21")]
              and row("`str` (:21") == [("RE-KEYED", "`str` (:22")] and row("`uni` (:22") == [("RE-KEYED", "`uni` (:23")])
        check("SELF GUARDS: a declaration dropped at HEAD and QUOTED in a comment there has no line to give: REPORTED, as "
              "with no quoted copy (before: re-keyed to the comment's line)",
              row("`gon` (:25") == [("REPORTED", None)])
        check("SELF GUARDS: a copy quoted in a comment at BASE (a block, a line) does not make the name declared twice",
              row("`quo` (:26") == [("RE-KEYED", "`quo` (:30")] and row("`com` (:29") == [("RE-KEYED", "`com` (:33")])
        check("SELF GUARDS: a list, and a list that runs on in either spelling, are not read: SELF-OFF, no row",
              cls["SELF-OFF"] == 3 and not any(r["cite"].startswith("`lst`") for r in rows))
        check("SELF GUARDS: a self cite declared foreign is FOREIGN, and one on a page whose declared pin is broken is "
              "REPORTED", row("`fgn` (:27") == [("FOREIGN", None)] and row("`bro` (:2") == [("REPORTED", None)])
        check("SELF GUARDS: code_only keeps the line count, skips a string that holds `--` and `/-`, and nests",
              code_only(sb).count("\n") == sb.count("\n") and code_only(sh).count("\n") == sh.count("\n")
              and code_only('x "-- /-" y -- z\n/- a /- b -/ c -/ d\n') == 'x "-- /-" y \n d\n'
              and code_only("a /- open\nb\n") == "a \n\n" and 'in it"' in code_only(sb))
        qa = '/- quoting \\"x\\" here -/\ntheorem a : True := trivial\ndef s := "y"\n'
        qb = '-- a " quote\n/-\ntheorem q : False\n-/\ntheorem r : True := trivial\ndef s := "y"\n'
        qc = "def c := '\"'\n/-\ntheorem z : False\n-/\ntheorem w : True := trivial\ndef s := \"y\"\n"
        check("SELF GUARDS: a `\"` in a block comment opens no string: the comment still closes, and the declaration "
              "under it keeps its line (paper's MED 9 (a), @144,806,461)",
              decl_lines(qa).get("a") == [2] and code_only(qa).count("\n") == qa.count("\n"))
        check("SELF GUARDS: a `\"` in a line comment opens no string: the block comment under it is still blanked, so "
              "its quoted declaration is not one (paper's MED 9 (b))",
              "q" not in decl_lines(qb) and decl_lines(qb).get("r") == [5])
        check("SELF GUARDS: an escaped quote does not close a string: a `--` after it, inside the string, is no comment",
              code_only('x "a\\" -- b" y\n') == 'x "a\\" -- b" y\n')
        check("SELF GUARDS: the char literal `'\"'` opens no string: the block comment after it is still blanked",
              "z" not in decl_lines(qc) and decl_lines(qc).get("w") == [5] and code_only(qc).startswith("def c := '\"'"))
        qd = "def c := '\\\"'\n/- quoted:\ntheorem z : True\n-/\ntheorem w : True\n"
        check("SELF GUARDS: the escaped char literal '\\\"' opens no string either (the comment below it is still blanked)",
              "z" not in decl_lines(qd) and decl_lines(qd).get("w") == [5] and code_only(qd).startswith("def c := '\\\"'"))
        check("SELF GUARDS: LIMITS names the comment rule, the strings it does not lex, and the spellings not read",
              "quoted in a comment is not one" in LIMITS and "three more spellings" in LIMITS
              and "opens no string" in LIMITS and "raw string" in LIMITS)
        printed(lambda: main_rc(d, ["HEAD~1", "HEAD"], applied=True))
        s_now = open(os.path.join(d, "Salt/S.lean"), encoding="utf-8").read()
        check("SELF GUARDS: --apply leaves the list, the run-on lists, the dropped and the foreign cite as written",
              all(x in s_now for x in (plan[5], plan[6], plan[7], plan[8], plan[12])) and "`own` (:" not in s_now
              and f"`S.own` (:{at('theorem own')[0]})" in s_now)
        git(d, "commit", "-q", "-am", "applied")
        e2, rows2, cls2 = census(d, "HEAD~2", "HEAD")
        k2 = [r for r in rows2 if r["src"] == "k.md"]
        check("SELF GUARDS: the pin question takes a RE-KEYED row's REPAIRED mark out of the count with it",
              _repaired_count(cite_repo) == [0, 1])
        check("SELF GUARDS: after the commit, the cite of the line that names its own stem reads DONE through the nested "
              "map: that cite was re-keyed once, by the line map, and not again by name",
              [(r["cls"], r["nested"]) for r in k2] == [("DONE", True)])
    # A SELF CITE BESIDE A RUN-ON LIST WITH THE SAME HEAD, AND A HAND NUMBER BESIDE A DROPPED ONE (reader-gemini's read of
    # salt #1018, HIGH-1 and MED-1). `foo` moves from 4 to 6; `foo` (:4, 9) is SELF-OFF, `foo` (:4) is read.
    F = "theorem foo : True := trivial\n"
    for tail, how in ((", 9", "a comma"), ("/:9", "a slash and a colon")):
        ro = lambda one, lst, pre="": f"-- `foo` (:{one}) is read\n-- `foo` (:{lst}{tail}) is not\nl3\n{pre}{F}l5\n"
        for hand, want_cls in (((4, 6), "RE-KEYED"), ((6, 4), "DONE"), ((6, 6), "DONE")):
            with tempfile.TemporaryDirectory() as d:
                cite_repo(d, {"Salt/A.lean": (ro(4, 4), ro(*hand, pre="i1\ni2\n"))}, {}, {})
                _, rows, cls = census(d, "HEAD~1", "HEAD")
                got = [(r["cite"], r["cls"], r["new"]) for r in rows if r["cls"] != "BARE"]
                check(f"SELF RUN-ON ({how}): HEAD writes (:{hand[0]}) and (:{hand[1]}{tail}): the read cite is {want_cls}, "
                      "whatever the list says", got == [("`foo` (:4", want_cls, "`foo` (:6")] and cls["SELF-OFF"] == 1)
        with tempfile.TemporaryDirectory() as d:
            cite_repo(d, {"Salt/A.lean": (ro(4, 4), ro(4, 4, pre="i1\ni2\n"))}, {}, {})
            rc, _ = printed(lambda: main_rc(d, ["HEAD~1", "HEAD"], applied=True))
            now = open(os.path.join(d, "Salt/A.lean"), encoding="utf-8").read()
            check(f"SELF RUN-ON ({how}): --apply writes the read cite and leaves the list as written, rc 0 (before: REPORTED, "
                  "`occurrences base 2 / head 2 differ`)", rc == 0 and now == ro(6, 4, pre="i1\ni2\n"))
        check(f"SELF RUN-ON ({how}): a record's sentence is re-hashed on the same rule: the list in it stands",
              substitute(f"`foo` (:4) and `foo` (:4{tail})", {"`foo` (:4": "`foo` (:6"}, {"`foo` (:4"})
              == f"`foo` (:6) and `foo` (:4{tail})")
        with tempfile.TemporaryDirectory() as d:          # the list edited by hand: a line around it is an edited line
            cite_repo(d, {"Salt/A.lean": (ro(4, 4), ro(6, 6, pre="i1\ni2\n"))}, {"m.md": "A.lean:1 · A.lean:2\n"},
                      {"m.md": "A.lean:1 · A.lean:2\n"})
            _, rows, _ = census(d, "HEAD~1", "HEAD")
            check(f"SELF RUN-ON ({how}): a line whose list was edited by hand is an edited line, not a nested re-key: a cite "
                  "of it is REPORTED, and one of the read cite's line is KEPT",
                  [(r["cite"], r["cls"]) for r in rows if r["src"] == "m.md"] == [("A.lean:1", "KEPT"), ("A.lean:2", "REPORTED")])
    dg = lambda one, off, body: f"-- `foo` (:{one})\n-- {off}\nl3\n{body}l5\n"
    for name, h1, h2, want_cls, *off in (
            ("a fresh number (:55) in its place while an old off one (:99) goes", "`foo` (:55)", "gone", "REPORTED"),
            ("the read cite made the head of a run-on list while an old off one goes", "`foo` (:4, 9)", "gone", "REPORTED"),
            ("CONTROL: both cites go", "gone", "gone", "GONE"),
            ("CONTROL: the read cite goes and the old off one stands", "gone", "`foo` (:99)", "GONE"),
            ("CONTROL: the read cite goes and a list that runs on from the same number stands, as it did at BASE", "gone",
             "`foo` (:4, 9)", "GONE", "`foo` (:4, 9)")):
        with tempfile.TemporaryDirectory() as d:
            cite_repo(d, {"Salt/A.lean": (dg(4, (off or ["`foo` (:99)"])[0], F), f"-- {h1}\n-- {h2}\nl3\nl5\n")}, {}, {})
            _, rows, _ = census(d, "HEAD~1", "HEAD")
            check(f"SELF GONE: the declaration is deleted, {name}: {want_cls} (each number is counted, not their sum)",
                  [(r["cite"], r["cls"]) for r in rows if r["cls"] != "BARE"] == [("`foo` (:4", want_cls)])
    # FIVE FROM A SEALED READ (gemini's guest, salt #1018 at 97c0ebd3): a shared stem, the cite's own closer, two lines on one,
    # a flag left on a REPORTED row, and a bare member beside a self cite that went.
    thm = lambda n: f"theorem {n} : True := trivial\n"
    ln = lambda q, a, b: "".join(f"{q}{i}\n" for i in range(a, b + 1))
    oa = ln("o", 1, 9) + thm("alpha")
    sx = lambda tok, pre="": f"s1\n/-- `{tok}` (:10) -/\ns3\n{pre}" + ln("s", 4, 9) + thm("alpha")
    for others, tok, want, what in (
            ({"Salt/A/Other.lean": oa, "Salt/B/Other.lean": oa}, "Other.alpha", [], "a stem two files share, both declaring the name, is neither's and not the citing file's"),
            ({"Salt/A/Other.lean": oa, "Salt/B/Other.lean": "x\n"}, "Other.alpha", [], "a shared stem of which ONE file declares the name is that file's"),
            ({"Salt/Other.lean": "x\n", "Salt/C.lean": oa}, "Other.alpha", [], "a stem whose file does not declare the name falls through to no file while two others do"),
            ({"Salt/Other.lean": "x\n"}, "Other.alpha", ["RE-KEYED"], "CONTROL: ... and to the ONE file that declares it (a namespace named like a file)"),
            ({"Salt/B/S.lean": oa}, "S.alpha", [], "CONTROL: a shared stem that is the citing file's own is the older form's (AMBIGUOUS), not a self cite"),
            ({"Salt/C.lean": oa}, "Ns.alpha", ["RE-KEYED"], "CONTROL: a qualifier that is no file's stem leaves the name the citing file's")):
        with tempfile.TemporaryDirectory() as d:
            cite_repo(d, {"Salt/S.lean": (sx(tok), sx(tok, "i1\ni2\n")), **{k: (v, v) for k, v in others.items()}}, {}, {})
            _, rows, _ = census(d, "HEAD~1", "HEAD")
            check(f"SHARED STEM: {what}", [r["cls"] for r in rows if r["cls"] not in ("BARE", "AMBIGUOUS")] == want)
    hb, ub, nb_ = ln("h", 1, 19), ln("u", 1, 4) + thm("only_u"), ln("n", 1, 19) + thm("only_n")
    for cite in ("`H`:12", "`H` :12", "`H.lean:12`", "`H:12`", "H.lean:12", "`H.x` (:12)", "`H.x (:12)`", "`H.x` (`:12`)"):
        with tempfile.TemporaryDirectory() as d:
            cit = {"a.md": f"{cite} and `only_u` (:5)\n", "b.md": f"{cite} and `N.only_n` (:15)\n", "c.md": f"{cite} and `only_u :5`\n"}
            cite_repo(d, {"Salt/H.lean": (hb, hb.replace("h10\n", "")), "Salt/U.lean": (ub, "top\n" + ub), "Salt/N.lean": (nb_, nb_)}, cit, cit)
            _, rows, _ = census(d, "HEAD~1", "HEAD")
            check(f"THE CITE'S CLOSER: after {cite} a bare member's own name is read, closed or open",
                  [(r["src"], r["target"], r["new"]) for r in rows if r["cls"] == "BARE"]
                  == [("a.md", "Salt/U.lean", ":6"), ("b.md", "Salt/N.lean", None), ("c.md", "Salt/U.lean", ":6")])
    with tempfile.TemporaryDirectory() as d:
        sb = "s1\n/-- `alpha` (:3) -/\n/-- `alpha` (:10) -/\n" + ln("s", 4, 9) + thm("alpha")
        sh = "s1\n/-- `alpha` (:11) -/\ns4\ns5\ni1\ni2\n" + ln("s", 6, 9) + thm("alpha")
        cite_repo(d, {"Salt/S.lean": (sb, sh)}, {"m.md": "S.lean:2 and S.lean:3\n"}, {"m.md": "S.lean:2 and S.lean:3\n"})
        _, rows, _ = census(d, "HEAD~1", "HEAD")
        check("ONE HEAD LINE, ONE BASE LINE: a deleted line does not take the head line its neighbour already has: REPORTED",
              [(r["cite"], r["cls"], r["new"]) for r in rows if r["src"] == "m.md"] == [("S.lean:2", "REPORTED", None), ("S.lean:3", "RE-KEYED", "S.lean:2")])
    by_name = {}
    for y in ("Y", "A"):                            # the same in the NESTED pass (paper on salt #1065): W has one line twice in a replaced
        with tempfile.TemporaryDirectory() as d:    # block, a cite of Y between the two; Y's line is mapped by Y's own nested pass, so W's
            xb = ln("x", 1, 12)                     # second pass aligns a longer run and offers the kept head line again. WHICH twin has it
            cite_repo(d, {"Salt/X.lean": (xb, ln("n", 1, 4) + xb),        # by then turns on the order the files are read in (named A, Y
                          f"Salt/{y}.lean": ("y1\ny2\nref X.lean:5\ny4\n", "top\ny1\ny2\nref X.lean:9\ny4\n"),    # is read before W)
                          "Salt/W.lean": (f"w1\nsee X.lean:5\nmid {y}.lean:3\nsee X.lean:5\nw5\n", f"w1\nmid {y}.lean:4\nsee X.lean:9\nw5\n")},
                      {"m.md": "W.lean:2, then W.lean:3, then W.lean:4\n"}, {"m.md": "W.lean:2, then W.lean:3, then W.lean:4\n"})
            _, rows, _ = census(d, "HEAD~1", "HEAD")
            by_name[y] = sorted(((r["cite"], r["cls"], r["new"]) for r in rows if r["src"] == "m.md"), key=str)
    between = ("W.lean:3", "RE-KEYED", "W.lean:2")
    one_twin = ([("W.lean:2", "RE-KEYED", "W.lean:3"), between, ("W.lean:4", "REPORTED", None)],
                [("W.lean:2", "REPORTED", None), between, ("W.lean:4", "RE-KEYED", "W.lean:3")])
    check("ONE HEAD LINE, ONE BASE LINE: ... nor in the nested pass: the line between two twin lines is RE-KEYED, and of the twins, of "
          "which HEAD keeps one, exactly one is given its head line and the other is REPORTED, whichever file is read first",
          all(by_name[y] in one_twin for y in ("Y", "A")))
    with tempfile.TemporaryDirectory() as d:
        sb = "r1\n/-- `alpha` (:3) -/\nr3\nr4\n" + thm("alpha")
        cite_repo(d, {"Salt/S.lean": (sb, "top\n" + sb.replace("(:3)", "(:6)"))}, {"m.md": "see S.lean:2\n"}, {"m.md": "see S.lean:2 and S.lean:2\n"})
        printed(lambda: main_rc(d, ["HEAD~1", "HEAD"], applied=True))
        check("REFUSED BY --apply: a row it turns REPORTED leaves the NESTED and REPAIRED counts",
              (LAST["cls"]["REPORTED"], LAST["cls"]["REPAIRED"], LAST["cls"]["NESTED"]) == (1, 0, 0))
    dl = lambda one, body: f"s1\n/-- {one} -/\n" + ln("s", 3, 9) + body + "s11\ndef twelve := 12\n"
    for one, want, what in (("see :12", ("REPORTED", []), "still stands: the cite is held"),
                            ("see :13", ("GONE", []), "is re-keyed: cleared"),
                            ("see it", ("GONE", [":13"]), "went too: cleared, and the member printed"),
                            ("see :14", ("GONE", [":13"]), "is re-keyed to another number: cleared, and the member printed")):
        with tempfile.TemporaryDirectory() as d:
            cite_repo(d, {"Salt/S.lean": (dl("`delta` (:10) and :12", thm("delta")), dl(one, thm("eps") + "ins\n"))}, {}, {})
            rc, _ = printed(lambda: main_rc(d, ["HEAD~1", "HEAD"]))
            _, rows, _ = census(d, "HEAD~1", "HEAD")
            check(f"SELF GONE, ITS MEMBER: `delta` (:10) went with its declaration and the moved `:12` of its sentence {what}",
                  ([r["cls"] for r in rows if r["cite"] == "`delta` (:10"][0], [r["new"] for r in rows if r["cls"] == "BARE"]) == want
                  and rc == (want[0] == "REPORTED"))
    ht = "".join(f"h{i}\n" for i in range(1, 9)) + thm("alpha")      # H declares `alpha` at 9 and moves down one line
    page = "H.lean:4 and `Other.alpha` (:10)\n"
    for b_other, src, want, what in (
            (oa, "m.md", ("Salt/H.lean", ":11", True), "two files of the stem declare it: no file, and the cite's as an IF"),
            ("x\n", "m.md", ("Salt/A/Other.lean", None, False), "one of the two declares it: that file, where it stands"),
            (oa, "Salt/A/Other.lean", ("Salt/A/Other.lean", None, False), "two declare it and the citing file is one of them: that one")):
        with tempfile.TemporaryDirectory() as d:
            a_other = oa + ("-- " + page if src != "m.md" else "")
            cit = {"m.md": page if src == "m.md" else "none\n"}
            cite_repo(d, {"Salt/H.lean": (ht + "z\n", "top\n" + ht + "z\n"), "Salt/A/Other.lean": (a_other, a_other), "Salt/B/Other.lean": (b_other, b_other)}, cit, cit)
            _, rows, _ = census(d, "HEAD~1", "HEAD")
            check(f"SHARED STEM, A BARE MEMBER: {what}", [(r["target"], r["new"], "file unresolved" in r["why"]) for r in rows
                                                          if r["cls"] == "BARE" and r["src"] == src] == [want])
    # paper's read of the delta (three LOWs)
    dg = lambda one, body: f"-- `foo` (:4) here\n-- {one}\nl3\n{body}l5\n"
    for a, b, want in (("`foo` (:4, 9, :11)", "`foo` (:4, 9, :55)", "REPORTED"), ("`foo` (:4, 9/11)", "`foo` (:4, 9/55)", "REPORTED"),
                       ("`foo` (:4, 9, :11)", "`foo` (:4, 9, :11)", "GONE")):
        with tempfile.TemporaryDirectory() as d:
            cite_repo(d, {"Salt/A.lean": (dg(a, thm("foo")), dg(b, "").replace("`foo` (:4) here", "here"))}, {}, {})
            _, rows, _ = census(d, "HEAD~1", "HEAD")
            check(f"SELF GONE: a run-on list is taken whole, past a member with a colon or a slash: {a} at BASE, {b} at HEAD: {want}",
                  [(r["cite"], r["cls"]) for r in rows if r["cls"] != "BARE"] == [("`foo` (:4", want)])
    for one, two, what in (("(:10,", "(:12,", "re-keyed"), ("(:3,", "(:12,", "repaired")):
        with tempfile.TemporaryDirectory() as d:
            w = lambda c, pre="": f"s1\n/-- `alpha` {c}\n12) -/\ns4\n{pre}" + ln("s", 5, 9) + thm("alpha")
            cite_repo(d, {"Salt/S.lean": (w(one), w(two, "i1\ni2\n"))}, {"m.md": "S.lean:2\n"}, {"m.md": "S.lean:2\n"})
            _, rows, _ = census(d, "HEAD~1", "HEAD")
            check(f"SELF RUN-ON, WRAPPED: a list that goes on on the next line is not a cite {what} by hand: its line is an edited line",
                  [r["cls"] for r in rows if r["src"] == "m.md"] == ["REPORTED"])
    with tempfile.TemporaryDirectory() as d:
        cpl = _cpl()
        rs = "/-- **Proved.** `foo` (:4) and `foo` (:4, 9) are proved. -/\nr2\nr3\n" + thm("foo")
        old = claim_shas(cpl, "Salt/A.lean", rs)
        rec = "".join(f"r{i}\tSalt/A.lean\t{h}\tSalt/A.lean::foo\t0\tmath\tpaper\t2026-10-27\n" for i, h in enumerate(old, 1))
        cite_repo(d, {"Salt/A.lean": (rs, "top\n" + rs)}, {".prose-lean-reads": rec}, {".prose-lean-reads": rec})
        printed(lambda: main_rc(d, ["HEAD~1", "HEAD"], applied=True))
        check("SELF RUN-ON: --apply re-hashes the record of a sentence that holds a read cite beside a list with the same head",
              len(old) > 0 and [len(x) for x in LAST["recs"]] == [sum("(:4)" in t for t in old.values()), 0, 0])
    with tempfile.TemporaryDirectory() as d:              # the own number of a LATER self cite is that cite's
        two = lambda a, body: f"s1\n/-- {a}`eta` (:12) -/\n" + ln("s", 3, 9) + body + "s11\n" + thm("eta")
        cite_repo(d, {"Salt/S.lean": (two("`delta` (:10) and ", thm("delta")), two("", thm("eps") + "ins\n"))}, {}, {})
        _, rows, _ = census(d, "HEAD~1", "HEAD")
        check("SELF GONE, ITS MEMBER: ... and the own number of a later self cite holds nothing",
              sorted((r["cite"], r["cls"]) for r in rows) == [("`delta` (:10", "GONE"), ("`eta` (:12", "RE-KEYED")])
    # ANOTHER FILE'S NAME (the second read of salt #1018): S.lean declares an `alpha` too, and cites `Other.alpha` (:N).
    T = "theorem alpha : True := trivial\n"
    fill = lambda q, a, b: "".join(f"{q}{i}\n" for i in range(a, b))
    S = lambda c, pre=0, body=T: f"s1\n-- see {c}\n" + fill("s", 3, 6) + fill("ins", 0, pre) + fill("s", 6, 10) + body
    O, O3, two = fill("o", 1, 10) + T, "o1\no2\n" + T, lambda *a, **k: _two_files(cite_repo, *a, **k)
    page = ("m.md", "S.lean:2")
    check("OTHER'S NAME: both files move and --apply re-keys the cite on Other's map: the page that cites that line reads "
          "KEPT at the next check, with S.lean's own `alpha` as without it",
          two(S("`Other.alpha` (:10)"), S("`Other.alpha` (:10)", 2), O, "t\nt\nt\n" + O, apply_first=True)[0][page]
          == two(S("`Other.alpha` (:10)", 0, T.replace("alpha", "beta")), S("`Other.alpha` (:10)", 2, T.replace("alpha", "beta")),
                 O, "t\nt\nt\n" + O, apply_first=True)[0][page] == "KEPT")
    check("OTHER'S NAME: a hand edit of the cite to S.lean's own `alpha`, which Other did not move to, is an edit: "
          "REPORTED (before: KEPT through the nested map)",
          two(S("`Other.alpha` (:10)"), S("`Other.alpha` (:12)", 2), O, O)[0][page] == "REPORTED")
    check("OTHER'S NAME: ... and with nothing moved it is not a repair either: REPORTED, like any other hand number",
          [two(S("`Other.alpha` (:3)"), S(f"`Other.alpha` (:{n})"), O3, O3)[0][page] for n in (10, 9)] == ["REPORTED"] * 2
          and two(S("`alpha` (:3)"), S("`alpha` (:10)"), O3, O3)[0][page] == "KEPT")
    quoted = "/-\n" + T + "-/\n"
    check("OTHER'S NAME: a file that only QUOTES the declaration does not declare it: the one file that does gives the "
          "member's file",
          [r["target"] for r in two("theorem foo : True := trivial\ns2\n", "top\ntheorem foo : True := trivial\ns2\n", O3, quoted + O3,
                                    page="`S.foo` (:1) and `alpha` :3\n")[1] if r["cls"] == "BARE"] == ["Salt/Other.lean"]
          and _quoted_member(cite_repo) == ["Salt/Other.lean"])
    D = T.replace("alpha", "delta")
    Sd = lambda c, pre=0, tail="": f"s1\n/-- see {c} -/\n" + fill("s", 3, 10) + D + fill("ins", 0, pre) + fill("s", 11, 21) + tail
    own = lambda hc, f=lambda t: t, bc="`delta` (:10)": [c for (src, cite), c in two(Sd(bc), f(Sd(hc, 1, D)), O3, O3)[0].items()
                                                       if src == "Salt/S.lean" and cite == "`delta` (:10"]
    ren = lambda t: t.replace("theorem delta", "theorem eps")
    check("SELF HAND: a name declared twice, or gone, at HEAD whose number a hand REPLACED is REPORTED (before: GONE, rc 0)",
          own("`delta` (:99)") == ["REPORTED"] and own("`delta` (:99)", ren) == ["REPORTED"])
    check("SELF HAND: ... CONTROLS: the number dropped is GONE, and so is the cite beside another that already stood off",
          own("`delta`") == ["GONE"] and own("`delta` (:7)", ren, "`delta` (:10) and `delta` (:7)") == ["GONE"])
    check("TREE LINE: the line quoted is the one the phrase starts on, not the line above it; a phrase wrapped over two "
          "lines is the first one's, and the word may come after the sha",
          [tree_line(t) for t in ("plain\nthe tree was read in March at abc1234\n", "plain\nnumbers of the\ncommit abc1234 stand\n",
                                  "plain\nat abc1234 the numbers\n", "plain\nat abc1234 we met\n")]
          == [(2, "the tree was read in March at abc1234"), (2, "numbers of the"), (2, "at abc1234 the numbers"), None])
    with tempfile.TemporaryDirectory() as d:
        hb, ub = fill("h", 1, 20), fill("u", 1, 5) + T.replace("alpha", "only_u")
        shapes = ["`H.foo (:12)` and `U.only_u :5`", "`H.foo` (`:12`) and `U.only_u`(:5)", "`H.foo` (:12) and `U.only_u`(:5)"]
        cit = {f"{i}.md": x + "\n" for i, x in enumerate(shapes)}
        cite_repo(d, {"Salt/H.lean": (hb, hb.replace("h10\n", "")), "Salt/U.lean": (ub, "top\n" + ub)}, cit, cit)
        _, rows, _ = census(d, "HEAD~1", "HEAD")
        got = sorted((r["src"], r["target"], r["new"]) for r in rows if r["cls"] == "BARE")
        check("BARE: a member's name is read after a cite in each of the three parenthesised spellings",
              got == [(f"{i}.md", "Salt/U.lean", ":6") for i in range(3)])
    check("LIMITS: a member's file is the one its name gives; a name cited at another number is held",
          "whatever file the sentence means" not in LIMITS and "at another number more often" in LIMITS)

    _reads_self_test(check)
    _reader_self_test(check)
    _forms_self_test(check)
    with tempfile.TemporaryDirectory() as d_ok, tempfile.TemporaryDirectory() as d_bad:
        cite_repo(d_ok, {"Salt/A.lean": ("a1\na2\n", "a1\na2\n")}, {"docs/a.md": "Salt/A.lean:1\n"}, {"docs/a.md": "Salt/A.lean:1\n"})
        cite_repo(d_bad, {"Salt/A.lean": ("a1\na2\n", "top\na1\na2\n")}, {"docs/a.md": "Salt/A.lean:1\n"}, {"docs/a.md": "Salt/A.lean:1\n"})
        c_ok = subprocess.run([sys.executable, os.path.abspath(__file__), "HEAD~1", "HEAD"], cwd=d_ok, capture_output=True, text=True).returncode
        c_bad = subprocess.run([sys.executable, os.path.abspath(__file__), "HEAD~1", "HEAD"], cwd=d_bad, capture_output=True, text=True).returncode
        check(f"CLI verdict: clean -> rc 0, shifted cite -> rc 1 (got {(c_ok, c_bad)})", (c_ok, c_bad) == (0, 1))

    print("rekey_cites self-test:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
