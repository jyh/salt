#!/usr/bin/env python3
"""THE RESULTS CATALOGUE, BY MACHINE (objective O13, item 1).

Reads every AUDITED name -- the arguments of `#audit_axioms` / `#print axioms` in the
ledgers `Salt/*/All.lean` -- resolves each to its declaration site, and classifies it:

  KIND (one per name), read off the STATEMENT by a binder walk, never off prose:
    infrastructure    non-Prop def/abbrev/structure/class/instance/inductive; plus
                      (HEURISTIC) a theorem whose conclusion is `=`/`↔` and whose proof
                      is rfl-shaped (`rfl`, `Iff.rfl`, `by rfl`, `by unfold/delta ...`)
    statement-only    a Prop-valued def/abbrev/structure/class/inductive: STATES, proves nothing
    conditional       a theorem/lemma with an explicit/instance binder, or a premise that its conclusion
                      assumes at any depth (`∃ R, … ∧ (P R → goal)`), whose TYPE's head symbol -- walked
                      through ∀ / ∃ / ∀ᶠ / → and through ∧ -- is a corpus-declared Prop-valued name, or one of
                      mathlib's open conjectures in OPEN_CONSTS (`RiemannHypothesis`)
    no-hypothesis-found  a theorem/lemma with no such premise. A word about this PARSER, not about the
                      theorem: a premise written out in full (`2 ≤ q`, `∀ N, ∃ x, …`) does not count, and
                      a named one under `↔` or `∨`, or in an implicit binder, can be missed
    unresolved        the audited name has no declaration site this parser can find

  OBJECT (one or more tags): from the declaration's PATH and from SYMBOLS in its statement,
  via the two data tables PATH_OBJECTS / SYMBOL_OBJECTS below (printed on the page).

  THE FREE-CONSTANT MARK (O114): a name whose `path::name` is a line of class `free` or `unread`
  in scripts/free_constants_baseline.tsv (read through check_free_constants.load_baseline,
  imported, not forked) carries a suffix after its name on the page. DISPLAY ONLY: the KIND and
  every count are unchanged. The matcher lives here; item 2 (methods_catalogue) uses this one.

  THE FREE-RIDER MARK (O114): the same, for a line of class `free` or `unread` in
  scripts/free_riders_baseline.tsv (read through check_free_riders.load_baseline, parse only): `free`, a choice
  of the statement's OWN constants proves it; `unread`, it has that shape and no reader has read it. A name can
  carry all three marks.

  THE PREMISE MARK (O88): a name whose `path::name` is a line of scripts/open_premises.tsv carries a
  suffix too: `open-premise` (a premise written out in the statement is an open problem) or
  `unproved-premise` (it is a theorem elsewhere, and no proof in this corpus supplies it). A READER's
  list, not this parser's: each line holds a hash of the statement that was read, and a statement that
  has moved since, or a line that names no declaration, stops the generation. DISPLAY ONLY, as above.

Pure Python 3 stdlib. Source-level parse only -- NO Lean elaboration -- so every limit of
that is printed on the page beside the counts.

Usage (from anywhere):
  python3 scripts/results_catalogue.py              write docs/CATALOGUE.md
  python3 scripts/results_catalogue.py --stdout     print the page instead
  python3 scripts/results_catalogue.py --check      exit 1 if docs/CATALOGUE.md is stale
  python3 scripts/results_catalogue.py --self-test  run the fixtures and the per-arm mutants
"""
from __future__ import annotations

import contextlib
import hashlib
import io
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_free_constants as fc  # noqa: E402  (O114: the free-constant baseline's reader, reused, not forked)
import check_free_riders as fr  # noqa: E402  (O114: the free-rider baseline's reader, reused, not forked)

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAGE = os.path.join("docs", "CATALOGUE.md")
COMMAND = "python3 scripts/results_catalogue.py"

# The word for a theorem in which this parser found no hypothesis. It was `unconditional`, which is false of a theorem that writes its
# premise out; `no-named-hypothesis` would be false of one that names a proposition where the parser does not look.
PLAIN = "no-hypothesis-found"
KINDS = [PLAIN, "conditional", "statement-only", "infrastructure", "unresolved"]
OBJECTS = ["zeros", "sieves", "characters", "entropy", "exponential sums", "other"]

# ---------------------------------------------------------------- the object map (DATA)
# A CHOICE, not a fact: printed verbatim in the page's LIMITS section.
# (path prefix or file-name substring) -> object tags. Prefix rules match the directory;
# the *substring* rules match the file's base name.
PATH_OBJECTS = [
    ("Salt/Entropy/", ["entropy"]),
    ("Salt/ExpSum/", ["exponential sums"]),
    ("Salt/Vk/", ["exponential sums", "zeros"]),
    ("Salt/Vmvt/", ["exponential sums"]),
    ("Salt/Weil/", ["exponential sums"]),
    ("Salt/Brun/", ["sieves"]),
    ("Salt/BrunLower/", ["sieves"]),
    ("Salt/Chen/", ["sieves"]),
    ("Salt/Maynard/", ["sieves"]),
    ("Salt/Parity/", ["sieves"]),
    ("Salt/LS/", ["sieves"]),
    ("Salt/BV/", ["sieves"]),
    ("Salt/SW/", ["sieves"]),
    ("Salt/Goldbach/", ["sieves"]),
    ("Salt/HardyLittlewood/", ["sieves"]),
    ("Salt/Twelve/", ["sieves"]),
    ("Salt/TwinBar/", ["sieves"]),
    ("Salt/Mertens/", ["sieves"]),
    ("Salt/HB/", ["characters"]),
    ("Salt/MR/", ["characters"]),
]
FILE_SUBSTRING_OBJECTS = [
    ("Zero", ["zeros"]), ("Zeta", ["zeros"]), ("ZFR", ["zeros"]), ("Littlewood", ["zeros"]),
    ("Sieve", ["sieves"]), ("Selberg", ["sieves"]),
    ("Char", ["characters"]), ("Dirichlet", ["characters"]), ("Liouville", ["characters"]),
    ("ExpSum", ["exponential sums"]), ("Weyl", ["exponential sums"]), ("VdC", ["exponential sums"]),
    ("Entropy", ["entropy"]),
]
# symbol (plain substring of the comment-stripped statement) -> object tags
SYMBOL_OBJECTS = [
    ("riemannZeta", ["zeros"]), ("LSeries", ["zeros"]), ("zeroFree", ["zeros"]),
    ("ZeroFree", ["zeros"]), ("zeroCount", ["zeros"]),
    ("DirichletCharacter", ["characters"]), ("MulChar", ["characters"]),
    ("legendreSym", ["characters"]), ("jacobiSym", ["characters"]),
    ("liouville", ["characters"]), ("moebius", ["characters"]), ("gaussSum", ["characters", "exponential sums"]),
    ("vonMangoldt", ["sieves"]), ("primeCounting", ["sieves"]), ("twinPrimeCounting", ["sieves"]),
    ("Sieve", ["sieves"]), ("sieve", ["sieves"]), ("Selberg", ["sieves"]),
    ("Complex.exp (2 * π * I", ["exponential sums"]), ("Complex.exp (2 * ↑π * I", ["exponential sums"]),
    ("Complex.exp (2 * Real.pi * Complex.I", ["exponential sums"]),
    ("AddChar", ["exponential sums"]), ("toCircle", ["exponential sums"]), ("fourier", ["exponential sums"]),
    ("expSum", ["exponential sums"]), ("ExpSum", ["exponential sums"]),
    ("entropy", ["entropy"]), ("Entropy", ["entropy"]), ("negMulLog", ["entropy"]), ("klFun", ["entropy"]),
]

DECL_KWS = ("theorem", "lemma", "def", "abbrev", "structure", "class", "instance", "inductive",
            "opaque", "irreducible_def")
MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe", "nonrec", "scoped", "local")
RELATIONS = ("=", "≠", "≤", "<", "≥", ">", "↔", "∣", "∈", "∉", "⊆", "⊂", "=O[", "=o[", "=ᶠ[", "≤ᶠ[", "~[")
MATHLIB_PROP_HEADS = {
    "Tendsto", "Filter.Tendsto", "Summable", "HasSum", "Continuous", "ContinuousOn", "ContinuousAt",
    "Differentiable", "DifferentiableAt", "DifferentiableOn", "HasDerivAt", "Integrable", "IntegrableOn",
    "IntervalIntegrable", "AnalyticAt", "Nat.Prime", "Prime", "Squarefree", "Asymptotics.IsBigO",
    "Asymptotics.IsLittleO", "IsBigO", "IsLittleO", "Monotone", "Antitone", "StrictMono", "MonotoneOn",
    "AntitoneOn", "MeasurableSet", "Measurable", "Set.Finite", "Set.Infinite", "Nonempty", "IsUnit", "Even",
    "Odd", "Nat.Coprime", "IsCoprime", "Irrational", "True", "False", "Filter.Eventually", "Filter.Frequently",
    "BddAbove", "BddBelow", "Disjoint", "Function.Injective", "Function.Surjective", "ContDiff", "ConvexOn",
    "ConcaveOn", "Fact", "Not", "Exists", "And", "Or", "Iff", "Eq", "Ne",
}

# ---------------------------------------------------------------- lexing helpers
IDENT_START = re.compile(r"[A-Za-z_À-ɏͰ-Ͽἀ-῿℀-⅏«]")
IDENT_RE = re.compile(r"(?:«[^»]*»|[A-Za-z_À-ɏͰ-Ͽἀ-῿℀-⅏]"
                      r"[A-Za-z0-9_'!?À-ɏͰ-Ͽἀ-῿₀-ₜᵢ-ᵪ℀-⅏]*)"
                      r"(?:\.(?:«[^»]*»|[A-Za-z_À-ɏͰ-Ͽἀ-῿℀-⅏]"
                      r"[A-Za-z0-9_'!?À-ɏͰ-Ͽἀ-῿₀-ₜᵢ-ᵪ℀-⅏]*))*")
KEYWORDS = {"theorem", "lemma", "def", "abbrev", "structure", "class", "instance", "inductive", "example",
            "namespace", "section", "end", "open", "variable", "import", "set_option", "noncomputable",
            "private", "protected", "attribute", "universe", "include", "omit", "mutual", "opaque", "axiom",
            "macro", "syntax", "elab", "notation", "infix", "infixl", "infixr", "prefix", "local", "scoped",
            "deriving", "export", "irreducible_def", "alias", "in", "where", "fun", "by", "at", "with",
            "public", "meta", "initialize"}
OPEN_BR = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}
CLOSE_BR = set(OPEN_BR.values())


def strip_comments(src: str) -> str:
    """Blank out `--` line comments and nested `/- -/` blocks (docstrings included), and the
    contents of string literals, preserving every newline so line numbers survive."""
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        if depth:
            if src.startswith("/-", i):
                depth += 1; out.append("  "); i += 2; continue
            if src.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if src.startswith("/-", i):
            depth = 1; out.append("  "); i += 2; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i)); i = j; continue
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            seg = src[i:j + 1]
            out.append('"' + re.sub(r"[^\n]", " ", seg[1:-1]) + '"' if len(seg) >= 2 else seg)
            i = j + 1; continue
        if c == "'" and (i == 0 or not re.match(r"[\w'!?\u0080-￿]", src[i - 1])):
            m = re.match(r"'(?:\\.|[^\\'\n])'", src[i:])
            if m:
                out.append(" " * len(m.group(0))); i += len(m.group(0)); continue
        out.append(c); i += 1
    return "".join(out)


def split_top(s: str, sep: str) -> list[str]:
    """Split s at depth-0 occurrences of sep."""
    parts, depth, cur, i = [], 0, [], 0
    while i < len(s):
        ch = s[i]
        if ch in OPEN_BR:
            depth += 1
        elif ch in CLOSE_BR:
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            parts.append("".join(cur)); cur = []; i += len(sep); continue
        cur.append(ch); i += 1
    parts.append("".join(cur))
    return parts


def find_top(s: str, pred) -> int:
    """First depth-0 index i where pred(s, i) holds, else -1."""
    depth = 0
    for i, ch in enumerate(s):
        if ch in OPEN_BR:
            depth += 1; continue
        if ch in CLOSE_BR:
            depth -= 1; continue
        if depth == 0 and pred(s, i):
            return i
    return -1


def top_colon(s: str) -> int:
    return find_top(s, lambda t, i: t[i] == ":" and not t.startswith(":=", i)
                    and (i == 0 or t[i - 1] not in ":"))


def strip_parens(s: str) -> str:
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        for i, ch in enumerate(s):
            if ch in OPEN_BR: depth += 1
            elif ch in CLOSE_BR: depth -= 1
            if depth == 0 and i < len(s) - 1:
                return s
        s = s[1:-1].strip()
    return s


# ---------------------------------------------------------------- statement parsing
def parse_binders(s: str):
    """Parse a leading run of bracketed binders. Returns (binders, rest) where each binder is
    (bracket, names, type)."""
    binders, i, s = [], 0, s
    while True:
        while i < len(s) and s[i].isspace():
            i += 1
        if i >= len(s) or s[i] not in OPEN_BR or s[i] == "⟨":
            return binders, s[i:]
        op, cl, depth, j = s[i], OPEN_BR[s[i]], 0, i
        while j < len(s):
            if s[j] in OPEN_BR: depth += 1
            elif s[j] in CLOSE_BR:
                depth -= 1
                if depth == 0: break
            j += 1
        inner = s[i + 1:j]
        k = top_colon(inner)
        if k >= 0:
            names = inner[:k].split()
            typ = inner[k + 1:]
            d = find_top(typ, lambda t, x: t.startswith(":=", x))
            if d >= 0: typ = typ[:d]
        else:
            names, typ = ([], inner) if op == "[" else (inner.split(), "")
        binders.append((op, names, typ.strip()))
        i = j + 1


def arrow_parts(t: str) -> list[str]:
    """Walk leading ∀-binders and → premises: return [premise..., conclusion]. An arrow below a quantifier stays in its
    scope: `A ↔ ∀ m, B m → C m` is one part. `→` binds tighter than `↔`: `A → B ↔ C` is `(A → B) ↔ C`, one part too."""
    t = strip_parens(t)
    if t.startswith("∀") and not t.startswith("∀ᶠ"):
        c = find_top(t, lambda s, i: s[i] == ",")
        if c > 0:
            bnd = t[1:c]
            prem = []
            bs, _ = parse_binders(bnd.strip())
            for op, names, typ in bs:
                if typ: prem.append(typ)
            return prem + arrow_parts(t[c + 1:])
    if len(split_scoped(t, "↔")) > 1: return [t]
    parts = split_scoped(t, "→")
    if len(parts) > 1:
        return parts[:-1] + arrow_parts(parts[-1])
    return [t]


def heads(t: str) -> list[str]:
    """Head symbol(s) of a type, walking through ∀/→ to the conclusion and through ∧. An `∃` that opens the
    type or a conjunct is the head of all in its scope: `∃ c, 0 < c ∧ P c` has the head `Exists`, not `<` and P. One
    that stands further in is not looked for: `P a ∨ ∃ c, c < 3` and `¬ ∃ c, c < 3` have the head `<`."""
    concl = strip_parens(arrow_parts(t)[-1])
    if concl.startswith("∃"): return ["Exists"]
    conj = split_scoped(concl, "∧")
    if len(conj) > 1:
        out = []
        for c in conj: out += heads(c)
        return out
    for rel in RELATIONS + ("∨", "¬"):
        if rel == "¬":
            if concl.startswith(rel): return ["Not"]
        elif find_top(concl, lambda s, i, r=rel: s.startswith(r, i)) >= 0:
            return [rel]
    s = concl.lstrip("@").strip()
    m = IDENT_RE.match(s)
    return [m.group(0)] if m else []


QUANTIFIER_RE = re.compile(r"∀ᶠ|∃ᶠ|∀ᵐ|∃!|∀|∃")


def split_scoped(s: str, sep: str) -> list[str]:
    """Split s at the depth-0 `sep`s that stand BEFORE its first depth-0 quantifier or `fun`: such a binder's scope runs
    to the end, so `A → ∀ g : ℕ → ℕ, P g → Q` has two parts at `→`, and `∃ x, A x → B x` has one."""
    q = find_top(s, lambda t, i: t.startswith(("∀", "∃", "λ"), i) or (t.startswith("fun ", i) and not re.match(r"[\w'.]", t[i - 1:i] or " ")))
    if q < 0: q = len(s)
    parts = split_top(s[:q], sep)
    parts[-1] += s[q:]
    return [p.strip() for p in parts]


def quantified(t: str):
    """(quantifier, binder text, body) of a type that starts with a quantifier, else None."""
    m = QUANTIFIER_RE.match(t)
    c = find_top(t, lambda s, i: s[i] == ",") if m else -1
    return (m.group(0), t[m.end():c].strip(), t[c + 1:].strip()) if c > 0 else None


def hyp_heads(t: str, neg: bool = False) -> list:
    """What a hypothesis of type `t` SAYS: its head symbols with their polarity, `(h, neg)`. Walked: the body of any
    quantifier (`∀`, `∃`, `∀ᶠ`), the last part of an arrow, every side of `∧`, and `¬`, which flips the polarity, as
    `P → False` does. NOT walked: a premise of the hypothesis (`P → Q` says Q, and assumes nothing about P), `↔`, `∨`."""
    t = strip_parens(t)
    q = quantified(t)
    if q: return hyp_heads(q[2], neg)
    if len(split_scoped(t, "↔")) > 1: return []
    parts = split_scoped(t, "→")
    if len(parts) > 1:
        if strip_parens(parts[-1]) == "False": return hyp_heads(parts[-2], not neg)
        return hyp_heads(parts[-1], neg)
    if len(split_scoped(t, "∨")) > 1: return []
    conj = split_scoped(t, "∧")
    if len(conj) > 1: return [h for c in conj for h in hyp_heads(c, neg)]
    m = re.match(r"¬|Not\b", t)
    if m: return hyp_heads(t[m.end():], not neg)
    return [(h, neg) for h in heads(t)]


def assumed(t: str) -> list[str]:
    """The premises that a CONCLUSION of type `t` assumes, at every depth: the typed binders of a `∀` and the parts before
    an arrow, under `∃`, `∀ᶠ` and `∧` too. A clause that ends in `P → False` proves `¬ P`: that P is refuted, not assumed.
    NOT walked: `↔`, `∨`, and a statement under `¬`."""
    t = strip_parens(t)
    q = quantified(t)
    if q:
        bs, rest = parse_binders(q[1])
        k = top_colon(rest)                            # `∀ h : P, …`, a binder with no brackets
        types = [typ for _, _, typ in bs if typ] + ([rest[k + 1:].strip()] if k >= 0 else [])
        return (types if q[0] == "∀" else []) + assumed(q[2])
    if len(split_scoped(t, "↔")) > 1: return []
    parts = split_scoped(t, "→")
    if len(parts) > 1:
        return parts[:-2] if strip_parens(parts[-1]) == "False" else parts[:-1] + assumed(parts[-1])
    if len(split_scoped(t, "∨")) > 1: return []
    conj = split_scoped(t, "∧")
    return [p for c in conj for p in assumed(c)] if len(conj) > 1 else []


class Scope:
    def __init__(self, kind, name, parts):
        self.kind, self.name, self.parts = kind, name, parts
        self.opens: list[str] = []
        self.vars: list = []
        self.includes: set[str] = set()


class Decl:
    def __init__(self, **kw): self.__dict__.update(kw)


def ns_of(stack):
    return [p for sc in stack for p in sc.parts]


LOCAL_DEF_RE = re.compile(r"(?<![\w'.])(?:let|have)I?(?![\w'.])")


def statement_end(text: str, start: int) -> int:
    """Index where the declaration's statement ends: depth-0 `:=` (not the one of a `let`, `letI`, `have` or `haveI` in it),
    ` where`, a match arm or a constructor (`| ` at the start of a line), or the next column-0 command line.
    `|` with no space after it opens an absolute value (mathlib's `|a|` allows none there), so it ends nothing.
    LIMIT: an arm written tight, `|0 => …`, is read on as statement; an arm INSIDE a statement (of a `match`, or of a local
    definition by cases, with no brackets round it) ends it. No declaration under Salt/ had either on 2026-12-22."""
    depth, i, n, bound = 0, start, len(text), 0            # bound: those whose `:=` is still to come
    while i < n:
        ch = text[i]
        if ch in OPEN_BR: depth += 1
        elif ch in CLOSE_BR: depth -= 1
        elif depth <= 0:
            if text.startswith(":=", i):
                if not bound: return i
                bound -= 1
            if LOCAL_DEF_RE.match(text, i): bound += 1
            if text.startswith("where", i) and not re.match(r"[\w']", text[i - 1]) \
                    and not re.match(r"[\w']", text[i + 5:i + 6] or " "): return i
            if ch == "|" and text[i + 1:i + 2].isspace() and text[text.rfind("\n", 0, i) + 1:i].strip() == "": return i
            if ch == "\n" and i + 1 < n and text[i + 1] not in " \t\n" and i > start + 1:
                nxt = IDENT_RE.match(text, i + 1)
                if (nxt and nxt.group(0) in KEYWORDS) or text[i + 1] in "@#":
                    return i
        i += 1
    return n


def body_after(text: str, stop: int, limit: int = 400) -> str:
    """The first stretch of the proof/body after `:=` (for the rfl heuristic)."""
    if not text.startswith(":=", stop): return ""
    b = text[stop + 2:stop + 2 + limit]
    m = re.search(r"\n(?=\S)", b)
    return (b[:m.start()] if m else b).strip()


DECL_RE = re.compile(r"^[ \t]*((?:@\[[^\]\n]*\]\s*)*)((?:(?:%s)\s+)*)(%s)\b" %
                     ("|".join(MODIFIERS), "|".join(DECL_KWS)), re.M)


def index_file(path: str, raw: str, decls: dict, opens_by_file: dict):
    text = strip_comments(raw)
    stack: list[Scope] = [Scope("file", "", [])]
    line_starts = [0] + [m.end() for m in re.finditer("\n", text)]
    # command-level scope tracking, line by line, with declarations spliced in
    decl_iter = {m.start(3): m for m in DECL_RE.finditer(text)}
    lines = text.split("\n")
    pos = 0
    for lineno, line in enumerate(lines, 1):
        st = line.strip()
        if line[:1] not in (" ", "\t"):
            m = re.match(r"(?:noncomputable\s+|public\s+|@\[[^\]]*\]\s*)*section\b\s*(\S*)", st)
            if st.startswith("namespace "):
                name = st.split()[1]
                stack.append(Scope("namespace", name, name.split(".")))
            elif m:
                stack.append(Scope("section", m.group(1), []))
            elif st == "mutual":
                stack.append(Scope("mutual", "", []))
            elif re.match(r"end\b", st) and len(stack) > 1:
                stack.pop()
            elif re.match(r"open\b", st) and not re.search(r"\bin\s*$", st):
                toks = st[4:].split()
                for t in toks:
                    if t == "scoped": continue
                    if t.startswith("(") or t in ("hiding", "renaming", "in"): break
                    if IDENT_RE.fullmatch(t): stack[-1].opens.append(t)
            elif re.match(r"variable\b", st):
                seg = text[pos + line.find("variable") + len("variable"):]
                e = statement_end(seg, 0)
                bs, _ = parse_binders(seg[:e])
                stack[-1].vars.extend(bs)
            elif re.match(r"include\b", st):
                stack[-1].includes.update(st.split()[1:])
        # declarations starting on this line
        for off in range(len(line)):
            m = decl_iter.get(pos + off)
            if m is None: continue
            kw = m.group(3)
            after = text[m.end(3):]
            mname = re.match(r"\s+(\([^)]*\)\s*)?(" + IDENT_RE.pattern + ")", after)
            if not mname or (kw == "instance" and mname.group(2) in (":",)):
                continue
            short = mname.group(2)
            if short in KEYWORDS: continue
            head_start = m.end(3) + mname.end(0)
            head_start += len(re.match(r"\.\{[^}]*\}", text[head_start:]).group(0)) \
                if re.match(r"\.\{[^}]*\}", text[head_start:]) else 0
            stop = statement_end(text, head_start)
            stmt = text[head_start:stop]
            ns = ns_of(stack)
            full = short[len("_root_."):] if short.startswith("_root_.") else ".".join(ns + [short])
            opens = [o for sc in stack for o in sc.opens]
            vars_ = [b for sc in stack for b in sc.vars]
            incl = set().union(*[sc.includes for sc in stack])
            d = Decl(name=full, short=short, kw=kw, path=path, line=lineno, stmt=stmt,
                     body=body_after(text, stop), ns=ns, opens=opens, vars=vars_, includes=incl,
                     attrs=m.group(1) or "", text_tail=text[stop:stop + 4000])
            decls.setdefault(full, d)
        pos += len(line) + 1
    opens_by_file[path] = None


# ---------------------------------------------------------------- classification
def resolve(ident: str, ns: list[str], opens: list[str], universe) -> str | None:
    ident = ident.lstrip("@")
    if ident.startswith("_root_."): ident = ident[7:]
    cands = []
    for k in range(len(ns), -1, -1):
        cands.append(".".join(ns[:k] + [ident]))
    for o in opens:
        for k in range(len(ns), -1, -1):
            cands.append(".".join(ns[:k] + [o, ident]))
    for c in cands:
        if c in universe: return c
    return None


def split_decl(d):
    """(binders, conclusion-type or None)."""
    bs, rest = parse_binders(d.stmt)
    rest = rest.strip()
    if rest.startswith(":"):
        return bs, rest[1:].strip()
    k = top_colon(rest)
    return bs, (rest[k + 1:].strip() if k >= 0 else None)


def structure_fields(d) -> list[str]:
    t = d.text_tail
    if not t.startswith("where"): return []
    lines = t[5:].split("\n")
    fields, cur, ind = [], None, None
    for ln in lines[1:] if lines and not lines[0].strip() else lines:
        if ln.strip() == "":
            continue
        if ln[:1] not in (" ", "\t"): break
        li = len(ln) - len(ln.lstrip())
        if ind is None: ind = li
        if li == ind and re.match(r"\s*[\w'.«»]+\s*(\(|\{|\[|⦃|:[^=])", ln) and "::" not in ln:
            if cur is not None: fields.append(cur)
            cur = ln
        elif li == ind and "::" in ln:
            continue
        elif cur is not None:
            cur += " " + ln
    if cur is not None: fields.append(cur)
    out = []
    for f in fields:
        bs, rest = parse_binders(f.strip().split(None, 1)[1] if len(f.split()) > 1 else "")
        rest = rest.strip()
        if rest.startswith(":"):
            typ = rest[1:]
            e = find_top(typ, lambda s, i: s.startswith(":=", i))
            out.append(typ[:e] if e >= 0 else typ)
    return out


def prop_shaped(typ: str, ns, opens, propdefs) -> bool:
    for h in heads(typ):
        if h in RELATIONS or h in ("∨", "Not", "Exists") or h in MATHLIB_PROP_HEADS:
            return True
        if resolve(h, ns, opens, propdefs): return True
    return False


# A `∀` body whose final codomain is headed by one of these is a TYPE (a family of data), not a Prop.
TYPE_FORMERS = ("Finset", "Set", "Multiset", "List", "Fin", "ZMod", "Option", "Matrix", "Polynomial", "Type",
                "Sort", "ℕ", "ℤ", "ℚ", "ℝ", "ℂ", "Bool", "ENNReal", "NNReal", "ℝ≥0", "ℝ≥0∞")


def type_codomain(body: str) -> bool:
    """`∀ (H : ℕ), Finset (ZMod H)` is a type; `∀ q, P q` is not (an `∃` body is always a Prop)."""
    b = " ".join(body.split())
    if not b.startswith("∀"): return False
    final = strip_parens(arrow_parts(b)[-1])
    head = final.split()[0].strip("(") if final else ""
    return head in TYPE_FORMERS


def build_propdefs(decls: dict) -> set[str]:
    """Every corpus-declared Prop-valued name (whole tree, not only the audited ones)."""
    props: set[str] = set()
    for _ in range(3):  # fixpoint for structures of Props / defs of Prop-defs
        for name, d in decls.items():
            if name in props or d.kw in ("theorem", "lemma", "instance"): continue
            bs, concl = split_decl(d)
            if concl is not None:
                final = strip_parens(arrow_parts(concl)[-1])
                if final == "Prop" or re.fullmatch(r"Prop\s*", final):
                    props.add(name); continue
            if d.kw in ("structure", "class") and concl is None:
                fs = structure_fields(d)
                if fs and all(prop_shaped(f, d.ns, d.opens, props) for f in fs):
                    props.add(name); continue
            if d.kw in ("def", "abbrev") and concl is None:
                b = d.body
                if (b.startswith(("∀", "∃")) and not type_codomain(b)) or (b and prop_shaped(b.split("\n")[0], d.ns, d.opens, props)
                                                  and not b.startswith(("fun", "λ", "by", "⟨", "{"))):
                    props.add(name)
    return props


RFL_RE = re.compile(r"^(rfl|Iff\.rfl|Eq\.refl\b.*|by\s+(rfl|unfold\b.*|delta\b.*|exact\s+rfl|exact\s+Iff\.rfl))\s*$",
                    re.S)


# Open conjectures that mathlib states and this corpus takes as a binder: named hypotheses too (data). Mathlib states no GRH.
OPEN_CONSTS = ("RiemannHypothesis",)


def named_prop(ident: str, d, propdefs):
    """The corpus proposition, or the open conjecture of mathlib, that `ident` names in the scope of `d`, else None."""
    last = ident.rsplit(".", 1)[-1]
    return resolve(ident, d.ns, d.opens, propdefs) or (last if last in OPEN_CONSTS else None)


BINDER_RE = re.compile(r"(?:∀ᶠ|∃ᶠ|∀ᵐ|∃!|∀|∃|\bfun\b|λ|\blet\b|[∑∏⋃⋂⨆⨅∫Σ])\s*([^,=↦]*)")
SET_RE = re.compile(r"\{\s*([\w']+)\s*(?:[:∈<≤][^|{}/]*)?(?:\||//)")      # `{x | …}`, `{x : T | …}`, `{x : T // …}`


def shadowed(decls, propdefs) -> list:
    """(declaration, bound name) for each name that a statement or a section variable binds and that, where it stands, is
    also the name of a proposition: this parser reads such a name as the proposition. A name is found where it is BOUND."""
    short = {p.rsplit(".", 1)[-1] for p in propdefs} | set(OPEN_CONSTS)
    out = []
    for name in sorted(decls):
        d = decls[name]
        bound = [x for _, ns, _ in parse_binders(d.stmt)[0] for x in ns] + [x for b in d.vars for x in b[1]]
        for m in BINDER_RE.finditer(d.stmt):
            bs, rest = parse_binders(m.group(1))
            bound += [x for _, ns, _ in bs for x in ns] + re.split(r"[:∈≤≥<>]|\bin\b", rest)[0].split()
        bound += SET_RE.findall(d.stmt)
        out += [(name, x) for x in dict.fromkeys(bound) if x in short and named_prop(x, d, propdefs)]
    return out


def shadow_line(shadows) -> str:
    """The LIMITS sentence of both pages about such names, with what stands in the corpus now."""
    return ("- **A bound name is not told from a proposition of the same name.** `∃ P : ℕ → Prop, P 3` would read as a statement "
            "about a corpus proposition called `P`. Looked at: the binders of the statement and of the section variables it stands under, "
            "quantifiers, `fun`, `let`, sums, products, unions and integrals, and `{x | …}`. Declarations that bind such a name now: %s."
            % (", ".join("`%s` (`%s`)" % s for s in shadows) or "none"))


def premise_types(d) -> list[str]:
    """The binder walk: the types of the explicit and instance binders, of the section variables that the statement uses,
    and of the premises that the conclusion assumes."""
    bs, concl = split_decl(d)
    toks = set(IDENT_RE.findall(d.stmt)) | d.includes
    used = [b for b in d.vars if b[0] in ("(", "[") and any(n in toks for n in b[1])]
    return [typ for op, _, typ in used + bs if op in ("(", "[") and typ] + (assumed(concl) if concl is not None else [])


def named_elsewhere(d, propdefs) -> list[str]:
    """Every proposition that a premise of `d` names, wherever it stands in it."""
    out = []
    for t in premise_types(d):
        for x in IDENT_RE.findall(t):
            r = named_prop(x, d, propdefs)
            if r and r not in out: out.append(r)
    return out


def classify(d, propdefs):
    """Returns (kind, hypothesis-name list, statement text used)."""
    bs, concl = split_decl(d)
    if d.kw in ("def", "abbrev", "structure", "class", "inductive", "opaque", "irreducible_def"):
        if d.name in propdefs: return "statement-only", []
        if d.kw in ("def", "abbrev", "opaque", "irreducible_def") and concl is not None \
                and prop_shaped(concl, d.ns, d.opens, propdefs) \
                and strip_parens(arrow_parts(concl)[-1]) != "Prop":
            pass  # a def whose TYPE is a proposition proves something: treated as a theorem
        else:
            return "infrastructure", []
    if d.kw == "instance" and not (concl and prop_shaped(concl, d.ns, d.opens, propdefs)):
        return "infrastructure", []
    if concl is not None and d.kw in ("theorem", "lemma"):
        final = strip_parens(arrow_parts(concl)[-1])
        if (find_top(final, lambda s, i: s.startswith("↔", i)) >= 0
                or find_top(final, lambda s, i: s[i] == "=" and s[i - 1:i] not in ("≠", "≤", "≥", ":", "=")
                            and s[i + 1:i + 2] not in ("O", "o", "ᶠ", "=")) >= 0) \
                and RFL_RE.match(d.body or ""):
            return "infrastructure", []
    hyps = []
    for t in premise_types(d):
        for h, neg in hyp_heads(t):
            r = named_prop(h, d, propdefs)
            if r:
                r = ("¬" + r) if neg else r
                if r not in hyps: hyps.append(r)
    return ("conditional" if hyps else PLAIN), hyps


def objects_for(path: str, stmt: str) -> list[str]:
    tags = set()
    for pre, ts in PATH_OBJECTS:
        if path.startswith(pre): tags.update(ts)
    base = os.path.basename(path)
    for sub, ts in FILE_SUBSTRING_OBJECTS:
        if sub in base: tags.update(ts)
    for sym, ts in SYMBOL_OBJECTS:
        if sym in stmt: tags.update(ts)
    return [o for o in OBJECTS if o in tags] or ["other"]


# ---------------------------------------------------------------- the ledgers
AUDIT_RE = re.compile(r"#audit_axioms\b|#print\s+axioms\b")


def parse_ledger(raw: str):
    """Audited names, with the ledger's namespace/open context at each command.
    Returns list of (name, line, ns, opens)."""
    text = strip_comments(raw)
    out = []
    stack = [Scope("file", "", [])]
    lines = text.split("\n")
    offsets = [0]
    for ln in lines: offsets.append(offsets[-1] + len(ln) + 1)
    events = []
    for i, ln in enumerate(lines):
        st = ln.strip()
        if ln[:1] in (" ", "\t"): continue
        if st.startswith("namespace "): events.append((offsets[i], "ns", st.split()[1]))
        elif re.match(r"(?:noncomputable\s+)?section\b", st): events.append((offsets[i], "sec", ""))
        elif re.match(r"end\b", st): events.append((offsets[i], "end", ""))
        elif re.match(r"open\b", st) and not re.search(r"\bin\s*$", st):
            events.append((offsets[i], "open", st[4:]))
    for m in AUDIT_RE.finditer(text):
        events.append((m.start(), "audit", m))
    events.sort(key=lambda e: e[0])
    for pos, kind, arg in events:
        if kind == "ns": stack.append(Scope("namespace", arg, arg.split(".")))
        elif kind == "sec": stack.append(Scope("section", "", []))
        elif kind == "end" and len(stack) > 1: stack.pop()
        elif kind == "open":
            for t in arg.split():
                if t == "scoped": continue
                if t.startswith("(") or t in ("hiding", "renaming"): break
                stack[-1].opens.append(t)
        elif kind == "audit":
            j = arg.end()
            while True:
                mm = re.compile(r"\s*(" + IDENT_RE.pattern + r")").match(text, j)
                if not mm or mm.group(1) in KEYWORDS: break
                # a token at column 0 that is not indented continuation is still part of ident+
                out.append((mm.group(1), text.count("\n", 0, mm.start(1)) + 1, ns_of(stack),
                            [o for sc in stack for o in sc.opens]))
                j = mm.end()
    return out


# ---------------------------------------------------------------- the build
class Unread(RuntimeError):
    """Git failed, or listed no Lean file: nothing was read, and a page made of it would be a nearly empty one."""


# what makes git read another repository than REPO, whatever `-C` says; git hands these to every hook. (GIT_CONFIG_* stays.)
ELSEWHERE = ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR", "GIT_OBJECT_DIRECTORY", "GIT_PREFIX")


def git(*args, ok=(0,)):
    """Git's output, or Unread when its exit code is not in `ok` (`git grep` answers 1 for "no line")."""
    # core.abbrev=8: `%h` has one length in every clone; git's own choice grows with the object count
    r = subprocess.run(["git", "-c", "core.abbrev=8", "-C", REPO] + list(args), capture_output=True, text=True,
                       env={k: v for k, v in os.environ.items() if k not in ELSEWHERE})
    if r.returncode not in ok: raise Unread("git %s: rc %d: %s" % (args[0], r.returncode, r.stderr.strip()[:200]))
    return r.stdout.strip()


# ---------------------------------------------------------------- FREE-CONSTANT MARK (DATA -- A CHOICE, O114)
# baseline class -> the suffix a marked name carries. The baseline's other classes (positivity, probe, ordinary)
# are not marked: by their reader's class those statements say more than "a witness exists".
FREE_MARKS = {"free": "free-constant", "unread": "free-constant-unread"}
FREE_SEP = "·"
# the sibling baseline's (scripts/free_riders_baseline.tsv); its class `ordinary` is not marked: a reader noted why the
# constant alone does not satisfy the statement
RIDER_MARKS = {"free": "free-rider", "unread": "free-rider-unread"}


class AmbiguousBaselineKey(Exception):
    """A baseline key of a marked class names more than one indexed declaration. `source`: that baseline's path."""
    def __init__(self, text, source):
        super().__init__(text)
        self.source = source


def free_marks(decls, rows, marks=FREE_MARKS, source=fc.BASELINE):
    """(full name -> baseline class, baseline keys of a marked class that match no indexed declaration).
    `rows` is check_free_constants.load_baseline's dict, or check_free_riders' with `marks` RIDER_MARKS. A key is `<path>::<name as written>`: a declaration
    matches by its path AND that name, never by the name alone. A marked key that names MORE than one
    declaration (one short name in two namespaces of one file) raises AmbiguousBaselineKey: the key cannot say
    which of them the reader classed, and marking both would mark a statement nobody read."""
    by_key = defaultdict(list)
    for n, d in decls.items(): by_key["%s::%s" % (d.path, d.short)].append(n)
    marked, unmatched, twice = {}, [], []
    for key in sorted(rows):
        cls = rows[key][1]
        if cls not in marks: continue
        if key not in by_key: unmatched.append(key)
        elif len(by_key[key]) > 1: twice.append("%s is %s" % (key, " and ".join(sorted(by_key[key]))))
        for n in by_key.get(key, ()): marked[n] = cls
    if twice: raise AmbiguousBaselineKey("; ".join(twice), source)
    return marked, unmatched


def parse_riders(root):
    """check_free_riders.load_baseline without its `# kernel:` lookup, which is that gate's own check."""
    return fr.load_baseline(root, kernels=False)


def baseline_rows(text: str, source=fc.BASELINE, load=fc.load_baseline):
    """A baseline's own reader on a baseline given as TEXT (a fixture's): (rows, bad lines)."""
    scratch = tempfile.mkdtemp(prefix="catalogue-baseline-")
    try:
        p = os.path.join(scratch, source)
        os.makedirs(os.path.dirname(p))
        with open(p, "w", encoding="utf-8") as fh: fh.write(text)
        return load(scratch)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def load_marked_baseline(who: str, source: str, load):
    """A baseline of the repository. A file that is missing or does not parse stops the generation:
    a page marked from half a baseline would read as a page with fewer marks."""
    rows, bad = load(REPO)
    if bad:
        print("%s: %s line %d: %s — the page is not generated from a baseline that does not parse"
              % (who, source, bad[0][0], bad[0][1]), file=sys.stderr)
        sys.exit(2)
    return rows


# ---------------------------------------------------------------- PREMISE MARK (DATA -- a reader's, O88)
PREMISES = "scripts/open_premises.tsv"
# class -> the suffix a marked name carries
PREMISE_MARKS = {"open": "open-premise", "unproved": "unproved-premise"}
CLOSER = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}


class StalePremiseLine(Exception):
    """A line of the premise list that no longer names the one statement its reader read."""


def statement_hash(d) -> str:
    """12 hex digits of sha256 over the statement as this parser reads it, white space folded, after the section
    variables it uses (a moved `variable` moves the statement): those it names, through a dot too (`χ.LFunction`), and
    those that the type of a used one names, to the end of the chain. An instance counts as used, with a name or without
    one, when its type names a used variable: Lean takes it into the theorem then."""
    def names(text): return {x for t in IDENT_RE.findall(text) for x in (t, t.split(".")[0])}
    toks, used, more = names(d.stmt) | d.includes, [], True
    while more:
        now = [b for b in d.vars if any(n in toks for n in b[1]) or b[0] == "[" and toks & names(" ".join(IDENT_RE.findall(b[2])[1:]))]
        more, used = len(now) > len(used), now
        for b in used: toks |= names(b[2])
    text = " ".join([b[0] + (" ".join(b[1]) + " : " if b[1] else "") + b[2] + CLOSER.get(b[0], b[0]) for b in used] + [d.stmt])
    return hashlib.sha256(" ".join(text.split()).encode("utf-8")).hexdigest()[:12]


def premise_rows(text: str):
    """(key -> (class, statement hash, reason), [(line, what is wrong)]) of a premise list given as text."""
    rows, bad = {}, []
    for i, ln in enumerate(text.split("\n"), 1):
        if not ln.strip() or ln.startswith("#"): continue
        f = ln.split("\t")
        if len(f) != 4 or not all(x.strip() for x in f): bad.append((i, "want 4 columns: path::name, class, statement hash, premise"))
        elif f[1] not in PREMISE_MARKS: bad.append((i, "unknown class `%s`" % f[1]))
        elif f[0] in rows: bad.append((i, "`%s` is listed twice" % f[0]))
        else: rows[f[0]] = (f[1], f[2], f[3].strip())
    return rows, bad


def premise_marks(decls, rows):
    """full name -> (class, reason). A key that names no declaration, or more than one, or whose statement is not the
    one that was read, raises StalePremiseLine with every such line: a mark on a statement nobody read is worse than none."""
    by_key = defaultdict(list)
    for n, d in decls.items(): by_key["%s::%s" % (d.path, d.short)].append(n)
    marked, stale = {}, []
    for key in sorted(rows):
        cls, h, why = rows[key]; ns = sorted(by_key.get(key, ()))
        if len(ns) != 1: stale.append("%s names %s" % (key, " and ".join(ns) or "no declaration")); continue
        now = statement_hash(decls[ns[0]])
        if now != h: stale.append("%s: the statement moved (read at %s, now %s)" % (key, h, now)); continue
        marked[ns[0]] = (cls, why)
    if stale: raise StalePremiseLine("; ".join(stale))
    return marked


def load_premises(who: str = "results_catalogue"):
    """The repository's premise list. Missing, or not parsing, it stops the generation."""
    try:
        with open(os.path.join(REPO, PREMISES), encoding="utf-8") as fh: rows, bad = premise_rows(fh.read())
    except OSError as e:
        rows, bad = {}, [(0, "cannot be read: %s" % e)]
    if bad:
        print("%s: %s line %d: %s — the page is not generated from a list that does not parse"
              % (who, PREMISES, bad[0][0], bad[0][1]), file=sys.stderr)
        sys.exit(2)
    return rows


def load_free_baseline(who: str = "results_catalogue"):
    return load_marked_baseline(who, fc.BASELINE, fc.load_baseline)


def load_rider_baseline(who: str = "results_catalogue"):
    return load_marked_baseline(who, fr.BASELINE, parse_riders)


def build(files: dict[str, str], ledgers: list[str], baseline=None, premises=None, riders=None):
    """`baseline`, `riders`: the rows of the free-constant and the free-rider baseline; `premises`: premise_rows' (None: nothing
    is marked)."""
    decls: dict = {}
    for p in sorted(files):
        index_file(p, files[p], decls, {})
    propdefs = build_propdefs(decls)
    free, free_unmatched = free_marks(decls, baseline or {})
    prem = premise_marks(decls, premises or {})
    rider, rider_unmatched = free_marks(decls, riders or {}, RIDER_MARKS, fr.BASELINE)
    audited = {}  # name -> (first ledger, line) ; plus ledgers list
    raw_count, per_ledger = 0, {}
    unresolved_ctx = {}
    for lp in ledgers:
        entries = parse_ledger(files[lp])
        per_ledger[lp] = len(entries)
        raw_count += len(entries)
        for ident, ln, ns, opens in entries:
            full = resolve(ident, ns, opens, decls)
            key = full or ident
            if key not in audited:
                audited[key] = {"ledgers": [], "resolved": full is not None}
            if lp not in audited[key]["ledgers"]:
                audited[key]["ledgers"].append(lp)
            if full is None: unresolved_ctx[key] = (lp, ln)
    rows = []
    for name in sorted(audited):
        a = audited[name]
        if not a["resolved"]:
            lp, ln = unresolved_ctx[name]
            rows.append(dict(name=name, kind="unresolved", free=None, premise=None, rider=None, path=lp, line=ln, hyps=[], elsewhere=[],
                             objects=objects_for(lp, "")))
            continue
        d = decls[name]
        kind, hyps = classify(d, propdefs)
        rows.append(dict(name=name, kind=kind, free=free.get(name), premise=prem.get(name), rider=rider.get(name), path=d.path, line=d.line, hyps=hyps,
                         elsewhere=named_elsewhere(d, propdefs) if kind == PLAIN else [],
                         objects=objects_for(d.path, d.stmt)))
    receipt = dict(ledgers=len(ledgers), with_commands=sum(1 for v in per_ledger.values() if v),
                   parsed=raw_count, distinct=len(audited),
                   resolved=sum(1 for r in rows if r["kind"] != "unresolved"),
                   unresolved=sum(1 for r in rows if r["kind"] == "unresolved"),
                   dup=sum(1 for a in audited.values() if len(a["ledgers"]) > 1),
                   repeats=raw_count - len(audited),
                   decls=len(decls), propdefs=len(propdefs),
                   free_lines=sum(1 for r in (baseline or {}).values() if r[1] in FREE_MARKS),
                   free_matched=len(free), free_unmatched=len(free_unmatched),
                   free_audited=sum(1 for r in rows if r["free"]),
                   premise_lines=len(premises or {}), premise_audited=sum(1 for r in rows if r["premise"]),
                   shadows=shadowed(decls, propdefs),
                   rider_lines=sum(1 for r in (riders or {}).values() if r[1] in RIDER_MARKS),
                   rider_matched=len(rider), rider_unmatched=len(rider_unmatched),
                   rider_audited=sum(1 for r in rows if r["rider"]))
    return rows, receipt


def free_suffix(x) -> str:
    """The suffixes a marked row's name carries on the page (empty for an unmarked row)."""
    return "".join(" %s%s" % (FREE_SEP, marks[x[k]]) for k, marks in (("free", FREE_MARKS), ("rider", RIDER_MARKS))
                   if x.get(k))


def by_kind(marked) -> str:
    """`no-hypothesis-found 3, conditional 1` for a list of rows, or `none`."""
    return ", ".join("%s %d" % (k, sum(1 for x in marked if x["kind"] == k)) for k in KINDS
                     if any(x["kind"] == k for x in marked)) or "none"


def premise_suffix(x) -> str:
    """The suffix of a row whose written-out premise a reader classed (empty for any other row)."""
    return " %s%s" % (FREE_SEP, PREMISE_MARKS[x["premise"][0]]) if x.get("premise") else ""


def md_escape(s: str) -> str:
    return s.replace("|", "\\|")


def render(rows, receipt, base_sha: str, digest: str) -> str:
    L = []
    L.append("# THE RESULTS CATALOGUE — by machine (O13 item 1)")
    L.append("")
    L.append("> **GENERATED — do not edit by hand.** Regenerate: `%s` · staleness gate: `%s --check`." % (COMMAND, COMMAND))
    L.append("> Base: last commit touching `Salt/` = `%s` · source digest `%s` (sha256 over every `Salt/**/*.lean`, "
             "sorted by path)." % (base_sha, digest))
    L.append("")
    L.append("## Population receipt")
    L.append("")
    L.append("| ledgers read | ledgers with audit commands | names parsed | distinct names | resolved | unresolved "
             "| audited in 2+ ledgers | repeat mentions folded |")
    L.append("|---|---|---|---|---|---|---|---|")
    r = receipt
    L.append("| %d | %d | %d | %d | %d | %d | %d | %d |" % (r["ledgers"], r["with_commands"], r["parsed"], r["distinct"],
             r["resolved"], r["unresolved"], r["dup"], r["repeats"]))
    L.append("")
    L.append("Declarations indexed across the tree: %d · corpus Prop-valued names (the hypothesis universe): %d."
             % (r["decls"], r["propdefs"]))
    L.append("")
    marked = [x for x in rows if x.get("free")]
    L.append("Free-constant baseline (`%s`, O114): %d lines of a marked class (%s) · declarations matched: %d · lines "
             "matching no indexed declaration: %d · audited names carrying the mark below: %d (%s)."
             % (fc.BASELINE, r["free_lines"], ", ".join("`%s`" % c for c in FREE_MARKS), r["free_matched"],
                r["free_unmatched"], len(marked), by_kind(marked)))
    L.append("")
    ridden = [x for x in rows if x.get("rider")]
    L.append("Free-rider baseline (`%s`, O114): %d lines of a marked class (%s) · declarations matched: %d · lines "
             "matching no indexed declaration: %d · audited names carrying the mark below: %d (%s)."
             % (fr.BASELINE, r["rider_lines"], ", ".join("`%s`" % c for c in RIDER_MARKS), r["rider_matched"],
                r["rider_unmatched"], len(ridden), by_kind(ridden)))
    L.append("")
    withp = sorted((x for x in rows if x.get("premise")), key=lambda x: (list(PREMISE_MARKS).index(x["premise"][0]), x["path"], x["line"]))
    L.append("Written-out premises (`%s`, O88): %d lines, read one by one · audited names carrying the mark below: %d (%s)."
             % (PREMISES, r["premise_lines"], len(withp),
                ", ".join("%s %d" % (c, sum(1 for x in withp if x["premise"][0] == c)) for c in PREMISE_MARKS)))
    L.append("")
    L.append("## KIND × OBJECT (counts; a name with several objects counts once in each object column)")
    L.append("")
    L.append("| kind | total | " + " | ".join(OBJECTS) + " |")
    L.append("|---|---|" + "---|" * len(OBJECTS))
    for k in KINDS:
        ks = [x for x in rows if x["kind"] == k]
        L.append("| %s | %d | " % (k, len(ks)) + " | ".join(str(sum(1 for x in ks if o in x["objects"])) for o in OBJECTS) + " |")
    L.append("| **all** | %d | " % len(rows) + " | ".join(str(sum(1 for x in rows if o in x["objects"])) for o in OBJECTS) + " |")
    L.append("")
    named = sorted((x for x in rows if x["elsewhere"]), key=lambda x: (x["path"], x["line"]))
    L.append("**`%s` does not mean unconditional.** It is a word about the parser: no premise says a proposition of this "
             "corpus, or `RiemannHypothesis`, by name. The premises are the binders and whatever the conclusion assumes at any "
             "depth (`∃ R, … ∧ (P R → goal)`), and each is read through `∀`, `∃`, `∀ᶠ`, `→` and `∧`. The parser can miss a "
             "proposition under `↔` or `∨`, or in an implicit binder. In %d of these names a premise names a proposition where it "
             "is not assumed, or where the parser cannot tell; a section below lists them. "
             "A premise written out in full does not count either, and it can be the whole difficulty: "
             "`Salt.HB.twinPrimeConjecture_of_frequently_pos` assumes that a sum over twin primes is positive at "
             "arbitrarily large `x`, an open problem. The names whose premise a reader found open or unproved are marked "
             "and listed below; a name with no mark has not been cleared. Read the statement. Earlier versions of "
             "this page called this kind `unconditional`." % (PLAIN, len(named)))
    L.append("")
    L.append("**`conditional` does not mean open.** It says that a premise has a name. The premise can be a side condition that "
             "the caller meets: `Salt.MR.logChowla2_ineffective_v7` asks `XCeilRiderStrict` of a function that the caller picks, "
             "and `Salt.MR.xceilRiderStrict_zero` proves it of the zero function. `docs/METHODS-CATALOGUE.md` gives the status of "
             "each named proposition of this corpus.")
    L.append("")
    L.append("## LIMITS — read these beside every count above")
    L.append("")
    L.append("- **Source-level parse, no elaboration.** Names, binders and types are read from comment-stripped "
             "source text. Anything produced by macros, `alias`, `to_additive`, `@[simps]`, or elaboration-time "
             "notation is invisible; section `variable`s are attached only when their name occurs in the statement "
             "or is `include`d; implicit `{}`/`⦃⦄` binders are NOT walked.")
    L.append("- **Unresolved: %d.** A name the parser cannot find a declaration site for is listed in its own "
             "section, never dropped. Unresolved ≠ absent from Lean." % r["unresolved"])
    L.append("- **The conditional test** is the premise's HEAD SYMBOL (walked through `∀`, `∃`, `∀ᶠ`, `→` and `∧`) "
             "resolved against the corpus Prop-valued set. A premise is a binder, or what stands before an arrow, or in a typed "
             "`∀` binder, at any depth of the conclusion (since 2026-12-22; before, only at its top). A binder `¬ P …` or "
             "`P … → False` is a hypothesis on P at NEGATIVE polarity, listed as `¬P` (since 2026-09-26). A clause of the "
             "CONCLUSION that ends in `P … → False` refutes P and does not assume it. A premise's own ANTECEDENT is not walked: "
             "`P → Q` as a hypothesis says Q. A theorem that states what a proposition costs (`P ρ → c ≤ ρ`) assumes it by this "
             "rule and is conditional, `Salt.MR.crownK6_flat_order_forced` for one; so is a theorem that supplies P in one clause and "
             "assumes it in another (`Salt.MR.crownNV_landedW_nonvacuous`). A hypothesis whose head is a mathlib or infix Prop (`2 ≤ x`, `Tendsto …`, `Squarefree P`) "
             "does not make a result conditional, except mathlib's open conjectures on the script's `OPEN_CONSTS` list "
             "(`RiemannHypothesis`). The Prop-valued set is itself heuristic: `: Prop` / `: … → Prop` "
             "ascriptions, structures/classes all of whose fields look Prop-shaped, and untyped defs whose body is "
             "`∀`/`∃`/relational, except a `∀` whose codomain is headed by a type former (`Finset`, `Set`, `ℕ`, … on "
             "the script's `TYPE_FORMERS` list): that is a family of data, not a Prop.")
    L.append(shadow_line(r["shadows"]))
    L.append("- **Mixed data+Prop bundles are DATA.** A corpus structure carrying both data and Prop fields "
             "(e.g. `ChowlaRegime`, `HBForms`, `TruncSieve`) is not Prop-valued, so a binder of that type does "
             "NOT make a result conditional — the constraints inside a regime bundle are invisible to this column.")
    L.append("- **The infrastructure split for theorems is a HEURISTIC:** a theorem/lemma whose conclusion is `=`/`↔` "
             "and whose proof is `rfl`, `Iff.rfl`, `Eq.refl …`, `by rfl`, `by unfold …`, `by delta …` or `by exact rfl`. "
             "Every other identity lemma is classed by its binders.")
    L.append("- **A `def` whose type is a proposition** (not `Prop` itself) is classed as a theorem, by its binders.")
    L.append("- **A `%s%s` suffix after a name is O114's baseline, read as data, not this parser's reading.** A "
             "name whose path and written name are a line of `%s` carries the suffix of its class (%s): its real "
             "constant is chosen after its variables, so `no-hypothesis-found` says that no hypothesis bundle was found and does "
             "NOT say its bound has content. The class is a reader's, assigned in that file; "
             "`scripts/check_free_constants.py` reads the statements and refuses a line gone stale. The baseline's "
             "other classes (%s) are not marked. DISPLAY ONLY: the KIND, the section a name is listed in and every "
             "count on this page are unchanged. A baselined theorem that is not audited is not on this page; "
             "`docs/METHODS-CATALOGUE.md` lists every marked line."
             % (FREE_SEP, FREE_MARKS["free"], fc.BASELINE,
                ", ".join("`%s`: `%s%s`" % (c, FREE_SEP, s) for c, s in FREE_MARKS.items()),
                ", ".join("`%s`" % c for c in fc.CLASSES if c not in FREE_MARKS)))
    L.append("- **A `%s%s` suffix after a name is the same kind of mark, from `%s`** (%s). Class "
             "`free`: a choice of the statement's own `∃` constants proves it, for example one that makes an antecedent "
             "of its own false; the line above the name in that file cites the lemma that does so. Class `unread`: the "
             "statement has a shape that can allow this, and no reader has read it; not a verdict. So `no-hypothesis-found` "
             "says that no hypothesis bundle was found and does NOT say its bound has content. The mark is about the "
             "STATEMENT: the theorem is true, and its proof may build a better constant than the statement exports. "
             "`scripts/check_free_riders.py` reads the statements and refuses a line gone stale; the class `ordinary` "
             "is not marked. DISPLAY ONLY, as above."
             % (FREE_SEP, RIDER_MARKS["free"], fr.BASELINE,
                ", ".join("`%s`: `%s%s`" % (c, FREE_SEP, s) for c, s in RIDER_MARKS.items())))
    L.append("- **A `%s%s` or `%s%s` suffix is a READER's, from `%s`.** `open`: a premise written out in the statement is an "
             "open problem for a general value of the parameters, or gives one. `unproved`: it is a theorem in the "
             "literature, or true by a known argument, and no proof in this corpus supplies it. The list holds what a reader "
             "found among the quantified premises on 2026-12-22, and it is not a proof that no other name belongs on it. "
             "Each line carries a hash of the statement that was read: this script refuses to write the page when the "
             "statement has moved. It cannot see that a premise was proved since: the pull request that proves one "
             "deletes its line. Nor can it see that a definition moved which the statement names: the hash covers the name. DISPLAY ONLY: no KIND and no count changes."
             % (FREE_SEP, PREMISE_MARKS["open"], FREE_SEP, PREMISE_MARKS["unproved"], PREMISES))
    L.append("- **The object map is a CHOICE**, reproduced verbatim below. `characters` includes multiplicative "
             "twists (`liouville`, `moebius`); symbol tags are plain substrings of the statement.")
    L.append("")
    L.append("<details><summary>Object map (data in the script)</summary>")
    L.append("")
    L.append("| rule | matches | objects |")
    L.append("|---|---|---|")
    for pre, ts in PATH_OBJECTS: L.append("| path prefix | `%s` | %s |" % (pre, ", ".join(ts)))
    for sub, ts in FILE_SUBSTRING_OBJECTS: L.append("| file-name substring | `%s` | %s |" % (sub, ", ".join(ts)))
    for sym, ts in SYMBOL_OBJECTS: L.append("| statement symbol | `%s` | %s |" % (md_escape(sym), ", ".join(ts)))
    L.append("| (none matched) | | other |")
    L.append("")
    L.append("</details>")
    L.append("")
    hyp_count = defaultdict(list)
    for x in rows:
        for h in x["hyps"]: hyp_count[h].append(x["name"])
    L.append("## Named hypotheses — how many conditional results hang on each (the O2 payoff table)")
    L.append("")
    L.append("| hypothesis | conditional results |")
    L.append("|---|---|")
    for h, ns in sorted(hyp_count.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        L.append("| `%s` | %d |" % (h, len(ns)))
    L.append("")
    L.append("## Written-out premises that are open or unproved (%d)" % len(withp))
    L.append("")
    if withp:
        L.append("| name | file:line | class | the premise |"); L.append("|---|---|---|---|")
        for x in withp: L.append("| `%s` | %s:%d | %s | %s |" % (md_escape(x["name"]), x["path"], x["line"], x["premise"][0], md_escape(x["premise"][1])))
    else: L.append("(none)")
    L.append("")
    L.append("## `%s`, but a premise names a proposition somewhere (%d)" % (PLAIN, len(named)))
    L.append("")
    L.append("In the antecedent of a premise (`(h : ∀ s t, P s t → …)`), inside a term (`S.filter P`), or under `↔` or `∨`.")
    L.append("")
    if named:
        L.append("| name | file:line | named |"); L.append("|---|---|---|")
        for x in named: L.append("| `%s` | %s:%d | %s |" % (md_escape(x["name"]), x["path"], x["line"], ", ".join("`%s`" % h for h in x["elsewhere"])))
    else: L.append("(none)")
    L.append("")
    for k in KINDS:
        ks = sorted((x for x in rows if x["kind"] == k), key=lambda x: (x["path"], x["line"], x["name"]))
        L.append("## %s (%d)" % (k, len(ks)))
        L.append("")
        if not ks:
            L.append("(none)"); L.append(""); continue
        if k == "conditional":
            L.append("| name | file:line | objects | hypotheses |"); L.append("|---|---|---|---|")
        else:
            L.append("| name | file:line | objects |"); L.append("|---|---|---|")
        for x in ks:
            loc = "%s:%d" % (x["path"], x["line"])
            if k == "unresolved": loc = "(audited at) " + loc
            row = "| `%s`%s%s | %s | %s |" % (md_escape(x["name"]), free_suffix(x), premise_suffix(x), loc, ", ".join(x["objects"]))
            if k == "conditional": row += " %s |" % ", ".join("`%s`" % h for h in x["hyps"])
            L.append(row)
        L.append("")
    return "\n".join(L) + "\n"


def load_repo():
    paths = [p for p in git("ls-files").split("\n") if p.startswith("Salt/") and p.endswith(".lean")]
    files = {}
    h = hashlib.sha256()
    for p in sorted(paths):
        with open(os.path.join(REPO, p), "rb") as f:
            b = f.read()
        h.update(p.encode() + b"\0" + b)
        files[p] = b.decode("utf-8", "replace")
    if not files: raise Unread("git ls-files: no .lean file under Salt/ is tracked in %s" % REPO)
    ledgers = sorted(p for p in paths if re.search(r"(^|/)All\.lean$", p))
    return files, ledgers, h.hexdigest()[:16]


def generate():
    files, ledgers, digest = load_repo()
    rows, receipt = build(files, ledgers, load_free_baseline(), load_premises(), load_rider_baseline())
    base = git("log", "-1", "--abbrev=8", "--format=%h", "--", "Salt") or "unknown"
    return render(rows, receipt, base, digest), rows, receipt


# ---------------------------------------------------------------- self-test
FIXTURE = {
    "Salt/Fx/Defs.lean": '''
namespace Salt.Fx
/-- a hypothesis: `SWHyp` states, proves nothing. -/
def SWHyp (q : ℕ) : Prop := ∀ a, a ≤ q
abbrev PairHyp : ℕ → ℕ → Prop := fun a b => a < b
structure Bundle where
  h1 : 1 ≤ 2
  h2 : SWHyp 3
structure Data where
  x : ℕ
  y : ℝ
abbrev TypeFam := ∀ (H : ℕ), Finset (ZMod H)
def ForallHyp := ∀ q : ℕ, SWHyp q
def ForallOpaque := ∀ q : ℕ, Zorp q
def weight (n : ℕ) : ℝ := n
theorem weight_eq (n : ℕ) : weight n = n := rfl
end Salt.Fx
''',
    "Salt/Fx/Main.lean": '''
import Salt.Fx.Defs
namespace Salt.Fx
open Real
-- theorem fake_decl (h : SWHyp 1) : True  -- a comment must not be read
theorem cond_simple (h : SWHyp 5) (x : ℕ) (hx : 2 ≤ x) : x ≤ x := le_rfl
theorem cond_forall (hSW : ∀ q, 1 ≤ q → SWHyp q) : True := trivial
theorem cond_bundle [Bundle] : True := trivial
theorem uncond_named (hSW : 2 ≤ 3) (hzeta : Tendsto f atTop atTop) : True := trivial
theorem cond_premise : PairHyp 1 2 → True := fun _ => trivial
theorem uncond_plain (x : ℕ) : x + 0 = x := by simp
theorem cond_neg (h : ¬ SWHyp 4) : True := trivial
theorem cond_negfalse (h : SWHyp 4 → False) : True := trivial
/-- docstring naming SWHyp must not matter -/
theorem ident_rfl (n : ℕ) : weight n = (n : ℝ) := rfl
theorem uncond_typefam (U : TypeFam) : True := trivial
theorem cond_forallhyp (h : ForallHyp) : True := trivial
theorem cond_forallopaque (h : ForallOpaque) : True := trivial
theorem cond_rh (hRH : RiemannHypothesis) : True := trivial
theorem cond_notrh (h : ¬ RiemannHypothesis) : True := trivial
theorem cond_inner : ∃ n : ℕ, n ≤ 5 ∧ (SWHyp n → True) := ⟨0, by omega, fun _ => trivial⟩
theorem cond_eventually (h : ∀ᶠ n in atTop, SWHyp n) : True := trivial
theorem cond_exists (h : ∃ n ∈ Finset.range 3, SWHyp n) : True := trivial
theorem cond_exists_and (h : ∃ n : ℕ, n ≤ 5 ∧ ¬ SWHyp n) : True := trivial
theorem cond_scope : 1 ≤ 2 → ∀ g : ℕ → ℕ, SWHyp (g 1) → True := fun _ _ _ => trivial
theorem cond_named_binder : ∃ n : ℕ, ∀ h : SWHyp n, n ≤ 5 := ⟨0, fun _ => by omega⟩
theorem cond_absline (t : ℝ) : ∃ C : ℝ, ∀ n : ℕ,
    |t| ≤ C →
    SWHyp n → True := sorry
theorem iff_scope (n : ℕ) : n ∈ Good ↔ ∀ m : ℕ, m ≤ n → 1 ≤ m := Iff.rfl
theorem supplies : ∃ n : ℕ, SWHyp n ∧ ∀ m : ℕ, m ≤ n → m ≤ 7 := sorry
theorem supplies_binder : ∃ (n : ℕ) (_h : SWHyp n), n ≤ 7 := sorry
theorem refutes : ∃ n : ℕ, n ≤ 5 ∧ (1 ≤ n → SWHyp n → False) := sorry
theorem refutes_all : ¬ ∀ n : ℕ, SWHyp n → n ≤ 5 := sorry
theorem antecedent (h : ∀ n : ℕ, SWHyp n → n ≤ 5) : True := trivial
theorem unseen_iff (h : SWHyp 1 ↔ 2 ≤ 1) : True := trivial
theorem unseen_or (h : SWHyp 1 ∨ 2 ≤ 1) : True := trivial
theorem free_c (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (n : ℝ) ≤ C := ⟨n, Nat.cast_nonneg n, le_rfl⟩
theorem free_k (h : SWHyp 2) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (n : ℝ) ≤ C := ⟨n, Nat.cast_nonneg n, le_rfl⟩
theorem free_o (n : ℕ) : ∃ c : ℝ, 0 < c ∧ c * 0 ≤ (n : ℝ) := ⟨1, one_pos, by simp⟩
theorem free_u (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (n : ℝ) ≤ C + 1 := ⟨n, Nat.cast_nonneg n, by linarith⟩
theorem prem_open (h : ∀ N : ℕ, ∃ x : ℕ,
    N ≤ x ∧ x ≤ 3) : True := trivial
theorem prem_unp (h : ∀ x : ℝ, x ≤ 1) : True := trivial
theorem prem_bare (h : ∀ x : ℕ, x ≤ 7) : True := trivial
section
variable (m : ℕ) (unused : ℝ)
theorem prem_var (h : ∀ x : ℕ, x ≤ m) : True := trivial
end
section
variable {r : ℕ} [NeZero r] (chi : Fin r → ℕ) (tag : Nat.Prime 3) [Fact (r ≤ 9)] [hr : Fact (2 ≤ r)] [Fact r.Prime]
include tag
theorem prem_dot (h : ∀ x : ℕ, chi.toFun x ≤ 1) : True := trivial
end
end Salt.Fx
''',
    "Salt/Fx/All.lean": '''
import Salt.Fx.Main
/-! `#audit_axioms Salt.Fx.ghost` inside a doc comment is not a command -/
#audit_axioms Salt.Fx.SWHyp Salt.Fx.PairHyp
  Salt.Fx.Bundle Salt.Fx.Data
  Salt.Fx.weight
#audit_axioms Salt.Fx.cond_simple
#audit_axioms Salt.Fx.cond_forall Salt.Fx.cond_bundle Salt.Fx.cond_premise
#audit_axioms Salt.Fx.uncond_named Salt.Fx.uncond_plain Salt.Fx.ident_rfl
#audit_axioms Salt.Fx.weight_eq Salt.Fx.missing_name
#audit_axioms Salt.Fx.cond_neg Salt.Fx.cond_negfalse
#audit_axioms Salt.Fx.TypeFam Salt.Fx.ForallHyp Salt.Fx.uncond_typefam Salt.Fx.cond_forallhyp
#audit_axioms Salt.Fx.ForallOpaque Salt.Fx.cond_forallopaque
#audit_axioms Salt.Fx.cond_rh Salt.Fx.cond_notrh
#audit_axioms Salt.Fx.cond_inner Salt.Fx.cond_eventually Salt.Fx.cond_exists Salt.Fx.cond_exists_and Salt.Fx.cond_scope
#audit_axioms Salt.Fx.cond_named_binder Salt.Fx.supplies Salt.Fx.refutes Salt.Fx.refutes_all Salt.Fx.antecedent
#audit_axioms Salt.Fx.unseen_iff Salt.Fx.unseen_or Salt.Fx.supplies_binder
#audit_axioms Salt.Fx.free_c Salt.Fx.free_k Salt.Fx.free_o
#audit_axioms Salt.Fx.cond_absline Salt.Fx.iff_scope
#audit_axioms Salt.Fx.prem_open Salt.Fx.prem_unp Salt.Fx.prem_var Salt.Fx.prem_dot
namespace Salt.Fx
#print axioms cond_simple
end Salt.Fx
''',
    # O114's free-constant baseline for the fixture (check_fixture takes it out before the corpus is indexed):
    # a `free` line on a name with no hypothesis found, an `unread` line on a conditional one, a class that is not marked,
    # a marked theorem that is not audited, and a line whose declaration is not in the corpus.
    fc.BASELINE: "".join(ln + "\n" for ln in (
        "# fixture",
        "Salt/Fx/Main.lean::free_c\tlast\tfree",
        "Salt/Fx/Main.lean::free_k\tnested\tunread",
        "Salt/Fx/Main.lean::free_o\tlast\tpositivity",
        "Salt/Fx/Main.lean::free_u\tlast\tfree",
        "Salt/Fx/Gone.lean::free_gone\tlast\tfree")),
    # O88's premise list for the fixture (taken out the same way). The hashes were computed outside this script
    # (shasum -a 256 over the statement on one line); prem_bare is listed and not audited.
    PREMISES: "".join(ln + "\n" for ln in (
        "# fixture",
        "Salt/Fx/Main.lean::prem_open\topen\t23a521a41036\tan | open one",
        "Salt/Fx/Main.lean::prem_unp\tunproved\t7fc359afd6f4\tan unproved one",
        "Salt/Fx/Main.lean::prem_var\topen\tf49899d5a7d9\tone over a section variable",
        "Salt/Fx/Main.lean::prem_dot\topen\tcfa5799a49b2\tone over variables that it uses through a dot, a type, an instance and an include",
        "Salt/Fx/Main.lean::free_c\topen\t4423df3c11b9\tbeside both other marks",
        "Salt/Fx/Main.lean::prem_bare\topen\tba90185cf539\tnot audited")),
    # and its free-rider baseline (the matcher reads path, name and class, so the shapes need not be the statements'):
    # a `free` line on a name with no hypothesis found and on one the other baseline marks too, an `unread` line on a
    # conditional one, a class that is not marked, and a line whose declaration is not in the corpus.
    fr.BASELINE: "".join(ln + "\n" for ln in (
        "# kernel: Salt/Fx/W.lean::uncond_plain_isFree",
        "Salt/Fx/Main.lean::uncond_plain\trider\tfree",
        "# kernel: Salt/Fx/W.lean::free_c_isFree",
        "Salt/Fx/Main.lean::free_c\torder\tfree",
        "Salt/Fx/Main.lean::cond_simple\trider\tunread",
        "# read: the constant alone does not satisfy it",
        "Salt/Fx/Main.lean::cond_neg\trider\tordinary",
        "# kernel: Salt/Fx/W.lean::ride_gone_isFree",
        "Salt/Fx/Gone.lean::ride_gone\trider\tfree")),
}
EXPECT = {
    "Salt.Fx.SWHyp": "statement-only", "Salt.Fx.PairHyp": "statement-only", "Salt.Fx.Bundle": "statement-only",
    "Salt.Fx.Data": "infrastructure", "Salt.Fx.weight": "infrastructure", "Salt.Fx.weight_eq": "infrastructure",
    "Salt.Fx.ident_rfl": "infrastructure",
    # an unfolding whose right side has an arrow under its own `∀`
    "Salt.Fx.iff_scope": "infrastructure",
    "Salt.Fx.cond_simple": "conditional", "Salt.Fx.cond_forall": "conditional",
    "Salt.Fx.cond_bundle": "conditional", "Salt.Fx.cond_premise": "conditional",
    "Salt.Fx.uncond_named": PLAIN, "Salt.Fx.uncond_plain": PLAIN,
    "Salt.Fx.missing_name": "unresolved",
    "Salt.Fx.cond_neg": "conditional", "Salt.Fx.cond_negfalse": "conditional",
    # a `∀` family of DATA is not a Prop (D4); a `∀` of Props is
    "Salt.Fx.TypeFam": "infrastructure", "Salt.Fx.ForallHyp": "statement-only",
    "Salt.Fx.uncond_typefam": PLAIN, "Salt.Fx.cond_forallhyp": "conditional",
    # in the Prop set by the `∀` arm alone (its codomain head is not Prop-shaped to item 1): F2
    "Salt.Fx.ForallOpaque": "statement-only", "Salt.Fx.cond_forallopaque": "conditional",
    # the free-constant mark changes no KIND: marked or not, a name is classed by its binders
    "Salt.Fx.free_c": PLAIN, "Salt.Fx.free_k": "conditional", "Salt.Fx.free_o": PLAIN,
    # an open conjecture of mathlib is a named hypothesis
    "Salt.Fx.cond_rh": "conditional", "Salt.Fx.cond_notrh": "conditional",
    # a premise that the conclusion assumes below its top, and a hypothesis under `∀ᶠ` or `∃`
    "Salt.Fx.cond_inner": "conditional", "Salt.Fx.cond_eventually": "conditional", "Salt.Fx.cond_exists": "conditional",
    "Salt.Fx.cond_exists_and": "conditional", "Salt.Fx.cond_scope": "conditional", "Salt.Fx.cond_named_binder": "conditional",
    # a premise written after a line that opens with an absolute value
    "Salt.Fx.cond_absline": "conditional",
    # what is not assumed: a proposition that the conclusion supplies or refutes, and the antecedent of a premise
    "Salt.Fx.supplies": PLAIN, "Salt.Fx.supplies_binder": PLAIN, "Salt.Fx.refutes": PLAIN, "Salt.Fx.refutes_all": PLAIN, "Salt.Fx.antecedent": PLAIN,
    # a DISCLOSED LIMIT, pinned: a named hypothesis under `↔` or `∨` is not found
    "Salt.Fx.unseen_iff": PLAIN, "Salt.Fx.unseen_or": PLAIN,
    # the premise mark changes no KIND: a premise written out names no hypothesis
    "Salt.Fx.prem_open": PLAIN, "Salt.Fx.prem_unp": PLAIN, "Salt.Fx.prem_var": PLAIN, "Salt.Fx.prem_dot": PLAIN,
}
# the free-constant mark (O114): audited name -> baseline class, for the marked classes only
EXPECT_FREE = {"Salt.Fx.free_c": "free", "Salt.Fx.free_k": "unread"}
# the free-rider mark (O114): the same, from the other baseline
EXPECT_RIDER = {"Salt.Fx.uncond_plain": "free", "Salt.Fx.free_c": "free", "Salt.Fx.cond_simple": "unread"}
EXPECT_FREE_PAGE = [
    "| `Salt.Fx.free_c` ·free-constant ·free-rider ·open-premise | Salt/Fx/Main.lean:",      # a line of each list: all three marks
    "| `Salt.Fx.uncond_plain` ·free-rider | Salt/Fx/Main.lean:",
    "| `Salt.Fx.cond_simple` ·free-rider-unread | Salt/Fx/Main.lean:",
    "| `Salt.Fx.cond_neg` | Salt/Fx/Main.lean:",                   # the class `ordinary`: the bare name
    "Free-rider baseline (`%s`, O114): 4 lines of a marked class (`free`, `unread`) · declarations matched: 3 · lines "
    "matching no indexed declaration: 1 · audited names carrying the mark below: 3 (no-hypothesis-found 2, conditional 1)."
    % fr.BASELINE,
    "| `Salt.Fx.free_k` ·free-constant-unread | Salt/Fx/Main.lean:",
    "| `Salt.Fx.free_o` | Salt/Fx/Main.lean:",                     # a class that is not marked: the bare name
    "4 lines of a marked class (`free`, `unread`) · declarations matched: 3 · lines matching no indexed declaration: 1 · "
    "audited names carrying the mark below: 2 (no-hypothesis-found 1, conditional 1).",
]
# the premise mark (O88): audited name -> class
EXPECT_PREMISE = {"Salt.Fx.prem_open": "open", "Salt.Fx.prem_unp": "unproved", "Salt.Fx.prem_var": "open", "Salt.Fx.prem_dot": "open",
                  "Salt.Fx.free_c": "open"}
EXPECT_PREMISE_PAGE = [
    "| `Salt.Fx.prem_open` ·open-premise | Salt/Fx/Main.lean:", "| `Salt.Fx.prem_unp` ·unproved-premise | Salt/Fx/Main.lean:",
    "6 lines, read one by one · audited names carrying the mark below: 5 (open 4, unproved 1).",
    "## Written-out premises that are open or unproved (5)", " | open | an \\| open one |", " | unproved | an unproved one |",
    "| `Salt.Fx.uncond_named` | Salt/Fx/Main.lean:",               # a name that is not listed: bare
]
EXPECT_HYPS = {"Salt.Fx.cond_simple": ["Salt.Fx.SWHyp"], "Salt.Fx.cond_forall": ["Salt.Fx.SWHyp"],
               "Salt.Fx.cond_bundle": ["Salt.Fx.Bundle"], "Salt.Fx.cond_premise": ["Salt.Fx.PairHyp"],
               "Salt.Fx.cond_neg": ["¬Salt.Fx.SWHyp"], "Salt.Fx.cond_negfalse": ["¬Salt.Fx.SWHyp"],
               "Salt.Fx.uncond_typefam": [], "Salt.Fx.cond_forallhyp": ["Salt.Fx.ForallHyp"],
               "Salt.Fx.cond_forallopaque": ["Salt.Fx.ForallOpaque"],
               "Salt.Fx.cond_inner": ["Salt.Fx.SWHyp"], "Salt.Fx.cond_eventually": ["Salt.Fx.SWHyp"],
               "Salt.Fx.cond_exists": ["Salt.Fx.SWHyp"], "Salt.Fx.cond_exists_and": ["¬Salt.Fx.SWHyp"],
               "Salt.Fx.cond_scope": ["Salt.Fx.SWHyp"], "Salt.Fx.cond_named_binder": ["Salt.Fx.SWHyp"],
               "Salt.Fx.cond_absline": ["Salt.Fx.SWHyp"],
               "Salt.Fx.cond_rh": ["RiemannHypothesis"], "Salt.Fx.cond_notrh": ["¬RiemannHypothesis"]}

# names with no hypothesis found whose premise names a proposition somewhere: the page's own list of them
EXPECT_ELSEWHERE = ["Salt.Fx.antecedent", "Salt.Fx.unseen_iff", "Salt.Fx.unseen_or"]
EXPECT_ELSEWHERE_PAGE = ["In 3 of these names a premise names a proposition", "but a premise names a proposition somewhere (3)",
                         "| `Salt.Fx.antecedent` | Salt/Fx/Main.lean:"]


def check_fixture(fx) -> list[str]:
    fx = dict(fx)
    base, bad = baseline_rows(fx.pop(fc.BASELINE, ""))
    prem, pbad = premise_rows(fx.pop(PREMISES, ""))
    ride, rbad = baseline_rows(fx.pop(fr.BASELINE, ""), fr.BASELINE, parse_riders)
    ledgers = sorted(p for p in fx if p.endswith("All.lean"))
    try:
        rows, rc = build(fx, ledgers, base, prem, ride)
    except StalePremiseLine as e:
        return ["premise list: %s" % e]
    got = {r["name"]: r for r in rows}
    errs = ["baseline line %d: %s" % b for b in bad + rbad] + ["premise line %d: %s" % b for b in pbad]
    marks = {n: r["premise"][0] for n, r in got.items() if r["premise"]}
    if marks != EXPECT_PREMISE: errs.append("premise marks %s" % sorted(marks.items()))
    named = sorted(n for n, r in got.items() if r["elsewhere"])
    if named != EXPECT_ELSEWHERE: errs.append("named elsewhere %s" % named)
    rider = {n: r["rider"] for n, r in got.items() if r["rider"]}
    if rider != EXPECT_RIDER: errs.append("rider marks %s" % sorted(rider.items()))
    free = {n: r["free"] for n, r in got.items() if r["free"]}
    if free != EXPECT_FREE: errs.append("free marks %s" % sorted(free.items()))
    page = render(rows, rc, "fixture", "fixture")
    for want in EXPECT_FREE_PAGE + EXPECT_PREMISE_PAGE + EXPECT_ELSEWHERE_PAGE:
        if want not in page: errs.append("the page lacks: %s" % want[:70])
    # "the same kind of mark" is said of the bullet above it: the free-constant one, not the premise one
    bl = [ln for ln in page.split("\n") if ln.startswith("- **A `") and " suffix" in ln[:90]]
    if [("O114's baseline" in ln, "the same kind of mark" in ln, "a READER's" in ln) for ln in bl] != [(True, False, False), (False, True, False), (False, False, True)]:
        errs.append("the bullets of the three marks are out of order: %s" % [ln[:60] for ln in bl])
    for n, k in EXPECT.items():
        if n not in got: errs.append("missing %s" % n); continue
        if got[n]["kind"] != k: errs.append("%s: kind %s, want %s" % (n, got[n]["kind"], k))
    for n, hs in EXPECT_HYPS.items():
        if n in got and got[n]["hyps"] != hs: errs.append("%s: hyps %s, want %s" % (n, got[n]["hyps"], hs))
    extra = set(got) - set(EXPECT)
    if extra: errs.append("unexpected names %s" % sorted(extra))
    if rc["parsed"] != 47 or rc["distinct"] != 46 or rc["repeats"] != 1:
        errs.append("receipt %s" % {k: rc[k] for k in ("parsed", "distinct", "repeats")})
    if got.get("Salt.Fx.cond_simple", {}).get("line") != 6: errs.append("cond_simple line %s" %
                                                                         got.get("Salt.Fx.cond_simple", {}).get("line"))
    return errs


# where a statement ends: (source after the declaration's name, the last characters of the statement that must be kept)
STATEMENT_ENDS = [
    (" (x y : ℝ) (h : x ≤ y) :\n    |x| ≤ y := by simp", "|x| ≤ y "),                         # an absolute value opens the line
    (" : a = b ∧\n    |x - y|\n      ≤ |x| + |y| := foo", "|x| + |y| "),                    # one that fills the line
    (" : ℕ → ℕ\n  | 0 => 1\n  | n + 1 => 2\n", " : ℕ → ℕ\n  "),                              # match arms
    (" : ∀ x : ℝ,\n    |x| = |x|\n  | _ => rfl\n", "|x| = |x|\n  "),                         # both
    (" (α : Type)\n  | nil : T α\n  | cons : T α\n", " (α : Type)\n  "),                     # constructors
    (" :\n    let k := 3\n    k ≤ 5 := by decide", "k ≤ 5 "),                                # the `:=` of a `let` is not the end
    (" :\n    let k := 3; let m := k\n    m ≤ 5 := by decide", "m ≤ 5 "),
    (" (d : ℕ) (hd : d ≠ 0) :\n    haveI : NeZero d := ⟨hd⟩\n    |x| ≤ d := by simp", "|x| ≤ d "),   # nor the one of a `letI` or a `haveI`
    (" (outlet : ℕ) : outlet = letter := rfl", "outlet = letter "),                         # `let` inside a name is not one
]


# where a type is cut at its arrows: (type, its parts). `→` binds tighter than `↔`
ARROW_PARTS = [
    ("A → B → C", ["A", "B", "C"]),
    ("A → B ↔ C", ["A → B ↔ C"]),                                                             # (A → B) ↔ C
    ("A ↔ B → C", ["A ↔ B → C"]),                                                             # A ↔ (B → C)
    ("∀ (n : ℕ), A n → B n ↔ C n", ["ℕ", "A n → B n ↔ C n"]),
    ("A → ∀ n, B n ↔ C n", ["A", "B n ↔ C n"]),                                               # the ↔ is inside the ∀
    ("(A ↔ B) → C", ["(A ↔ B)", "C"]),                                                        # the ↔ is inside the premise
]


def check_arrows(cut=None) -> list[str]:
    cut = cut or arrow_parts
    return ["%r is cut into %r, want %r" % (t, cut(t), want) for t, want in ARROW_PARTS if cut(t) != want]


# declarations that bind a name of a corpus proposition: (source, the bound names that must be reported)
SHADOWS = [
    ("theorem s (SWHyp : ℕ → Prop) (h : SWHyp 3) : True := trivial", ["SWHyp"]),
    ("theorem s : ∃ (n : ℕ) (SWHyp : ℕ → Prop), SWHyp n := sorry", ["SWHyp"]),
    ("theorem s : ∃ n : ℕ, ∀ SWHyp : ℕ → Prop, SWHyp n → True := sorry", ["SWHyp"]),
    ("theorem s (n : ℕ) (f : ℕ → ℕ) : ∃ g : ℕ → ℕ, g n = f n := sorry", []),
    ("theorem s (h : ∀ n : ℕ, SWHyp n) : ∃ m, SWHyp m := sorry", []),                          # named, not bound
    ("variable (SWHyp : ℕ → Prop)\ntheorem s (h : SWHyp 3) : True := trivial", ["SWHyp"]),
    ("theorem s : ∃ f : ℕ → Prop, f = fun n ↦ SWHyp n := sorry", []),
    ("theorem s : ∃ f : ℕ → Prop, f = fun SWHyp ↦ SWHyp = 3 := sorry", ["SWHyp"]),
    ("theorem s : {SWHyp : ℕ → Prop | SWHyp 3}.Nonempty := sorry", ["SWHyp"]),
    ("theorem s : {n : ℕ | SWHyp n}.Nonempty := sorry", []),
    ("theorem s : Nonempty {SWHyp : ℕ → Prop // SWHyp 3} := sorry", ["SWHyp"]),
    ("theorem s : (let SWHyp := fun n : ℕ => n = n; SWHyp 3) := sorry", ["SWHyp"]),
    ("theorem s : ∑ SWHyp ∈ Finset.range 3, SWHyp = 3 := sorry", ["SWHyp"]),
    ("theorem s : (Σ SWHyp : ℕ, Fin SWHyp) = PUnit := sorry", ["SWHyp"]),
    ("theorem s : ∀ᶠ n in SWHyp 3, n = n := sorry", []),                                      # the filter is named, not bound
]


def check_shadows() -> list[str]:
    out = []
    for src, want in SHADOWS:
        decls: dict = {}
        index_file("Salt/Fx/Defs.lean", FIXTURE["Salt/Fx/Defs.lean"], decls, {})
        index_file("Salt/Fx/S.lean", "namespace Salt.Fx\n%s\nend Salt.Fx\n" % src, decls, {})
        got = [x for _, x in shadowed(decls, build_propdefs(decls))]
        if got != want: out.append("%r: bound names %r, want %r" % (src[:40], got, want))
    return out


def premise_list_stops() -> list[str]:
    """The real `load_premises` on a list that is missing, and on one that does not parse: it must leave with rc 2 and
    name the list. A page made after either one would carry no marks, and would read as a page that needs none."""
    global REPO
    out, saved = [], REPO
    for what, text in (("missing", None), ("does not parse", "Salt/A.lean::x\topen\n")):
        scratch = tempfile.mkdtemp(prefix="catalogue-premises-")
        try:
            os.makedirs(os.path.join(scratch, os.path.dirname(PREMISES)))
            if text is not None:
                with open(os.path.join(scratch, PREMISES), "w", encoding="utf-8") as fh: fh.write(text)
            REPO, err, code = scratch, io.StringIO(), "went on"
            try:
                with contextlib.redirect_stderr(err): load_premises()
            except SystemExit as e: code = e.code
            if code != 2 or PREMISES not in err.getvalue(): out.append("a premise list that %s: rc %s" % ("is " + what if text is None else what, code))
        finally:
            REPO = saved
            shutil.rmtree(scratch, ignore_errors=True)
    return out


def check_ends() -> list[str]:
    out = []
    for src, tail in STATEMENT_ENDS:
        got = src[:statement_end(src, 0)]
        if not got.endswith(tail): out.append("statement %r ends in %r, want %r" % (src[:30], got[-24:], tail))
    return out


# one mutant per arm: each must make the fixture check FAIL (the arm is shown able to fail)
# a type -> its head symbols (`heads`): no page of the corpus turns on these, so they are pinned here (row 689)
HEADS_ARM = [
    ("P a ∧ (Q b ∧ R c)", ["P", "Q", "R"]), ("∀ n, A n → P n ∧ Q n", ["P", "Q"]), ("a ≤ b", ["≤"]), ("¬ P a", ["Not"]),
    ("∃ c, 0 < c ∧ P c", ["Exists"]), ("P a ∧ ∃ c, 0 < c ∧ Q c", ["P", "Exists"]), ("∀ n, A n → ∃ c, Q c ∧ R n c", ["Exists"]),
    ("P a ∧ (∃ c, Q c) ∧ R b", ["P", "Exists", "R"]), ("P a ∨ ∃ c, c < 3", ["<"]), ("¬ ∃ c, c < 3", ["<"]),
]
MUTANTS = [
    ("statement-only arm: SWHyp's `: Prop` removed", "Salt/Fx/Defs.lean",
     "def SWHyp (q : ℕ) : Prop := ∀ a, a ≤ q", "def SWHyp (q : ℕ) : ℕ := q"),
    ("statement-only arm (structure of Props): Bundle gains a data field", "Salt/Fx/Defs.lean",
     "  h2 : SWHyp 3\n", "  h2 : SWHyp 3\n  n : ℕ\n"),
    ("infrastructure arm: Data gains `: Prop`", "Salt/Fx/Defs.lean", "structure Data where",
     "structure Data : Prop where"),
    ("infrastructure heuristic: ident_rfl proof no longer rfl", "Salt/Fx/Main.lean",
     "(n : ℝ) := rfl", "(n : ℝ) := by simp [weight]"),
    ("conditional arm: cond_simple binder head becomes infix", "Salt/Fx/Main.lean",
     "(h : SWHyp 5)", "(h : 5 ≤ 6)"),
    ("conditional arm (∀/→ walk): cond_forall head replaced", "Salt/Fx/Main.lean",
     "1 ≤ q → SWHyp q", "1 ≤ q → q ≤ q"),
    ("conditional arm (premise): cond_premise premise dropped", "Salt/Fx/Main.lean",
     "PairHyp 1 2 → True := fun _ => trivial", "True := trivial"),
    ("no-hypothesis-found arm: uncond_named gains a corpus hypothesis", "Salt/Fx/Main.lean",
     "(hSW : 2 ≤ 3)", "(hSW : SWHyp 3)"),
    ("open-conjecture arm: cond_rh's binder becomes a name mathlib does not leave open", "Salt/Fx/Main.lean",
     "(hRH : RiemannHypothesis)", "(hRH : Zorp)"),
    ("open-conjecture arm (¬): cond_notrh loses its negation", "Salt/Fx/Main.lean",
     "(h : ¬ RiemannHypothesis)", "(h : RiemannHypothesis)"),
    ("negative-polarity arm (¬): cond_neg's negated head becomes infix", "Salt/Fx/Main.lean",
     "(h : ¬ SWHyp 4)", "(h : ¬ 4 ≤ 5)"),
    ("negative-polarity arm (→ False): cond_negfalse's False becomes True", "Salt/Fx/Main.lean",
     "SWHyp 4 → False", "SWHyp 4 → True"),
    ("inner premise: the clause's premise dropped", "Salt/Fx/Main.lean", "n ≤ 5 ∧ (SWHyp n → True)", "n ≤ 5 ∧ (n ≤ 6 → True)"),
    ("inner premise: supplied, not assumed", "Salt/Fx/Main.lean", "n ≤ 5 ∧ (SWHyp n → True)", "n ≤ 5 ∧ (True → SWHyp n)"),
    ("∀ᶠ arm: cond_eventually's body made infix", "Salt/Fx/Main.lean", "∀ᶠ n in atTop, SWHyp n", "∀ᶠ n in atTop, n ≤ n"),
    ("∃ arm: cond_exists says its proposition in the antecedent", "Salt/Fx/Main.lean", "range 3, SWHyp n", "range 3, SWHyp n → n ≤ 5"),
    ("∃ and ¬: cond_exists_and loses its negation", "Salt/Fx/Main.lean", "n ≤ 5 ∧ ¬ SWHyp n", "n ≤ 5 ∧ SWHyp n"),
    ("a premise after `|t| ≤ C`: made infix", "Salt/Fx/Main.lean", "|t| ≤ C →\n    SWHyp n → True", "|t| ≤ C →\n    1 ≤ n → True"),
    ("infrastructure heuristic: iff_scope is an implication, not an unfolding", "Salt/Fx/Main.lean", "n ∈ Good ↔ ∀ m : ℕ, m ≤ n", "n ∈ Good → ∀ m : ℕ, m ≤ n"),
    ("scope: cond_scope's premise moves into the conclusion", "Salt/Fx/Main.lean", "SWHyp (g 1) → True", "True → SWHyp (g 1)"),
    ("a `∀ h : P` with no brackets: its type made infix", "Salt/Fx/Main.lean", "∀ h : SWHyp n, n ≤ 5", "∀ h : 1 ≤ n, n ≤ 5"),
    ("supplied: the proposition becomes a premise", "Salt/Fx/Main.lean", "SWHyp n ∧ ∀ m : ℕ, m ≤ n → m ≤ 7", "∀ m : ℕ, SWHyp n → m ≤ 7"),
    ("supplied by a binder: the ∃ made a ∀", "Salt/Fx/Main.lean", "∃ (n : ℕ) (_h : SWHyp n), n ≤ 7", "∀ (n : ℕ) (_h : SWHyp n), n ≤ 7"),
    ("refuted: `False` becomes `True`", "Salt/Fx/Main.lean", "SWHyp n → False", "SWHyp n → True"),
    ("refuted: a second premise is assumed, not refuted", "Salt/Fx/Main.lean", "1 ≤ n → SWHyp n → False", "SWHyp n → 1 ≤ n → False"),
    ("under ¬: refutes_all loses its negation", "Salt/Fx/Main.lean", "¬ ∀ n : ℕ, SWHyp n → n ≤ 5", "∀ n : ℕ, SWHyp n → n ≤ 5"),
    ("antecedent: the proposition becomes what the premise says", "Salt/Fx/Main.lean", "(h : ∀ n : ℕ, SWHyp n → n ≤ 5)", "(h : ∀ n : ℕ, n ≤ 5 → SWHyp n)"),
    ("limit ↔: the premise says the proposition", "Salt/Fx/Main.lean", "SWHyp 1 ↔ 2 ≤ 1", "SWHyp 1 ∧ 2 ≤ 1"),
    ("limit ∨: the premise says the proposition", "Salt/Fx/Main.lean", "SWHyp 1 ∨ 2 ≤ 1", "SWHyp 1 ∧ 2 ≤ 1"),
    ("the list of names: an antecedent that names nothing", "Salt/Fx/Main.lean", "(h : ∀ n : ℕ, SWHyp n → n ≤ 5)", "(h : ∀ n : ℕ, 1 ≤ n → n ≤ 5)"),
    ("Prop-set type-codomain arm: TypeFam's codomain made a Prop", "Salt/Fx/Defs.lean",
     "abbrev TypeFam := ∀ (H : ℕ), Finset (ZMod H)", "abbrev TypeFam := ∀ (H : ℕ), H ≤ H"),
    ("Prop-set ∀ arm: ForallHyp's codomain made a type", "Salt/Fx/Defs.lean",
     "def ForallHyp := ∀ q : ℕ, SWHyp q", "def ForallHyp := ∀ q : ℕ, Finset (Fin q)"),
    ("Prop-set ∀ arm alone: ForallOpaque's codomain made a type", "Salt/Fx/Defs.lean",
     "def ForallOpaque := ∀ q : ℕ, Zorp q", "def ForallOpaque := ∀ q : ℕ, Finset (Fin q)"),
    ("unresolved arm: missing_name gets a declaration", "Salt/Fx/Main.lean",
     "end Salt.Fx", "theorem missing_name : True := trivial\nend Salt.Fx"),
    ("comment stripping: the commented decl is un-commented", "Salt/Fx/Main.lean",
     "-- theorem fake_decl (h : SWHyp 1) : True  -- a comment must not be read",
     "theorem uncond_plain (h : SWHyp 1) : True := trivial"),
    ("ledger parse: continuation line dropped", "Salt/Fx/All.lean", "  Salt.Fx.weight\n", "\n"),
    ("ledger parse: doc-comment audit un-commented", "Salt/Fx/All.lean",
     "/-! `#audit_axioms Salt.Fx.ghost` inside a doc comment is not a command -/",
     "#audit_axioms Salt.Fx.ghost"),
    ("FREE mark: a marked line removed from the baseline", fc.BASELINE,
     "Salt/Fx/Main.lean::free_c\tlast\tfree\n", ""),
    ("FREE classes: a class that is not marked made `free`", fc.BASELINE,
     "free_o\tlast\tpositivity", "free_o\tlast\tfree"),
    ("FREE suffix by class: the `unread` line made `free`", fc.BASELINE,
     "free_k\tnested\tunread", "free_k\tnested\tfree"),
    ("FREE receipt: the line with no declaration removed", fc.BASELINE,
     "Salt/Fx/Gone.lean::free_gone\tlast\tfree\n", ""),
    ("FREE baseline: one more line, with two columns (no mark changes)", fc.BASELINE,
     "# fixture\n", "# fixture\nSalt/Fx/Main.lean::cond_simple\tlast\n"),
    ("FREE changes no KIND: the marked conditional name loses its binder", "Salt/Fx/Main.lean",
     "free_k (h : SWHyp 2) (n : ℕ)", "free_k (n : ℕ)"),
    ("PREMISE mark: a listed line removed", PREMISES,
     "Salt/Fx/Main.lean::prem_open\topen\t23a521a41036\tan | open one\n", ""),
    ("PREMISE class: the `unproved` line made `open`", PREMISES, "prem_unp\tunproved", "prem_unp\topen"),
    ("PREMISE class: a class that is not one", PREMISES, "prem_unp\tunproved", "prem_unp\tproved"),
    ("PREMISE list: a line with three columns", PREMISES, "# fixture\n", "# fixture\nSalt/Fx/Main.lean::cond_simple\topen\tba90185cf539\n"),
    ("PREMISE list: a key listed twice", PREMISES, "# fixture\n", "# fixture\nSalt/Fx/Main.lean::prem_bare\topen\tba90185cf539\tagain\n"),
    ("PREMISE receipt: the line that is not audited removed", PREMISES,
     "Salt/Fx/Main.lean::prem_bare\topen\tba90185cf539\tnot audited\n", ""),
    ("PREMISE stale: the statement moved", "Salt/Fx/Main.lean", "N ≤ x ∧ x ≤ 3", "N ≤ x ∧ x ≤ 4"),
    ("PREMISE stale: a listed statement that is not audited moved", "Salt/Fx/Main.lean", "x ≤ 7", "x ≤ 8"),
    ("PREMISE stale: the section variable it uses moved", "Salt/Fx/Main.lean", "variable (m : ℕ)", "variable (m : ℤ)"),
    ("PREMISE stale: the variable it uses through a dot moved", "Salt/Fx/Main.lean", "(chi : Fin r → ℕ)", "(chi : Fin r → ℤ)"),
    ("PREMISE stale: a variable that only another one's type uses", "Salt/Fx/Main.lean", "variable {r : ℕ}", "variable {r : ℤ}"),
    ("PREMISE stale: an instance over that variable", "Salt/Fx/Main.lean", "[NeZero r]", "[NeOne r]"),
    ("PREMISE stale: an instance that names it through a dot", "Salt/Fx/Main.lean", "[Fact r.Prime]", "[Fact r.Even]"),
    ("PREMISE stale: a NAMED instance over that variable", "Salt/Fx/Main.lean", "[hr : Fact (2 ≤ r)]", "[hr : Fact (3 ≤ r)]"),
    ("PREMISE stale: an included variable that nothing names", "Salt/Fx/Main.lean", "(tag : Nat.Prime 3)", "(tag : Nat.Prime 5)"),
    ("PREMISE list: a blank column, on a line that is right otherwise", PREMISES, "ba90185cf539\tnot audited\n", "ba90185cf539\t \n"),
    ("PREMISE stale: the declaration renamed", "Salt/Fx/Main.lean", "theorem prem_bare", "theorem prem_bald"),
    ("PREMISE stale: a second declaration of the listed name", "Salt/Fx/Main.lean", "end Salt.Fx\n",
     "end Salt.Fx\nnamespace Salt.Fy\ntheorem prem_unp (h : ∀ x : ℝ, x ≤ 1) : True := trivial\nend Salt.Fy\n"),
    ("RIDER mark: a marked line removed from the baseline", fr.BASELINE,
     "# kernel: Salt/Fx/W.lean::uncond_plain_isFree\nSalt/Fx/Main.lean::uncond_plain\trider\tfree\n", ""),
    ("RIDER classes: the `ordinary` line made `unread`", fr.BASELINE, "cond_neg\trider\tordinary",
     "cond_neg\trider\tunread"),
    ("RIDER suffix by class: the `unread` line made `ordinary`", fr.BASELINE,
     "Salt/Fx/Main.lean::cond_simple\trider\tunread", "# read: x\nSalt/Fx/Main.lean::cond_simple\trider\tordinary"),
    ("RIDER both marks: free_c's line leaves the FREE baseline only", fc.BASELINE,
     "Salt/Fx/Main.lean::free_c\tlast\tfree\n", ""),
    ("RIDER both marks: free_c's line leaves the RIDER baseline only", fr.BASELINE,
     "# kernel: Salt/Fx/W.lean::free_c_isFree\nSalt/Fx/Main.lean::free_c\torder\tfree\n", ""),
    ("RIDER receipt: the line with no declaration removed", fr.BASELINE,
     "# kernel: Salt/Fx/W.lean::ride_gone_isFree\nSalt/Fx/Gone.lean::ride_gone\trider\tfree\n", ""),
    ("RIDER baseline: a `free` line without its comment (no mark changes)", fr.BASELINE,
     "# kernel: Salt/Fx/W.lean::uncond_plain_isFree\n", ""),
]


def self_test() -> int:
    errs = check_fixture(dict(FIXTURE)) + check_ends() + check_arrows() + check_shadows() + premise_list_stops()
    if errs:
        print("SELF-TEST FAIL (clean fixture):"); [print("  " + e) for e in errs]; return 1
    print("clean fixture: %d names, every KIND arm landed as expected" % len(EXPECT))
    killed = 0
    for label, f, old, new in MUTANTS:
        fx = dict(FIXTURE)
        assert old in fx[f], "mutant anchor missing: " + label
        fx[f] = fx[f].replace(old, new, 1)
        e = check_fixture(fx)
        status = "KILLED" if e else "SURVIVED"
        killed += bool(e)
        print("  mutant %-62s %s%s" % (label[:62], status, (" (" + e[0][:60] + ")") if e else ""))
    # the twin arm: a marked key whose short name is declared twice in its file (two namespaces) refuses the build
    fx = dict(FIXTURE)
    fx["Salt/Fx/Main.lean"] += "namespace Salt.Fy\ntheorem free_c : True := trivial\nend Salt.Fy\n"
    base, _bad = baseline_rows(fx.pop(fc.BASELINE, "")); fx.pop(PREMISES)
    del fx[fr.BASELINE]
    try:
        build(fx, sorted(q for q in fx if q.endswith("All.lean")), base)
        twin = "NOT REFUSED"
    except AmbiguousBaselineKey as e:
        twin = str(e)
    twin_ok = twin == "Salt/Fx/Main.lean::free_c is Salt.Fx.free_c and Salt.Fy.free_c"
    print("twin arm: %s" % ("ok" if twin_ok else "FAIL (%s)" % twin))
    # the same twin on the OTHER marked class (`unread`): the repository's baseline has no `unread` line today,
    # so only this arm reaches that class (kent's read of #946: a refusal kept to `free` survived every other arm)
    fx = dict(FIXTURE)
    fx["Salt/Fx/Main.lean"] += "namespace Salt.Fy\ntheorem free_k : True := trivial\nend Salt.Fy\n"
    base, _bad = baseline_rows(fx.pop(fc.BASELINE, "")); fx.pop(PREMISES)
    del fx[fr.BASELINE]
    try:
        build(fx, sorted(q for q in fx if q.endswith("All.lean")), base)
        twin = "NOT REFUSED"
    except AmbiguousBaselineKey as e:
        twin = str(e)
    utwin_ok = twin == "Salt/Fx/Main.lean::free_k is Salt.Fx.free_k and Salt.Fy.free_k"
    print("twin arm, the `unread` class: %s" % ("ok" if utwin_ok else "FAIL (%s)" % twin))
    main_ok, why = main_refuses_twin(main, sys.modules[__name__], "results_catalogue")
    print("main arm (--check on a twin): %s" % ("ok" if main_ok else "FAIL (%s)" % why))
    ride_ok, why = main_refuses_twin(main, sys.modules[__name__], "results_catalogue", fr.BASELINE)
    print("main arm (--check on a twin of a rider line): %s" % ("ok" if ride_ok else "FAIL (%s)" % why))
    # an UNMARKED class may name two declarations: nothing is marked from it, so nothing is refused
    fx = dict(FIXTURE)
    fx["Salt/Fx/Main.lean"] += "namespace Salt.Fy\ntheorem free_o : True := trivial\nend Salt.Fy\n"
    try:
        untwin_ok = not check_fixture(fx)
    except AmbiguousBaselineKey:
        untwin_ok = False
    print("twin arm, a class that is not marked: %s" % ("ok" if untwin_ok else "FAIL"))
    # the short sha has ONE length whatever git would pick (git picks it from the object count: 8 below 65,536, 9 from there)
    sha_ok, why = short_sha_is_pinned()
    print("short-sha arm: %s" % ("ok" if sha_ok else "FAIL (%s)" % why))
    # the premise list: what must NOT make a line stale (a re-flowed statement, a moved section variable it does not use)
    fx = dict(FIXTURE)
    fx["Salt/Fx/Main.lean"] = fx["Salt/Fx/Main.lean"].replace("∃ x : ℕ,\n    N ≤ x", "∃ x : ℕ, N ≤ x").replace("(unused : ℝ)", "(unused : ℕ)")
    flow_errs = check_fixture(fx) if fx != FIXTURE else ["the fixture did not change"]
    print("premise arm, a re-flowed statement is the same statement: %s" % ("ok" if not flow_errs else "FAIL (%s)" % flow_errs[0]))
    stale_ok, why = main_refuses_stale_premise()
    print("main arm (--check on a moved premise): %s" % ("ok" if stale_ok else "FAIL (%s)" % why))
    # object arm
    oerrs = []
    if objects_for("Salt/Entropy/X.lean", "") != ["entropy"]: oerrs.append("path entropy")
    if "zeros" not in objects_for("Salt/Fx/X.lean", "riemannZeta s = 0"): oerrs.append("symbol zeros")
    if objects_for("Salt/Fx/X.lean", "x ≤ y") != ["other"]: oerrs.append("fallback other")
    if "zeros" in objects_for("Salt/Fx/X.lean", "x ≤ y"): oerrs.append("object mutant: zeros from nothing")
    print("object arm: %s" % ("ok" if not oerrs else oerrs))
    # head arm: the head of a type is read in its own scope, and what stands under an `∃` is no head
    herrs = ["heads(%s) = %s, want %s" % (t, heads(t), w) for t, w in HEADS_ARM if heads(t) != w]
    print("head arm: %s" % ("ok (%d types)" % len(HEADS_ARM) if not herrs else "FAIL (%s)" % "; ".join(herrs)))
    print("mutants killed: %d / %d" % (killed, len(MUTANTS)))
    unread_ok, why = main_refuses_unread(main, sys.modules[__name__], "results_catalogue")
    print("main arm (unknown argument, --help, git failing, nothing listed, control): %s" % ("ok" if unread_ok else "FAIL (%s)" % why))
    verdict_ok, why = main_refuses_stale(main, sys.modules[__name__], "results_catalogue")
    print("main arm (--check current -> 0, stale -> 1): %s" % ("ok" if verdict_ok else "FAIL (%s)" % why))
    here_ok, why = git_reads_this_repository()
    print("git arm (GIT_DIR names no repository): %s" % ("ok" if here_ok else "FAIL (%s)" % why))
    return 0 if killed == len(MUTANTS) and not oerrs and unread_ok and verdict_ok and here_ok and twin_ok and untwin_ok and utwin_ok and main_ok \
        and sha_ok and not flow_errs and stale_ok and ride_ok and not herrs else 1


def short_sha_is_pinned():
    """(ok, why): a page's `%h` keeps 8 digits where git would print 12. The environment asks git for 12 (a config named
    there counts as any clone's own, and a reader's `-c` outranks it); the arm only reads this repository."""
    keys = {"GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "core.abbrev", "GIT_CONFIG_VALUE_0": "12"}
    saved = {k: os.environ.get(k) for k in keys}
    os.environ.update(keys)
    try:
        plain = subprocess.run(["git", "-C", REPO, "log", "-1", "--format=%h"], capture_output=True, text=True).stdout.strip()
        got = git("log", "-1", "--format=%h")
    finally:
        for k, v in saved.items():
            os.environ.pop(k) if v is None else os.environ.__setitem__(k, v)
    if len(plain) != 12: return False, "the arm reaches nothing: git itself printed %d digits, want 12" % len(plain)
    return len(got) == 8, "the short sha has %d digits, want 8" % len(got)


def main_refuses_twin(main_fn, mod, who: str, source=fc.BASELINE):
    """The generator's OWN `main(["--check"])` on the fixture with a twin of a marked key: (ok, why). `mod` is the
    module whose `load_repo`, `load_free_baseline`, `load_premises` and `load_rider_baseline` that generator's `generate` calls;
    all are stubbed for the call and restored after it, the baseline named by `source` to the fixture's, the others to none. `--check` writes nothing, so a mutant here cannot touch the tree.
    ok = rc 2 and the refusal names the key: a `main` that lets the exception out, or a refusal that returns 0,
    fails this arm (both survived every command CI ran before it)."""
    fx = dict(FIXTURE)
    fx["Salt/Fx/Main.lean"] += "namespace Salt.Fy\ntheorem free_c : True := trivial\nend Salt.Fy\n"
    base, _bad = baseline_rows(fx.pop(fc.BASELINE, "")); fx.pop(PREMISES)
    ride, _bad = baseline_rows(fx.pop(fr.BASELINE, ""), fr.BASELINE, parse_riders)
    ledgers = sorted(q for q in fx if q.endswith("All.lean"))
    saved = mod.load_repo, mod.load_free_baseline, mod.load_premises, mod.load_rider_baseline
    mod.load_repo = lambda: (dict(fx), list(ledgers), "fixture")
    mod.load_free_baseline = lambda *a, **k: base if source == fc.BASELINE else {}
    mod.load_premises = lambda *a, **k: {}
    mod.load_rider_baseline = lambda *a, **k: ride if source == fr.BASELINE else {}
    err = io.StringIO()
    try:
        with contextlib.redirect_stderr(err):
            code = main_fn(["--check"])
    except AmbiguousBaselineKey as e:
        return False, "the exception left main: %s" % e
    finally:
        mod.load_repo, mod.load_free_baseline, mod.load_premises, mod.load_rider_baseline = saved
    if code != 2: return False, "rc %s, want 2" % code
    if "%s: %s: " % (who, source) not in err.getvalue() or "Salt/Fx/Main.lean::free_c" not in err.getvalue():
        return False, "the refusal does not name %s, %s and the key: %r" % (who, source, err.getvalue()[:120])
    return True, ""


def main_refuses_stale_premise():
    """This generator's OWN `main(["--check"])` on the fixture with one listed statement moved: (ok, why). rc 2, and the
    refusal names the list and the key. The loaders are stubbed as in main_refuses_twin, and restored."""
    global load_repo, load_free_baseline, load_premises, load_rider_baseline
    saved = load_repo, load_free_baseline, load_premises, load_rider_baseline
    load_repo, load_free_baseline, load_premises, load_rider_baseline = fixture_loaders(
        lambda fx: fx.update({"Salt/Fx/Main.lean": fx["Salt/Fx/Main.lean"].replace("x ≤ 7", "x ≤ 8")}))
    err = io.StringIO()
    try:
        with contextlib.redirect_stderr(err): code = main(["--check"])
    except StalePremiseLine as e:
        return False, "the exception left main: %s" % e
    finally:
        load_repo, load_free_baseline, load_premises, load_rider_baseline = saved
    if code != 2: return False, "rc %s, want 2" % code
    if PREMISES not in err.getvalue() or "Salt/Fx/Main.lean::prem_bare" not in err.getvalue():
        return False, "the refusal does not name the list and the key: %r" % err.getvalue()[:120]
    return True, ""


def fixture_loaders(edit=lambda fx: None):
    """The four loaders of `generate`, over the fixture (`edit` changes it first)."""
    fx = dict(FIXTURE); edit(fx)
    base, _bad = baseline_rows(fx.pop(fc.BASELINE, "")); prem, _pbad = premise_rows(fx.pop(PREMISES)); del fx[fr.BASELINE]
    return (lambda: (dict(fx), sorted(q for q in fx if q.endswith("All.lean")), "fixture"), lambda *a, **k: base, lambda *a, **k: prem, lambda *a, **k: {})


def main_refuses_unread(main_fn, mod, who: str, names=("PAGE",)):
    """The generator's OWN `main`, writing to a scratch directory: (ok, why). An unknown argument is rc 2 and `--help` rc 0, git
    failing (REPO is no repository) and git listing no Lean file are rc 2, each says why, and none of the four writes a page.
    The fifth case is the control: a call that is not refused does write (to the scratch), so the arm can see a write.
    NOT SEEN: a page that is not in `names`; the control would write it into the tree."""
    global REPO, git, load_repo, load_free_baseline, load_premises, load_rider_baseline
    saved, real = (REPO, git), {n: getattr(mod, n) for n in names}
    wrong = []
    # one file is enough to see a write; the headlines need the files of their names, and this generator, whose premise list
    # names its statements, gets the fixture
    one = None if who in ("results_catalogue", "headline_theorems") else "Salt/Brun/N6.lean"
    loaders = load_repo, load_free_baseline, load_premises, load_rider_baseline
    with tempfile.TemporaryDirectory() as d:
        try:
            for n in names: setattr(mod, n, os.path.join(d, n + ".out"))      # an absolute path: os.path.join(REPO, it) is the path
            for label, argv, repo, listing, want, needle in (
                    ("an unknown argument", ["--chek"], saved[0], None, 2, "--chek"),
                    ("--help", ["--help"], saved[0], None, 0, "--check"),
                    ("git fails", [], d, None, 2, "rc 128"),
                    ("git lists no Lean file", [], saved[0], "", 2, "no .lean file"),
                    ("control", [], saved[0], one, 0, "wrote ")):
                if listing == "" and who == "headline_theorems": continue     # it lists no files: its names are its own
                REPO, git = repo, saved[1] if listing is None else (lambda *a, **k: listing)
                if label == "control" and who == "results_catalogue": load_repo, load_free_baseline, load_premises, load_rider_baseline = fixture_loaders()
                said = io.StringIO()
                try:
                    with contextlib.redirect_stderr(said), contextlib.redirect_stdout(said): code = main_fn(argv)
                except SystemExit as e:
                    code = "sys.exit(%s)" % e.code
                except Exception as e:
                    code = "%s left main" % type(e).__name__
                wrote = [n for n in names if os.path.exists(os.path.join(d, n + ".out"))]
                if code != want or needle not in said.getvalue() or bool(wrote) != (label == "control"):
                    wrong.append("%s: rc %s, want %s; wrote %s; it said %r" % (label, code, want, wrote, said.getvalue()[-90:]))
                for n in wrote: os.remove(os.path.join(d, n + ".out"))
        finally:
            REPO, git = saved
            load_repo, load_free_baseline, load_premises, load_rider_baseline = loaders
            for n in names: setattr(mod, n, real[n])
    return not wrong, " | ".join(wrong)


def main_refuses_stale(main_fn, mod, who: str, names=("PAGE",), relax=()):
    """The generator's OWN `main(["--check"])` against a scratch page: (ok, why). Freshly generated -> rc 0; mutated to stale -> rc 1."""
    global REPO, git, load_repo, load_free_baseline, load_premises, load_rider_baseline
    saved, real = (REPO, git), {n: getattr(mod, n) for n in names}
    relaxed = {k: getattr(mod, k) for k, _ in relax}
    one = None if who in ("results_catalogue", "headline_theorems") else "Salt/Brun/N6.lean"
    loaders = load_repo, load_free_baseline, load_premises, load_rider_baseline
    wrong = []
    with tempfile.TemporaryDirectory() as d:
        try:
            for n in names: setattr(mod, n, os.path.join(d, n + ".out"))
            for k, v in relax: setattr(mod, k, v)
            if one is not None: git = lambda *a, **k: one
            if who == "results_catalogue": load_repo, load_free_baseline, load_premises, load_rider_baseline = fixture_loaders()
            with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
                w_rc = main_fn([])
            if w_rc != 0:
                wrong.append("write setup: rc %s, want 0" % w_rc)
            for label, mutate, want in (("current", False, 0), ("stale", True, 1)):
                if mutate:
                    with open(os.path.join(d, names[0] + ".out"), "w", encoding="utf-8") as fh: fh.write("# STALE\n")
                said = io.StringIO()
                try:
                    with contextlib.redirect_stderr(said), contextlib.redirect_stdout(said): code = main_fn(["--check"])
                except SystemExit as e:
                    code = "sys.exit(%s)" % e.code
                except Exception as e:
                    code = "%s left main" % type(e).__name__
                if code != want or (mutate and "stale" not in said.getvalue().lower()):
                    wrong.append("%s: rc %s, want %s; it said %r" % (label, code, want, said.getvalue()[-90:]))
        finally:
            REPO, git = saved
            load_repo, load_free_baseline, load_premises, load_rider_baseline = loaders
            for n in names: setattr(mod, n, real[n])
            for k, v in relaxed.items(): setattr(mod, k, v)
    return not wrong, " | ".join(wrong)


def git_reads_this_repository():
    """(ok, why): a caller's GIT_DIR (git hands one to every hook) does not turn `git` to another repository."""
    was, os.environ["GIT_DIR"] = os.environ.get("GIT_DIR"), os.path.join(tempfile.gettempdir(), "no-such-repository")
    try:
        n = len(git("ls-files", "--", "scripts").split("\n"))
    except Exception as e:
        return False, "%s: %s" % (type(e).__name__, e)
    finally:
        os.environ.pop("GIT_DIR") if was is None else os.environ.__setitem__("GIT_DIR", was)
    return n > 10, "%d files listed under scripts/" % n


FLAGS = {"--self-test": 0, "--check": 0, "--stdout": 0}     # what a page generator takes -> how many words follow it


def refuse_args(who: str, argv, doc, takes=FLAGS, along={}):
    """None when every argument is known, else the exit code: 0 after --help, 2 for a word that `who` does not take. Asked before
    anything is read: such a word was dropped, and the page was written (`--chek`, and `--help` too). Every flag is a mode of its own
    and stands alone, but for those in `along`, which go with the flag named there: of two modes one was dropped."""
    if "--help" in argv or "-h" in argv:
        print((doc or "").strip()); return 0
    i = 0
    while i < len(argv):
        n = takes.get(argv[i], -1)
        rest = argv[i + 1:i + 1 + max(n, 0)]
        if n < 0 or len(rest) < n or any(w.startswith("--") for w in rest):
            print("%s: %s: %s — nothing is read or written; --help says what it takes"
                  % (who, argv[i], "unknown argument" if n < 0 else "%d word(s) must follow" % n), file=sys.stderr)
            return 2
        i += 1 + n
    seen = [a for a in argv if a in takes]
    modes = [a for a in seen if a not in along]
    lost = [a for a in seen if a in along and along[a] not in seen]
    if len(modes) > 1 or lost:
        print("%s: %s — nothing is read or written" % (who, "one of %s at a time" % ", ".join(modes) if len(modes) > 1
                                                       else "%s goes with %s only" % (lost[0], along[lost[0]])), file=sys.stderr)
        return 2
    return None


def refuse_unread(who: str, e) -> int:
    print("%s: %s — the page is not generated: nothing was read" % (who, e), file=sys.stderr)
    return 2


def refuse_ambiguous(who: str, e) -> int:
    print("%s: %s: a line of a marked class names more than one declaration (%s) — the page is not generated: "
          "the key `path::name` cannot tell them apart" % (who, e.source, e), file=sys.stderr)
    return 2


def main(argv):
    stop = refuse_args("results_catalogue", argv, __doc__)
    if stop is not None: return stop
    if "--self-test" in argv: return self_test()
    try:
        page, rows, rc = generate()
    except AmbiguousBaselineKey as e:
        return refuse_ambiguous("results_catalogue", e)
    except Unread as e:
        return refuse_unread("results_catalogue", e)
    except StalePremiseLine as e:
        print("results_catalogue: %s: %s — the page is not generated: read the statement again, then re-key the line or "
              "delete it" % (PREMISES, e), file=sys.stderr)
        return 2
    if "--check" in argv:
        try:
            cur = open(os.path.join(REPO, PAGE), encoding="utf-8").read()
        except OSError:
            cur = None
        if cur != page:
            print("STALE: %s differs from a fresh generation (%d names); run `%s`" % (PAGE, len(rows), COMMAND))
            return 1
        print("OK: %s is current (%d names)" % (PAGE, len(rows)))
        return 0
    if "--stdout" in argv:
        sys.stdout.write(page); return 0
    with open(os.path.join(REPO, PAGE), "w", encoding="utf-8") as f:
        f.write(page)
    print("wrote %s: %s" % (PAGE, " · ".join("%s %s" % (k, v) for k, v in rc.items())))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
