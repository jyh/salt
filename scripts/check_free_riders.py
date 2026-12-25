#!/usr/bin/env python3
"""check_free_riders.py -- a statement that one of its own constants can satisfy is listed, and a new one is refused.

THE CLASS. `theorem t : ∃ K : ℝ, 0 < K ∧ (e^(-100) ≤ K → P)` exports only the sign of K. A witness K < e^(-100) makes
the antecedent false, so the statement holds whatever P says: its proof may build the K it wants, and the statement
does not export it. scripts/check_free_constants.py reads a constant that is the LAST quantifier; here the constant is
bound first and is used in an antecedent of the body, which that gate does not see.

WHAT IS READ. Every tracked .lean file under Salt/ and SaltC1/, as TEXT, with check_free_constants.py's reader: each
`theorem` and `lemma`, its statement after the first colon outside brackets. The statement is walked from the left:
`∀` binders, antecedents, `∃` binders, and each conjunct. A hypothesis written as a `∀` binder (`(h : 2 ≤ K)`) is an
antecedent: it is known by its type, or by a name `_` or `h…` before the application of a predicate. Four shapes,
for a constant v bound by an `∃`:
  RIDER  an antecedent in the scope of v is a plain relation with v on one side (`E ≤ v`, `v ≤ E`, `<`, `≥`, `>`), and
         names no variable bound by a `∀` after v (that is the ordinary threshold `∃ x₀, ∀ x, x₀ ≤ x → …`; a
         function-valued v is read even so, because a function can be taken large at every argument).
  ORDER  an antecedent is `w ≤ v`, `w < v`, `v ≤ w` or `v < w` (or the same with `2 * v`) for a variable w bound by
         a `∀` after v; a later antecedent H names w and is more than a sign condition; what follows H does not name w; and everything H
         names besides w was chosen before v or together with it, with no `∀` between. `∃ δ₀ R, 0 < δ₀ ∧ ∀ δ ≤ δ₀,
         Door R δ → P`: at a fixed R the door may fail for small δ, and then a small δ₀ satisfies the statement.
  HIDDEN read only when the statement is neither of the two above, and only for a v whose written type is ℝ, ℕ, ℤ, ℚ or
         NNReal: an antecedent H bounds v where no plain relation of the statement shows it. H is opened: past its own `∀` and
         `→`, into each conjunct, and into the fields of a `structure … : Prop` (or `class`) or the body of a `def … : Prop` (or `abbrev`) of this
         tree, three levels deep, with the arguments put in for the parameters. The hidden bound is a relation found
         there with v on one side only, that is no sign condition: `∃ x₀, (∀ b, Base b → Gate x₀ b) → P`, where `Gate`
         has a field `x₀ ≤ b`. An equation with v on one side only is read as well, also when H itself is one (`c = v`),
         and so is `v ≠ E` for an E that is not 0. An equation is dropped where v is held on both sides (and `0 = v` as a sign condition), a `≠` where on either.
         H may name no variable bound by a `∀` after v, and no constant bound after v with a `∀` between (the ORDER
         rule's condition).
         When v stands inside the call of a function (`dist f (twist v) ≤ c`, a cap at a chosen centre), a bound on v
         itself says nothing of the cap: here only a bound whose outermost function at v is the cap's own (`dist`), shown beside H, takes v out
         (`∀ u, dist f (twist v) ≤ dist f (twist u)`: v is a minimiser). A plain relation is read for this case too.
  LATER  read only when the statement is none of the three above. The RIDER rule drops an antecedent that names a
         variable w bound by a `∀` after v: that is the ordinary threshold. Two forms of it are no threshold.
         A ZERO FACTOR: every term of the relation that names such a w is a product with a bare factor or divisor k,
         another constant of the statement's `∃`s that nothing beside shows positive; and v stands in a term that names
         no such w, on one side of the relation only, free on that side. `∃ c k, 0 < c ∧ 0 ≤ k ∧ ∀ T, 2 ≤ c - k * g T →
         P T`: at k = 0 the antecedent is a rider on c.
         A WINDOW: one antecedent is `v ≤ w` or `w ≤ v`, both sides bare names, and another bounds the same w from the
         other side by an E that names neither v nor w, and nothing bound after v but a constant chosen with v, no `∀`
         between. `∃ x₀, ∀ x, x₀ ≤ x → x ≤ X → P x`: at x₀ > X no x passes both. Not read when a conjunct beside is the
         second antecedent at w := v, as strict as it (`0 < δ₀` beside `0 < δ → δ ≤ δ₀`, the ordinary small parameter;
         `g x₀ ≤ X` beside `g x ≤ X`): then v itself passes both, if it is of w's type (a real v under a natural w need not: a miss). Nor when a conjunct bounds v on the side it would
         leave the window by.
  A bound on v in the rider's own direction, written as a conjunct beside it (`1/4 ≤ v` beside `E ≤ v`), takes v out
  of every shape, but for the centre case above. A relation is read as `large side - small side ≥ 0`: it bounds v from
  below where v stands in that with a plus sign and from above where with a minus sign (`-2 ≤ -K` and `0 < 1 - K` bound K
  from above, `1 / K ≤ 1` bounds a K shown positive from below), and only when every other constant of an `∃` in it is itself
  bounded on the side its own sign asks for: `K₂ ≤ K₁` bounds K₁ where K₂ is bounded from below, `5 ≤ K₁ + K₂` where K₂ is
  bounded from above. `K ≤ K`, `0 * K ≤ 1` and a ring of partners bound nothing. An equation is two relations. `5 ≤ g K` and
  `1 ≤ K ^ 2` bound `g K` and `K ^ 2`, not K; an exponential and a cast are read through, and so are a logarithm, a
  square root and a power of a K shown positive. For a structure R only a bound on the part the rider names counts: `5 ≤
  R.x` beside `50 ≤ R.Hlo` does not, a bound on R whole does. A sign condition (`0 < v`, `-v ≤ 0`, `0 < v - 0`) is not such
  a bound; `0 ≤ v - 10` is one.
A statement of any of these shapes is RIDER-SHAPED. That is a shape, not a verdict.

THE BASELINE  scripts/free_riders_baseline.tsv, one rider-shaped statement per line, TAB-separated:
    <tracked .lean path>::<declaration name>  shape  class
  shape: `rider`, `order`, `rider+order`, `hidden` or `later`. class:
    free      a lemma of the corpus proves the statement's exact type from a choice of its constants. The line above
              reads `# kernel: <path>::<lemma>`, and the lemma's statement must hold `type_of% @<declaration name>`;
    unread    rider-shaped, not yet read by a reader. Not a verdict either way;
    ordinary  read by a reader: that constant alone does not satisfy the statement. The line above reads
              `# read: <why>`.
  The file is the census of main at its birth (2026-12-21), and of the shape `hidden` when that was added. It shrinks when a statement is re-stated or deleted.

REFUSALS (each printed with its class; exit 1):
  NEW-RIDER-SHAPED  a rider-shaped statement with no baseline line. Export the bound the rider asks for (a conjunct
                    beside it), or put the constant before the variables; or, when the shape is intended, add its line.
  STALE-BASELINE    a baseline line whose statement is no longer rider-shaped at that path and name: delete the line.
  BAD-BASELINE      a malformed line, an unknown shape or class, a key listed twice, a shape that differs from the one
                    read, a class whose comment is missing, or a `# kernel:` lemma that is not there or does not hold
                    the statement's `type_of%`.
  DUPLICATE-KEY     two rider-shaped statements of one file share a name.

DECLARED LIMITS (printed beside every verdict):
  * TEXT, not elaboration: check_free_constants.py's reading limits hold here too. A bound under a disjunction, a
    negation or an iff is not seen. A HIDDEN bound is not seen under an `∃`, in a structure's parent (`extends`), in a
    definition of mathlib or one written by cases, past the third level, in dot notation, or for a v of no written
    number type.
  * Not seen either: a function type behind an `abbrev`, a relation that needs a `let` written in the statement, a
    definition whose last argument stands in its type (`def G (x : ℕ) : ℕ → Prop`), and an ORDER shape whose conclusion
    names w to no purpose (`P ∧ δ = δ`). Each was planted and passed; none of the four hides a statement of Salt/ at
    b721c53e (a search by another author over its 20,410 theorems and lemmas that are not private).
  * An antecedent that is neither a plain relation nor a HIDDEN bound is not seen, whatever it names: a predicate of a
    chosen structure (`Door R → P`, `(∀ H, R.Hlo ≤ H → …) → P`), a membership (`K ∈ Set.Ici 2`).
  * Definitions are matched by last name and number of explicit arguments; two of one name are both read.
  * Any written bound on v in the rider's direction, however weak, takes v out of the shape, and so does `-10 ≤ 1 / v` beside `0 < v`, which always holds; the same written of a partner that bounds v (`-10 ≤ 1 / w ∧ 0 < w ∧ v ≤ w`) takes v out too. A factor without v is taken
    positive unless it is written with a minus sign (a power of one is taken positive: `(-5) ^ 3`) or names a constant of an `∃`: `5 ≤ A - A * K` is read as a bound from above
    for every A.
  * The shape does not say the statement is free: the rider's other side may depend on v's partners, H may hold for
    every w (`0 ≤ δ ^ 2`), the antecedent may hold at every v shown (`-1 ≤ v` beside `0 < v`), or a conjunct this reader
    does not open may hold v (a named predicate, a `∀`). Such a statement is listed `ordinary`, with
    the reason. THIS GATE kernel-checks no class: it reads that the `# kernel:` lemma is there and names the statement,
    and the lemma's own build checks the rest.
  * A baselined statement edited into another rider-shaped statement of the same shape keeps its line. `hidden` is said only where the statement has no other shape: a hidden bound beside a rider, on whatever constant, is not told. An equation as the antecedent is not read where v is held on both sides, nor a `≠` where on either, though a value inside the bounds may do (`1 / 2 ≤ K ∧ (K ≠ 1 → P)`). For a centre, a bound on the cap's own function at v counts at whatever other argument (`dist f (twist v) 1 ≤ 9` beside a cap at X), and so does one under a `∀` with a premise of its own, or one that the rider itself concludes where its arrow stands under a `∀` or inside a bracket (`T ∧ (cap → D ≤ h ∧ S)`). The centre's function is found only where operators have spaces around them and no bracket wraps the call: `2*dist …` and `-dist …` give the inner function, so a bound on that one answers the cap, and `(dist …)^2` gives none, so nothing answers it, a minimiser included. A cap of two functions (`h v + dist f (twist v) X ≤ c`) is answered by a bound on either. What follows an arrow is not read as shown, also where the rider follows the same arrow: `T → S ∧ K = 3 ∧ (2 ≤ K → P)` is listed. An ORDER threshold written `δ ≤ min δ₀ 1` or `δ ∈ Set.Ioc 0 δ₀` is not read. A bound is read through `Real.exp`, `Real.log`, `Real.sqrt` and a cast as written: one written through `|·|`, `⌈·⌉`, `v * v`, `2 ^ v`, `√` or an opened `log` is not read as a bound on v, and such a statement is listed though it exports one.
  * LATER is a lower bound, but for the places named here where it lists a statement that no choice frees. A window is read for a bare threshold only (`2 * x₀ ≤ x` is not), and the second bound's
    near side is taken to grow with w whatever is written there (`1 / w ≤ E` is read as a bound from above); a conjunct that keeps it open is asked word for word (beside `0 < N₀` with `1 ≤ n → n ≤ N₀`, or `x₀ + 1 ≤ E` between two chosen constants, the statement is listed). A bound
    through two later variables, or under `∨` or `↔`, is not read. A zero factor is read bare, through a cast, a type
    ascription or brackets round it alone (`↑k`, `(k : ℝ)`): `k⁻¹`, `k ^ 2`, `|k|` and `(k + 1)` are not, nor a later variable that anything but a zero factor switches off (`min`, a bounded
    function). Its sign or a numeral bound beside takes it out (`0 < k`, `1 ≤ k`); a bound by a quotient, by another constant or by an equation does not (`1 / 2 ≤ k`, `c ≤ k` or `k = 2 * c` with `0 < c`), nor `k ≠ 0`, `k < 0` or `k ≤ 0`: the statement is listed, though all of these but the last exclude k = 0. A statement of another shape is not read for LATER: its line's class speaks of the constant of the
    shape it is listed with.

Exit: 0 clean, 1 findings, 2 usage or an input that cannot be read.
Usage: python3 scripts/check_free_riders.py [--root DIR] [--list] [--explain] [--self-test]
  --list     print the rider-shaped statements read, in the baseline's first two columns
  --explain  the same, with the constant and the antecedent that make each one rider-shaped
"""
from __future__ import annotations

import argparse
import bisect
import functools
import os
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_free_constants as fc  # noqa: E402  (its reader, reused, not forked)

BASELINE = "scripts/free_riders_baseline.tsv"
SHAPES = ("rider", "order", "rider+order", "hidden", "later")
CLASSES = ("free", "unread", "ordinary")
IDENT = r"[^\W\d][\w'₀-₉]*"
NUMBER = ("ℝ", "ℕ", "ℤ", "ℚ", "Real", "Nat", "Int", "Rat", "NNReal", "ℝ≥0")
ASCII = (("<->", "↔"), ("->", "→"), ("/\\", "∧"), ("\\/", "∨"), (">=", "≥"), ("<=", "≤"), ("!=", "≠"))
NUMERAL = re.compile(r"-?\s*\d+(?:\.\d+)?")
GROWS = ("Real.log", "Real.exp", "Real.sqrt", "Nat.cast", "Int.cast", "Rat.cast")    # a function that grows with its argument
ROOTS = ("Real.log", "Real.sqrt")                          # these where the argument is positive
DEPTH = 3                                                   # how many definitions deep a HIDDEN bound is looked for
ELEMENTARY = ("Real.log", "Real.exp", "Real.sqrt", "Nat.cast", "max", "min")       # v is not "inside a call" of these
PROPS = re.compile(r"^" + fc.ATTR + fc.MODS + r"(structure|class|def|abbrev)\s+(" + fc.NAME + r")", re.M)
FIELD = re.compile(r"^( +)(" + IDENT + r")\s*((?:[({\[][^\n]*?[)}\]]\s*)*):(?!=)", re.M)
WORD = re.compile(r"(?<![\w.'₀-₉])(" + IDENT + r")")
NOT_PLAIN = ("→", "∨", "↔", "∧", "=", "≠", "->", "\\/", "¬", "∀", "∃")


def names(v, text):
    """Does `text` name the variable v? A projection `R.Hlo` names R; `foo.v` does not name v."""
    return re.search(r"(?<![\w.'₀-₉])" + re.escape(v) + r"(?![\w'₀-₉])", text) is not None


def relation(text):
    """(small side, large side) of a plain relation, else None."""
    t = fc.unparen(text)
    if fc.top_holds(t, NOT_PLAIN):
        return None
    depth, cut = 0, []
    for i, ch in enumerate(t):
        depth += ch in fc.OPEN
        depth -= ch in fc.CLOSE
        if depth == 0 and ch in "≤<≥>":
            cut.append(i)
    if len(cut) != 1:
        return None
    a, r, b = t[:cut[0]].strip(), t[cut[0]], t[cut[0] + 1:].strip()
    return (a, b) if r in "≤<" else (b, a)


def is_hypothesis(name, ty):
    """Is `(name : ty)` a hypothesis and not a variable? By its type (a relation, an equation, a `≠`, a `∀`, a `¬`), or, for
    a name `_` or `h…`, by a type that is an application of a predicate (`_ : Door R δ`)."""
    t = fc.unparen(ty)
    if relation(t) or equation(t) or unequal(t) or t[:1] in ("∀", "¬"):
        return True
    return re.match(r"_$|h", name) is not None and len(atoms(t)) > 1 and "→" not in t


def binders(text):
    """([(name, "fun" | "num" | "")], [hypothesis written in the binder]) of a `∀` or `∃` binder text: typed groups and bare
    names in any order (`(K : ℝ) x`), and one relation or type at the end that belongs to the bare names before it."""
    out, rels, parts, bare, i = [], [], [], "", 0
    while i < len(text):
        ch = text[i]
        if ch in "({[⦃":                                    # a group: up to its closing bracket
            depth, j = 0, i
            while j < len(text):
                depth += (text[j] in fc.OPEN) - (text[j] in fc.CLOSE)
                j += 1
                if depth == 0:
                    break
            parts += [text[i + 1:j - 1]] if ch in "({" else []
            i = j
        elif ch in ":≤<≥>∈⊆":                               # `x y : T`, `x ≥ x₀`, `ξ ∈ S`: the rest of the text
            bare += text[i:]
            break
        else:
            bare += ch
            i += 1
    for g in parts + ([bare] if bare.strip() else []):
        c = fc.split_top(g, ":")
        head, ty = (g, "") if c is None else (g[:c], g[c + 1:])
        m = re.match(r"^\s*(" + IDENT + r"(?:\s+" + IDENT + r")*)\s*([≤<≥>])\s*(.+)$", head, re.S)
        if m:
            got = m.group(1).split()
            rels += [f"{n} {m.group(2)} {m.group(3).strip()}" for n in got]
        else:
            got = re.split(r"[∈⊆]", head)[0].split()
        if ty and got and is_hypothesis(got[0], ty):
            rels.append(" ".join(ty.split()))
            continue
        kind = "fun" if "→" in ty else "num" if ty.strip() in NUMBER else ""
        out += [(n, kind) for n in got if re.fullmatch(IDENT, n) and n != "_"]
    return out, rels


def spelled(text):
    """`text` with the ASCII spellings of the connectives and relations (`->`, `/\\`, `<=`) written as symbols."""
    for a, b in ASCII:
        text = text.replace(a, b)
    return re.sub(r"(?<![\w.])forall(?=\s)", "∀", re.sub(r"(?<![\w.])exists(?=\s)", "∃", text))


def top_minus(text):
    """The places of the binary minus signs of `text` outside brackets."""
    t, out, depth = text, [], 0
    for i, ch in enumerate(t):
        depth += (ch in fc.OPEN) - (ch in fc.CLOSE)
        if ch == "-" and depth == 0 and t[:i].strip() and t[:i].rstrip()[-1] not in "+-*/^":
            out.append(i)
    return out


def bare(text):
    """`text` without the brackets round the whole, the type ascription in them and a `↑` before it."""
    while True:
        t = fc.unparen(text)
        c = fc.split_top(t, ":") if t != text.strip() else None
        t = (t if c is None else t[:c]).strip().lstrip("↑").strip()
        if t == text:
            return t
        text = t


def numeral(text):
    """The number `text` writes, with its sign, else None."""
    t = bare(text)
    return float(re.sub(r"\s", "", t)) if NUMERAL.fullmatch(t) else None


def terms(text):
    """[(+1 or -1, term)] of a sum, through brackets, the zeros left out."""
    t, out = bare(text), []
    cut = top_minus(t)
    for i, j in zip([-1] + cut, cut + [len(t)]):
        for n, x in enumerate(fc.split_all_top(t[i + 1:j], "+")):
            x, sign = x.strip(), -1 if n == 0 and i >= 0 else 1
            while x[:1] == "-":
                x, sign = x[1:].strip(), -sign
            b = bare(x)
            if b[:1] == "-" or top_minus(b) or fc.top_has(b, "+"):
                out += [(sign * k, y) for k, y in terms(b)]
            elif x and numeral(b) != 0:
                out.append((sign, b))
    return out


def is_sign(small, large):
    """Does the relation give a sign and no more: 0 on one side, and terms of the one sign on the other (`0 ≤ v`, `-v < 0`,
    `0 < v - 0`)? `0 ≤ v - 10` is a bound on v, and so is `v ≤ 0`."""
    a, b = terms(small), terms(large)
    return bool(a or b) and (not a and all(k == 1 for k, _x in b) or not b and all(k == -1 for k, _x in a))


def leaves(v, text, sure, own):
    """[(+1 or -1, leaf)]: the parts of v that `text` is made of, and whether it grows or falls with each. Read: sums, products
    and quotients, and GROWS. A factor without v is taken positive, unless its terms all carry a minus sign; a 0 leaves
    nothing. v below a `/` or under a power, the argument of ROOTS when it names a constant whole, and a factor that names another constant of `own`, are read
    when they stand in `sure`, the texts shown to be positive. Any other term that names v (`g v`, `v ^ 2`, `v * v`) is a leaf by itself: what bounds it says nothing of v."""
    return [(s * k, x) for s, t in terms(text) if names(v, t) for k, x in factors(v, t, sure, own)]


def factors(v, t, sure, own):
    """leaves() of one term."""
    whole, ops, last, depth = [(1, " ".join(t.split()))], [], 0, 0
    if t in parts_of(v, t):
        return whole
    for i, ch in enumerate(t + "*"):
        depth += (ch in fc.OPEN) - (ch in fc.CLOSE)
        if depth == 0 and ch in "*/":
            ops.append((t[last - 1] if last else "*", bare(t[last:i])))
            last = i + 1
    if len(ops) > 1:
        signs = [{k for k, _y in terms(x)} for _o, x in ops if not names(v, x)]
        if set() in signs:                                  # a factor 0
            return []
        sign = -1 if signs.count({-1}) % 2 else 1
        with_v = [(o, x) for o, x in ops if names(v, x)]
        partners = [x for _o, x in ops if not names(v, x) and any(names(n, x) for n in own)]
        if len(with_v) > 1 or not sure.issuperset(partners) or with_v[0][0] == "/" and with_v[0][1] not in sure:
            return whole
        return [(-sign * k if with_v[0][0] == "/" else sign * k, x) for k, x in leaves(v, with_v[0][1], sure, own)]
    power = fc.split_all_top(t, "^")
    if len(power) == 2 and not names(v, power[1]) and bare(power[0]) in sure:
        n = numeral(power[1])
        return [] if n == 0 else [(-k if bare(power[1])[:1] == "-" else k, x) for k, x in leaves(v, power[0], sure, own)]
    at = atoms(t)
    if len(at) != 2 or at[0] not in GROWS or at[0] in ROOTS and bare(at[1]) not in sure and any(n in parts_of(n, at[1]) for n in own):
        return whole
    return leaves(v, at[1], sure, own)


def groups(text):
    """[(opening bracket, inside)] of the outermost bracket groups."""
    out, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch in fc.OPEN:
            start = i if depth == 0 else start
            depth += 1
        elif ch in fc.CLOSE:
            depth -= 1
            if depth == 0:
                out.append((text[start], text[start + 1:i]))
    return out


def atoms(text):
    """The words of an application: split at white space outside brackets."""
    out, cur, depth = [], "", 0
    for ch in text + " ":
        depth += (ch in fc.OPEN) - (ch in fc.CLOSE)
        if ch.isspace() and depth == 0:
            out += [cur] if cur else []
            cur = ""
        else:
            cur += ch
    return out


def corpus_props(flats):
    """{last name: [(explicit parameters, [proposition])]} of every `structure`/`class`/`def`/`abbrev` … : Prop."""
    table = {}
    for flat in map(spelled, flats):
        stops = sorted([m.start() for m in fc.DECL.finditer(flat)] + [m.start() for m in fc.STOP.finditer(flat)] + [len(flat)])
        for m in PROPS.finditer(flat):
            sig = flat[m.end():stops[bisect.bisect_right(stops, m.start())]]
            c = fc.split_top(sig, ":")
            if c is None:
                continue
            rest = sig[c + 1:]
            if m.group(1) in ("structure", "class"):
                w = re.match(r"\s*Prop\s+where\b", rest)
                heads = list(FIELD.finditer(rest, w.end())) if w else []
                heads = [h for h in heads if len(h.group(1)) == min(len(x.group(1)) for x in heads)]
                ends = [h.start() for h in heads[1:]] + [len(rest)]
                props = [rest[h.end():e] for h, e in zip(heads, ends)]
            else:
                w = re.match(r"\s*Prop\s*:=", rest)
                props = [rest[w.end():]] if w else []
            if props:
                ps = []
                for o, g in groups(sig[:c]):
                    k = fc.split_top(g, ":")
                    ps += (g if k is None else g[:k]).split() if o == "(" else []
                table.setdefault(m.group(2).split(".")[-1], []).append((ps, [" ".join(x.split()) for x in props]))
    return table


def head_of(text):
    """`text` before its first quantifier outside brackets: a quantifier takes the rest of the text, so only a connective
    that stands in here joins the whole."""
    depth = 0
    for i, ch in enumerate(text):
        depth += (ch in fc.OPEN) - (ch in fc.CLOSE)
        if depth == 0 and ch in "∀∃":
            return text[:i]
    return text


def goals(text, bound=frozenset()):
    """[(a proposition the text yields, the names bound on the way)]: past `∀` and `→`, and in each conjunct."""
    t = fc.unparen(text)
    if t[:1] == "∀":
        k = fc.split_top(t, ",")
        return [] if k is None else goals(t[k + 1:], bound | {n for n, _k in binders(t[1:k])[0]})
    head = head_of(t)
    if not head or fc.top_holds(head, ("↔",)):
        return []
    k = fc.split_top(head, "→")
    if k is not None:
        return goals(t[k + 1:], bound)
    if fc.top_holds(head, ("∨",)):
        return []
    parts, out = fc.split_all_top(t, "∧"), []
    if len(parts) == 1:
        return [(t, bound)]
    for i, p in enumerate(parts):
        if p.strip()[:1] in ("∀", "∃"):                     # a quantifier takes the rest of the text
            return out + goals("∧".join(parts[i:]), bound)
        out += goals(p, bound)
    return out


def opened(text, table, level=DEPTH, bound=frozenset()):
    """[((small, large), names bound on the way, definitions gone through)] for every relation the text yields."""
    out = []
    for g, b in goals(text, bound):
        r, at, two, off = relation(g), atoms(g), equation(g), unequal(g)
        if r or two or off:
            out.append((r or two or off, b, ("=",) if two else ("≠",) if off else ()))
        elif at and level:
            name = at[0].split(".")[-1]
            for ps, props in table.get(name, []):
                if len(ps) == len(at) - 1:
                    put = {p: f"({fc.unparen(a)})" for p, a in zip(ps, at[1:])}
                    for p in props:
                        said = WORD.sub(lambda m: put.get(m.group(1), m.group(1)), p)
                        out += [(q, x, (name,) + way) for q, x, way in opened(said, table, level - 1, b)]
    return out


def callers(v, text):
    """The functions v stands inside a call of; empty when v is reached through arithmetic alone."""
    t = fc.unparen(text)
    if not names(v, t) or t == v:
        return set()
    out = set().union(*(callers(v, g) for _o, g in groups(t)))
    at = atoms(t)
    for i, a in enumerate(at):
        j = i
        while j and not re.search(r"[-+*/^·,∑∏∫|‖]$", at[j - 1]):
            j -= 1
        f = at[j].lstrip("|‖")
        if j < i and names(v, a) and re.match(IDENT, f) and f not in ELEMENTARY:
            out.add(f)
    return out


def outer_call(v, text):
    """The outermost function that v stands inside a call of, in each place: `dist` in `3 * (dist f (twist v) X)`, not
    `twist`. Arithmetic, brackets and the ELEMENTARY functions are gone through, where operators have spaces around them
    (`2*dist …` gives `twist`, `(dist …)^2` nothing: declared limits)."""
    t = fc.unparen(text)
    if not names(v, t) or t == v:
        return set()
    out, at = set(), atoms(t)
    for i, a in enumerate(at):
        if not names(v, a):
            continue
        j = i
        while j and not re.search(r"[-+*/^·,∑∏∫|‖]$", at[j - 1]):
            j -= 1
        f = at[j].lstrip("|‖")
        if j < i and re.match(IDENT, f) and f not in ELEMENTARY:
            out.add(f)
        elif a.strip("|‖") != t:
            out |= outer_call(v, a.strip("|‖"))
    return out


def hidden(ant, scope, exported, beside, table, own=()):
    """[(v, reason)] for every number constant of an `∃` that the antecedent bounds where the statement does not show it."""
    pos = {n: i for i, (_k, n, _f) in enumerate(scope)}
    ev = [(n, i) for n, i in pos.items() if scope[i][0] == "E" and scope[i][2] == "num" and names(n, ant)]
    out = []
    for (small, large), bound, way in opened(ant, table) if ev else []:
        sign, way = "".join(x for x in way if x in "=≠") or "≤", tuple(x for x in way if x not in "=≠")
        for v, i in ev:
            if v in bound:
                continue
            later = [j for n, j in pos.items() if j > i and n not in bound and names(n, ant)]
            if any(scope[j][0] == "A" or any(scope[m][0] == "A" for m in range(i, j)) for j in later):
                continue
            for side, mine, other in (("lower", large, small), ("upper", small, large)):
                if not names(v, mine) or names(v, other) or is_sign(small, large):
                    continue
                inside = callers(v, mine)
                if sign == "≠" and re.fullmatch(r"\(?\s*0\s*(:[^()]*)?\)?", other):
                    continue                                # `K ≠ 0 → P`: beside `0 < K` it always holds
                if sign != "≤":       # `K = 3 → P`: another K will do unless K is held on both sides; `K ≠ 1 → P` asks for K = 1
                    free = (all if sign == "≠" else any)(free_side(v, d, exported, mine, beside, own) for d in ("lower", "upper"))
                elif inside:
                    said = [r[side == "lower"] for y in beside for x in shown_parts(y) for r, _b, w in opened(x, {}) if w != ("≠",)]
                    free = not any(outer_call(v, mine) & outer_call(v, x) for x in said)
                else:
                    free = free_side(v, side, exported, mine, beside, own)
                if free:
                    out.append((v, " ".join(f"{small} {sign} {large}".split()) + (f" (inside {'.'.join(way)})" if way else "")))
    return out


def conjuncts(text):
    """The conjuncts of an antecedent. A `∨` or a `↔` outside brackets binds looser than `∧`, and a quantifier takes the
    rest of the text, so `∀ k, A ∧ B` and `A ∧ B ∨ C` are one part each."""
    t = fc.unparen(text)
    parts = fc.split_all_top(t, "∧")
    for i, p in enumerate(parts):
        if p.strip().lstrip("¬ ")[:1] in ("∀", "∃"):
            parts = parts[:i] + ["∧".join(parts[i:])]
            break
    return [t] if any(fc.top_holds(p, ("∨", "↔")) for p in parts if p.strip().lstrip("¬ ")[:1] not in ("∀", "∃")) else parts


def walk(text, scope, exported, ants, out, beside=(), table=None):
    """Walk one proposition. scope: [(kind 'A'|'E', name, "fun" | "num" | "")] in binding order; exported: [(small,
    large)] conjuncts beside and above, and beside: their texts; ants: the antecedents met so far, a hypothesis written
    in a `∀` binder among them; out: {(shape, v, antecedent)};
    table: corpus_props."""
    t = fc.unparen(text)
    ants = list(ants)
    while True:
        t = fc.unparen(t)
        if t[:1] in ("∀", "∃"):
            k = fc.split_top(t, ",")
            if k is None:
                return
            got, rels = binders(t[1:k])
            kind, t = ("A" if t[0] == "∀" else "E"), t[k + 1:].strip()
            scope = scope + [(kind, n, f) for n, f in got]
            if kind == "A":
                for r in rels:
                    ants.append(r)
                    judge(ants, scope, exported, t, out, beside, table)
                continue
            # `A → B ∧ ∀ x, C` is an arrow, and `A ∧ B ∧ ∀ x, P → Q` a conjunction whose last part is the quantifier's
            arrow = fc.split_top(head_of(fc.unparen(t)), "→") is not None
            parts = [t] if arrow else conjuncts(t)
            here = exported + [r for r in (relation(x) for x in rels + parts) if r]
            for p in parts:
                if relation(p) is None:                     # `¬ (…)` ends the walk by itself; `¬ T → …` is an arrow
                    walk(p, scope, here, ants, out, [*beside, *rels, *parts], table)
            return
        a = fc.split_top(head_of(t), "→")
        if a is None:
            for c in (conjuncts(t) if fc.top_has(t, "∧") else []):
                if c != t and re.search(r"[∀∃→]", c):
                    walk(c, scope, exported, ants, out, beside, table)
            return
        for c in conjuncts(t[:a]):
            ants.append(" ".join(c.split()))
            judge(ants, scope, exported, t[a + 1:], out, beside, table)
        t = t[a + 1:].strip()


def equation(text):
    """(left side, right side) of a plain equation, else None."""
    t = fc.unparen(text)
    two = [x.strip() for x in fc.split_all_top(t, "=")]
    return tuple(two) if len(two) == 2 and all(two) and not fc.top_holds(t, ("→", "∨", "↔", "∧", "≠", ":=", "≤", "<", "≥", ">", "¬", "∀", "∃")) else None


def unequal(text):
    """(left side, right side) of a plain `a ≠ b`, else None."""
    t = fc.unparen(text)
    two = [x.strip() for x in fc.split_all_top(t, "≠")]
    return tuple(two) if len(two) == 2 and all(two) and not fc.top_holds(t, [x for x in NOT_PLAIN if x != "≠"] + ["≤", "<", "≥", ">"]) else None


def parts_of(v, text):
    """The parts of v that `text` names: `v` whole, or a projection `v.Hlo`."""
    return {m.group(0) for m in re.finditer(r"(?<![\w.'₀-₉])" + re.escape(v) + r"(?:\.[\w'₀-₉]+)*(?![\w'₀-₉])", text)}


def shown_parts(text):
    """The conjuncts that a text written beside an antecedent shows. None when an arrow joins the whole: what follows it
    is concluded, the rider's own conclusion included. A text under `∨` or `↔` is one part, which is no relation. An arrow
    under a `∀` or inside a bracket is not seen here (a declared limit)."""
    return [] if fc.split_top(head_of(fc.unparen(text)), "→") is not None else conjuncts(text)


@functools.lru_cache(maxsize=64)
def positive(shown):
    """The texts that `shown`, a tuple of propositions, shows to be positive: `0 < x`, `1 ≤ x`, `x = 3`."""
    out = set()
    for c in shown:
        for x in shown_parts(c):
            r, two = relation(x), equation(x)
            for a, b in [r] if r else [two, two[::-1]] if two else []:
                n = numeral(a)
                if n is not None and (n > 0 or n == 0 and r and fc.top_has(fc.unparen(x), "<>")):
                    out.add(bare(b))
    return frozenset(out)


@functools.lru_cache(maxsize=64)
def bounds(exported, shown, own):
    """{(leaf, side)}: every leaf that something shown bounds, with the side; the least set closed under one rule. A fact is a
    set of leaves with the sign each has in `large side - small side`, which is `≥ 0`: a leaf with + is bounded from below,
    one with - from above, when every other leaf is bounded on the side its own sign asks for. `K₂ ≤ K₁` bounds K₁ from
    below only where K₂ is bounded from below, and a ring of such facts bounds nothing. A leaf with both signs is not
    bounded by that fact. An equation is two facts, a sign condition none."""
    pins = [e for c in shown for x in shown_parts(c) for e in (equation(x),) if e]
    facts, held = [], set()
    for small, large in [*exported, *pins, *(e[::-1] for e in pins)]:
        f = {}
        for n in () if is_sign(small, large) else own:
            for k, x in leaves(n, large, positive(shown), own) + [(-k, x) for k, x in leaves(n, small, positive(shown), own)]:
                f.setdefault(x, set()).add(k)
        facts.append(f)
    while True:
        new = {(x, "lower" if k == 1 else "upper") for f in facts for x in f if len(f[x]) == 1 for k in f[x]
               if all(is_held(y, "upper" if e == 1 else "lower", held) for y in f if y != x for e in f[y])}
        if new <= held:
            return held
        held |= new


def is_held(leaf, side, held):
    """Is the leaf bounded on that side, given the set `held`? What is held of `R` counts for `R.Hlo`, what is held of `R.x`
    does not, and what is held of K says nothing of `g K`."""
    return any((leaf[:i], side) in held for i in [len(leaf)] + [m.start() for m in re.finditer("[.]", leaf)])


def free_side(v, side, exported, mine, shown, own):
    """True when nothing shown beside the antecedent bounds `mine` through v on that side by more than its sign. exported:
    the relations beside it; shown: the texts, read for equations and for what is positive; own: the constants of the
    statement's `∃`s, v among them."""
    want, held = leaves(v, mine, positive(tuple(shown)), own), bounds(tuple(exported), tuple(shown), tuple(own))
    other = {"lower": "upper", "upper": "lower"}[side]
    return not want or not all(is_held(x, side if k == 1 else other, held) for k, x in want)


def squeezed(text):
    """`text` bare and without white space, for comparing two written sides."""
    return re.sub(r"\s+", "", bare(text))


def is_strict(text):
    """Is the plain relation written with `<` or `>`?"""
    t, depth = fc.unparen(text), 0
    for ch in t:
        depth += (ch in fc.OPEN) - (ch in fc.CLOSE)
        if depth == 0 and ch in "≤<≥>":
            return ch in "<>"
    return False


def switched_off(v, r, later, own, shown):
    """LATER, the zero factor. The constants that take every variable of `later` out of the relation r when they are 0:
    each term that names one is a product with a bare factor or divisor k, a constant of `own` other than v that `shown`
    does not show positive. [] when one such term has no k, or when v stands in no term that stays."""
    ks, sure, stays = set(), positive(tuple(shown)), False
    for side in r:
        for _s, term in terms(side):
            if not any(names(w, term) for w in later):
                stays = stays or names(v, term)
                continue
            ops, last, depth = [], 0, 0
            for i, ch in enumerate(term + "*"):
                depth += (ch in fc.OPEN) - (ch in fc.CLOSE)
                if depth == 0 and ch in "*/":
                    ops.append(bare(term[last:i]))
                    last = i + 1
            k = [x for x in ops if x in own and x != v and x not in sure]
            if len(ops) < 2 or not k:
                return []
            ks.update(k)
    return sorted(ks) if stays else []


def window(ants, scope, pos, v, i, exported, beside, own):
    """LATER, the window. [the two antecedents, written `A ∧ B`] for a constant v at place i of the scope: one antecedent
    is `v ≤ w` or `w ≤ v`, both sides bare names, w bound by a `∀` after v; the other bounds the same w from the other
    side, and the newest antecedent is one of the two. The other's far side names neither v nor w; it names nothing bound
    after v but a constant chosen with v, no `∀` between. Not when a conjunct beside is that other antecedent at w := v
    (then v itself passes both, if it is of w's type), nor when one bounds v on the side v would leave the window by."""
    out, rels = [], [(a, relation(a)) for a in ants]
    for a, r in rels:
        if not r:
            continue
        small, large = bare(r[0]), bare(r[1])
        for w, below in ((large, True), (small, False)):   # v ≤ w: v below  |  w ≤ v: v above
            if (small if below else large) != v or w not in pos or pos[w] <= i or scope[pos[w]][0] != "A":
                continue
            for b, q in rels:
                if b == a or not q or ants[-1] not in (a, b):
                    continue
                near, far = (q[0], q[1]) if below else (q[1], q[0])
                if not names(w, near) or names(w, far) or names(v, near) or names(v, far):
                    continue
                used = [pos[n] for n in pos if n not in (v, w) and names(n, b) and pos[n] > i]
                if any(scope[j][0] == "A" or any(scope[m][0] == "A" for m in range(i, j)) for j in used):
                    continue
                at_v = tuple(squeezed(WORD.sub(lambda m: v if m.group(1) == w else m.group(1), x)) for x in q)
                passes = any(tuple(map(squeezed, e)) == at_v and (is_strict(x) or not is_strict(b))
                             for x in beside for e in (relation(x),) if e)
                if passes or not free_side(v, "upper" if below else "lower", exported, v, beside, own):
                    continue
                out.append(f"{a} ∧ {b}")
    return out


def judge(ants, scope, exported, rest, out, beside=(), table=None):
    """Read the newest antecedent: a rider on an `∃`-bound v, the H of an ORDER shape, a HIDDEN bound, or a LATER form?"""
    ant = ants[-1]
    out.update(("hidden", v, why) for v, why in hidden(ant, scope, exported, beside, table or {},
                                                          [n for k, n, _f in scope if k == "E"]))
    pos = {}
    for i, (_k, n, _f) in enumerate(scope):
        pos[n] = i                                          # the innermost binding of a name wins
    ev = [(n, i, scope[i][2]) for n, i in pos.items() if scope[i][0] == "E"]
    own = [n for n, _i, _f in ev]
    r = relation(ant)
    if r:
        for v, i, fun in ev:
            out.update(("later", v, why) for why in window(ants, scope, pos, v, i, exported, beside, own))
            later = [n for n, j in pos.items() if j > i and scope[j][0] == "A"]
            if fun != "fun" and any(names(n, ant) for n in later):
                off = switched_off(v, r, [n for n in later if names(n, ant)], own, beside)
                for side, mine, other in (("lower", r[1], r[0]), ("upper", r[0], r[1])) if off else ():
                    if names(v, mine) and not names(v, other) and free_side(v, side, exported, mine, beside, own):
                        out.add(("later", v, f"{ant} (at {', '.join(off)} = 0)"))
                continue
            for side, mine, other in (("lower", r[1], r[0]), ("upper", r[0], r[1])):
                if not names(v, mine) or names(v, other) or not free_side(v, side, exported, mine, beside, own):
                    continue
                if fun != "num" or is_sign(*r) or not callers(v, mine):     # a number inside a call is HIDDEN's centre case
                    out.add(("rider", v, ant))
    for past in ants[:-1]:
        q = relation(past)
        if not q:
            continue
        for v, i, _fun in ev:
            for side, mine, w in (("lower", q[1], q[0]), ("upper", q[0], q[1])):
                w = fc.unparen(w)
                if w not in pos or scope[pos[w]][0] != "A" or pos[w] < i:
                    continue
                if not names(w, ant) or names(w, rest) or leaves(v, mine, positive(tuple(beside)), own) != [(1, v)] or not free_side(v, side, exported, mine, beside, own):
                    continue
                if r and is_sign(*r) and w in (bare(r[1]), bare(r[0]).lstrip("- ")):
                    continue
                used = [pos[n] for n in pos if n not in (v, w) and names(n, ant) and pos[n] > i]
                if any(scope[j][0] == "A" or any(scope[m][0] == "A" for m in range(i, j)) for j in used):
                    continue
                out.add(("order", v, ant))


def rider_shape(sig, table=None):
    """(shape or None, sorted reasons) for the text after a theorem's name. `hidden` is said only where there is neither a
    rider nor an order shape, and `later` only where there is none of the three; the reasons are those of the shape said."""
    _b, concl = fc.statement(spelled(sig))
    if concl is None or "∃" not in concl:
        return None, []
    out = set()
    walk(concl, [], [], [], out, (), table)
    got = {s for s, _v, _a in out}
    said = [s for s in ("rider", "order") if s in got] or [s for s in ("hidden", "later") if s in got][:1]
    return ("+".join(said) or None), sorted(x for x in out if x[0] in said)


def read_tree(root):
    """-> ({key: (shape, line, reasons)}, [duplicate keys], files read, theorems read)."""
    found, dups, n_thm = {}, [], 0
    files, flats = fc.tracked(root), {}
    for f in files:
        try:
            with open(os.path.join(root, f), encoding="utf-8") as fh:
                flats[f] = fc.strip_comments(fh.read())
        except OSError as e:
            print(f"check_free_riders: cannot read {f}: {e}", file=sys.stderr)
            sys.exit(2)
    table = corpus_props(flats.values())
    for f in files:
        for name, line, sig in fc.theorems(flats[f]):
            n_thm += 1
            shape, why = rider_shape(sig, table)
            if shape:
                key = f"{f}::{name}"
                if key in found:
                    dups.append((key, line))
                else:
                    found[key] = (shape, line, why)
    return found, dups, len(files), n_thm


def kernel_lemma(root, ref, target, files=None):
    """None when `ref` (`path::lemma`) is a tracked lemma whose statement is `type_of% @target`, or a conjunction with that
    as one part; else what is wrong. files: the tracked files, when the caller has them."""
    path, _, lemma = ref.partition("::")
    if path not in (fc.tracked(root) if files is None else files):
        return f"`{path}` is not a tracked file"
    with open(os.path.join(root, path), encoding="utf-8") as fh:
        hits = [sig for n, _l, sig in fc.theorems(fc.strip_comments(fh.read())) if n == lemma]
    if not hits:
        return f"`{path}` has no theorem `{lemma}`"
    said = [re.fullmatch(r"type_of%\s*@?([\w.'₀-₉]+)", fc.unparen(x)) for x in conjuncts(fc.statement(hits[0])[1] or "")]
    return None if any(m and m.group(1).split(".")[-1] == target for m in said) else f"`{lemma}` does not state `type_of% @{target}`"


def load_baseline(root, kernels=True):
    """-> ({key: (shape, class, line number)}, [(line number, message)]). `kernels=False` parses only: the `# kernel:`
    lemma is not looked up. The catalogues read the file that way; this gate's own run looks every lemma up."""
    rows, bad, above, files = {}, [], "", set(fc.tracked(root)) if kernels else set()
    p = os.path.join(root, BASELINE)
    if not os.path.exists(p):
        return rows, [(0, f"{BASELINE} is missing")]
    with open(p, encoding="utf-8") as fh:
        lines = fh.read().split("\n")
    for i, ln in enumerate(lines, 1):
        if not ln or ln.startswith("#"):
            above = ln
            continue
        c, note, above = ln.split("\t"), above, ""
        if len(c) != 3 or "::" not in c[0]:
            bad.append((i, f"expected `path::name TAB shape TAB class`: {ln[:100]}"))
            continue
        if c[1] not in SHAPES or c[2] not in CLASSES:
            bad.append((i, f"unknown shape or class: {c[1]} {c[2]}"))
            continue
        if c[0] in rows:
            bad.append((i, f"listed twice: {c[0]}"))
            continue
        rows[c[0]] = (c[1], c[2], i)
        want = {"free": "# kernel: ", "ordinary": "# read: "}.get(c[2])
        if want and not (note.startswith(want) and note[len(want):].strip()):
            bad.append((i, f"class `{c[2]}` needs a `{want.strip()}` comment on the line above: {c[0]}"))
        elif c[2] == "free" and kernels:
            wrong = kernel_lemma(root, note[len(want):].strip(), c[0].split("::")[1], files)
            if wrong:
                bad.append((i, f"{c[0]}: the `# kernel:` lemma: {wrong}"))
    return rows, bad


LIMITS = [
    "  LIMITS: text, not elaboration (check_free_constants.py's reading limits hold); a bound under a disjunction, a negation",
    "    or an iff is not seen, nor a hidden one under an `∃`, in a parent structure, in mathlib's definitions, in one written by cases, in dot notation or past three",
    "    levels; a hidden bound is read only for a constant whose number type is written, and told only where the statement has no other shape; definitions are matched by last name and number of arguments; an antecedent that is no plain relation and no hidden bound (`Door R`, `∀ H, R.Hlo ≤ H → …`, `∀ n, 2 ≤ f n`) and a",
    "    membership (`K ∈ S`) are not seen, and that is the largest unseen class; a function type behind an `abbrev`, a",
    "    `let`, a definition of type `ℕ → Prop` and a conclusion that names the ORDER variable idly are not seen; an ORDER threshold written `min δ₀ 1` or `δ ∈ Set.Ioc 0 δ₀` is not read; any written",
    "    bound on the constant in the rider's direction, or on a partner that bounds it there, however weak, takes it out (a factor without the constant is taken positive), but one written through `|·|`, `⌈·⌉`, `K * K`, `2 ^ K`, `√` or an opened `log` is not read; an equation as antecedent is not read where the constant is held on both sides, nor a `≠` where on either; for a centre a bound on the same function at another argument counts, and so does one under a `∀` with a premise, or one that the rider itself concludes where its arrow stands under a `∀` or inside a bracket; the centre's function is found only where operators have spaces and no bracket wraps the call (`2*dist …` gives the inner function, `(dist …)^2` none), and a cap of two functions is answered by a bound on either; what follows an arrow is not read as shown, also where the rider follows the same arrow; the shape is not a verdict, and this gate kernel-checks no",
    "    class (it reads that a `# kernel:` lemma is there and names the statement); a baselined statement edited into another of the same shape keeps its line;",
    "    LATER is a lower bound: a bare threshold only, the second bound's near side taken to grow with the variable, a bare zero factor only (read through a cast; listed also beside `k ≠ 0`, `k < 0` or `1 / 2 ≤ k`, and a window beside a conjunct that keeps it open in other words),",
    "    nothing under `∨` or `↔` or through two later variables, and no statement that has another shape.",
]


def check(root):
    found, dups, n_files, n_thm = read_tree(root)
    rows, bad = load_baseline(root)
    findings = [(BASELINE, i, "BAD-BASELINE", msg) for i, msg in bad]
    for key, line in dups:
        findings.append((key.split("::")[0], line, "DUPLICATE-KEY",
                         f"a second rider-shaped statement named {key.split('::')[1]} in this file"))
    for key, (shape, line, why) in sorted(found.items()):
        if key not in rows:
            _s, v, ant = why[0]
            findings.append((key.split("::")[0], line, "NEW-RIDER-SHAPED",
                             f"{key.split('::')[1]} ({shape}): its own constant `{v}` can make the antecedent `{ant[:90]}` "
                             f"fail; export the bound beside it, or add `{key}\\t{shape}\\t<class>` to {BASELINE}"))
        elif rows[key][0] != shape:
            findings.append((BASELINE, rows[key][2], "BAD-BASELINE", f"{key} is listed `{rows[key][0]}` and reads `{shape}`"))
    for key, (_shape, _cls, i) in sorted(rows.items()):
        if key not in found:
            findings.append((BASELINE, i, "STALE-BASELINE", f"{key} is no longer rider-shaped at that path and name: delete the line"))
    by_class = {c: sum(1 for r in rows.values() if r[1] == c) for c in CLASSES}
    by_shape = {s: sum(1 for v in found.values() if v[0] == s) for s in SHAPES}
    summary = (f"files {n_files} | theorems and lemmas {n_thm} | rider-shaped {len(found)} ("
               + ", ".join(f"{s} {by_shape[s]}" for s in SHAPES) + f") | baseline {len(rows)} ("
               + ", ".join(f"{c} {by_class[c]}" for c in CLASSES) + ")")
    return findings, summary, found, rows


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


FIXTURE = """namespace Fx
/-- docstring: theorem in_prose : ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P) -/
theorem pearl (A : ℝ) : ∃ (ε : ℚ) (Ks C : ℝ), 0 < ε ∧ 0 < Ks ∧ 0 < C ∧ (Real.exp (-100) ≤ Ks → ∃ R : Reg, Q R C) := sorry
theorem pearl_arrow : ∃ K : ℝ, 0 < K ∧ (R0 → 2 ≤ K → P) := sorry
theorem exported : ∃ Ks : ℝ, 0 < Ks ∧ Real.exp (-100) ≤ Ks ∧ (Real.exp (-100) ≤ Ks → P) := sorry
theorem weak_export : ∃ K : ℝ, 1 / 4 ≤ K ∧ (2 ≤ K → P) := sorry
theorem wrong_side : ∃ K : ℝ, 0 < K ∧ K ≤ 7 ∧ (2 ≤ K → P) := sorry
theorem supply : ∃ (Kv : ℕ → ℕ → ℝ) (C : ℝ), (∀ a b, 0 ≤ Kv a b) ∧ ∀ (k : ℕ) (R : Reg), 32 * Kv k 3 ≤ Real.log R.Hhi → S k R := sorry
theorem supply_bounded : ∃ Kv : ℕ → ℝ, Kv 3 ≤ 7 ∧ ∀ R : Reg, 32 * Kv 3 ≤ Real.log R.Hhi → S R := sorry
theorem threshold : ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x → f x ≤ 1 := sorry
theorem threshold_bb : ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x ≥ x₀, f x ≤ 1 := sorry
theorem mirror : ∃ K : ℝ, 0 < K ∧ (K ≥ 2 → P) := sorry
theorem conj_ant : ∃ K : ℝ, 0 < K ∧ (T ∧ 2 ≤ K → P) := sorry
theorem under_forall : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → 2 ≤ K → f x ≤ 1 := sorry
theorem outer : ∀ x : ℝ, 1 ≤ x → ∃ K : ℝ, 0 < K ∧ (x ≤ K → P) := sorry
theorem chained : ∃ ε : ℚ, 0 < ε ∧ ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P) := sorry
theorem typed_sign : ∃ K : ℝ, (0 : ℝ) < K ∧ (2 ≤ K → P) := sorry
theorem binder_sign : ∃ K > 0, T ∧ (2 ≤ K → P) := sorry
theorem foreign (x : ℝ) : ∃ K : ℝ, 0 < K ∧ (2 ≤ x → f x ≤ K) := sorry
theorem both_sides : ∃ K : ℝ, 0 < K ∧ (K ≤ 2 * K → P) := sorry
theorem projection : ∃ R : Reg, T ∧ (50 ≤ Real.log R.Hlo → S R) := sorry
theorem field_name (R : Reg) : ∃ K : ℝ, 0 < K ∧ (2 ≤ R.K → f 1 ≤ K) := sorry
theorem negated : ∃ K : ℝ, 0 < K ∧ ¬ (2 ≤ K → P) := sorry
theorem door_only : ∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ → ¬ Fails R := sorry
theorem door_outer (R : Reg) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ → ¬ Fails R := sorry
theorem budget_head : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ N : ℕ, ∃ R : Reg, N ≤ R.Hlo ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ → ¬ Fails R := sorry
theorem regime_last : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ R : Reg, Door R δ → ¬ Fails R := sorry
theorem pinned : ∃ (δ₀ : ℝ) (R : Reg), 1 / 838400 ≤ δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ → ¬ Fails R := sorry
theorem uniform : ∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ → f R ≤ δ := sorry
theorem sign_only : ∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ δ : ℝ, δ ≤ δ₀ → 0 < δ → ¬ Fails R := sorry
theorem two_exists : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ R : Reg, T R ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ → ¬ Fails R := sorry
theorem large_side : ∃ (N₀ : ℕ) (R : Reg), ∀ n : ℕ, N₀ ≤ n → Door R n → ¬ Fails R := sorry
theorem door_written : ∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → (∀ H : ℕ, R.Hlo ≤ H → g H ≤ δ * H) → ¬ Fails R := sorry
theorem other_variable : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (R : Reg) (δ : ℝ), 0 < δ → δ ≤ δ₀ → Door R δ → ¬ Fails R := sorry
theorem both : ∃ (δ₀ K : ℝ) (R : Reg), 0 < δ₀ ∧ 0 < K ∧ (2 ≤ K → ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ → ¬ Fails R) := sorry
theorem export_ge : ∃ K : ℝ, K ≥ 3 ∧ (2 ≤ K → P) := sorry
theorem binder_export : ∃ K ≥ 3, T ∧ (2 ≤ K → P) := sorry
theorem longer_name (Kx : ℝ) : ∃ K : ℝ, 0 < K ∧ (2 ≤ Kx → f 1 ≤ K) := sorry
theorem negated_forall : ∃ K : ℝ, 0 < K ∧ ¬ ∀ x : ℝ, 0 < x → 2 ≤ K → f x ≤ 1 := sorry
theorem door_bb : ∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ δ ≤ δ₀, Door R δ → ¬ Fails R := sorry
theorem h_without_w : ∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ δ : ℝ, δ ≤ δ₀ → Cond R → ¬ Fails R := sorry
example : ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P) := sorry
theorem other_field : ∃ R : Reg, 0 < R.a ∧ 5 ≤ R.x ∧ (50 ≤ R.a → P) := sorry
theorem longer_field : ∃ R : Reg, 5 ≤ R.ab ∧ 5 ≤ R.a.b ∧ (50 ≤ R.a → P) := sorry
theorem shorter_field : ∃ R : Reg, 5 ≤ R.a ∧ (50 ≤ R.ab → P) := sorry
theorem same_field : ∃ R : Reg, 5 ≤ R.x ∧ 5 ≤ R.a ∧ (50 ≤ R.a → P) := sorry
theorem whole : ∃ R : Reg, N ≤ R ∧ (50 ≤ R.a → P) := sorry
theorem field_of_field : ∃ R : Reg, 5 ≤ R.a ∧ (50 ≤ R.a.b → P) := sorry
theorem pin : ∃ R : Reg, R.a = 60 ∧ (50 ≤ R.a → P) := sorry
theorem pin_turned : ∃ R : Reg, T ∧ 60 = R.a ∧ (50 ≤ Real.log R.a → P) := sorry
theorem pin_other : ∃ R : Reg, R.b = 60 ∧ (50 ≤ R.a → P) := sorry
theorem pin_open : ∃ (R : Reg) (A : ℕ), R.a = A ∧ (50 ≤ R.a → P) := sorry
theorem pin_sum : ∃ R : Reg, R.a + R.b = 60 ∧ (50 ≤ R.a → P) := sorry
theorem pin_either : ∃ R : Reg, (R.a = 60 ∨ T) ∧ (50 ≤ R.a → P) := sorry
theorem turned : ∃ K : ℝ, 0 < K ∧ -2 ≤ -K ∧ (10 ≤ K → P) := sorry
theorem turned_shown : ∃ K : ℝ, 0 < K ∧ -K ≤ -20 ∧ (10 ≤ K → P) := sorry
theorem less_shown : ∃ K : ℝ, 0 < K ∧ 3 - K ≤ 1 ∧ (2 ≤ K → P) := sorry
theorem less_other : ∃ K : ℝ, 0 < K ∧ 0 < 1 - K ∧ (2 ≤ K → P) := sorry
theorem over : ∃ K : ℝ, 0 < K ∧ 1 / K ≤ 1 ∧ (K ≤ 1 / 2 → P) := sorry
theorem over_shown : ∃ K : ℝ, 1 ≤ K ∧ (1 / K ≤ 2 → P) := sorry
theorem scaled_shown : ∃ K : ℝ, 0 < K ∧ 5 ≤ K / 2 ∧ (2 ≤ 3 * K → P) := sorry
theorem unknown_slope (A : ℝ) : ∃ K : ℝ, 0 < K ∧ 5 ≤ A - A * K ∧ (2 ≤ K → P) := sorry
theorem scaled_turned : ∃ K : ℝ, 0 < K ∧ -2 ≤ 2 * (1 - K) ∧ (10 ≤ K → P) := sorry
theorem itself : ∃ K : ℝ, 0 < K ∧ K ≤ K ∧ (K ≤ 2 → P) := sorry
theorem shifted : ∃ K : ℝ, 0 ≤ K - 10 ∧ (2 ≤ K → P) := sorry
theorem partner : ∃ (K₁ K₂ : ℝ), 0 < K₁ ∧ 0 < K₂ ∧ K₂ ≤ K₁ ∧ (2 ≤ K₁ → P) := sorry
theorem partner_held : ∃ (K₁ K₂ : ℝ), 0 < K₁ ∧ 5 ≤ K₂ ∧ K₂ ≤ K₁ ∧ (2 ≤ K₁ → P) := sorry
theorem partner_pinned : ∃ (K₁ K₂ : ℝ), 0 < K₁ ∧ K₂ = 5 ∧ K₂ ≤ K₁ ∧ (2 ≤ K₁ → P) := sorry
theorem partner_ring : ∃ (K₁ K₂ K₃ : ℝ), K₂ ≤ K₁ ∧ K₃ ≤ K₂ ∧ K₁ ≤ K₃ ∧ (2 ≤ K₁ → P) := sorry
theorem ascii_arrow : ∃ K : ℝ, 0 < K ∧ (2 <= K -> P) := sorry
theorem ascii_and : exists K : ℝ, 0 < K /\\ (K >= 2 → P) := sorry
theorem ascii_or : ∃ K : ℝ, (5 ≤ K \\/ T) ∧ (2 ≤ K → P) := sorry
theorem ascii_iff : ∃ K : ℝ, (5 ≤ K <-> T) ∧ (2 ≤ K → P) := sorry
theorem door_scaled : ∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 2 * δ₀ → Door R δ → ¬ Fails R := sorry
theorem door_falling : ∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / δ₀ → Door R δ → ¬ Fails R := sorry
theorem in_proof (X : ℝ) : f X ≤ g X := by
  have h : ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P) := sorry
  exact foo
end Fx
"""


FIXTURE_DEFS = """/-- the gates -/
structure Gate (x₀ : ℕ) (c : ℝ) {R : Reg} (b : ℕ) : Prop where
  /-- a field that says nothing of the first two -/
  size (k : ℕ) (hk : 1 ≤ k) : k ≤ b
  floor : x₀ ≤ b
  sign : 0 < c
def Fits (c : ℝ) (b : ℕ) : Prop := ∀ k : ℕ, b ≤ k → 8 * c ≤ g k ∧ T k
def Two (x : ℕ) (b : ℕ) : Prop := T b ∧ Gate x 1 b
def Three (x : ℕ) (b : ℕ) : Prop := Two x b
def Four (x : ℕ) (b : ℕ) : Prop := Three x b
def Off (x : ℕ) (b : ℕ) : Prop := (x ≤ b ∧ T b ∨ T b) ∧ ¬ (x ≤ b) ∧ (x ≤ b ∧ T b ↔ T b) ∧ ∃ y, T y ∧ x ≤ y ∧ T b
def Before (x : ℕ) (b : ℕ) : Prop := x ≤ b ∧ ∀ k, k ≤ b → T k
def Past (x : ℕ) (b : ℕ) : Prop := T b ∧ ∀ k, k ≤ b → T k ∧ (T b ∨ T k → ¬ T k → x ≤ b)
def Under (x : ℕ) (b : ℕ) : Prop := ∀ y : ℕ, x ≤ y → T y
def Swapped (b x : ℕ) : Prop := x ≤ b
def Exact (x : ℕ) (b : ℕ) : Prop := b = x
def Loop (x : ℕ) (b : ℕ) : Prop := x ≤ 2 * x
def Ascii (x : ℕ) (b : ℕ) : Prop := T b /\\ x <= b
def valued (x : ℕ) (b : ℕ) : ℕ := x
"""
FIXTURE_TWICE = "namespace A\ndef Same (x b : ℕ) : Prop := T b\nend A\nnamespace B\ndef Same (x b : ℕ) : Prop := x ≤ b\nend B\n"
FIXTURE_HIDDEN = """
theorem field (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ ((∀ b, Base R b → Gate x₀ 1 b) → P) := sorry
theorem through_def (R : Reg) : ∃ c : ℝ, 0 < c ∧ (Fits c 3 → P) := sorry
theorem conjunct (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (T R ∧ Gate x₀ 1 3 → P) := sorry
theorem level_three (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Three x₀ 3 → P) := sorry
theorem second_place (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Swapped 3 x₀ → P) := sorry
theorem before (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Before x₀ 3 → P) := sorry
theorem past (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Past x₀ 3 → P) := sorry
theorem foreign_number (R : Reg) : ∀ x₀ : ℕ, Gate x₀ 1 3 → ∃ y : ℕ, S y := sorry
theorem written_out (R : Reg) : ∃ c : ℝ, 0 < c ∧ ((∀ k : ℕ, 1 ≤ k → c ≤ g k) → P) := sorry
theorem in_namespace (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Ns.Gate x₀ 1 3 → P) := sorry
theorem twice (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Same x₀ 3 → P) := sorry
theorem level_four (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Four x₀ 3 → P) := sorry
theorem off (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Off x₀ 3 → P) := sorry
theorem under (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Under x₀ 3 → P) := sorry
theorem sign_field (R : Reg) : ∃ c : ℝ, 0 < c ∧ (Gate 1 c 3 → P) := sorry
theorem both_sides (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Loop x₀ 3 → P) := sorry
theorem lower (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Swapped x₀ 3 → P) := sorry
theorem arity (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Gate x₀ 1 → P) := sorry
theorem shown (R : Reg) : ∃ x₀ : ℕ, x₀ ≤ 7 ∧ (Gate x₀ 1 3 → P) := sorry
theorem uniform_first : ∃ x₀ : ℕ, 0 < x₀ ∧ ∀ R : Reg, (∀ b, Base R b → Gate x₀ 1 b) → P := sorry
theorem regime_after : ∃ x₀ : ℕ, 0 < x₀ ∧ ∀ N : ℕ, ∃ R : Reg, N ≤ R.Hlo ∧ ((∀ b, Base R b → Gate x₀ 1 b) → P) := sorry
theorem regime_with : ∃ (x₀ : ℕ) (R : Reg), 0 < x₀ ∧ ((∀ b, Base R b → Gate x₀ 1 b) → P) := sorry
theorem own_name (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ ∀ b : ℕ, T b → (∀ b, Base R b → Gate x₀ 1 b) → P := sorry
theorem own_constant (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ ((∀ x₀, Gate x₀ 1 3) → S x₀) := sorry
theorem no_number (R : Reg) : ∃ x₀ : Ord, T x₀ ∧ (Gate x₀ 1 3 → P) := sorry
theorem no_type (R : Reg) : ∃ x₀, T x₀ ∧ (Gate x₀ 1 3 → P) := sorry
theorem rider_too (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (2 ≤ x₀ → Gate x₀ 1 3 → P) := sorry
theorem centre (X : ℝ) : ∃ t₁ : ℝ, |t₁| ≤ X ∧ ((∀ x : ℝ, X ≤ x → dist f (twist t₁) x ≤ 1 / 16 * g X) → S t₁) := sorry
theorem centre_plain (X : ℝ) : ∃ t₁ : ℝ, |t₁| ≤ X ∧ (dist f (twist t₁) X ≤ 1 / 16 * g X → S t₁) := sorry
theorem centre_factor (X : ℝ) : ∃ t₁ : ℝ, |t₁| ≤ X ∧ (3 * (dist f (twist t₁) X) ≤ g X → S t₁) := sorry
theorem minimiser (X : ℝ) : ∃ t₁ : ℝ, |t₁| ≤ X ∧ (∀ v : ℝ, |v| ≤ X → dist f (twist t₁) X ≤ dist f (twist v) X) ∧ (dist f (twist t₁) X ≤ 1 / 16 * g X → S t₁) := sorry
theorem other_side (X : ℝ) : ∃ t₁ : ℝ, |t₁| ≤ X ∧ 1 ≤ dist f (twist t₁) X ∧ (dist f (twist t₁) X ≤ 1 / 16 * g X → S t₁) := sorry
theorem either_plain : ∃ K : ℝ, 0 < K ∧ (2 ≤ K ∧ T ∨ T → P) := sorry
theorem all_and : ∃ K : ℝ, 0 < K ∧ (T ∧ (∀ k : ℕ, T k ∧ 2 ≤ K) → P) := sorry
theorem equal (c : ℕ) : ∃ K : ℕ, 0 < K ∧ (c = K → P) := sorry
theorem equal_inside (c : ℕ) : ∃ K : ℕ, 0 < K ∧ (Exact K c → P) := sorry
theorem equal_call (c : ℕ) : ∃ K : ℕ, 0 < K ∧ (g K = c → P) := sorry
theorem equal_pinned (c : ℕ) : ∃ K : ℕ, K = 3 ∧ (c = K → P) := sorry
theorem equal_below (c : ℕ) : ∃ K : ℕ, K ≤ 3 ∧ (c = K → P) := sorry
theorem equal_above (c : ℕ) : ∃ K : ℕ, 3 ≤ K ∧ (c = K → P) := sorry
theorem equal_both : ∃ K : ℕ, 0 < K ∧ (K = 2 * K → P) := sorry
theorem equal_later : ∃ K : ℕ, 0 < K ∧ ∀ c : ℕ, c = K → S c := sorry
theorem member : ∃ K : ℕ, 0 < K ∧ (K ∈ Set.Ici 2 → P) := sorry
theorem ascii_def (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Ascii x₀ 3 → P) := sorry
theorem ascii_iff_inside : ∃ K : ℝ, 0 < K ∧ ((∀ k : ℕ, T k <-> 2 ≤ K) → P) := sorry
theorem ascii_or_inside : ∃ K : ℝ, 0 < K ∧ ((∀ k : ℕ, 2 ≤ K ∧ T k \\/ T k) → P) := sorry
theorem shifted_inside : ∃ K : ℝ, 0 < K ∧ ((∀ k : ℕ, 0 ≤ K - 2) → P) := sorry
theorem equal_named (c : NNReal) : ∃ K : NNReal, 0 < K ∧ (c = K → P) := sorry
theorem unequal_one : ∃ K : ℝ, 0 < K ∧ (K ≠ 1 → P) := sorry
theorem unequal_zero : ∃ K : ℝ, 0 < K ∧ (K ≠ 0 → P) := sorry
theorem unequal_shown : ∃ K : ℝ, 2 ≤ K ∧ (K ≠ 1 → P) := sorry
theorem unequal_beside : ∃ K : ℕ, g K ≠ 7 ∧ (g K = 5 → P) := sorry
theorem unequal_centre (X : ℝ) : ∃ t₁ : ℝ, |t₁| ≤ X ∧ dist f (twist t₁) X ≠ 7 ∧ (dist f (twist t₁) X ≤ 1 / 16 * g X → S t₁) := sorry
theorem log_only (X : ℝ) : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ X ∧ (Real.log t₁ ≤ 1 / 16 * g X → S t₁) := sorry
theorem spine (X : ℝ) : ∃ t₁ : ℝ, t₁ ≤ X ∧ (g X + t₁ ≤ 3 * g X → S t₁) := sorry
"""
FIXTURE_LATER = """
theorem zero_factor : ∃ (c k : ℝ), 0 < c ∧ 0 ≤ k ∧ ∀ T : ℝ, 2 ≤ c - k * g T → P T := sorry
theorem zero_divisor : ∃ (c k : ℝ), 0 < c ∧ ∀ T : ℝ, 2 ≤ c - g T / k → P T := sorry
theorem zero_shown : ∃ (c k : ℝ), 0 < c ∧ 0 < k ∧ ∀ T : ℝ, 2 ≤ c - k * g T → P T := sorry
theorem zero_itself : ∃ k : ℝ, 0 ≤ k ∧ ∀ T : ℝ, k - k * g T ≤ 2 → P T := sorry
theorem zero_part : ∃ (c k : ℝ), 0 < c ∧ 0 ≤ k ∧ ∀ T : ℝ, 2 ≤ c - k * g T - T → P T := sorry
theorem zero_gone (A : ℝ) : ∃ (c k : ℝ), 0 ≤ k ∧ ∀ T : ℝ, 2 ≤ A - k * c * g T → P T := sorry
theorem zero_held : ∃ (c k : ℝ), 5 ≤ c ∧ 0 ≤ k ∧ ∀ T : ℝ, 2 ≤ c - k * g T → P T := sorry
theorem zero_power : ∃ (c k : ℝ), 0 < c ∧ 0 ≤ k ∧ ∀ T : ℝ, 2 ≤ c - k ^ 2 * g T → P T := sorry
theorem zero_cast : ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ T : ℝ, 2 ≤ c - (↑k : ℝ) * g T → P T := sorry
theorem zero_ne : ∃ (c k : ℝ), 0 < c ∧ k ≠ 0 ∧ ∀ T : ℝ, 2 ≤ c - k * g T → P T := sorry
theorem window (X : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ≤ X → P x := sorry
theorem window_mirror (X : ℝ) : ∃ δ₀ : ℝ, ∀ δ : ℝ, X ≤ δ → δ ≤ δ₀ → P δ := sorry
theorem window_power (D : ℝ) : ∃ x₁ : ℝ, ∀ x : ℕ, x₁ ≤ (x : ℝ) → (x : ℝ) ^ ((11 : ℝ) / 24) / 8 ≤ D → P x := sorry
theorem window_chosen : ∃ (E x₀ : ℝ), ∀ x : ℝ, x₀ ≤ x → x ≤ E → P x := sorry
theorem window_binder (X : ℝ) : ∃ x₀ : ℝ, ∀ x ≥ x₀, x ≤ X → P x := sorry
theorem window_weak_sign : ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → P δ := sorry
theorem window_wrong_side (X : ℝ) : ∃ x₀ : ℝ, 7 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → x ≤ X → P x := sorry
theorem small_parameter : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → P δ := sorry
theorem small_parameter_weak : ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → P δ := sorry
theorem ceiling (X : ℝ) : ∃ x₀ : ℝ, g x₀ ≤ X ∧ ∀ x : ℝ, x₀ ≤ x → g x ≤ X → P x := sorry
theorem window_held (X : ℝ) : ∃ x₀ : ℝ, x₀ ≤ 7 ∧ ∀ x : ℝ, x₀ ≤ x → x ≤ X → P x := sorry
theorem window_later_far : ∃ x₀ : ℝ, ∀ (x y : ℝ), x₀ ≤ x → x ≤ y → P x y := sorry
theorem window_after : ∃ x₀ : ℝ, ∀ N : ℕ, ∃ E : ℝ, (N : ℝ) ≤ E ∧ ∀ x : ℝ, x₀ ≤ x → x ≤ E → P x := sorry
theorem window_scaled (X : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, 2 * x₀ ≤ x → x ≤ X → P x := sorry
theorem window_same_side (X : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → X ≤ x → P x := sorry
theorem window_far_itself : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ≤ g x → P x := sorry
theorem window_far_threshold : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ≤ 2 * x₀ → P x := sorry
theorem window_near_threshold (X : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x - x₀ ≤ X → P x := sorry
theorem window_far_before : ∃ x₀ : ℝ, ∀ (y x : ℝ), x₀ ≤ x → x ≤ y → P x y := sorry
theorem small_parameter_gt : ∃ δ₀ : ℝ, δ₀ > 0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → P δ := sorry
theorem zero_both_sides : ∃ (c k : ℝ), 0 ≤ k ∧ ∀ T : ℝ, c ≤ 2 + c - k * g T → P T := sorry
theorem zero_upper : ∃ (c k : ℝ), 0 ≤ k ∧ ∀ T : ℝ, c + k * g T ≤ 2 → P T := sorry
theorem rider_first (X : ℝ) : ∃ (K x₀ : ℝ), 0 < K ∧ (2 ≤ K → ∀ x : ℝ, x₀ ≤ x → x ≤ X → P x) := sorry
theorem hidden_first : ∃ x₀ : ℕ, 0 < x₀ ∧ (Gate x₀ 1 3 → ∀ x : ℕ, x₀ ≤ x → x ≤ 3 → P x) := sorry
"""


def _self_test_inner():
    arms = []

    def arm(label, got, want):
        arms.append((label, got == want, got, want))

    shapes = {n: rider_shape(sig)[0] for n, _l, sig in fc.theorems(fc.strip_comments(FIXTURE))}

    def S(*ns):
        return tuple(shapes[n] for n in ns)
    arm("R1 a rider that bounds a constant of the statement's own `∃`, with only its sign exported", S("pearl", "pearl_arrow"), ("rider", "rider"))
    arm("R2 the rider's bound exported beside it, or any written bound on that side: not rider-shaped", S("exported", "weak_export", "export_ge", "binder_export"), (None,) * 4)
    arm("R3 a bound exported on the OTHER side does not take it out", S("wrong_side"), ("rider",))
    arm("R4 an upper rider on a function bound by the `∃`, read at a later variable", S("supply", "supply_bounded"), ("rider", None))
    arm("R5 the ordinary threshold, with the `∀` written as an arrow or as a bounded binder", S("threshold", "threshold_bb"), (None, None))
    arm("R6 the rider written `K ≥ …`, inside a conjunction of antecedents, and under a `∀` that does not name it",
        S("mirror", "conj_ant", "under_forall"), ("rider", "rider", "rider"))
    arm("R7 the constant bound under an outer `∀`, and an `∃` that follows a conjunct", S("outer", "chained"), ("rider", "rider"))
    arm("R8 a sign written `(0 : ℝ) < K`, and in the binder `∃ K > 0`, is a sign and not a bound", S("typed_sign", "binder_sign"), ("rider", "rider"))
    arm("R9 an antecedent that names no constant of the `∃`, a rider with the constant on both sides: not rider-shaped",
        S("foreign", "both_sides"), (None, None))
    arm("R10 a projection of a bound structure counts as its name; a field of that name, or a longer name, does not", S("projection", "field_name", "longer_name"), ("rider", None, None))
    arm("R11 a rider under a negation is not read", S("negated", "negated_forall"), (None, None))
    arm("R12 a bound on another part of the structure, or on a part of the rider's part, does not take a rider out", S("other_field", "longer_field", "shorter_field"), ("rider",) * 3)
    arm("R13 a bound on the same part, on the structure whole, or on a part that holds the rider's: not rider-shaped", S("same_field", "whole", "field_of_field"), (None,) * 3)
    arm("R14 a conjunct that pins the part by an equation, either way round: not rider-shaped", S("pin", "pin_turned"), (None, None))
    arm("R15 an equation on another part, on a sum, under `∨`, or against a constant of the same `∃`: no pin",
        S("pin_other", "pin_sum", "pin_either", "pin_open"), ("rider",) * 4)
    arm("R16 a bound is read in its own direction: `-2 ≤ -K` and `0 < 1 - K` bound K from above, `1 / K ≤ 1` from below, and none takes a rider the other way out",
        S("turned", "less_other", "over", "scaled_turned", "unknown_slope"), ("rider",) * 5)
    arm("R17 the same forms on the rider's side take it out",
        S("turned_shown", "less_shown", "over_shown", "scaled_shown", "shifted"), (None,) * 5)
    arm("R18 a relation of the constant with itself, or with a partner that nothing holds (its sign alone, or a ring of partners), is no bound",
        S("itself", "partner", "partner_ring"), ("rider",) * 3)
    arm("R19 a partner held by a bound or an equation of its own: not rider-shaped", S("partner_held", "partner_pinned"), (None, None))
    arm("R20 the ASCII spellings `->`, `/\\\\`, `\\\\/`, `<->`, `<=`, `>=` and `exists` are read as the symbols",
        S("ascii_arrow", "ascii_and", "ascii_or", "ascii_iff"), ("rider",) * 4)
    arm("O7 a threshold that is a multiple of δ₀ is read as δ₀ is, and one that falls as δ₀ grows is not", S("door_scaled", "door_falling"), ("order", None))
    arm("O1 δ₀ chosen together with the regime, also as a bounded binder, or under an outer one: order",
        S("door_only", "door_bb", "door_outer"), ("order",) * 3)
    arm("O2 a `∀` between δ₀ and the regime, or the regime chosen after δ: not rider-shaped", S("budget_head", "regime_last"), (None, None))
    arm("O3 δ₀ bounded below by a conjunct, a conclusion that names δ, H a sign condition alone, and H without δ: not rider-shaped",
        S("pinned", "uniform", "sign_only", "h_without_w"), (None,) * 4)
    arm("O4 the regime in a second `∃` with no `∀` between; the large side (`N₀ ≤ n`)", S("two_exists", "large_side"), ("order", "order"))
    arm("O5 H written as a `∀` statement", S("door_written"), ("order",))
    arm("O6 H names a variable of a `∀` after δ₀", S("other_variable"), (None,))
    arm("B1 both shapes at once", S("both"), ("rider+order",))
    arm("P1 an `∃` in the proof, in a docstring and in an `example` is not read", (shapes.get("in_proof"), "in_prose" in shapes, len(shapes)), (None, False, 73))
    table = corpus_props([fc.strip_comments(FIXTURE_DEFS), fc.strip_comments(FIXTURE_TWICE)])
    shapes = {n: rider_shape(sig, table)[0] for n, _l, sig in fc.theorems(fc.strip_comments(FIXTURE_HIDDEN))}
    arm("H1 a bound inside a structure's field, a definition's body, a conjunct of the antecedent, three definitions down, at the second parameter, from below, past a `∀`, a `∨ →` and a `¬ →`, and beside a `∀`",
        S("field", "through_def", "conjunct", "level_three", "second_place", "lower", "past", "before"), ("hidden",) * 8)
    arm("H2 a bound written out under the antecedent's own `∀`; a definition named with its namespace; one of two definitions of a name",
        S("written_out", "in_namespace", "twice"), ("hidden",) * 3)
    arm("H3 a bound four definitions down, under `∃`, `∨`, `¬` or `↔`, or left of an arrow: not read", S("level_four", "off", "under"), (None,) * 3)
    arm("H4 a field that is a sign condition, a relation with the constant on both sides, an argument missing: not rider-shaped",
        S("sign_field", "both_sides", "arity"), (None,) * 3)
    arm("H5 the bound shown beside the antecedent; the constant bound before the regime, or the regime chosen after a `∀`: not rider-shaped",
        S("shown", "uniform_first", "regime_after"), (None,) * 3)
    arm("H6 the regime chosen with the constant; a later `∀` whose name the antecedent binds again: hidden; the constant's own name bound again: not",
        S("regime_with", "own_name", "own_constant"), ("hidden", "hidden", None))
    arm("H7 a constant of no number type, or of no written type; a number bound by a `∀`: not read", S("no_number", "no_type", "foreign_number"), (None,) * 3)
    both = rider_shape(": ∃ x₀ : ℕ, 0 < x₀ ∧ (2 ≤ x₀ → Gate x₀ 1 3 → P) := sorry", table)
    arm("H8 a rider beside a hidden bound reads `rider`, and the rider alone is named", (S("rider_too"), both), (("rider",), ("rider", [("rider", "x₀", "2 ≤ x₀")])))
    arm("H9 a cap on a function at a chosen centre, written under a `∀` or plain, with only the centre's size shown, or a bound on the other side",
        S("centre", "centre_plain", "other_side", "centre_factor"), ("hidden",) * 4)
    arm("H10 the centre shown to be a minimiser; a cap on the constant itself, through a logarithm or arithmetic, with its size shown: not rider-shaped",
        S("minimiser", "log_only", "spine"), (None,) * 3)
    arm("H13 an equation on the constant, inside a definition, or on a function of it: hidden", S("equal", "equal_inside", "equal_call"), ("hidden",) * 3)
    arm("H14 the same with the constant pinned, bounded on both sides, or against a later variable; a membership: not read. Bounded on one side only it is still hidden",
        S("equal_pinned", "equal_below", "equal_above", "equal_both", "equal_later", "member"), (None, "hidden", "hidden", None, None, None))
    arm("H15 `0 ≤ K - 2` is a bound and no sign; a constant of type NNReal; an antecedent `K ≠ 1`",
        S("shifted_inside", "equal_named", "unequal_one"), ("hidden",) * 3)
    arm("H16 `K ≠ 0`, and `K ≠ 1` beside a bound on K: not read; a `≠` written beside an antecedent bounds nothing",
        S("unequal_zero", "unequal_shown", "unequal_beside", "unequal_centre"), (None, None, "hidden", "hidden"))
    arm("H17 the ASCII spellings are read in a definition too; a `<->` or a `\\/` under the antecedent's `∀` yields no bound",
        S("ascii_def", "ascii_iff_inside", "ascii_or_inside"), ("hidden", None, None))
    arm("H18 an antecedent `A ∧ B ∨ C` is one part, and so is `∀ k, A ∧ B`, whose conjuncts are read inside it", S("either_plain", "all_and"), (None, "hidden"))
    arm("H11 the definitions read: a structure and thirteen names of `def … : Prop`, not a `def … : ℕ`; explicit parameters only; every field",
        (sorted(table), [ps for ps, _p in table["Gate"]], [len(p) for _ps, p in table["Gate"]], len(table["Same"])),
        (["Ascii", "Before", "Exact", "Fits", "Four", "Gate", "Loop", "Off", "Past", "Same", "Swapped", "Three", "Two", "Under"], [["x₀", "c", "b"]], [3], 2))
    def R(*texts):
        return tuple(rider_shape(f": {x} := sorry", table)[0] for x in texts)
    door = "0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ → ¬ Fails R"
    arm("W1 a bracketed binder beside a bare one, in either order: both are read",
        R("∃ (K : ℝ) x, 0 < K ∧ (2 ≤ K → P x)", "∃ x (K : ℝ), 0 < K ∧ (2 ≤ K → P x)", "∃ (δ₀ : ℝ) R, " + door,
          "∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (x : ℝ) y, x₀ ≤ x → f x y ≤ 1", "∃ x₀ : ℝ, 0 < x₀ ∧ ∀ y (x : ℝ), x₀ ≤ x → f x y ≤ 1", "∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (x : ℝ) y, x₀ ≤ y → f x y ≤ 1"),
        ("rider", "rider", "order", None, None, None))
    arm("W2 a bracket inside a bare binder's relation or type is no binder", (binders("y ∈ S (x + 1)"), binders("f : Fin (n + 1) → ℝ"), binders("x ≥ g (a : ℕ)")),
        (([("y", "")], []), ([("f", "fun")], []), ([("x", "")], ["x ≥ g (a : ℕ)"])))
    arm("W3 an arrow before the first quantifier joins the whole: what follows it is concluded and not exported",
        R("∃ K : ℝ, 2 ≤ K → P ∧ 3 ≤ K ∧ ∀ x : ℝ, Q x", "∃ K : ℝ, 0 < K ∧ T ∧ 5 ≤ K ∧ ∀ x : ℝ, 2 ≤ K → P", "∃ K : ℝ, T ∨ T ∧ 5 ≤ K ∧ ∀ x : ℝ, 2 ≤ K → P"),
        ("rider", None, None))
    arm("W8 an equation in the rider's own conclusion, in another arrow's, or under a `∨`, pins nothing and shows no sign; a bound concluded by an arrow at the top of its conjunct shows nothing of a centre",
        R("∃ K : ℝ, 0 < K ∧ (2 ≤ K → P ∧ K = 3)", "∃ K : ℝ, 2 ≤ K → P ∧ K = 3", "∃ K : ℝ, 0 < K ∧ (K = 3 ∧ S ∨ K = 1) ∧ (2 ≤ K → P)",
          "∃ K : ℝ, 0 < K ∧ (5 ≤ K → S ∧ K = 7) ∧ (2 ≤ K → P)", "∃ K : ℝ, (0 < K ∧ S ∨ K = -1) ∧ 1 / K ≤ 1 ∧ (1 ≤ K → P)",
          "∃ t₁ : ℝ, |t₁| ≤ X ∧ (dist f (twist t₁) X ≤ 1 / 16 * g X → dist f (twist t₁) X ≤ h X ∧ S t₁)",
          "∃ K : ℝ, 0 < K ∧ (2 ≤ K → P ∧ K ≤ 3)", "∃ K : ℝ, K = 3 ∧ (2 ≤ K → P)", "∃ K : ℝ, (K = 3 ∧ T) ∧ (2 ≤ K → P)"),
        ("rider",) * 5 + ("hidden", "rider", None, None))
    centre = "∃ t₁ : ℝ, |t₁| ≤ X ∧ %s(dist f (twist t₁) X ≤ 1 / 16 * g X → S t₁)"
    arm("H19 for a centre only a bound on the cap's own function at it counts: a size of the twist does not, at any factor or through a bracket; the same function at another argument does (a limit)",
        R(centre % "‖twist t₁ 5‖ ≤ 1 ∧ ", centre % "3 * ‖twist t₁ 5‖ ≤ 1 ∧ ", centre % "(∀ u : ℝ, dist f (twist t₁) X ≤ dist f (twist u) X + 1) ∧ ",
          centre % "dist f (twist t₁) 1 ≤ 9 * X ∧ ", centre % "",
          "∃ t₁ : ℝ, |t₁| ≤ X ∧ 3 * ‖twist t₁ 5‖ ≤ 1 ∧ (3 * (dist f (twist t₁) X) ≤ g X → S t₁)",
          "∃ t₁ : ℝ, |t₁| ≤ X ∧ (∀ u : ℝ, 3 * (dist f (twist t₁) X) ≤ 3 * (dist f (twist u) X) + 1) ∧ (3 * (dist f (twist t₁) X) ≤ g X → S t₁)",
          "∃ t₁ : ℝ, |t₁| ≤ X ∧ c * ‖twist t₁ 5‖ ≤ 1 ∧ (c * dist f (twist t₁) X ≤ g X → S t₁)"),
        ("hidden", "hidden", None, None, "hidden", "hidden", None, "hidden"))
    c2 = "∃ t₁ : ℝ, |t₁| ≤ X ∧ %s ∧ (%s ≤ g X → S t₁)"
    D = "dist f (twist t₁) X"
    arm("H20 the centre's function: through norm bars, an ELEMENTARY function, a bracket and a sum; not a function of the call. Limits: either function of a sum answers, `2*dist` reads the inner one, `(dist …)^2` none, a conclusion inside a bracket counts",
        R(c2 % ("‖F t₁ 5‖ ≤ 3", "‖F t₁ 5‖"), c2 % ("‖H (F t₁)‖ ≤ 1", "‖F t₁‖"), c2 % (D + " ≤ h X", "Real.log (" + D + ")"),
          c2 % ("(∀ u : ℝ, ‖(" + D + ")‖ ≤ ‖(dist f (twist u) X)‖ + 1)", "‖(" + D + ")‖"), c2 % (D + " ≤ h X", "(h t₁) + " + D),
          c2 % ("‖twist t₁ 5‖ ≤ 1", "2*" + D), c2 % ("(∀ u : ℝ, (" + D + ")^2 ≤ (dist f (twist u) X)^2 + 1)", "(" + D + ")^2"),
          "∃ t₁ : ℝ, |t₁| ≤ X ∧ (T ∧ (" + D + " ≤ g X → " + D + " ≤ h X ∧ S t₁))"),
        (None, "hidden", None, None, None, None, "hidden", None))
    arm("W4 an `∃` that is a later conjunct is walked with its own binders; one under a `∨` or a `¬` is not",
        R("A ∧ ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → 2 ≤ K → P x", "A ∧ ∃ (δ₀ : ℝ) (R : Reg), " + door, "A ∨ ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P)",
          "A ∧ ¬ ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P)"), ("rider", "order", None, None))
    arm("W5 a hypothesis written as a binder is an antecedent, by its type or by its name, and a variable is not",
        R("∃ K : ℝ, 0 < K ∧ ∀ (h : 2 ≤ K), P", "∃ K : ℝ, 0 < K ∧ ∀ (big : 2 ≤ K), P", "∃ K : ℝ, 0 < K ∧ ∀ (big : ∀ k : ℕ, 2 ≤ K), P",
          "∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ (δ : ℝ) (_ : 0 < δ) (_ : δ ≤ δ₀) (_ : Door R δ), ¬ Fails R",
          "∃ (δ₀ : ℝ) (R : Reg), 0 < δ₀ ∧ ∀ (δ : ℝ) (hδ : δ ≤ δ₀) (hD : Door R δ), ¬ Fails R",
          "∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (h : ℝ) (hh : x₀ ≤ h), f h ≤ 1", "∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (h : ℕ → ℝ) (n : ℕ), x₀ ≤ h n → T h",
          "∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (v : Vec 3), x₀ ≤ size v → T v", "∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (h : Vec 3 → ℝ), x₀ ≤ size h → T h"),
        ("rider", "rider", "hidden", "order", "order", None, None, None, None))
    arm("W7 an antecedent that begins with `¬` is an antecedent, and what follows its arrow is walked",
        R("∃ K : ℝ, ¬ T → 2 ≤ K → P", "A ∧ ∀ x : ℝ, ∃ K : ℝ, 0 < K ∧ (¬ T x → 2 ≤ K → P)", "∃ K : ℝ, T ∧ ¬ (T → 2 ≤ K → P)"), ("rider", "rider", None))
    arm("W6 a bound written as a binder of the `∃` is exported", R("∃ (K : ℝ) (_ : 5 ≤ K), T ∧ (2 ≤ K → P)", "∃ (K : ℝ) (_ : 0 < K), T ∧ (2 ≤ K → P)"), (None, "rider"))
    def K(shown, ask="1 ≤ K"):
        return R(f"∃ (K K₂ K₃ : ℝ) (p : ℝ × ℝ), {shown} ∧ ({ask} → P)")[0]
    arm("D1 a relation that leaves the constant no part (`0 * K`, `0 / K`, `2 + K - K`) bounds nothing",
        (K("0 * K ≤ 1", "K ≤ 0"), K("-1 ≤ K * 0"), K("0 < K ∧ 0 / K ≤ 1"), K("0 < K ∧ 1 ≤ 2 + K - K", "10 ≤ K")), ("rider",) * 4)
    arm("D2 a numeral over K, and a power of K, are read where K is shown positive, and only for K itself",
        (K("1 / K ≤ 1"), K("0 ≤ K ∧ 1 / K ≤ 1"), K("0 < K ∧ 1 / (K - 10) ≤ 1", "100 ≤ K"), K("1 ≤ K ^ 2"), K("1 ≤ K * K")), ("rider",) * 5)
    arm("D3 the same with K shown positive: `0 < K`, `1 ≤ K₂`, `K₂ = 3`, `K > 0` as a binder",
        (K("0 < K ∧ 1 / K ≤ 1"), K("0 < K ∧ 4 ≤ K ^ 2"), K("1 ≤ K₂ ∧ K₂ ≤ 3 ∧ 1 / K₂ ≤ K"), K("K₂ = 3 ∧ 1 / K₂ ≤ K"), K("0 < K ∧ K ^ (-2) ≤ 1"),
         R("∃ K > 0, 1 / K ≤ 1 ∧ (1 ≤ K → P)")[0]), (None,) * 6)
    arm("D4 a power turned or gone: `K ^ (-2)` falls, `K ^ 0` says nothing", (K("0 < K ∧ 1 ≤ K ^ (-2)"), K("0 < K ∧ 1 ≤ K ^ 0")), ("rider",) * 2)
    arm("D5 a sign written `-K ≤ 0`, `0 < K - 0` or `0 < K + K₂` is a sign; `K ≤ 0` is a bound",
        (K("-K ≤ 0"), K("0 < K - 0"), K("0 < K + K₂"), K("K ≤ 0", "K ≤ 5")), ("rider", "rider", "rider", None))
    arm("D6 a factor or a divisor with a minus sign turns the bound", (K("1 ≤ (-1) * K"), K("1 ≤ K / (-2)"), K("1 ≤ (-c) * K"), K("(-1) * K ≤ -1"), K("K / (-2 : ℝ) ≤ -1"), K("1 ≤ K / -2"), K("1 ≤ (0 + (-1)) * K"), K("1 ≤ (-(-5)) * K"), K("K / -2 ≤ -1"), K("5 ≤ (1 - c) * K")),
        ("rider", "rider", "rider", None, None, "rider", "rider", None, None, None))
    arm("D7 a partner counts where it is bounded on the side the relation needs, through any number of steps",
        (K("K₂ ≤ 10 ∧ K₂ ≤ K"), K("1 ≤ K₂ ∧ K ≤ K₂", "K ≤ 1 / 2"), K("1 ≤ K₃ ∧ K₂ ≤ K₃ ∧ K₂ ≤ K"), K("1 ≤ K₂ ∧ K₂ ≤ K"), K("K₂ ≤ 10 ∧ K ≤ K₂", "K ≤ 1 / 2"),
         K("1 ≤ K₃ ∧ K₃ ≤ K₂ ∧ K₂ ≤ K")), ("rider", "rider", "rider", None, None, None))
    arm("D8 a partner behind a minus sign or below a `/` is needed on its other side", (K("1 ≤ K₂ ∧ -K₂ ≤ K"), K("1 ≤ K₂ ∧ 1 / K₂ ≤ K"), K("K₂ ≤ 7 ∧ -K₂ ≤ K")),
        ("rider", "rider", None))
    arm("D9 a partner shown by its sign, by `0 * K₂ = 0`, or in another part of it, is not held",
        (K("-K₂ ≤ 0 ∧ K₂ ≤ K"), K("0 * K₂ = 0 ∧ K₂ ≤ K"), K("5 ≤ p.1 ∧ p.2 ≤ K"), K("5 ≤ p.2 ∧ p.2 ≤ K")), ("rider", "rider", "rider", None))
    arm("D10 a partner on the constant's own side: `5 ≤ K + K₂` bounds K from below where K₂ is bounded from above",
        (K("5 ≤ K + K₂"), K("5 ≤ K * K₂"), K("K₂ + K₃ = 5 ∧ K₂ ≤ K"), K("5 ≤ K₂ + K₃ ∧ K₂ ≤ K"), K("5 ≤ K + K₂ ∧ 1 ≤ K₂"), K("5 ≤ K + K₂ ∧ K₂ ≤ 1"), K("K₂ + K₃ = 5 ∧ K₃ ≤ 1 ∧ K₂ ≤ K"),
         K("5 ≤ K * K₂ ∧ K₂ ≤ 1"), K("0 < K ∧ 5 ≤ K * K₂ ∧ 0 < K₂ ∧ K₂ ≤ 1"), K("0 < K ∧ 5 ≤ K * K₂ ∧ 0 < K₂")),
        ("rider",) * 5 + (None, None, "rider", None, "rider"))
    arm("D11 a function that grows is read through, any other is a term by itself: what is shown of K says nothing of `g K`",
        (K("0 < K ∧ 5 ≤ Real.log K"), K("5 ≤ Real.log K"), K("0 < K ∧ 5 ≤ Real.sqrt (K : ℝ)"), K("0 < K ∧ 5 ≤ Real.log (-K)"), K("-5 ≤ Real.sqrt K"), R("∃ R : Reg, 5 ≤ Real.log (R.a : ℝ) ∧ (1 ≤ R.a → P)")[0], K("5 ≤ g K"), K("5 ≤ g K", "2 ≤ g K"), K("0 < K ∧ K ≤ 7 ∧ 1 ≤ K", "2 ≤ g K"), K("1 ≤ K₂ ∧ g K₂ ≤ K"), K("0 < K", "0 ≤ g K")),
        (None, "rider", None, "rider", "rider", None, "rider", None, "hidden", "rider", "rider"))
    arm("D12 the ORDER shape reads the same bounds: its sign written `-δ₀ < 0`, a partner bounded on the wrong side; `-δ < 0` is δ's sign",
        R(*(f"∃ (δ₀ K₂ : ℝ) (R : Reg), {x} → ¬ Fails R" for x in ("-δ₀ < 0 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ", "0 < δ₀ ∧ K₂ ≤ 10 ∧ K₂ ≤ δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ",
            "0 < δ₀ ∧ 1 ≤ K₂ ∧ K₂ ≤ δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → Door R δ", "0 < δ₀ ∧ ∀ δ : ℝ, δ ≤ δ₀ → -δ < 0"))), ("order", "order", None, None))
    arm("D13 a sum is read through its brackets and past its first minus sign, and an equation on a multiple of K pins it", (K("5 ≤ 3 - 1 + K"), K("5 ≤ 2 - (3 - K)"), K("5 ≤ 2 - (3 + K)"), K("2 * K = 20")), (None, None, "rider", None))
    arm("D14 a rider on two parts of one constant asks for both; one on `0 * K` is not answered by anything shown",
        (K("5 ≤ p.1", "50 ≤ p.1 + p.2"), K("5 ≤ p.1 ∧ 5 ≤ p.2", "50 ≤ p.1 + p.2"), K("5 ≤ K", "1 ≤ 0 * K")), ("rider", None, "rider"))
    arm("D15 a chosen structure inside a call stays a rider; in an ORDER shape `5 ≤ δ` is no sign of δ",
        R("∃ R : Reg, T ∧ (5 ≤ g R → P)", "∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ ≤ δ₀ → 5 ≤ δ → P"), ("rider", "order"))
    why = rider_shape(": ∃ x₀ : ℕ, 0 < x₀ ∧ (Two x₀ 3 → P) := sorry", table)[1]
    arm("H12 the reason names the constant, the relation found and the definitions gone through",
        (why, rider_shape(": ∃ K : ℕ, 0 < K ∧ (Exact K 3 → P) := sorry", table)[1]),
        ([("hidden", "x₀", "(x₀) ≤ (3) (inside Two.Gate)")], [("hidden", "K", "(3) = (K) (inside Exact)")]))
    later = {n: rider_shape(sig, table) for n, _l, sig in fc.theorems(fc.strip_comments(FIXTURE_LATER))}
    shapes = {n: x[0] for n, x in later.items()}
    arm("L1 a later variable under a zero factor or a zero divisor, the other constant free: later", S("zero_factor", "zero_divisor"), ("later", "later"))
    arm("L2 the factor shown positive, or the constant itself; a term that names the variable with no such factor; the constant only in a term that goes; the constant bounded on its side: not read",
        S("zero_shown", "zero_itself", "zero_part", "zero_gone", "zero_held"), (None,) * 5)
    arm("L3 a factor under a power is not bare (a declared limit)", S("zero_power"), (None,))
    arm("L4 a threshold and a bound on the same variable from the other side: either way round, through a power, by a bounded binder, against a constant chosen with it",
        S("window", "window_mirror", "window_power", "window_binder", "window_chosen"), ("later",) * 5)
    arm("L5 the second antecedent shown at the threshold itself, as strict as it is: the ordinary small parameter, and a ceiling. Not read",
        S("small_parameter", "small_parameter_weak", "ceiling"), (None,) * 3)
    arm("L6 `0 ≤ δ₀` beside `0 < δ` leaves δ₀ = 0, and a bound on the threshold's other side leaves it free: later", S("window_weak_sign", "window_wrong_side"), ("later", "later"))
    arm("L7 the threshold bounded on the side it would leave by; a far side that names a later variable, or a constant chosen after a `∀`; a threshold that is not bare; two bounds from one side: not read",
        S("window_held", "window_later_far", "window_after", "window_scaled", "window_same_side"), (None,) * 5)
    arm("L8 `later` is said only where no other shape is, and the reasons are those of the shape said",
        (later["rider_first"], shapes["hidden_first"]), (("rider", [("rider", "K", "2 ≤ K")]), "hidden"))
    arm("L9 the reason names the constant and the two antecedents, or the antecedent and the factor that goes",
        (later["window"][1], later["zero_factor"][1]),
        ([("later", "x₀", "x₀ ≤ x ∧ x ≤ X")], [("later", "c", "2 ≤ c - k * g T (at k = 0)")]))
    arm("L10 a factor is read through a cast and a type ascription; `k ≠ 0` beside does not take it out, and the statement is listed (a declared limit)",
        (shapes["zero_cast"], shapes["zero_ne"]), ("later", "later"))
    arm("L11 a far side that names the variable itself, or the threshold; a near side that names the threshold; a far side bound by a `∀` before the variable's; "
        "a sign written `δ₀ > 0`; a zero factor with the constant on both sides: not read. A zero factor on the upper side: later",
        S("window_far_itself", "window_far_threshold", "window_near_threshold", "window_far_before", "small_parameter_gt", "zero_both_sides", "zero_upper"), (None,) * 6 + ("later",))
    scratch = tempfile.mkdtemp(prefix="free-riders-selftest-")
    try:
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}

        def git(*a):
            subprocess.run(["git", "-C", scratch, *a], capture_output=True, text=True, env=env, check=True)
        os.makedirs(os.path.join(scratch, "Salt"))
        os.makedirs(os.path.dirname(os.path.join(scratch, BASELINE)))
        src, wit, base = (os.path.join(scratch, *x) for x in (("Salt", "Fx.lean"), ("Salt", "Wit.lean"), tuple(BASELINE.split("/"))))

        def put(path, text):
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(text)
        put(src, "theorem a : ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P) := sorry\ntheorem b : ∃ K : ℝ, 0 < K ∧ (3 ≤ K → P) := sorry\n"
                 "theorem c : ∃ (d : ℝ) (R : Reg), 0 < d ∧ ∀ e : ℝ, 0 < e → e ≤ d → Door R e → P := sorry\n")
        put(wit, "theorem a_isFree : type_of% @Ns.a := sorry\ntheorem other : type_of% @Ns.b := sorry\n")
        git("init", "-q")
        git("add", "Salt")

        def run(lines):
            put(base, "".join(x + "\n" for x in lines))
            return sorted({c for _p, _l, c, _m in check(scratch)[0]})
        K, A = "# kernel: Salt/Wit.lean::a_isFree", "Salt/Fx.lean::a\trider\tfree"
        B, C = "Salt/Fx.lean::b\trider\tunread", "Salt/Fx.lean::c\torder\tordinary"
        W = "# read: the door holds for every e"
        good = ["# header", K, A, B, W, C]
        arm("G1 the baseline that lists exactly what is read: clean", run(good), [])
        arm("G2 a rider-shaped and an order-shaped statement with no line: NEW-RIDER-SHAPED",
            (run([K, A, W, C]), run([K, A, B])), (["NEW-RIDER-SHAPED"], ["NEW-RIDER-SHAPED"]))
        arm("G3 a line whose statement is gone: STALE-BASELINE", run(good + ["Salt/Fx.lean::z\trider\tunread"]), ["STALE-BASELINE"])
        arm("G4 a shape that differs from the one read: BAD-BASELINE", run([K, A, "Salt/Fx.lean::b\torder\tunread", W, C]), ["BAD-BASELINE"])
        arm("G5 an unknown class, two columns, a key twice",
            (run([K, A, "Salt/Fx.lean::b\trider\tfine", W, C]), run([K, A, "Salt/Fx.lean::b\trider", W, C]), run(good + [B])),
            (["BAD-BASELINE", "NEW-RIDER-SHAPED"], ["BAD-BASELINE", "NEW-RIDER-SHAPED"], ["BAD-BASELINE"]))
        arm("G6 class `free` with no `# kernel:` line, and class `ordinary` with no `# read:` line or an empty one",
            (run(["#", A, B, W, C]), run([K, A, B, C]), run([K, A, B, "# read: ", C])), (["BAD-BASELINE"],) * 3)
        arm("G7 a `# kernel:` lemma that is absent, in an untracked file, or about another statement: BAD-BASELINE",
            tuple(run([f"# kernel: {x}", A, B, W, C]) for x in ("Salt/Wit.lean::gone", "Salt/Nofile.lean::a_isFree", "Salt/Wit.lean::other")),
            (["BAD-BASELINE"],) * 3)
        put(wit, "theorem a_isFree : type_of% @Ns.a := sorry\ntheorem other : type_of% @Ns.b := sorry\ntheorem idle : type_of% @Ns.a → True := sorry\n"
                 "theorem either : type_of% @Ns.a ∨ True := sorry\ntheorem pair : type_of% @Ns.b ∧ type_of% @Ns.a := sorry\n")
        arm("G14 a `# kernel:` lemma that only assumes the type, or states it under a `∨`, proves nothing; one conjunct of two does",
            tuple(run([f"# kernel: Salt/Wit.lean::{x}", A, B, W, C]) for x in ("idle", "either", "pair")), (["BAD-BASELINE"], ["BAD-BASELINE"], []))
        arm("G8 a comment vouches for ONE line: the next line needs its own", 
            (run([K, A, "Salt/Fx.lean::b\trider\tfree", W, C]), run([K, A, W, C, "Salt/Fx.lean::b\trider\tordinary"])), (["BAD-BASELINE"],) * 2)
        put(base, "# kernel: Salt/Wit.lean::gone\n" + A + "\n# x\nSalt/Fx.lean::b\trider\tordinary\n")
        arm("G12 parse only: an absent `# kernel:` lemma is not looked up, a missing comment still reads bad",
            tuple([i for i, _m in load_baseline(scratch, k)[1]] for k in (True, False)), ([2, 4], [4]))
        os.remove(base)
        arm("G9 no baseline file: BAD-BASELINE, and every statement NEW", sorted({c for _p, _l, c, _m in check(scratch)[0]}),
            ["BAD-BASELINE", "NEW-RIDER-SHAPED"])
        put(os.path.join(scratch, "Salt", "Untracked.lean"), "theorem t : ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P) := sorry\n")
        arm("G10 an untracked file is not read", run(good), [])
        cli_ok = subprocess.run([sys.executable, os.path.abspath(__file__), "--root", scratch], capture_output=True, text=True).returncode
        run(good[:-1])
        cli_bad = subprocess.run([sys.executable, os.path.abspath(__file__), "--root", scratch], capture_output=True, text=True).returncode
        arm("G14 CLI verdict: clean -> rc 0, new rider-shaped -> rc 1", (cli_ok, cli_bad), (0, 1))
        put(os.path.join(scratch, "Salt", "Gate.lean"), FIXTURE_DEFS)
        put(os.path.join(scratch, "Salt", "Hid.lean"), "theorem h (R : Reg) : ∃ x₀ : ℕ, 0 < x₀ ∧ (Gate x₀ 1 3 → P) := sorry\n")
        git("add", "Salt/Hid.lean")
        arm("G12 a definition in an untracked file opens nothing", run(good), [])
        git("add", "Salt/Gate.lean")
        arm("G13 a hidden bound through another file's structure: NEW-RIDER-SHAPED, and its own line answers it",
            (run(good), run(good + ["Salt/Hid.lean::h\thidden\tunread"]), run(good + ["Salt/Hid.lean::h\trider\tunread"])),
            (["NEW-RIDER-SHAPED"], [], ["BAD-BASELINE"]))
        git("rm", "-q", "--cached", "Salt/Hid.lean", "Salt/Gate.lean")
        put(os.path.join(scratch, "Salt", "Lat.lean"), "theorem w (X : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → x ≤ X → P x := sorry\n")
        git("add", "Salt/Lat.lean")
        arm("G15 a later-shaped statement: NEW-RIDER-SHAPED, its own line answers it, and a line of another shape does not",
            (run(good), run(good + ["Salt/Lat.lean::w\tlater\tunread"]), run(good + ["Salt/Lat.lean::w\trider\tunread"])),
            (["NEW-RIDER-SHAPED"], [], ["BAD-BASELINE"]))
        git("rm", "-q", "--cached", "Salt/Lat.lean")
        os.remove(os.path.join(scratch, "Salt", "Lat.lean"))
        with open(src, "a", encoding="utf-8") as fh:
            fh.write("namespace Fy\ntheorem a : ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P) := sorry\nend Fy\n")
        arm("G11 a second rider-shaped statement of the same name in one file: DUPLICATE-KEY", run(good), ["DUPLICATE-KEY"])
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    bad = sum(1 for a in arms if not a[1])
    for label, ok, got, want in arms:
        print(f"{'ok  ' if ok else 'FAIL'} {label}" + ("" if ok else f"\n       got  {got!r}\n       want {want!r}"))
    print(f"check_free_riders --self-test: {'PASS' if not bad else 'FAIL'} ({len(arms)} arms, {bad} failed)")
    return 1 if bad else 0


def main(argv=None):
    ap = argparse.ArgumentParser(description="list statements one of whose own constants can falsify an antecedent; refuse a new one")
    ap.add_argument("--root", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--explain", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    root = os.path.abspath(a.root)
    findings, summary, found, _rows = check(root)
    if a.list or a.explain:
        for key, (shape, _line, why) in sorted(found.items()):
            print(f"{key}\t{shape}")
            for s, v, ant in (why if a.explain else []):
                print(f"    {s} {v}: {ant[:200]}")
        return 0
    for path, line, cls, msg in findings:
        print(f"{path}:{line}: {cls}: {msg}")
    print(f"check_free_riders: {'FAIL' if findings else 'OK'} ({len(findings)} finding(s)) | {summary}")
    print("\n".join(LIMITS))
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
