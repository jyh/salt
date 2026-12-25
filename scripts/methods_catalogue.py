#!/usr/bin/env python3
"""THE METHODS CATALOGUE + HYPOTHESIS STATUS, BY MACHINE (objective O13, item 2).

Built ON TOP of item 1 (`scripts/results_catalogue.py`): its parser, name index, binder walk,
Prop-valued set and KIND classifier are IMPORTED, never forked.

DELIVERABLE A -- HYPOTHESIS STATUS. For every corpus Prop-valued name P (item 1's set):
  DISCHARGED  some declaration anywhere in `Salt/` whose item-1 KIND is `no-hypothesis-found` has a
              conclusion whose HEAD SYMBOL is P -- after walking leading ∀/→, ONE level of
              top-level ∧ and a leading `∀ᶠ` (`P`, `P args`, `∀ x, P x`, `P ∧ Q`; a producer under `∀ᶠ` is GUARDED). `↔` and definitional unfolding are
              NOT followed, and a conclusion with a top-level `↔`, `∨` or `if … then … else` produces
              nothing: each binds looser than `∧`, so the split would read inside it (`a ↔ b ∧ P`
              is `a ↔ (b ∧ P)`). `=` binds tighter, so `a = b ∧ P` still produces P. A producer
              carrying non-corpus Prop premises (`2 ≤ q → P q`, `(hRH : RiemannHypothesis)`,
              `(hp : p.Prime)`, bound by the declaration or by a section `variable` it uses) is GUARDED, and so
              is one that instantiates P at an argument that is not a name it binds (`theorem : P 3`,
              `theorem (n) : P (n + 1)`, `theorem : P chi4`) or at one name twice (`theorem (n) : P n n`): it
              shows P at those arguments only.
              At least one producer must be unguarded.
  GUARDED     P has such producers and every one of them is GUARDED. P is NOT proved as stated: each
              producer asks for more, or shows P at chosen arguments (`TwinPrimeConjecture` from an open premise).
              A declaration in an INHABITANT file (`INHABITANT_FILES`: O114's vacuity witnesses) never
              discharges: it is listed as a WITNESS of P (P holds at a point chosen to be satisfiable).
  STRUCTURAL  (HEURISTIC, rule printed as data) P hangs as a binder head on >= 1 audited
              conditional result AND P's definition body passes STRUCTURAL_RULE.
  FRAME       P has no producer and passes the parameter-frame rule (FRAME_TEXT, printed as data): a bundle of order
              relations on parameters, not a mathematical claim.
  AT-SOME-PARAMETER  none of the four, and a theorem without a named hypothesis, in an ordinary file, gives P under an
              `∃` (`∃ C, 0 < C ∧ P C`, `∃ N₀, ∀ N, N₀ ≤ N → P N`): P holds at a parameter, or past a bound, that the
              theorem picks. Not a discharge: a result that assumes P at a parameter of its own must be read beside it.
  OPEN        none of the five: a word about this parser, which found no theorem that gives P.
DELIVERABLE B -- METHODS BY MACHINE. Each declaration's PROOF BODY (text after the statement,
up to the next command) is tokenised and every token that resolves in item 1's name index (with
item 1's namespace/open resolution) is a direct reference. Families are seeded by FAMILIES (data,
a CHOICE, printed on the page); family reach is propagated over the reference graph.
THE FREE-CONSTANT MARK (O114). `scripts/free_constants_baseline.tsv` lists the theorems whose real
constant is chosen after their variables; `scripts/check_free_constants.py` reads the statements and keeps that
file current, and its baseline reader is IMPORTED here, never forked. A declaration whose `path::name` is a line
of a class in FREE_MARKS (data) carries a suffix on its KIND cell wherever it has a result row, and the page
lists every such line. DISPLAY ONLY: KIND stays item 1's in every count, and no status reads the mark.
THE FREE-RIDER MARK (O114): the same suffix on the KIND cell for a line of `scripts/free_riders_baseline.tsv` (class
`free`, a choice of the statement's own constants proves it); item 1 holds its marks and reader. That file is the list of them.

Usage:
  python3 scripts/methods_catalogue.py              write docs/METHODS-CATALOGUE.md + docs/methods-catalogue.tsv
  python3 scripts/methods_catalogue.py --stdout     print the page instead
  python3 scripts/methods_catalogue.py --check      exit 1 if either generated file is stale
  python3 scripts/methods_catalogue.py --self-test  run the fixture and the per-arm mutants
"""
from __future__ import annotations

import os
import re
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import results_catalogue as rc  # noqa: E402  (item 1: the parser is reused, not forked)
import check_free_constants as fc  # noqa: E402  (O114: the free-constant baseline's reader, reused, not forked)

REPO = rc.REPO
PAGE = os.path.join("docs", "METHODS-CATALOGUE.md")
TSV = os.path.join("docs", "methods-catalogue.tsv")
COMMAND = "python3 scripts/methods_catalogue.py"
SOME = "AT-SOME-PARAMETER"
STATUSES = ["DISCHARGED", "GUARDED", "STRUCTURAL", "FRAME", SOME, "OPEN"]
RESULT_ROW_CAP = 300   # per-result rows on the page; the TSV carries all of them
REF_CAP_TSV = 8        # direct references listed per TSV row (the count is always full)

# item 1 strips comments inside index_file; memoise so this script strips each file once.
_strip_orig = rc.strip_comments
_strip_cache: dict = {}


def _strip_memo(src):
    k = hash(src), len(src)
    if k not in _strip_cache: _strip_cache[k] = _strip_orig(src)
    return _strip_cache[k]


rc.strip_comments = _strip_memo

# ---------------------------------------------------------------- METHOD FAMILIES (DATA -- A CHOICE)
# family -> rules. A declaration belongs to every family one of whose rules matches:
#   paths  : path prefix · files : base-name substring · ns : namespace prefix of the full name
#   names  : substring of the declaration's last name component · stmt : substring of its statement
FAMILIES = [
    ("circle method / Fourier", dict(files=["CircleMethod", "StrideCircle", "Fourier", "Parseval", "Dft"],
                                     names=["dft", "Dft", "parseval", "Parseval", "fourier", "Fourier",
                                            "circleMethod", "CircleMethod"])),
    ("entropy decrement", dict(paths=["Salt/Entropy/"], names=["condEntropy", "mutualInfo", "entropy", "Entropy"])),
    ("large sieve", dict(paths=["Salt/LS/"], files=["LargeSieve"], names=["largeSieve", "LargeSieve"])),
    ("Selberg/Brun sieve", dict(paths=["Salt/Brun/", "Salt/BrunLower/", "Salt/Chen/", "Salt/Maynard/", "Salt/Parity/"],
                                files=["Sieve", "Selberg"])),
    ("Bombieri-Vinogradov / Siegel-Walfisz", dict(paths=["Salt/BV/", "Salt/SW/"], files=["SiegelWalfisz"])),
    ("zero-density / zero-free regions", dict(paths=["Salt/Vk/", "Salt/Vmvt/"], files=["Zero", "Zeta", "ZFR"],
                                              names=["zeroFree", "ZeroFree", "zeroDensity", "ZeroDensity"])),
    ("character sums / L-functions", dict(paths=["Salt/HB/", "Salt/Weil/"], files=["Char", "LFunction", "Dirichlet"],
                                          stmt=["DirichletCharacter", "LSeries"])),
    ("exponential sums", dict(paths=["Salt/ExpSum/", "Salt/Weil/"], files=["ExpSum", "Weyl", "VdC", "Kloosterman"],
                              names=["expSum", "ExpSum", "weilSum", "WeilSum"])),
    ("Mertens / PNT-type", dict(paths=["Salt/Mertens/"], files=["Mertens", "PNT"], names=["mertens", "Mertens"])),
    ("certificates / explicit numerics", dict(paths=["Salt/Certs/"], files=["CertEval"], ns=["Salt.CertEval", "Salt.Certs"])),
    ("explog/lognum numeral tactic", dict(ns=["Salt.Tactic"])),
    ("Matomaki-Radziwill / Halasz (short intervals)", dict(paths=["Salt/MR/"], files=["Halasz"])),
]
FAMILY_NAMES = [f for f, _ in FAMILIES]

# ---------------------------------------------------------------- STRUCTURAL (DATA -- A HEURISTIC)
STRUCTURAL_RULE = dict(
    max_body_chars=600,
    allowed_heads=list(rc.RELATIONS) + ["∨", "Not", "Nat.Coprime", "Coprime", "IsCoprime", "Squarefree",
                                        "Nat.Prime", "Prime", "Even", "Odd", "Disjoint", "True", "False",
                                        "Fin"],   # the type of a bound `(k : Fin n)`, which (iv) allows
    forbidden_substrings=["Tendsto", "atTop", "=O[", "=o[", "∫", "∑'", "tsum", "limsup", "liminf", "Summable",
                          "HasSum", "deriv", "Filter", "∀ᶠ", "∃ᶠ", "volume", "Measure", "Real.exp", "Real.log",
                          "∑", "∏"],
    quantifier_bounds=["∈", "<", "≤", "⊆", "∣", ": Fin "],
)
STRUCTURAL_TEXT = (
    "P is STRUCTURAL iff (i) P is a binder head of >= 1 audited conditional result; (ii) P has a readable "
    "definition body (def/abbrev body after any `fun … =>`, or a Prop structure's fields joined by ∧) of at most "
    "`max_body_chars` characters; (iii) the body contains none of `forbidden_substrings`; (iv) every ∀/∃ in it is "
    "BOUNDED (its binder text, up to the depth-0 comma, contains one of `quantifier_bounds`); (v) every head symbol of "
    "every ∀/→-part and ∧-conjunct of the body, under an `∃` too, is in `allowed_heads` or is itself a STRUCTURAL corpus Prop (fixpoint); "
    "(vi) the body references NO corpus declaration other than a STRUCTURAL corpus Prop (so an estimate on a corpus "
    "function — a count, a weighted sum — is never STRUCTURAL: it is a hypothesis). "
    "DISCHARGED and GUARDED take precedence over STRUCTURAL.")


# ---------------------------------------------------------------- the corpus
def family_of(d) -> frozenset:
    out = set()
    base = os.path.basename(d.path)
    last = d.name.rsplit(".", 1)[-1]
    for i, (_, r) in enumerate(FAMILIES):
        if any(d.path.startswith(p) for p in r.get("paths", ())) \
                or any(s in base for s in r.get("files", ())) \
                or any(d.name == n or d.name.startswith(n + ".") for n in r.get("ns", ())) \
                or any(s in last for s in r.get("names", ())) \
                or any(s in d.stmt for s in r.get("stmt", ())):
            out.add(i)
    return frozenset(out)


_BOUND_WORDS = sorted(k for k in rc.KEYWORDS if k not in ("in", "at", "with", "by", "fun", "where", "local",
                                                          "scoped", "public", "meta"))
BOUNDARY_RE = re.compile(r"\n(?=@\[|#|(?:%s)\b)" % "|".join(re.escape(k) for k in _BOUND_WORDS))


def attach_bodies(files: dict, decls: dict):
    """Give every indexed declaration `.proof` = its full body text (statement end -> next command)."""
    by_site = defaultdict(list)
    for d in decls.values(): by_site[(d.path, d.line)].append(d)
    for path in sorted(files):
        text = rc.strip_comments(files[path])
        ms = list(rc.DECL_RE.finditer(text))
        for k, m in enumerate(ms):
            line = text.count("\n", 0, m.start(3)) + 1 if k == 0 else None
            if k: line = prev_line + text.count("\n", ms[k - 1].start(3), m.start(3))
            prev_line = line
            mname = re.match(r"\s+(\([^)]*\)\s*)?(" + rc.IDENT_RE.pattern + ")", text[m.end(3):])
            if not mname: continue
            cand = [d for d in by_site.get((path, line), ()) if d.short == mname.group(2)]
            if not cand: continue
            head = m.end(3) + mname.end(0)
            mm = re.match(r"\.\{[^}]*\}", text[head:])
            if mm: head += len(mm.group(0))
            stop = rc.statement_end(text, head)
            nxt = ms[k + 1].start(0) if k + 1 < len(ms) else len(text)
            b = BOUNDARY_RE.search(text, stop, nxt)
            end = b.start() if b else nxt
            for d in cand:
                if not hasattr(d, "proof"): d.proof = text[stop:end]
    for d in decls.values():
        if not hasattr(d, "proof"): d.proof = ""


def direct_refs(d, decls, cache) -> list:
    out, seen = [], set()
    ctx = (tuple(d.ns), tuple(d.opens))
    for m in rc.IDENT_RE.finditer(d.proof):
        s = m.start()
        if s and d.proof[s - 1] in ".'_": continue          # field/dot notation: `h.foo`, `(x).bar`
        tok = m.group(0)
        if tok in rc.KEYWORDS: continue
        key = (tok,) + ctx
        if key not in cache: cache[key] = rc.resolve(tok, d.ns, d.opens, decls)
        r = cache[key]
        if r and r != d.name and r not in seen:
            seen.add(r); out.append(r)
    return out


def load_corpus(files: dict, ledgers: list):
    decls: dict = {}
    for p in sorted(files): rc.index_file(p, files[p], decls, {})
    props = rc.build_propdefs(decls)
    attach_bodies(files, decls)
    audited = {}
    for lp in ledgers:
        for ident, ln, ns, opens in rc.parse_ledger(files[lp]):
            full = rc.resolve(ident, ns, opens, decls)
            if full and full not in audited: audited[full] = None
    kinds, hyps = {}, {}
    for n in audited:
        kinds[n], hyps[n] = rc.classify(decls[n], props)
    return decls, props, audited, kinds, hyps


# ---------------------------------------------------------------- deliverable A
_OPEN_A, _CLOSE_A = "([{⟨⦃", ")]}⟩⦄"
_ATOM_IDENT = re.compile(r"^[^\s()\[\]{}⟨⟩⦃⦄,:]+$")


def _top_atoms(s: str) -> list:
    """The top-level application arguments of `s` (whitespace-separated, brackets kept whole)."""
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in _OPEN_A: depth += 1
        elif ch in _CLOSE_A: depth -= 1
        if ch.isspace() and depth == 0:
            if cur: out.append(cur); cur = ""
        else:
            cur += ch
    if cur: out.append(cur)
    return out


def _forall_names(t: str) -> set:
    """Names bound by every `∀ …,` in `t` (bracketed or bare)."""
    names: set = set()
    for m in re.finditer("∀", t):
        rest = t[m.end():]
        c = rc.find_top(rest, lambda s, i: s[i] == ",")
        if c < 0: continue
        bnd = rest[:c].strip()
        bs, _ = rc.parse_binders(bnd)
        if bs:
            for _, ns, _ in bs: names |= set(ns)
        else:
            k = bnd.find(":")
            names |= set((bnd[:k] if k >= 0 else bnd).split())
    return names


# Premises item 1's `prop_shaped` does not see (a CHOICE, printed in the page's limits): a Prop CONSTANT, and a
# predicate written with dot notation or bare (`p.Prime`, `χ.IsPrimitive`, `[Finite S]`).
PREMISE_CONSTS = rc.OPEN_CONSTS
PREMISE_PREDS = ("Prime", "IsPrimitive", "IsMultiplicative", "IsQuadratic", "Odd", "Even", "Coprime", "Monic",
                 "Finite", "Infinite", "Nonempty", "Squarefree", "IsUnit", "Injective", "Surjective", "Bijective")


def _premise_like(t: str, d, props) -> bool:
    if rc.prop_shaped(t, d.ns, d.opens, props): return True
    return any(h.rsplit(".", 1)[-1] in PREMISE_CONSTS + PREMISE_PREDS for h in rc.heads(t))


_BINDERS = ("∃", "∀", "fun ", "λ")


def _conjuncts(final: str) -> list:
    """The top-level conjuncts of `final`. A conjunct that starts with a binder (`∃`, `∀`, `fun`, `λ`), or with
    `¬` before one, runs to the end, so the `∧`s after it are under the binder: `a ∧ ∃ y, b ∧ P y` and
    `a ∧ ¬ ∃ y, b ∧ P y` have two conjuncts, not three."""
    parts = rc.split_top(final, "∧")
    for k, c in enumerate(parts):
        if c.strip().lstrip("¬ ").startswith(_BINDERS):
            return parts[:k] + [" ∧ ".join(x.strip() for x in parts[k:])]
    return parts


def _looser_than_and(final: str) -> bool:
    """A top-level `↔`, `∨` or `if`: the conclusion is not a conjunction, whatever `∧` it holds."""
    if final.startswith("if "): return True
    return any(rc.find_top(final, lambda s, i, t=t: s.startswith(t, i)) >= 0 for t in (" if ", "↔", "∨"))


def _at_specific_args(s: str, head: str, bound: set) -> bool:
    """`head a₁ … aₙ` with some aᵢ that is not a bound name (or `_`), or with one bound name twice (`P n n` shows
    P on the diagonal only): P at specific arguments."""
    seen = set()
    for a in _top_atoms(s.lstrip("@").strip()[len(head):]):
        a = rc.strip_parens(a)
        if a == "_": continue
        if a in seen or not (_ATOM_IDENT.match(a) and a in bound):
            return True
        seen.add(a)
    return False


def _used_vars(d) -> list:
    """The section `variable` binders that this declaration takes: item 1's rule (a name of the binder stands in the
    statement or in an `include`), and an instance binder one of whose own names does (Lean adds those by itself)."""
    toks = set(rc.IDENT_RE.findall(d.stmt)) | d.includes
    return [b for b in d.vars if b[0] in ("(", "[") and b[2] and
            (any(n in toks for n in b[1]) or (b[0] == "[" and toks & set(rc.IDENT_RE.findall(b[2])[1:])))]


def _arrows(t: str, d, props) -> list:
    """`rc.arrow_parts` less the binders that carry data (`∀ (n : ℕ), P n`): they are no premises. As there, each arrow
    is read inside the scope of its quantifier: `∃ C, ∀ x, A x → P C x` is one part, a conclusion that starts with `∃`,
    and not a premise `∃ C, ∀ x, A x` followed by `P C x`."""
    t = rc.strip_parens(t)
    q = rc.quantified(t)
    if q and q[0] == "∀":
        return [typ for _, _, typ in rc.parse_binders(q[1])[0] if typ and _premise_like(typ, d, props)] + _arrows(q[2], d, props)
    if len(rc.split_scoped(t, "↔")) > 1: return [t]         # `A ↔ B → P` is `A ↔ (B → P)`: it shows P under no premise
    parts = rc.split_scoped(t, "→")
    return parts[:-1] + _arrows(parts[-1], d, props) if len(parts) > 1 else [t]


def _eventual(parts: list, d, props):
    """`_arrows`' list walked through a leading `∀ᶠ`: (parts, True) when the last part is `∀ᶠ … in …, body`: a P
    shown under it is shown for all large values, not for every one."""
    under = False
    while True:
        s = rc.strip_parens(parts[-1])
        q = rc.quantified(s) if s.startswith("∀ᶠ") else None
        if not q: return parts, under
        parts, under = parts[:-1] + _arrows(q[2], d, props), True


def producer_heads(d, props):
    """(corpus Prop names this declaration's conclusion produces, guarded?)."""
    bs, concl = rc.split_decl(d)
    if concl is None: return [], False
    parts = _arrows(concl, d, props)
    guarded = any(op in ("(", "[") and t and _premise_like(t, d, props) for op, _, t in _used_vars(d) + bs) \
        or len(parts) > 1
    final = rc.strip_parens(parts[-1])
    bound = {n for _, ns, _ in bs for n in ns} | _forall_names(concl)
    out = []
    if final.startswith(("∃", "¬")): return [], guarded       # head is ∃ / ¬, never P
    if _looser_than_and(final): return [], guarded         # `a ↔ b ∧ P`, `if c ∧ P then …`, `P ∧ Q ∨ R`
    for c in _conjuncts(final):                          # ONE level of conjunction; a binder runs to the end
        cp, under = _eventual(_arrows(c, d, props), d, props)
        guarded = guarded or under                       # `∀ᶠ n, P n`: shown for large n only
        if len(cp) > 1:
            if any(rc.resolve(h, d.ns, d.opens, props) for t in cp[:-1] for h in rc.heads(t)): continue
            guarded = True
        s = rc.strip_parens(cp[-1])
        if s.startswith(("∃", "¬")): continue
        if rc.find_top(s, lambda t, i: t.startswith("∧", i)) >= 0: continue   # a deeper ∧: not walked
        hs = rc.heads(s)
        if len(hs) != 1: continue
        r = rc.resolve(hs[0], d.ns, d.opens, props)
        if r and _at_specific_args(s, hs[0], bound):
            guarded = True                               # P at specific arguments: shown there only
        if r and r not in out: out.append(r)
    return out, guarded


def _under_exists(t: str, under: bool = False) -> list:
    """The heads that a conclusion of type `t` gives under an `∃`, at any depth: walked are the body of a quantifier, the last
    part of an arrow and every side of `∧`. NOT walked: `↔`, `∨`, and a statement under `¬`."""
    t = rc.strip_parens(t)
    q = rc.quantified(t)
    if q: return _under_exists(q[2], under or q[0] in ("∃", "∃!"))
    if len(rc.split_scoped(t, "↔")) > 1: return []
    parts = rc.split_scoped(t, "→")
    if len(parts) > 1: return _under_exists(parts[-1], under)
    if len(rc.split_scoped(t, "∨")) > 1: return []
    conj = rc.split_scoped(t, "∧")
    if len(conj) > 1: return [h for c in conj for h in _under_exists(c, under)]
    return rc.heads(t) if under and not t.startswith("¬") else []


def witness_heads(d, props):
    """Corpus Props P that the conclusion gives under an `∃` (`∃ w, … ∧ P w`): NOT a discharge."""
    concl = rc.split_decl(d)[1]
    if concl is None or "∃" not in concl: return []
    return list(dict.fromkeys(r for r in (rc.resolve(h, d.ns, d.opens, props) for h in _under_exists(concl)) if r))


PRODUCER_KWS = ("theorem", "lemma", "def", "abbrev", "instance", "opaque", "irreducible_def")
# Files whose producers with no hypothesis found are INHABITANTS, never discharges (data, a CHOICE): O114's vacuity
# witnesses show a bundle satisfiable at a point chosen for that purpose, not at any consumer's arguments.
INHABITANT_FILES = ("Salt/MR/VacuityWitnesses.lean", "Salt/MR/DoorFailsWitnesses.lean",
                    "Salt/MR/GatedWitnesses.lean", "Salt/MR/DoorRowCarriedWitness.lean",
                    "Salt/MR/SievedDoorSqLW.lean",
                    "Salt/MR/DoorRowCarriedW/Point.lean", "Salt/MR/DoorRowCarriedW/Floors.lean",
                    "Salt/MR/DoorRowCarriedW/Band.lean", "Salt/MR/DoorRowCarriedW/Door.lean",
                    "Salt/MR/DoorRowCarriedW/Window.lean", "Salt/MR/DoorRowCarriedW/Exit.lean",
                    "Salt/MR/DoorRowCarriedSiblings.lean", "Salt/MR/DoorRowCarriedPoolW.lean",
                    "Salt/MR/DoorRowCarriedLW.lean", "Salt/MR/DoorRowCarriedT0W.lean",
                    "Salt/MR/DoorBandBaseW.lean", "Salt/MR/DoorCapBasePerBlockW.lean",
                    "Salt/MR/MRTPropA3Vacuity.lean", "Salt/MR/JointWitnesses.lean",
                    "Salt/MR/JointWitnessesSide.lean", "Salt/MR/JointWitnessesTower.lean",
                    "Salt/MR/JointWitnessesField.lean",
                    "Salt/MR/StandaloneWitnessesB37.lean",
                    "Salt/MR/StandaloneWitnesses.lean",
                    "Salt/MR/StandaloneWitnessesB36.lean",
                    "Salt/MR/StandaloneWitnessesB38.lean",
                    "Salt/MR/StandaloneWitnessesB39.lean",
                    "Salt/MR/A2Frame3W.lean",
                    "Salt/MR/StandaloneWitnessesB40.lean",
                    "Salt/MR/StandaloneWitnessesB41.lean",
                    "Salt/MR/StandaloneWitnessesB42.lean",
                    "Salt/MR/StandaloneWitnessesB43.lean",
                    "Salt/MR/StandaloneWitnessesB44.lean")


def def_body(d, decls):
    if d.kw in ("structure", "class"):
        fs = rc.structure_fields(d)
        return " ∧ ".join("(%s)" % f.strip() for f in fs) if fs else ""
    b = d.proof.strip()
    if not b.startswith(":="): return ""
    b = b[2:].strip()
    while True:
        m = re.match(r"(?:fun|λ)\s[^=]*?=>\s*", b)
        if not m: break
        b = b[m.end():]
    return b.strip()


def body_heads(t: str) -> list[str]:
    """Every head symbol of a definition body, for rule (v): of each ∀/→-part, of each side of `∧`, and of what stands
    under an `∃`, which rule (iv) has bounded. `rc.heads` stops at an `∃`: the head of all in its scope is `Exists`."""
    t = rc.strip_parens(t)
    parts = rc.arrow_parts(t)
    if parts == [t]:
        q = rc.quantified(t) if t.startswith("∃") else None
        parts = [q[2]] if q else rc.split_scoped(t, "∧")
    return rc.heads(t) if parts == [t] else [h for p in parts for h in body_heads(p)]


def structural_body_ok(d, decls, props, structural) -> bool:
    R = STRUCTURAL_RULE
    b = def_body(d, decls)
    if not b or len(b) > R["max_body_chars"]: return False
    if any(s in b for s in R["forbidden_substrings"]): return False
    for m in re.finditer(r"[∀∃]!?", b):
        rest = b[m.end():]
        c = rc.find_top(rest, lambda t, i: t[i] == ",")
        binder = rest[:c] if c >= 0 else rest
        if not any(q in binder for q in R["quantifier_bounds"]): return False
    for m in rc.IDENT_RE.finditer(b):
        if m.start() and b[m.start() - 1] in ".'_": continue
        r = rc.resolve(m.group(0), d.ns, d.opens, decls)
        if r and r != d.name and not (r in props and r in structural): return False
    for h in body_heads(b):
        if h in R["allowed_heads"]: continue
        r = rc.resolve(h, d.ns, d.opens, props)
        if r and r in structural and r != d.name: continue
        return False
    return True


# ---------------------------------------------------------------- FRAME (DATA -- A HEURISTIC, O13 pull 2)
FRAME_RULE = dict(
    relations=["≤", "<", "=", "≠", "≥", ">", "∣", "∈", "∉"],
    binder_types=["ℕ", "ℝ", "ℚ", "ℤ"],
    forbidden_substrings=["∃", "∨", "↔", "¬", "Tendsto", "atTop", "=O[", "=o[", "=ᶠ[", "≤ᶠ[", "~[", "∫", "∑", "∏",
                          "tsum", "limsup", "liminf", "Summable", "HasSum", "deriv", "Filter", "∀ᶠ", "∃ᶠ", "volume",
                          "Measure", "ℂ", "‖", "LFunction", "DirichletCharacter", "riemannZeta", "Complex"],
    # closed-form ℕ/ℝ-valued arithmetic in their own arguments (each body read at source, O13 pull 2):
    # no sum, no set, no ℂ, no corpus analytic object; each references only mathlib or this list.
    allowed_corpus_helpers=[
        "Salt.MR.calE", "Salt.MR.calP", "Salt.MR.calQK", "Salt.MR.s13GK", "Salt.MR.Adoor", "Salt.MR.AdoorL",
        "Salt.MR.doorRowFloor", "Salt.MR.theta293", "Salt.MR.rho293", "Salt.MR.s13Aexp", "Salt.MR.s13Eta",
        "Salt.MR.ramQbase", "Salt.MR.a2Level1", "Salt.MR.a2Level1_L", "Salt.MR.H1door", "Salt.MR.H1doorL",
        "Salt.MR.Q83", "Salt.MR.P83", "Salt.MR.H83", "Salt.MR.vkStripConst", "Salt.MR.s13Mr", "Salt.MR.calH",
        "Salt.MR.s13Lr", "Salt.MR.s13EpsD", "Salt.MR.mrAlpha", "Salt.MR.arcDen", "Salt.MR.s13BlockExp",
        "Salt.MR.s13BlockExp_gk", "Salt.MR.s13BlockFloor", "Salt.MR.s13BlockFloor_gk", "Salt.MR.Tstar",
        "Salt.MR.ballMertensThreshold", "Salt.MR.ramRbot", "Salt.MR.seamT0",
    ],
)
FRAME_TEXT = (
    "P is FRAME iff its readable definition body (def/abbrev body after any `fun … =>`, or a Prop structure's OWN "
    "fields joined by ∧) (i) contains none of `forbidden_substrings`; (ii) after walking leading ∀-binders — each "
    "binder's type in `binder_types`, untyped, or bounded by a relation (`n ∈ A`) — and → premises and top-level ∧, "
    "every atom is an ORDER RELATION (a depth-0 symbol from `relations`), `True`, or a FRAME corpus Prop (fixpoint); "
    "(iii) every token of the body that resolves to a corpus declaration is a FRAME corpus Prop or is in "
    "`allowed_corpus_helpers`. Mathlib functions (`Real.log`, `Real.exp`, `Nat.log`, casts) are outside the corpus and "
    "are not restricted beyond (i). Precedence: DISCHARGED, GUARDED, STRUCTURAL, FRAME, OPEN. "
    "A FRAME name is a bundle of range conditions on its own parameters: its negation is 'the parameters are out of "
    "range', never a fulcrum horn.")


def _frame_binder_ok(bnd: str) -> bool:
    R = FRAME_RULE
    bnd = bnd.strip()
    if any(rc.find_top(bnd, lambda t, i, r=r: t.startswith(r, i)) >= 0 for r in R["relations"]):
        return True                                           # a bounded binder: `n ∈ A`, `x ≤ y`
    bs, rest = rc.parse_binders(bnd)
    if bs:
        return not rest.strip() and all(t.strip() in R["binder_types"] for _, _, t in bs)
    k = rc.top_colon(bnd)
    return k < 0 or bnd[k + 1:].strip() in R["binder_types"]


def _frame_shape_ok(s: str, d, props, frame) -> bool:
    R = FRAME_RULE
    s = rc.strip_parens(s)
    if not s: return False
    if s.startswith("∀"):
        c = rc.find_top(s, lambda t, i: t[i] == ",")
        if c < 0 or not _frame_binder_ok(s[1:c]): return False
        return _frame_shape_ok(s[c + 1:], d, props, frame)
    parts = [p.strip() for p in rc.split_top(s, "→")]
    if len(parts) > 1: return all(_frame_shape_ok(p, d, props, frame) for p in parts)
    conj = rc.split_top(s, "∧")
    if len(conj) > 1: return all(_frame_shape_ok(c, d, props, frame) for c in conj)
    if s == "True": return True
    if any(rc.find_top(s, lambda t, i, r=r: t.startswith(r, i)) >= 0 for r in R["relations"]): return True
    m = rc.IDENT_RE.match(s.lstrip("@"))
    if not m: return False
    r = rc.resolve(m.group(0), d.ns, d.opens, props)
    return bool(r) and r != d.name and r in frame


def frame_body_ok(d, decls, props, frame) -> bool:
    R = FRAME_RULE
    b = def_body(d, decls)
    if not b or any(x in b for x in R["forbidden_substrings"]): return False
    for m in rc.IDENT_RE.finditer(b):
        if m.start() and b[m.start() - 1] in ".'_": continue
        r = rc.resolve(m.group(0), d.ns, d.opens, decls)
        if r and r != d.name and not (r in props and r in frame) and r not in R["allowed_corpus_helpers"]:
            return False
    return _frame_shape_ok(b, d, props, frame)


def frame_set(decls, props) -> set:
    """The FRAME rule's fixpoint over EVERY corpus Prop (status-blind; the status precedence is applied after)."""
    frame: set = set()
    for _ in range(12):
        new = {P for P in props if frame_body_ok(decls[P], decls, props, frame)}
        if new == frame: break
        frame = new
    return frame


def hypothesis_status(decls, props, audited, kinds, hyps):
    producers = defaultdict(list)     # P -> [(name, guarded)]
    cond_producers = defaultdict(list)
    witness = defaultdict(list)
    supply = defaultdict(list)        # P -> the theorems that give P under an `∃`: no hypothesis found, ordinary file
    cond_some = defaultdict(set)      # P -> those of cond_producers[P] that give P under an `∃` only
    for n, d in decls.items():
        if d.kw not in PRODUCER_KWS: continue
        hs, guarded = producer_heads(d, props)
        ws = witness_heads(d, props)
        if not hs and not ws: continue
        k, hy = rc.classify(d, props)
        # a producer whose only named hypotheses are open conjectures of mathlib stays a (GUARDED) producer here
        if k == rc.PLAIN or (k == "conditional" and all(h.lstrip("¬") in rc.OPEN_CONSTS for h in hy)):
            for P in ws:
                witness[P].append(n)
                if k == rc.PLAIN and d.path not in INHABITANT_FILES: supply[P].append(n)
            k = rc.PLAIN
        elif k == "conditional":
            for P in ws:
                if P not in hs: cond_producers[P].append(n); cond_some[P].add(n)
        for P in hs:
            if P == n: continue
            if k == rc.PLAIN:
                if d.path in INHABITANT_FILES:                 # an inhabitant: a witness, never a discharge
                    if n not in witness[P]: witness[P].append(n)
                else: producers[P].append((n, guarded))
            elif k == "conditional": cond_producers[P].append(n)
    for ns in list(witness.values()) + list(supply.values()):  # the page names the first: an ordinary file, the shortest statement
        ns.sort(key=lambda n: (decls[n].path in INHABITANT_FILES, len(decls[n].stmt), n))
    hang = defaultdict(list)
    for n in audited:
        for h in hyps[n]: hang[h].append(n)
    structural: set = set()
    for _ in range(4):                                     # fixpoint over Props built from Props
        new = {P for P in props if P in hang and P not in producers
               and structural_body_ok(decls[P], decls, props, structural)}
        if new == structural: break
        structural = new
    frame = frame_set(decls, props)
    status = {}
    for P in props:
        if producers.get(P): status[P] = "GUARDED" if all(g for _, g in producers[P]) else "DISCHARGED"
        elif P in structural: status[P] = "STRUCTURAL"
        else: status[P] = "FRAME" if P in frame else (SOME if supply.get(P) else "OPEN")
    return status, producers, cond_producers, hang, witness, frame, supply, cond_some


# ---------------------------------------------------------------- FREE-CONSTANT MARK (O114)
# The marked classes, the matcher and the baseline readers are item 1's (results_catalogue): one matcher for
# both pages, imported and not forked. Here the suffix goes on a result's KIND cell.
FREE_MARKS, RIDER_MARKS, FREE_SEP = rc.FREE_MARKS, rc.RIDER_MARKS, rc.FREE_SEP
free_marks, baseline_rows = rc.free_marks, rc.baseline_rows
RIDERS = rc.fr.BASELINE


def kind_cell(r) -> str:
    """Item 1's KIND, with the suffix of each baseline that lists the result under a marked class."""
    return (r["kind"] + (FREE_SEP + FREE_MARKS[r["free"]] if r.get("free") else "")
            + (FREE_SEP + RIDER_MARKS[r["rider"]] if r.get("rider") else ""))


# ---------------------------------------------------------------- deliverable B
def build_graph(decls):
    cache: dict = {}
    names = sorted(decls)
    idx = {n: i for i, n in enumerate(names)}
    succ = [[idx[r] for r in direct_refs(decls[n], decls, cache)] for n in names]
    return names, idx, succ


def sccs(n, succ):
    """Iterative Tarjan; returns SCCs in reverse topological order (sinks first)."""
    index, low, on, st, out = [-1] * n, [0] * n, [False] * n, [], []
    counter = 0
    for root in range(n):
        if index[root] >= 0: continue
        work = [(root, 0)]
        while work:
            v, pi = work.pop()
            if pi == 0:
                index[v] = low[v] = counter; counter += 1; st.append(v); on[v] = True
            recursed = False
            for j in range(pi, len(succ[v])):
                w = succ[v][j]
                if index[w] < 0:
                    work.append((v, j + 1)); work.append((w, 0)); recursed = True; break
                if on[w]: low[v] = min(low[v], index[w])
            if recursed: continue
            if low[v] == index[v]:
                comp = []
                while True:
                    w = st.pop(); on[w] = False; comp.append(w)
                    if w == v: break
                out.append(comp)
            if work:
                u = work[-1][0]
                low[u] = min(low[u], low[v])
    return out


def propagate(names, succ, fam, audited_idx):
    """reach[v]: family bitmask over v's STRICT transitive closure; anc[v]: bitset (over audited
    ordinal) of audited results that reach v strictly."""
    n = len(names)
    comps = sccs(n, succ)
    comp_of = [0] * n
    for ci, c in enumerate(comps):
        for v in c: comp_of[v] = ci
    famask = [sum(1 << f for f in fam[v]) for v in range(n)]
    reach = [0] * n
    for c in comps:                                        # sinks first
        m = 0
        for v in c:
            for w in succ[v]:
                m |= famask[w] | reach[w]
        for v in c: reach[v] = m
    pred = [[] for _ in range(n)]
    for v in range(n):
        for w in succ[v]: pred[w].append(v)
    abit = [(1 << audited_idx[v]) if v in audited_idx else 0 for v in range(n)]
    anc = [0] * n
    for c in reversed(comps):                              # sources first
        m = 0
        for v in c:
            for u in pred[v]:
                m |= abit[u] | anc[u]
        for v in c: anc[v] = m
    return reach, anc, famask


# ---------------------------------------------------------------- the build
def build(files: dict, ledgers: list, families=None, baseline=None, riders=None):
    """`baseline`, `riders`: the rows of the free-constant and the free-rider baseline (None: nothing is marked)."""
    global FAMILIES
    saved = FAMILIES
    if families is not None: FAMILIES = families
    try:
        decls, props, audited, kinds, hyps = load_corpus(files, ledgers)
        status, producers, condp, hang, witness, frame, supply, csome = hypothesis_status(decls, props, audited, kinds, hyps)
        free, free_unmatched = free_marks(decls, baseline or {})
        rider, rider_unmatched = free_marks(decls, riders or {}, RIDER_MARKS, RIDERS)
        names, idx, succ = build_graph(decls)
        fam = [family_of(decls[nm]) for nm in names]
        aud_list = sorted(audited)
        audited_idx = {idx[a]: i for i, a in enumerate(aud_list)}
        reach, anc, famask = propagate(names, succ, fam, audited_idx)
        results = {}
        for a in aud_list:
            v = idx[a]
            dfam = 0
            for w in succ[v]: dfam |= famask[w]
            results[a] = dict(kind=kinds[a], free=free.get(a), rider=rider.get(a), path=decls[a].path, line=decls[a].line,
                              refs=[names[w] for w in succ[v]], own=famask[v], direct=dfam,
                              trans=reach[v], indeg=bin(anc[v]).count("1"))
        nfam = len(FAMILIES)
        fstats = []
        for f in range(nfam):
            bit = 1 << f
            members = [v for v in range(len(names)) if famask[v] & bit]
            amembers = [v for v in members if v in audited_idx]
            dep = 0
            for v in members: dep |= anc[v]
            own = 0
            for v in amembers: own |= 1 << audited_idx[v]
            by_kind = {k: sum(1 for a in aud_list if results[a]["trans"] & bit and results[a]["kind"] == k)
                       for k in rc.KINDS}
            top = sorted(amembers, key=lambda v: (-bin(anc[v]).count("1"), names[v]))[:10]
            fstats.append(dict(members=len(members), amembers=len(amembers), by_kind=by_kind,
                               dependents=bin(dep).count("1"), external=bin(dep & ~own).count("1"),
                               top=[(names[v], bin(anc[v]).count("1")) for v in top]))
        receipt = dict(decls=len(decls), props=len(props), audited=len(audited),
                       shadows=rc.shadowed(decls, props), edges=sum(len(s) for s in succ), with_body=sum(1 for d in decls.values() if d.proof.strip()))
        return dict(decls=decls, props=props, status=status, frame=frame, producers=producers, condp=condp, hang=hang, witness=witness, supply=supply, csome=csome,
                    results=results, fstats=fstats, receipt=receipt, audited=audited, families=list(FAMILIES),
                    free=free, free_unmatched=free_unmatched,
                    free_lines=sum(1 for r in (baseline or {}).values() if r[1] in FREE_MARKS),
                    rider=rider, rider_unmatched=rider_unmatched,
                    rider_lines=sum(1 for r in (riders or {}).values() if r[1] in RIDER_MARKS))
    finally:
        FAMILIES = saved


def fams_str(mask, families, codes=False) -> str:
    sep = "," if codes else "; "
    return sep.join(("F%02d" % (i + 1)) if codes else families[i][0]
                    for i in range(len(families)) if mask >> i & 1) or "-"


# ---------------------------------------------------------------- render
CONTROLS = (("Salt.MR.FlatDoorAllGradesW", "DISCHARGED"), ("Salt.MR.MRTDoorAllGrades", "OPEN"),
            ("TwinPrimeConjecture", "GUARDED"), ("Salt.MR.MmuChiRate", "DISCHARGED"),
            ("Salt.MR.DoorBaseFrame", "FRAME"), ("Salt.MR.DoorArithFrameRho_L", "FRAME"),
            ("Salt.MR.CofactorSocket", "OPEN"), ("Salt.Fulcrum.FulcrumQualityMin", "OPEN"),
            ("Salt.MR.ShortIntervalDatum", "GUARDED"), ("Salt.MR.S16CofactorSupply_L_gk", SOME))


def render(B, base: str, digest: str) -> tuple[str, str]:
    st, prod, condp, hang, res, fs, decls = (B["status"], B["producers"], B["condp"], B["hang"], B["results"],
                                             B["fstats"], B["decls"])
    families, audited, rcp = B["families"], B["audited"], B["receipt"]
    L = []
    L.append("# THE METHODS CATALOGUE + HYPOTHESIS STATUS — by machine (O13 item 2)")
    L.append("")
    L.append("> **GENERATED — do not edit by hand.** Regenerate: `%s` · staleness gate: `%s --check`." % (COMMAND, COMMAND))
    L.append("> Base: last commit touching `Salt/` = `%s` · source digest `%s` (the same digest as item 1's "
             "`docs/CATALOGUE.md`). Full per-result data: `%s`." % (base, digest, TSV))
    L.append("")
    L.append("## Receipt")
    L.append("")
    L.append("Declarations indexed: %d · with a proof/definition body: %d · direct corpus references (edges): %d · "
             "audited results: %d · corpus Prop-valued names: %d." % (rcp["decls"], rcp["with_body"], rcp["edges"],
                                                                     rcp["audited"], rcp["props"]))
    L.append("")
    fm, f_un = B["free"], B["free_unmatched"]
    f_res = sorted(a for a in res if res[a]["free"])
    f_prod = sorted({n for ps in prod.values() for n, _ in ps if n in fm})
    L.append("Free-constant baseline (`%s`, O114): %d lines of a marked class (%s) · declarations matched: %d · lines "
             "matching no indexed declaration: %d · audited results carrying the mark: %d (%s) · marked names in a "
             "producers list: %d."
             % (fc.BASELINE, B["free_lines"], ", ".join("`%s`" % c for c in FREE_MARKS), len(fm), len(f_un), len(f_res),
                ", ".join("%s %d" % (k, sum(1 for a in f_res if res[a]["kind"] == k)) for k in rc.KINDS
                          if any(res[a]["kind"] == k for a in f_res)) or "none", len(f_prod)))
    L.append("")
    r_res = [res[a] for a in res if res[a]["rider"]]
    L.append("Free-rider baseline (`%s`, O114): %d lines of a marked class (%s) · declarations matched: %d · lines "
             "matching no indexed declaration: %d · audited results carrying the mark: %d (%s) · marked names in a "
             "producers list: %d."
             % (RIDERS, B["rider_lines"], ", ".join("`%s`" % c for c in RIDER_MARKS), len(B["rider"]),
                len(B["rider_unmatched"]), len(r_res), rc.by_kind(r_res),
                len({n for ps in prod.values() for n, _ in ps if n in B["rider"]})))
    L.append("")
    L.append("## Hypothesis status (Deliverable A)")
    L.append("")
    hung = {P for P in st if hang.get(P)}
    L.append("| status | corpus Props | hung on >= 1 audited conditional result | audited conditional results hanging on them |")
    L.append("|---|---|---|---|")
    for s in STATUSES:
        ps = [P for P in st if st[P] == s]
        L.append("| %s | %d | %d | %d |" % (s, len(ps), sum(1 for P in ps if P in hung),
                                          len({r for P in ps for r in hang.get(P, [])})))
    L.append("| **all** | %d | %d | %d |" % (len(st), len(hung), len({r for P in st for r in hang.get(P, [])})))
    L.append("")
    L.append("**GUARDED does not mean proved.** Every producer of a GUARDED Prop carries non-corpus Prop premises "
             "(`2 ≤ q → P q`) or shows P at specific arguments only. The premise can be as strong as P or stronger: "
             "`TwinPrimeConjecture` is GUARDED because two theorems derive it from premises that are themselves open. "
             "Until pull request #1048 this page counted these Props as DISCHARGED.")
    L.append("")
    L.append("**AT-SOME-PARAMETER does not mean proved either.** A theorem in which the parser found no named hypothesis gives "
             "the Prop under an `∃`: P holds at a parameter that the theorem picks (`∃ C, 0 < C ∧ P C`) or past a bound that it "
             "picks (`∃ N₀, ∀ N, N₀ ≤ N → P N`), perhaps under a premise that has no name. Whether that serves a result "
             "which assumes P depends on the parameter that the result asks for: read the two together. The tables below name the theorem with the shortest statement.")
    L.append("")
    n_open = [P for P in st if st[P] == "OPEN"]
    L.append("**OPEN is a word about this parser.** It found no theorem that gives the Prop, at its own arguments or under "
             "an `∃`, outside the INHABITANT files (LIMITS). It does not say that the Prop is false, or that nothing is known. It does not put a "
             "reduction together with a proved premise: `WinFrontierMW` reads OPEN, and `gaps_le_twelve` obtains it at one large "
             "cutoff from `winSlackM_ev` and `winFrontierMW_of`. And %d of the %d "
             "OPEN Props have a witness in the tables below, most of them O114's inhabitants."
             % (sum(1 for P in n_open if B["witness"].get(P)), len(n_open)))
    L.append("")
    fr = B["frame"]
    L.append("FRAME overlap (the FRAME rule is evaluated on EVERY corpus Prop, status-blind; precedence then assigns one "
             "status): %d Props pass the FRAME rule — %d are DISCHARGED, %d are GUARDED, %d are STRUCTURAL "
             "(STRUCTURAL kept, not re-labelled), %d carry status FRAME. STRUCTURAL Props that FAIL the FRAME rule: %d."
             % (len(fr), sum(1 for P in fr if st[P] == "DISCHARGED"), sum(1 for P in fr if st[P] == "GUARDED"),
                sum(1 for P in fr if st[P] == "STRUCTURAL"),
                sum(1 for P in fr if st[P] == "FRAME"), sum(1 for P in st if st[P] == "STRUCTURAL" and P not in fr)))
    L.append("")
    L.append("## LIMITS — read these beside every count above")
    L.append("")
    L.append("- **Everything item 1's LIMITS say applies** (source-level parse, no elaboration; macros/`alias`/"
             "`to_additive`/`simps` invisible; implicit binders not walked; the Prop-valued set is itself heuristic).")
    L.append(rc.shadow_line(B["receipt"]["shadows"]))
    L.append("- **DISCHARGED is a SOURCE-LEVEL head match.** A producer's conclusion head (after ∀/→, ONE level "
             "of top-level ∧ and a leading `∀ᶠ`) must resolve to P; a producer under `∀ᶠ` shows P for large values only and is "
             "marked GUARDED; a conclusion with a top-level `↔`, `∨` or `if … then … else` produces "
             "nothing, since each binds looser than `∧`, and a conjunct that starts with `∃`, `∀` or `fun` runs to the "
             "end of the conclusion, with or without a `¬` before it (`a ∧ ∃ y, b ∧ P y` gives P at some parameter only). `↔`, definitional unfolding, `.mp`/`.1` projections, anonymous "
             "`instance : P`, and producers generated by macros are NOT seen — so OPEN may over-count. `P args` counts: "
             "a producer at SPECIFIC arguments (`theorem : P 3`) or under side conditions is marked GUARDED, and a Prop "
             "with no other kind of producer has status GUARDED — read the producer before relying on it. A Prop is "
             "DISCHARGED when at least one producer is not GUARDED. A premise is a binder that item 1 reads "
             "as Prop-shaped, or whose head is `RiemannHypothesis`, or ends in a "
             "predicate on the script's `PREMISE_PREDS` list (`Prime`, `IsPrimitive`, `Finite`, `Coprime`, …): a "
             "CHOICE, so another Prop constant or predicate written as a binder is missed. The specific-argument "
             "mark reads "
             "source text: a bound name under a type ascription (`P (x : ℝ)`), passed as a named argument "
             "(`P (q := k)`), or bound by a section `variable` reads as specific, and so does a bound name written twice "
             "(`P n n`). A premise bound by a section `variable` is read when the statement or an `include` names it. "
             "An argument fixed by elaboration and not written (an inferred type or instance) is not read.")
    L.append("- **A Prop under an `∃` is never discharged by that theorem.** `∃ w, … ∧ P w` gives the status %s, "
             "after GUARDED, STRUCTURAL and FRAME; a GUARDED Prop may have such a theorem too, and its row does not say so. "
             "Whether it serves a given consumer depends on how the consumer quantifies P's parameters — a question this "
             "parser does not answer. An arrow is read inside the scope of its quantifier, so `∃ C, ∀ x, A x → P C x` gives P "
             "under the `∃` and is no GUARDED producer. Not read: whether P's arguments depend on the names that the `∃` binds. "
             "The word follows the text: `∀ᶠ N in atTop, P N` reads GUARDED, and `∃ N₀, ∀ N, N₀ ≤ N → P N`, which says the same, does not." % SOME)
    L.append("- **A declaration in an INHABITANT file never discharges** (%s, a CHOICE: O114's vacuity witnesses). "
             "It shows P satisfiable at a point chosen for that purpose, not at any consumer's arguments, so it is "
             "listed as a WITNESS of P and P keeps the status that the other theorems give it, `∃` or no `∃`. A file is matched by its path; a witness moved to another file discharges again."
             % ", ".join("`%s`" % f for f in INHABITANT_FILES))
    L.append("- **A producer's own KIND is item 1's classifier:** a theorem with a corpus-Prop binder, or whose conclusion "
             "assumes a corpus Prop at any depth, is conditional and does NOT discharge (it is listed as a conditional producer: a REDUCTION, not a proof).")
    L.append("- **STRUCTURAL is a HEURISTIC** (rule below, as data). It only separates benign predicates "
             "(bounded arithmetic / membership conditions) from unproved hypotheses; a STRUCTURAL name is not "
             "proved anywhere, its instances are expected to be produced by a proof step at the use site.")
    L.append("- **FRAME is a HEURISTIC** (rule below, as data): a bundle of order relations over the Prop's own "
             "parameters, built only from mathlib functions and a WRITTEN allow-list of corpus arithmetic helpers. It "
             "is not proved anywhere; it is separated from OPEN because its negation is 'the parameters are out of "
             "range', never a fulcrum horn. A frame that references a corpus helper NOT on the allow-list stays OPEN "
             "(the rule errs toward OPEN); a local variable sharing a corpus name also keeps a Prop OPEN. A projection of "
             "a PARAMETER (`R.Hlo` for `R : ChowlaRegime`) is not a corpus token, so a range condition on a regime's "
             "fields can be FRAME even though the regime's type is a corpus structure.")
    L.append("- **Hang counts are over AUDITED conditional results only**, as in item 1's payoff table.")
    L.append("- **References are TOKENS in the proof body** that resolve in item 1's name index with item 1's "
             "namespace/`open` resolution. Dot/field notation (`h.foo`, `(x).bar`), notation, `simp` sets named by "
             "attribute, instance resolution and elaboration-time references are INVISIBLE; a local variable that "
             "shares a corpus declaration's name is a FALSE edge. mathlib is outside the graph.")
    L.append("- **Transitive closure is STRICT** (a result's own family is reported separately as `own`) and "
             "within the corpus only. The family map is a CHOICE (below); a declaration may sit in several families "
             "or none. Transitive in-degree = number of AUDITED results whose strict closure contains the declaration.")
    L.append("- **A `%s%s` suffix on a KIND is O114's baseline, read as data, not this parser's reading.** A result "
             "whose path and written name are a line of `%s` carries the suffix of its class (%s): its real constant "
             "is chosen after its variables, so a KIND of `no-hypothesis-found` says that no hypothesis bundle was found and does NOT say its bound "
             "has content. The class is a reader's, assigned in that file; `scripts/check_free_constants.py` reads "
             "the statements and refuses a line gone stale. The baseline's other classes (%s) are not marked. The mark "
             "is DISPLAY ONLY: every count on this page uses item 1's KIND (Families × KIND counts a marked "
             "`no-hypothesis-found` result as such), and no status reads it; the Receipt prints how many marked "
             "names stand in a producers list. A line is matched by path AND name, so a name declared twice in one "
             "file (two namespaces) is marked at both. A baselined theorem that is not an audited result has no "
             "result row; the section `Free-constant statements` lists every marked line, audited or not."
             % (FREE_SEP, FREE_MARKS["free"], fc.BASELINE,
                ", ".join("`%s`: `%s%s`" % (c, FREE_SEP, s) for c, s in FREE_MARKS.items()),
                ", ".join("`%s`" % c for c in fc.CLASSES if c not in FREE_MARKS)))
    L.append("- **A `%s%s` suffix on a KIND is the same kind of mark, from `%s`** (%s): class `free`, a choice "
             "of the statement's own constants proves it; class `unread`, it has a shape that can allow this and no "
             "reader has read it. Item 1's LIMITS say what that does and does not mean. DISPLAY ONLY, as above. This page has no section "
             "for these lines: that file lists them, and for the class `free` it cites the lemma beside each."
             % (FREE_SEP, RIDER_MARKS["free"], RIDERS,
                ", ".join("`%s`: `%s%s`" % (c, FREE_SEP, s) for c, s in RIDER_MARKS.items())))
    L.append("- **Per-result rows on this page are CAPPED at %d** (the most depended-upon audited results); every "
             "audited result is in `%s` (direct references listed up to %d per row, the count always full)."
             % (RESULT_ROW_CAP, TSV, REF_CAP_TSV))
    L.append("")
    L.append("<details><summary>STRUCTURAL rule (data in the script)</summary>")
    L.append("")
    L.append(STRUCTURAL_TEXT)
    L.append("")
    for k, v in STRUCTURAL_RULE.items():
        L.append("- `%s`: %s" % (k, rc.md_escape(", ".join("`%s`" % x for x in v) if isinstance(v, list) else str(v))))
    L.append("")
    L.append("</details>")
    L.append("")
    L.append("<details><summary>FRAME rule (data in the script)</summary>")
    L.append("")
    L.append(FRAME_TEXT)
    L.append("")
    for k, v in FRAME_RULE.items():
        L.append("- `%s`: %s" % (k, rc.md_escape(", ".join("`%s`" % x for x in v) if isinstance(v, list) else str(v))))
    L.append("")
    L.append("</details>")
    L.append("")
    L.append("<details><summary>Method family map — A CHOICE (data in the script)</summary>")
    L.append("")
    L.append("| family | rules |")
    L.append("|---|---|")
    for f, r in families:
        L.append("| %s | %s |" % (f, rc.md_escape(" · ".join("%s: %s" % (k, ", ".join("`%s`" % x for x in v))
                                                          for k, v in r.items()))))
    L.append("")
    L.append("</details>")
    L.append("")
    L.append("## Positive controls")
    L.append("")
    for P, want in CONTROLS:
        got = st.get(P, "ABSENT")
        pr = ", ".join("`%s`" % n for n, _ in prod.get(P, [])[:3]) or "none"
        L.append("- `%s`: **%s** (expected %s) · producers: %s · conditional producers: %d · hang count: %d"
                 % (P, got, want, pr, len(condp.get(P, [])), len(hang.get(P, []))))
    L.append("")

    def prod_cell(P):
        ps = prod.get(P, [])
        if not ps:                                   # no producer: name a witness (∃ / inhabitant) if one exists
            ws = B["supply" if st[P] == SOME else "witness"].get(P, [])
            if not ws: return "—"
            d = decls[ws[0]]
            return rc.md_escape("%s `%s` (%s:%d)%s" % ("under `∃`:" if st[P] == SOME else "— · witness", ws[0], d.path, d.line,
                                                                 " +%d" % (len(ws) - 1) if len(ws) > 1 else ""))
        out = []
        for n, g in ps[:3]:
            d = decls[n]
            out.append("`%s`%s%s (%s:%d)" % (n, " ✓audited" if n in audited else "", " GUARDED" if g else "",
                                             d.path, d.line))
        if len(ps) > 3: out.append("+%d" % (len(ps) - 3))
        return rc.md_escape(" · ".join(out))

    L.append("## THE O2 PAYOFF TABLE — OPEN hypotheses ranked by hang-count")
    L.append("")
    L.append("Which single unproved Prop, if proved, unlocks the most audited results. `cond. producers` = corpus "
             "theorems that REDUCE it to other hypotheses (`k ∃`: k of them give it under an `∃` only). `witnesses (∃ / inhabitant)` = theorems with no named hypothesis found, declared in an INHABITANT "
             "file, that conclude `P args` or `∃ w, … P w …`, and theorems anywhere that give `∃ w, … P w …` from `RiemannHypothesis` alone. A witness shows P at some parameter, "
             "perhaps under a premise that has no name, and is not a discharge — read it before ranking P as unproved. GUARDED and %s Props are unproved as stated too "
             "and are NOT ranked here: %d and %d of them hang on at least one audited conditional result (next table)."
             % ((SOME,) + tuple(sum(1 for P in st if st[P] == s and P in hung) for s in ("GUARDED", SOME))))
    L.append("")
    L.append("| rank | hypothesis | hang count | cond. producers | witnesses (∃ / inhabitant) | defined at |")
    L.append("|---|---|---|---|---|---|")
    opens = sorted((P for P in st if st[P] == "OPEN" and hang.get(P)), key=lambda P: (-len(hang[P]), P))
    for i, P in enumerate(opens, 1):
        k_some = len(B["csome"].get(P, ()))
        L.append("| %d | `%s` | %d | %d%s | %s | %s:%d |" % (
            i, rc.md_escape(P), len(hang[P]), len(condp.get(P, [])), " (%d ∃)" % k_some if k_some else "",
            rc.md_escape(", ".join("`%s`" % w for w in B["witness"].get(P, [])[:2])
                         + (" +%d" % (len(B["witness"][P]) - 2) if len(B["witness"].get(P, [])) > 2 else "")) or "—",
            decls[P].path, decls[P].line))
    L.append("")
    L.append("## Item 1's payoff table, re-ranked by status")
    L.append("")
    L.append("| hypothesis | status | hang count | producer(s) |")
    L.append("|---|---|---|---|")
    for P in sorted(hung, key=lambda P: (STATUSES.index(st[P]), -len(hang[P]), P)):
        L.append("| `%s` | %s | %d | %s |" % (rc.md_escape(P), st[P], len(hang[P]), prod_cell(P)))
    L.append("")
    L.append("## Every corpus Prop not hung on an audited result (%d)" % (len(st) - len(hung)))
    L.append("")
    L.append("| hypothesis | status | producer(s) |")
    L.append("|---|---|---|")
    for P in sorted((P for P in st if P not in hung), key=lambda P: (STATUSES.index(st[P]), P)):
        L.append("| `%s` | %s | %s |" % (rc.md_escape(P), st[P], prod_cell(P)))
    L.append("")
    L.append("## Families × KIND (Deliverable B) — audited results whose STRICT closure reaches the family")
    L.append("")
    L.append("| family | decls in family | audited in family | " + " | ".join(rc.KINDS) +
             " | audited dependents | external dependents |")
    L.append("|---|---|---|" + "---|" * len(rc.KINDS) + "---|---|")
    for i, f in enumerate(families):
        s = fs[i]
        L.append("| %s | %d | %d | " % (f[0], s["members"], s["amembers"]) +
                 " | ".join(str(s["by_kind"][k]) for k in rc.KINDS) + " | %d | %d |" % (s["dependents"], s["external"]))
    L.append("")
    L.append("`audited dependents` = audited results whose strict closure contains a member of the family; "
             "`external` excludes the family's own audited members.")
    L.append("")
    L.append("## The load-bearing methods — per family, top 10 audited members by transitive in-degree")
    L.append("")
    order = sorted(range(len(families)), key=lambda i: -fs[i]["external"])
    for i in order:
        L.append("### %s — %d external dependents" % (families[i][0], fs[i]["external"]))
        L.append("")
        if not fs[i]["top"]:
            L.append("(no audited member)"); L.append(""); continue
        L.append("| audited member | in-degree | file:line |")
        L.append("|---|---|---|")
        for n, c in fs[i]["top"]:
            L.append("| `%s` | %d | %s:%d |" % (rc.md_escape(n), c, decls[n].path, decls[n].line))
        L.append("")
    L.append("## Dormant machinery — families by fewest external dependents (candidates for the fulcrum-broadly item)")
    L.append("")
    L.append("| family | external dependents | audited members | decls |")
    L.append("|---|---|---|---|")
    for i in sorted(range(len(families)), key=lambda i: (fs[i]["external"], families[i][0])):
        L.append("| %s | %d | %d | %d |" % (families[i][0], fs[i]["external"], fs[i]["amembers"], fs[i]["members"]))
    L.append("")
    L.append("## Free-constant statements — O114's baseline, the marked classes (%d)" % len(fm))
    L.append("")
    L.append("Every declaration that a line of `%s` of a marked class names, by path and name. Each is a theorem whose "
             "real constant is chosen after its variables (class `free`), or one the nested rule lists and no reader "
             "has read yet (class `unread`). Read the statement before citing one as a bound." % fc.BASELINE)
    L.append("")
    L.append("**A baseline line's constant is chosen per point, so it is not a uniform estimate.** Its `∃` stands "
             "after the statement's variables, so the witness may be a different number at every point, whatever "
             "the name or the docstring says. Read by elaborated type at main 2d50a299 (O114), 87 of the 90 "
             "lines are per point (one of them, `hbEulerLog_tendsto`, is a limit, so its witness is determined at "
             "each point rather than free); the other three are `last` lines of class `ordinary` whose `∃` "
             "mentions none of the variables before it: the two in `Salt/MR/FlatDoorStandoff.lean` and "
             "`not_fulcrum_siegelFree_SW`. A per-point statement cannot be "
             "consumed as one bound with one constant for every point. A proof that needs one constant takes it "
             "from a statement that puts the constant outside the variables or takes it as a hypothesis: the Chen "
             "count does this with `Salt.Chen.count_bound_uniformK` (`Salt/Chen/CountAtOp3.lean`), not with "
             "`tripleSum_le_weighted_pairSum` or its sharp twin.")
    L.append("")
    L.append("| statement | baseline class | KIND | in-degree | file:line |")
    L.append("|---|---|---|---|---|")
    for n in sorted(fm):
        r = res.get(n)
        L.append("| `%s` | %s | %s | %s | %s:%d |" % (rc.md_escape(n), fm[n], kind_cell(r) if r else "— (not an audited result)",
                                                    r["indeg"] if r else "—", decls[n].path, decls[n].line))
    L.append("")
    if f_un:
        L.append("Baseline lines of a marked class that match NO indexed declaration (%d; this catalogue indexes "
                 "`Salt/` only): %s." % (len(f_un), ", ".join("`%s`" % k for k in f_un)))
        L.append("")
    L.append("## Audited results — the %d most depended-upon (cap; all rows in `%s`)" % (RESULT_ROW_CAP, TSV))
    L.append("")
    L.append("| result | kind | in-degree | direct refs | own family | direct families | transitive families |")
    L.append("|---|---|---|---|---|---|---|")
    top = sorted(res, key=lambda a: (-res[a]["indeg"], a))[:RESULT_ROW_CAP]
    for a in top:
        r = res[a]
        L.append("| `%s` | %s | %d | %d | %s | %s | %s |" % (rc.md_escape(a), kind_cell(r), r["indeg"], len(r["refs"]),
                                                            fams_str(r["own"], families), fams_str(r["direct"], families),
                                                            fams_str(r["trans"], families)))
    L.append("")
    page = "\n".join(L) + "\n"
    T = ["# GENERATED by `%s` — base %s · digest %s. record=hyp: status/hang/producers (!g = GUARDED; status GUARDED = "
         "every producer is, so NOT proved as stated; !e = gives P under an ∃, listed at status AT-SOME-PARAMETER); "
         "record=result: methods; a result's kind ends in %s when %s lists it (O114: its constant is chosen after "
         "its variables), and in %s when %s does (O114: a choice of its own constants proves it, or `unread`). Family codes: %s"
         % (COMMAND, base, digest, " or ".join("`%s%s`" % (FREE_SEP, s) for s in FREE_MARKS.values()), fc.BASELINE,
                                             " or ".join("`%s%s`" % (FREE_SEP, s) for s in RIDER_MARKS.values()), RIDERS,
                                             " · ".join("F%02d=%s" % (i + 1, f) for i, (f, _) in enumerate(families))),
         "record\tname\tstatus_or_kind\tfile:line\thang_or_indeg\tproducers_or_refcount\town\tdirect_families"
         "\ttransitive_families\trefs"]
    for P in sorted(st):
        T.append("hyp\t%s\t%s\t%s:%d\t%d\t%s\t\t\t\t" % (P, st[P], decls[P].path, decls[P].line, len(hang.get(P, [])),
                                                         ",".join([n + ("!g" if g else "") for n, g in prod.get(P, [])] +
                                                                  [n + "!e" for n in (B["supply"][P] if st[P] == SOME else ())])))
    for a in sorted(res):
        r = res[a]
        refs = r["refs"][:REF_CAP_TSV]
        more = len(r["refs"]) - len(refs)
        T.append("result\t%s\t%s\t%s:%d\t%d\t%d\t%s\t%s\t%s\t%s" % (
            a, kind_cell(r), r["path"], r["line"], r["indeg"], len(r["refs"]), fams_str(r["own"], families, True),
            fams_str(r["direct"], families, True), fams_str(r["trans"], families, True),
            ",".join(refs) + (",+%d" % more if more > 0 else "")))
    return page, "\n".join(T) + "\n"


def generate():
    files, ledgers, digest = rc.load_repo()
    B = build(files, ledgers, baseline=rc.load_free_baseline("methods_catalogue"),
              riders=rc.load_rider_baseline("methods_catalogue"))
    base = rc.git("log", "-1", "--abbrev=8", "--format=%h", "--", "Salt") or "unknown"
    page, tsv = render(B, base, digest)
    return page, tsv, B


# ---------------------------------------------------------------- self-test
FIXTURE = {
    "Salt/Fx/Defs.lean": '''
namespace Salt.Fx
def HDis (n : ℕ) : Prop := ∀ m, m ≤ n → m ≤ n
def HLoose (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n
def HRH (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 2
def HPr (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 3
def HEqConj (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 1
def HPt (n : ℕ) : Prop := ∀ m, m ≤ n → m ≤ n
def HPt3 (n : ℕ) : Prop := ∀ m, m ≤ n → m ≤ n
def HConj : Prop := ∀ x : ℕ, x = x
def HIff : Prop := ∀ x : ℕ, x = x
def HCondProd : Prop := ∀ x : ℕ, 0 ≤ x
def HOpen : Prop := ∀ x : ℕ, ∃ y, x < y
def HStruct (q : ℕ) (A : Finset ℕ) : Prop :=
  ∀ n ∈ A, n ≠ 0 ∧ Nat.Coprime n q
def HNested : Prop := ∀ x : ℕ, x ≤ x + 1
def HWit (c : ℕ) : Prop := ∀ x : ℕ, x ≤ x + c
def fxw (n : ℕ) : ℕ := n
def HGate (x T : ℝ) : Prop := Real.exp (30 * Real.log x) ≤ T
structure HFrame (X j : ℕ) : Prop where
  X_three : (3 : ℝ) ≤ (X : ℝ)
  h_four : 4 ≤ 2 ^ j ∧ j ≠ 0
  gate : HGate (X : ℝ) (2 * (X : ℝ))
def HSock (b : ℕ → ℕ) (R : ℕ) : Prop := ∀ n : ℕ, n ≤ R → fxw (b n) ≤ R
def HInh (c : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + c
def HDiag (m n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + m * n
def HVar (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 4
def HInst (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 5
def HEv (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 6
def HEvWit (c n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + c * n + 7
def HInner (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 8
def HScope (c n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + c * n + 9
def HDeep (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 10
def HCondEx (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 11
def HRHEx (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 12
def HTyped (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 13
def HTypedP (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 14
def HBeside (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x < y + n + 15
def HRefuted (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + y < n
def HStructG (q : ℕ) (A : Finset ℕ) : Prop :=
  ∀ n ∈ A, n ≠ 1 ∧ Nat.Coprime n q
def HStructE (n : ℕ) : Prop := n ≠ 1 ∧ ∃ k ∈ Finset.range n, n ≤ 2 * k ∧ Nat.Coprime k n ∧ ∀ (j : Fin n), j.1 ≤ n
end Salt.Fx
''',
    "Salt/LS/Fx.lean": '''
namespace Salt.LS
theorem ls_core : 1 ≤ 2 := by norm_num
theorem free_c : 1 ≤ 3 := by norm_num
end Salt.LS
''',
    "Salt/Entropy/Fx.lean": '''
namespace Salt.Entropy
theorem ent_core : 2 ≤ 3 := by norm_num
theorem ent_uses_ls : 1 ≤ 2 := Salt.LS.ls_core
end Salt.Entropy
''',
    "Salt/Fx/Main.lean": '''
import Salt.Fx.Defs
namespace Salt.Fx
open Salt.Entropy
theorem top_a : 1 ≤ 2 := by
  -- Salt.LS.ls_core in a comment must not count
  exact (ent_uses_ls)
theorem top_b : 2 ≤ 3 := Salt.Entropy.ent_core
theorem top_c (h : HStruct 3 ∅) : True := trivial
theorem top_d (h : HOpen) : True := trivial
theorem top_e (h : HOpen) (h2 : HNested) : True := trivial
theorem hdis_holds : ∀ n, HDis n := fun n m h => h
theorem hpt_three : HPt 3 := fun m h => h
theorem hpt_bound (k : ℕ) : HPt k := fun m h => h
theorem hpt3_only (k : ℕ) : HPt3 (k + 3) := fun m h => h
theorem hrh_cond (hRH : RiemannHypothesis) (k : ℕ) : HRH k := fun x => ⟨x + 1, by omega⟩
theorem hpr_cond (p : ℕ) (hp : p.Prime) : HPr p := fun x => ⟨x + 1, by omega⟩
theorem loose_iff (n : ℕ) : n = n ↔ True ∧ HLoose n := by simp
theorem loose_ite (n : ℕ) : fxw n = if n ≠ 0 ∧ HLoose n then 1 else 0 := by simp
theorem loose_or (n : ℕ) : HLoose n ∧ True ∨ n = n := Or.inr rfl
theorem deep_ex (n : ℕ) : n = n ∧ ∃ y, y = n ∧ HDeep y ∧ y ≤ n := ⟨rfl, n, rfl, fun x => ⟨x + 1, by omega⟩, le_rfl⟩
theorem beside_ex (n : ℕ) : (∀ m : ℕ, HBeside m) ∧ ∃ y, n ≤ y := ⟨fun m x => ⟨x + 1, by omega⟩, n, le_rfl⟩
theorem iff_ex (n : ℕ) : ∃ y : ℕ, y = n + 1 ↔ y = 0 ∧ HLoose y := ⟨n + 2, by omega⟩
theorem or_ex (n : ℕ) : ∃ y, HLoose y ∨ y = n := ⟨n, Or.inr rfl⟩
theorem neg_ex : ∃ y : ℕ, ¬ ∀ w, w ≤ y → w = 1 ∧ HLoose w := ⟨0, fun h => by simpa using (h 0 le_rfl).1⟩
theorem typed_all : ∀ (n : ℕ), HTyped n := fun n x => ⟨x + 1, by omega⟩
theorem typed_prem : ∀ (n : ℕ) (_ : 2 ≤ n), HTypedP n := fun n _ x => ⟨x + 1, by omega⟩
theorem deep_all : ∀ m : ℕ, ∃ y, m ≤ y ∧ (0 ≤ m → HDeep (y + m)) := fun m => ⟨m, le_rfl, fun _ x => ⟨x + 1, by omega⟩⟩
theorem scope_ex : ∃ c : ℕ, ∀ n, 1 ≤ n → HScope c n := ⟨0, fun n _ x => ⟨x + 1, by omega⟩⟩
theorem condex_ex (h : HOpen) : ∃ c : ℕ, HCondEx c := ⟨0, fun x => ⟨x + 1, by omega⟩⟩
theorem condex_at (h : HOpen) : HCondEx 0 := fun x => ⟨x + 1, by omega⟩
theorem rhex_ex (hRH : RiemannHypothesis) : ∃ c : ℕ, HRHEx c := ⟨0, fun x => ⟨x + 1, by omega⟩⟩
theorem loose_iffarr (n : ℕ) : n = n ↔ 1 ≤ 2 → HLoose n := by simp
theorem loose_neg (n : ℕ) : n = n ∧ ¬ ∃ y, y < n ∧ HLoose y := ⟨rfl, fun ⟨y, h, _⟩ => by omega⟩
theorem refutes_all : ¬ ∀ n, 1 ≤ n → HRefuted n := fun h => by obtain ⟨y, hy⟩ := h 1 le_rfl 1; omega
theorem eqconj_holds (n : ℕ) : fxw n = n ∧ HEqConj n := ⟨rfl, fun x => ⟨x + 1, by omega⟩⟩
theorem conj_holds : HConj ∧ 1 ≤ 2 := ⟨fun x => rfl, by norm_num⟩
theorem iff_only : HIff ↔ True := by simp [HIff]
theorem cp (h : HOpen) : HCondProd := fun x => Nat.zero_le x
theorem wit : ∃ c : ℕ, 0 ≤ c ∧ HWit c := ⟨0, le_rfl, fun x => le_rfl⟩
theorem nested : (HNested ∧ True) ∧ True := ⟨⟨fun x => Nat.le_succ x, trivial⟩, trivial⟩
theorem free_c (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (n : ℝ) ≤ C := ⟨n, Nat.cast_nonneg n, le_rfl⟩
theorem free_k (h : HNested) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (n : ℝ) ≤ C := ⟨n, Nat.cast_nonneg n, le_rfl⟩
theorem free_n (n : ℕ) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ C : ℝ, 0 ≤ C ∧ X ≤ (n : ℝ) + C :=
  ⟨0, fun X hX => ⟨X, hX, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩⟩
theorem free_o (n : ℕ) : ∃ c : ℝ, 0 < c ∧ c * 0 ≤ (n : ℝ) := ⟨1, one_pos, by simp⟩
theorem free_u (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (n : ℝ) ≤ C + 1 := ⟨n, Nat.cast_nonneg n, by linarith⟩
theorem hdiag_only (k : ℕ) : HDiag k k := fun x => ⟨x + 1, by omega⟩
theorem hev_large : ∀ᶠ n in atTop, HEv n := Eventually.of_forall fun n x => ⟨x + 1, by omega⟩
theorem hevwit : ∃ c : ℕ, 0 ≤ c ∧ ∀ᶠ n in atTop, HEvWit c n := ⟨0, le_rfl, Eventually.of_forall fun n x => ⟨x + 1, by omega⟩⟩
theorem hinner_from (k : ℕ) : HInner k ∧ (HOpen → 1 ≤ 2) := ⟨fun x => ⟨x + 1, by omega⟩, fun _ => by norm_num⟩
theorem hstructg_at : HStructG 3 ∅ := by simp [HStructG]
theorem top_f (h : HStructG 5 ∅) : True := trivial
theorem top_g (h : HScope 1 2) : True := trivial
theorem top_h (h : HStructE 5) : True := trivial
section
variable (hRH : RiemannHypothesis)
include hRH
theorem hvar_cond (k : ℕ) : HVar k := fun x => ⟨x + 1, by omega⟩
end
section
variable {T₀ : Type} [Finite T₀]
theorem hinst_cond (t : T₀) (k : ℕ) : HInst k := fun x => ⟨x + 1, by omega⟩
end
end Salt.Fx
''',
    "Salt/MR/VacuityWitnesses.lean": '''
namespace Salt.Fx
theorem hinh_at : HInh 0 := fun x => ⟨x + 1, by omega⟩
theorem hinh_ex : ∃ c : ℕ, 0 ≤ c ∧ HInh c := ⟨0, le_rfl, fun x => ⟨x + 1, by omega⟩⟩
end Salt.Fx
''',
    "Salt/Fx/All.lean": '''
#audit_axioms Salt.Fx.top_a Salt.Fx.top_b Salt.Fx.top_c Salt.Fx.top_d Salt.Fx.top_e
#audit_axioms Salt.Entropy.ent_uses_ls Salt.LS.ls_core Salt.Entropy.ent_core Salt.Fx.hdis_holds
#audit_axioms Salt.Fx.free_c Salt.Fx.free_k Salt.Fx.free_n Salt.Fx.free_o Salt.LS.free_c
#audit_axioms Salt.Fx.top_f Salt.Fx.top_g Salt.Fx.top_h
''',
    # O114's free-constant baseline for the fixture (check_fixture takes it out before the corpus is indexed):
    # a marked line on a result without a named hypothesis and on a conditional one, a nested `unread` line, a class that is not
    # marked, a marked theorem that is not audited, and a line whose declaration is not in the corpus.
    fc.BASELINE: "".join(ln + "\n" for ln in (
        "# fixture",
        "Salt/Fx/Main.lean::free_c\tlast\tfree",
        "Salt/Fx/Main.lean::free_k\tlast\tfree",
        "Salt/Fx/Main.lean::free_n\tnested\tunread",
        "Salt/Fx/Main.lean::free_o\tlast\tpositivity",
        "Salt/Fx/Main.lean::free_u\tlast\tfree",
        "Salt/Fx/Gone.lean::free_gone\tlast\tfree")),
    # and its free-rider baseline: a marked line beside the other mark, one alone, a class that is not marked
    RIDERS: "".join(ln + "\n" for ln in (
        "# kernel: Salt/Fx/W.lean::free_c_isFree",
        "Salt/Fx/Main.lean::free_c\trider\tfree",
        "Salt/Fx/Main.lean::top_b\torder\tunread",
        "# read: the constant alone does not satisfy it",
        "Salt/Fx/Main.lean::top_a\trider\tordinary")),
}
EXPECT_STATUS = {"Salt.Fx.HDis": "DISCHARGED", "Salt.Fx.HPt": "DISCHARGED",
                 # a top-level ↔ / if / ∨ produces nothing (OPEN); `=` binds tighter than ∧ (DISCHARGED)
                 "Salt.Fx.HLoose": "OPEN", "Salt.Fx.HEqConj": "DISCHARGED",
                 # only GUARDED producers: a premise item 1 does not read (RH, `p.Prime`), one specific argument
                 "Salt.Fx.HRH": "GUARDED", "Salt.Fx.HPr": "GUARDED", "Salt.Fx.HPt3": "GUARDED",
                 "Salt.Fx.HConj": "DISCHARGED", "Salt.Fx.HIff": "FRAME",
                 "Salt.Fx.HCondProd": "FRAME", "Salt.Fx.HOpen": "OPEN", "Salt.Fx.HStruct": "STRUCTURAL",
                 "Salt.Fx.HNested": "FRAME", "Salt.Fx.HWit": "FRAME",
                 # FRAME (O13): a structure frame by fixpoint through a gate, and a socket that must NOT be FRAME
                 "Salt.Fx.HGate": "FRAME", "Salt.Fx.HFrame": "FRAME", "Salt.Fx.HSock": "OPEN",
                 # an inhabitant in an INHABITANT file (O114's witnesses), under an `∃` or not, is a witness: P stays OPEN
                 "Salt.Fx.HInh": "OPEN",
                 # GUARDED: one bound name twice; a premise bound by a section variable (by `include`, by instance)
                 "Salt.Fx.HDiag": "GUARDED", "Salt.Fx.HVar": "GUARDED", "Salt.Fx.HInst": "GUARDED",
                 # GUARDED: shown under `∀ᶠ`. OPEN: from a theorem whose conclusion assumes HOpen
                 "Salt.Fx.HEv": "GUARDED", "Salt.Fx.HInner": "OPEN",
                 # given under an `∃`: with a `∀ᶠ` or an arrow below it, in a conjunct, below a `∀`
                 "Salt.Fx.HEvWit": SOME, "Salt.Fx.HScope": SOME, "Salt.Fx.HDeep": SOME,
                 # a data binder of the conclusion is no premise; a typed premise is
                 "Salt.Fx.HTyped": "DISCHARGED", "Salt.Fx.HTypedP": "GUARDED",
                 # beside an `∃`, not under it: no supply
                 "Salt.Fx.HBeside": "DISCHARGED",
                 # given under an `∃` from a named hypothesis, or from RiemannHypothesis alone: OPEN
                 "Salt.Fx.HCondEx": "OPEN", "Salt.Fx.HRHEx": "OPEN",
                 # OPEN: its one theorem refutes `∀ n, 1 ≤ n → HRefuted n`, and shows HRefuted nowhere
                 "Salt.Fx.HRefuted": "OPEN",
                 # GUARDED before STRUCTURAL: HStruct's body, with a producer at one argument
                 "Salt.Fx.HStructG": "GUARDED",
                 # a bounded `∃` in a conjunct: what stands under it is read, and may stand there, a `∀` over `Fin n` too
                 "Salt.Fx.HStructE": "STRUCTURAL"}
# the payoff table counts the GUARDED and the AT-SOME-PARAMETER Props that hang on an audited result (HStructG by top_f, HScope by top_g)
EXPECT_GUARDED_HUNG = "and are NOT ranked here: 1 and 1 of them hang on at least one audited conditional result (next table)."
EXPECT_SOME_PAGE = [
    "| `Salt.Fx.HScope` | AT-SOME-PARAMETER | 1 | under `∃`: `Salt.Fx.scope_ex` (Salt/Fx/Main.lean:",
    "| `Salt.Fx.HDeep` | AT-SOME-PARAMETER | under `∃`: `Salt.Fx.deep_ex` (Salt/Fx/Main.lean:",      # the shorter statement of two
    "| `Salt.Fx.HRHEx` | OPEN | — · witness `Salt.Fx.rhex_ex` (Salt/Fx/Main.lean:",
    "2 of the %d OPEN Props have a witness in the tables below" % sum(1 for s in EXPECT_STATUS.values() if s == "OPEN"),
]
FI = {f: i for i, (f, _) in enumerate(FAMILIES)}
ENT, LS = 1 << FI["entropy decrement"], 1 << FI["large sieve"]
EXPECT_GRAPH = {  # name -> (direct family mask, transitive family mask, transitive in-degree)
    "Salt.Fx.top_a": (ENT, ENT | LS, 0), "Salt.Fx.top_b": (ENT, ENT, 0),
    "Salt.Entropy.ent_uses_ls": (LS, LS, 1), "Salt.LS.ls_core": (0, 0, 2), "Salt.Entropy.ent_core": (0, 0, 1),
}
# the free-constant mark (O114): full name -> baseline class, for the marked classes only
EXPECT_FREE = {"Salt.Fx.free_c": "free", "Salt.Fx.free_k": "free", "Salt.Fx.free_n": "unread", "Salt.Fx.free_u": "free"}
EXPECT_FREE_UNMATCHED = ["Salt/Fx/Gone.lean::free_gone"]
EXPECT_KIND_CELL = {  # the TSV's kind cell; None = no result row (not audited)
    "Salt.Fx.free_c": "no-hypothesis-found·free-constant·free-rider", "Salt.Fx.free_k": "conditional·free-constant",
    "Salt.Fx.top_b": "no-hypothesis-found·free-rider-unread",
    "Salt.Fx.free_n": "no-hypothesis-found·free-constant-unread", "Salt.Fx.free_o": "no-hypothesis-found",
    "Salt.LS.free_c": "no-hypothesis-found", "Salt.Fx.free_u": None, "Salt.Fx.top_a": "no-hypothesis-found"}
EXPECT_FREE_PAGE = [
    "## Free-constant statements — O114's baseline, the marked classes (4)",
    "| `Salt.Fx.free_c` | free | no-hypothesis-found·free-constant·free-rider | 0 | Salt/Fx/Main.lean:",
    "| `Salt.Fx.free_k` | free | conditional·free-constant | 0 | Salt/Fx/Main.lean:",
    "| `Salt.Fx.free_n` | unread | no-hypothesis-found·free-constant-unread | 0 | Salt/Fx/Main.lean:",
    "| `Salt.Fx.free_u` | free | — (not an audited result) | — | Salt/Fx/Main.lean:",
    "match NO indexed declaration (1; this catalogue indexes `Salt/` only): `Salt/Fx/Gone.lean::free_gone`.",
    "5 lines of a marked class (`free`, `unread`) · declarations matched: 4 · lines matching no indexed declaration: 1 · "
    "audited results carrying the mark: 3 (no-hypothesis-found 2, conditional 1) · marked names in a producers list: 0.",
    "| `Salt.Fx.free_c` | no-hypothesis-found·free-constant·free-rider | 0 | 0 |",   # the audited-results table carries both
    "Free-rider baseline (`%s`, O114): 2 lines of a marked class (`free`, `unread`) · declarations matched: 2 · lines "
    "matching no indexed declaration: 0 · audited results carrying the mark: 2 (no-hypothesis-found 2) · marked names in a "
    "producers list: 0." % RIDERS,
]


def check_fixture(fx, families=None) -> list:
    fx = dict(fx)
    rows, bad = baseline_rows(fx.pop(fc.BASELINE, ""))
    ride, rbad = baseline_rows(fx.pop(RIDERS, ""), RIDERS, rc.parse_riders)
    ledgers = sorted(p for p in fx if p.endswith("All.lean"))
    B = build(fx, ledgers, families, rows, ride)
    errs = ["baseline line %d: %s" % b for b in bad + rbad]
    if B["free"] != EXPECT_FREE: errs.append("free marks %s" % sorted(B["free"].items()))
    if B["free_unmatched"] != EXPECT_FREE_UNMATCHED: errs.append("free unmatched %s" % B["free_unmatched"])
    page, tsv = render(B, "fixture", "fixture")
    cells = {c[1]: c[2] for c in (ln.split("\t") for ln in tsv.split("\n")) if c[0] == "result"}
    for n, want in EXPECT_KIND_CELL.items():
        if cells.get(n) != want: errs.append("%s: KIND cell %s, want %s" % (n, cells.get(n), want))
    if any(r["kind"] not in rc.KINDS for r in B["results"].values()):
        errs.append("a result's KIND is no longer item 1's (the mark is display only)")
    for want in EXPECT_FREE_PAGE:
        if want not in page: errs.append("the page lacks: %s" % want[:70])
    for P, s in EXPECT_STATUS.items():
        if B["status"].get(P) != s: errs.append("%s: status %s, want %s" % (P, B["status"].get(P), s))
    if B["producers"].get("Salt.Fx.HDis", []) != [("Salt.Fx.hdis_holds", False)]:
        errs.append("HDis producers %s" % B["producers"].get("Salt.Fx.HDis"))
    # GUARDED by a premise item 1 does not read: a Prop constant, a dotted predicate
    for P, n in (("Salt.Fx.HRH", "Salt.Fx.hrh_cond"), ("Salt.Fx.HPr", "Salt.Fx.hpr_cond")):
        if B["producers"].get(P, []) != [(n, True)]:
            errs.append("%s producers %s" % (P, B["producers"].get(P)))
    # GUARDED at specific arguments: `HPt 3` is, `(k) : HPt k` is not
    if sorted(B["producers"].get("Salt.Fx.HPt", [])) != [("Salt.Fx.hpt_bound", False), ("Salt.Fx.hpt_three", True)]:
        errs.append("HPt producers %s" % B["producers"].get("Salt.Fx.HPt"))
    if B["condp"].get("Salt.Fx.HCondProd") != ["Salt.Fx.cp"]: errs.append("HCondProd cond producers")
    if B["witness"].get("Salt.Fx.HWit") != ["Salt.Fx.wit"]: errs.append("HWit witness %s" % B["witness"].get("Salt.Fx.HWit"))
    if B["witness"].get("Salt.Fx.HEvWit") != ["Salt.Fx.hevwit"]: errs.append("HEvWit witness %s" % B["witness"].get("Salt.Fx.HEvWit"))
    if B["condp"].get("Salt.Fx.HInner") != ["Salt.Fx.hinner_from"]: errs.append("HInner cond producers")
    hyp = {c[1]: c[5] for c in (ln.split("\t") for ln in tsv.split("\n")) if c[0] == "hyp"}
    if hyp.get("Salt.Fx.HScope") != "Salt.Fx.scope_ex!e": errs.append("HScope in the TSV: %s" % hyp.get("Salt.Fx.HScope"))
    if sorted(B["supply"]) != ["Salt.Fx.HDeep", "Salt.Fx.HEvWit", "Salt.Fx.HScope", "Salt.Fx.HWit"]: errs.append("supplies %s" % sorted(B["supply"]))
    if sorted(B["condp"].get("Salt.Fx.HCondEx", [])) != ["Salt.Fx.condex_at", "Salt.Fx.condex_ex"] or \
            B["csome"].get("Salt.Fx.HCondEx") != {"Salt.Fx.condex_ex"}:
        errs.append("HCondEx cond producers %s, under an ∃ %s" % (B["condp"].get("Salt.Fx.HCondEx"), B["csome"].get("Salt.Fx.HCondEx")))
    if B["witness"].get("Salt.Fx.HInh") != ["Salt.Fx.hinh_at", "Salt.Fx.hinh_ex"]: errs.append("HInh witness %s" % B["witness"].get("Salt.Fx.HInh"))
    page, _ = render(B, "fixture", "fixture")       # the witness is NAMED on the page where no producer is
    if "| `Salt.Fx.HInh` | OPEN | — · witness `Salt.Fx.hinh_at` (Salt/MR/VacuityWitnesses.lean:" not in page:
        errs.append("HInh row does not name its witness")
    if EXPECT_GUARDED_HUNG not in page: errs.append("the payoff table's counts of Props not ranked are not 1 and 1")
    for want in EXPECT_SOME_PAGE:
        if want not in page: errs.append("the page lacks: %s" % want[:70])
    if len(B["hang"].get("Salt.Fx.HOpen", [])) != 2: errs.append("HOpen hang %s" % B["hang"].get("Salt.Fx.HOpen"))
    for n, (dm, tm, deg) in EXPECT_GRAPH.items():
        r = B["results"].get(n)
        if r is None: errs.append("missing %s" % n); continue
        if (r["direct"], r["trans"], r["indeg"]) != (dm, tm, deg):
            errs.append("%s: direct %d trans %d indeg %d, want %d %d %d" % (n, r["direct"], r["trans"], r["indeg"],
                                                                            dm, tm, deg))
    return errs


def _fam_without(fname, key, val):
    out = []
    for f, r in FAMILIES:
        r2 = {k: [x for x in v if not (f == fname and k == key and x == val)] for k, v in r.items()}
        out.append((f, r2))
    return out


# each mutant must make the fixture check FAIL (the arm is shown able to fail)
MUTANTS = [
    ("A DISCHARGED arm: producer gains a corpus binder", "Salt/Fx/Main.lean",
     "theorem hdis_holds : ∀ n, HDis n", "theorem hdis_holds (hh : HOpen) : ∀ n, HDis n", None),
    ("A ∀-walk arm: producer's ∀ body loses P", "Salt/Fx/Main.lean",
     "hdis_holds : ∀ n, HDis n", "hdis_holds : ∀ n, n ≤ n", None),
    ("A ∧ arm: conjunct producer loses P", "Salt/Fx/Main.lean",
     "conj_holds : HConj ∧ 1 ≤ 2", "conj_holds : 1 ≤ 1 ∧ 1 ≤ 2", None),
    ("A GUARDED (premise): the RiemannHypothesis binder removed", "Salt/Fx/Main.lean",
     "hrh_cond (hRH : RiemannHypothesis) (k : ℕ) : HRH k", "hrh_cond (k : ℕ) : HRH k", None),
    ("A GUARDED (premise): the dotted p.Prime binder removed", "Salt/Fx/Main.lean",
     "hpr_cond (p : ℕ) (hp : p.Prime) : HPr p", "hpr_cond (p : ℕ) : HPr p", None),
    ("A top-level ↔: the iff's right side made the whole conclusion", "Salt/Fx/Main.lean",
     "loose_iff (n : ℕ) : n = n ↔ True ∧ HLoose n", "loose_iff (n : ℕ) : True ∧ HLoose n", None),
    ("A top-level if: the condition made the conclusion", "Salt/Fx/Main.lean",
     "loose_ite (n : ℕ) : fxw n = if n ≠ 0 ∧ HLoose n then 1 else 0", "loose_ite (n : ℕ) : n ≠ 0 ∧ HLoose n", None),
    ("A binder conjunct: the ∃ dropped, its last conjunct made a producer", "Salt/Fx/Main.lean",
     "deep_ex (n : ℕ) : n = n ∧ ∃ y, y = n ∧ HDeep y ∧ y ≤ n", "deep_ex (n : ℕ) : n = n ∧ n = n ∧ HDeep n", None),
    ("A negated binder conjunct: the ¬ ∃ dropped, its last conjunct made a producer", "Salt/Fx/Main.lean",
     "loose_neg (n : ℕ) : n = n ∧ ¬ ∃ y, y < n ∧ HLoose y", "loose_neg (n : ℕ) : n = n ∧ n < n ∧ HLoose n", None),
    ("A refuted ∀: the ¬ before it dropped (GUARDED)", "Salt/Fx/Main.lean", "refutes_all : ¬ ∀ n,", "refutes_all : ∀ n,", None),
    ("A top-level ∨: the disjunction made its left side", "Salt/Fx/Main.lean",
     "loose_or (n : ℕ) : HLoose n ∧ True ∨ n = n", "loose_or (n : ℕ) : HLoose n ∧ True", None),
    ("A `=` conjunct: the conjunction made a disjunction", "Salt/Fx/Main.lean",
     "eqconj_holds (n : ℕ) : fxw n = n ∧ HEqConj n", "eqconj_holds (n : ℕ) : fxw n = n ∨ HEqConj n", None),
    ("A ↔ exclusion: iff producer becomes a direct producer", "Salt/Fx/Main.lean",
     "iff_only : HIff ↔ True := by simp [HIff]", "iff_only : HIff := fun x => rfl", None),
    ("A one-level ∧: nested producer flattened", "Salt/Fx/Main.lean",
     "(HNested ∧ True) ∧ True", "HNested ∧ True ∧ True", None),
    ("A conditional producer: its binder is dropped", "Salt/Fx/Main.lean",
     "cp (h : HOpen) : HCondProd", "cp : HCondProd", None),
    ("A OPEN arm: a producer without a named hypothesis appears", "Salt/Fx/Main.lean",
     "end Salt.Fx", "theorem hopen_holds : HOpen := fun x => ⟨x + 1, Nat.lt_succ_self x⟩\nend Salt.Fx", None),
    ("A STRUCTURAL body rule: quantifier unbounded", "Salt/Fx/Defs.lean",
     "∀ n ∈ A, n ≠ 0", "∀ n, n ∈ A → n ≠ 0 ∧ ∃ m, m < n", None),
    ("A INHABITANT file: the same inhabitant declared in an ordinary module", "Salt/Fx/Main.lean",
     "end Salt.Fx", "theorem hinh_main : HInh 0 := fun x => ⟨x + 1, by omega⟩\nend Salt.Fx", None),
    ("A ∃ exclusion: witness producer becomes direct", "Salt/Fx/Main.lean",
     "wit : ∃ c : ℕ, 0 ≤ c ∧ HWit c", "wit : HWit 0", None),
    ("A STRUCTURAL (v): under the ∃, a head that is not allowed", "Salt/Fx/Defs.lean",
     "n ≤ 2 * k ∧ Nat.Coprime k n", "n ≤ 2 * k ∧ Nat.Weird k", None),
    ("A STRUCTURAL (iv): the ∃ loses its bound", "Salt/Fx/Defs.lean", "∃ k ∈ Finset.range n, n ≤ 2 * k", "∃ k, n ≤ 2 * k", None),
    ("A STRUCTURAL (vi): body calls a corpus function", "Salt/Fx/Defs.lean",
     "∀ n ∈ A, n ≠ 0", "∀ n ∈ A, fxw n ≠ 0", None),
    ("A STRUCTURAL use rule: its only user removed", "Salt/Fx/Main.lean",
     "theorem top_c (h : HStruct 3 ∅) : True", "theorem top_c : True", None),
    ("A FRAME (iii): a non-allow-listed corpus name enters the frame", "Salt/Fx/Defs.lean",
     "X_three : (3 : ℝ) ≤ (X : ℝ)", "X_three : (3 : ℝ) ≤ (fxw X : ℝ)", None),
    ("A FRAME fixpoint: the gate stops being a frame", "Salt/Fx/Defs.lean",
     "Real.exp (30 * Real.log x) ≤ T", "∃ y : ℝ, Real.exp (30 * Real.log x) ≤ y + T", None),
    ("A FRAME (ii): a field that is not an order relation", "Salt/Fx/Defs.lean",
     "4 ≤ 2 ^ j ∧ j ≠ 0", "4 ≤ 2 ^ j ∧ Nat.Prime j", None),
    ("A FRAME socket: its corpus call removed (becomes a frame)", "Salt/Fx/Defs.lean",
     "fxw (b n) ≤ R", "b n ≤ R", None),
    ("A GUARDED status: the only producer binds its argument (DISCHARGED)", "Salt/Fx/Main.lean",
     "hpt3_only (k : ℕ) : HPt3 (k + 3)", "hpt3_only (k : ℕ) : HPt3 k", None),
    ("A GUARDED status: a second, unguarded producer appears (DISCHARGED)", "Salt/Fx/Main.lean",
     "end Salt.Fx", "theorem hpr_all (k : ℕ) : HPr k := fun x => ⟨x + 1, by omega⟩\nend Salt.Fx", None),
    ("A GUARDED (specific args): the producer at 3 binds its argument", "Salt/Fx/Main.lean",
     "hpt_three : HPt 3", "hpt_three (j : ℕ) : HPt j", None),
    ("A GUARDED (specific args): the bound producer at k + 1", "Salt/Fx/Main.lean",
     "hpt_bound (k : ℕ) : HPt k", "hpt_bound (k : ℕ) : HPt (k + 1)", None),
    ("A GUARDED (specific args): a ∀-bound argument made a constant", "Salt/Fx/Main.lean",
     "hdis_holds : ∀ n, HDis n := fun n m h => h", "hdis_holds : ∀ n, HDis 0 := fun n m h => h", None),
    ("A GUARDED (specific args): the diagonal producer gets two names", "Salt/Fx/Main.lean",
     "hdiag_only (k : ℕ) : HDiag k k", "hdiag_only (j k : ℕ) : HDiag j k", None),
    ("A GUARDED (section variable): the `include` removed", "Salt/Fx/Main.lean", "include hRH\n", "", None),
    ("A GUARDED (section instance): the instance binder removed", "Salt/Fx/Main.lean",
     "variable {T₀ : Type} [Finite T₀]\n", "variable {T₀ : Type}\n", None),
    ("A GUARDED before STRUCTURAL: the only producer removed (STRUCTURAL)", "Salt/Fx/Main.lean",
     "theorem hstructg_at : HStructG 3 ∅ := by simp [HStructG]\n", "", None),
    ("A payoff count: the GUARDED Prop's only audited user removed", "Salt/Fx/Main.lean",
     "theorem top_f (h : HStructG 5 ∅) : True", "theorem top_f : True", None),
    ("B direct-ref arm: top_b's reference removed", "Salt/Fx/Main.lean",
     "top_b : 2 ≤ 3 := Salt.Entropy.ent_core", "top_b : 2 ≤ 3 := by norm_num", None),
    ("B open-resolution arm: `open` dropped", "Salt/Fx/Main.lean", "open Salt.Entropy\n", "\n", None),
    ("B transitive arm: middle link cut", "Salt/Entropy/Fx.lean",
     "ent_uses_ls : 1 ≤ 2 := Salt.LS.ls_core", "ent_uses_ls : 1 ≤ 2 := by norm_num", None),
    ("B comment stripping: commented ref made live", "Salt/Fx/Main.lean",
     "  -- Salt.LS.ls_core in a comment must not count\n", "  have := Salt.LS.ls_core\n", None),
    ("B family map: entropy path rule removed", None, None, None,
     lambda: _fam_without("entropy decrement", "paths", "Salt/Entropy/")),
    ("A ∀ᶠ arm: the producer's body loses P", "Salt/Fx/Main.lean", "∀ᶠ n in atTop, HEv n", "∀ᶠ n in atTop, n ≤ n", None),
    ("A ∀ᶠ is GUARDED: the producer shows P for every n", "Salt/Fx/Main.lean", "∀ᶠ n in atTop, HEv n", "∀ n, HEv n", None),
    ("A ∀ᶠ witness: the ∃'s conjunct loses P", "Salt/Fx/Main.lean", "∀ᶠ n in atTop, HEvWit c n", "∀ᶠ n in atTop, c ≤ n", None),
    ("A conditional by an inner premise: the premise made infix", "Salt/Fx/Main.lean", "HInner k ∧ (HOpen → 1 ≤ 2)", "HInner k ∧ (0 ≤ 1 → 1 ≤ 2)", None),
    ("A ∃ scope: the ∃ dropped, its arrow made a side condition (GUARDED)", "Salt/Fx/Main.lean",
     "scope_ex : ∃ c : ℕ, ∀ n, 1 ≤ n → HScope c n", "scope_ex (c : ℕ) : ∀ n, 1 ≤ n → HScope c n", None),
    ("A ∃ supply: its body loses P", "Salt/Fx/Main.lean", "1 ≤ n → HScope c n", "1 ≤ n → c ≤ n", None),
    ("A ∃ supply: P made the premise of the arrow", "Salt/Fx/Main.lean", "1 ≤ n → HScope c n", "HScope c n → 1 ≤ n", None),
    ("A ∃ supply: it gains a named hypothesis", "Salt/Fx/Main.lean", "scope_ex : ∃", "scope_ex (h : HOpen) : ∃", None),
    ("A ∃ supply: the conditional one loses its hypothesis", "Salt/Fx/Main.lean", "condex_ex (h : HOpen)", "condex_ex", None),
    ("A ∃ supply: the one from RiemannHypothesis loses it", "Salt/Fx/Main.lean", "rhex_ex (hRH : RiemannHypothesis)", "rhex_ex", None),
    ("A ∃ supply: the inhabitant under ∃ declared in an ordinary module", "Salt/Fx/Main.lean",
     "end Salt.Fx", "theorem hinh_exm : ∃ c : ℕ, HInh c := ⟨0, fun x => ⟨x + 1, by omega⟩⟩\nend Salt.Fx", None),
    ("A ∃ supply under ↔: the iff made its right side", "Salt/Fx/Main.lean",
     "loose_iff (n : ℕ) : n = n ↔ True ∧ HLoose n", "loose_iff (n : ℕ) : ∃ y, y = n ∧ HLoose y", None),
    ("A arrow under a ↔: the iff made a premise", "Salt/Fx/Main.lean", "loose_iffarr (n : ℕ) : n = n ↔ 1 ≤ 2 → HLoose n",
     "loose_iffarr (n : ℕ) : (n = n ↔ 1 ≤ 2) → HLoose n", None),
    ("A ∃ supply under ¬: the ¬ dropped", "Salt/Fx/Main.lean", "n = n ∧ ¬ ∃ y, y < n ∧ HLoose y", "n = n ∧ ∃ y, y < n ∧ HLoose y", None),
    ("A ∃ supply: the disjunction under it made its left side", "Salt/Fx/Main.lean", "∃ y, HLoose y ∨ y = n", "∃ y, HLoose y", None),
    ("A ∃ supply: the ↔ under it made a ∧", "Salt/Fx/Main.lean", "∃ y : ℕ, y = n + 1 ↔ y = 0 ∧ HLoose y", "∃ y : ℕ, y = 0 ∧ HLoose y", None),
    ("A ∃ supply: the ¬ under it dropped", "Salt/Fx/Main.lean", "∃ y : ℕ, ¬ ∀ w,", "∃ y : ℕ, ∀ w,", None),
    ("A data binder is no premise: it gains a side condition (GUARDED)", "Salt/Fx/Main.lean", "typed_all : ∀ (n : ℕ), HTyped n",
     "typed_all : ∀ (n : ℕ) (_ : 1 ≤ n), HTyped n", None),
    ("A typed premise: removed (DISCHARGED)", "Salt/Fx/Main.lean", "∀ (n : ℕ) (_ : 2 ≤ n), HTypedP n", "∀ (n : ℕ), HTypedP n", None),
    ("A ∃ supply below a ∀: the longer statement made the shorter", "Salt/Fx/Main.lean",
     "deep_all : ∀ m : ℕ, ∃ y, m ≤ y ∧ (0 ≤ m → HDeep (y + m))", "deep_all : ∃ y, HDeep y", None),
    ("A payoff count: the AT-SOME-PARAMETER Prop's only audited user removed", "Salt/Fx/Main.lean",
     "theorem top_g (h : HScope 1 2) : True", "theorem top_g : True", None),
    ("B in-degree arm: an extra audited dependent", "Salt/Fx/Main.lean",
     "theorem top_d (h : HOpen) : True := trivial", "theorem top_d (h : HOpen) : True := (fun _ => trivial) Salt.LS.ls_core", None),
    ("FREE mark: a marked line removed from the baseline", fc.BASELINE,
     "Salt/Fx/Main.lean::free_c\tlast\tfree\n", "", None),
    ("FREE key is path AND name: the line names the other file's free_c", fc.BASELINE,
     "Salt/Fx/Main.lean::free_c\tlast\tfree", "Salt/LS/Fx.lean::free_c\tlast\tfree", None),
    ("FREE classes: a class that is not marked made `free`", fc.BASELINE,
     "free_o\tlast\tpositivity", "free_o\tlast\tfree", None),
    ("FREE suffix by class: the `unread` line made `free`", fc.BASELINE,
     "free_n\tnested\tunread", "free_n\tnested\tfree", None),
    ("FREE unmatched: the line with no declaration removed", fc.BASELINE,
     "Salt/Fx/Gone.lean::free_gone\tlast\tfree\n", "", None),
    ("FREE baseline: one more line, with two columns (no mark changes)", fc.BASELINE,
     "# fixture\n", "# fixture\nSalt/Fx/Main.lean::top_a\tlast\n", None),
    ("FREE on any KIND: the conditional result loses its binder", "Salt/Fx/Main.lean",
     "free_k (h : HNested) (n : ℕ)", "free_k (n : ℕ)", None),
    ("FREE not audited: the unaudited theorem gains a ledger line", "Salt/Fx/All.lean",
     "Salt.Fx.free_o Salt.LS.free_c", "Salt.Fx.free_o Salt.LS.free_c Salt.Fx.free_u", None),
    ("RIDER mark: a marked line removed from the baseline", RIDERS, "Salt/Fx/Main.lean::top_b\torder\tunread\n", "", None),
    ("RIDER classes: the `ordinary` line made `unread`", RIDERS, "top_a\trider\tordinary", "top_a\trider\tunread", None),
    ("RIDER beside FREE: free_c's rider line removed", RIDERS,
     "# kernel: Salt/Fx/W.lean::free_c_isFree\nSalt/Fx/Main.lean::free_c\trider\tfree\n", "", None),
]


def self_test() -> int:
    errs = check_fixture(dict(FIXTURE))
    if errs:
        print("SELF-TEST FAIL (clean fixture):"); [print("  " + e) for e in errs]; return 1
    print("clean fixture: %d statuses + %d graph rows + %d free-constant marks, %d KIND cells and %d page lines as expected"
          % (len(EXPECT_STATUS), len(EXPECT_GRAPH), len(EXPECT_FREE), len(EXPECT_KIND_CELL), len(EXPECT_FREE_PAGE)))
    killed = 0
    for label, f, old, new, fam in MUTANTS:
        fx = dict(FIXTURE)
        if f:
            assert old in fx[f], "mutant anchor missing: " + label
            fx[f] = fx[f].replace(old, new, 1)
        e = check_fixture(fx, fam() if fam else None)
        killed += bool(e)
        print("  mutant %-56s %s%s" % (label[:56], "KILLED" if e else "SURVIVED", (" (" + e[0][:70] + ")") if e else ""))
    print("mutants killed: %d / %d" % (killed, len(MUTANTS)))
    # this generator's own main on a twin of a marked key: rc 2 by the refusal (results_catalogue's fixture)
    main_ok, why = rc.main_refuses_twin(main, rc, "methods_catalogue")
    print("main arm (--check on a twin): %s" % ("ok" if main_ok else "FAIL (%s)" % why))
    ride_ok, why = rc.main_refuses_twin(main, rc, "methods_catalogue", RIDERS)
    print("main arm (--check on a twin of a rider line): %s" % ("ok" if ride_ok else "FAIL (%s)" % why))
    unread_ok, why = rc.main_refuses_unread(main, sys.modules[__name__], "methods_catalogue", ("PAGE", "TSV"))
    print("main arm (unknown argument, --help, git failing, nothing listed, control): %s" % ("ok" if unread_ok else "FAIL (%s)" % why))
    verdict_ok, why = rc.main_refuses_stale(main, sys.modules[__name__], "methods_catalogue", ("PAGE", "TSV"), (("CONTROLS", ()),))
    print("main arm (--check current -> 0, stale -> 1): %s" % ("ok" if verdict_ok else "FAIL (%s)" % why))
    return 0 if killed == len(MUTANTS) and main_ok and ride_ok and unread_ok and verdict_ok else 1


def main(argv):
    stop = rc.refuse_args("methods_catalogue", argv, __doc__)
    if stop is not None: return stop
    if "--self-test" in argv: return self_test()
    try:
        page, tsv, B = generate()
    except rc.AmbiguousBaselineKey as e:
        return rc.refuse_ambiguous("methods_catalogue", e)
    except rc.Unread as e:
        return rc.refuse_unread("methods_catalogue", e)
    if "--check" in argv:
        bad = []
        for P, want in CONTROLS:
            if B["status"].get(P) != want:
                bad.append("control %s is %s, want %s" % (P, B["status"].get(P), want))
        for p, want in ((PAGE, page), (TSV, tsv)):
            try:
                cur = open(os.path.join(REPO, p), encoding="utf-8").read()
            except OSError:
                cur = None
            if cur != want: bad.append(p)
        if bad:
            print("STALE: %s differ(s) from a fresh generation; run `%s`" % (", ".join(bad), COMMAND)); return 1
        print("OK: %s and %s are current" % (PAGE, TSV)); return 0
    if "--stdout" in argv:
        sys.stdout.write(page); return 0
    for p, t in ((PAGE, page), (TSV, tsv)):
        with open(os.path.join(REPO, p), "w", encoding="utf-8") as fh: fh.write(t)
    s = B["status"]
    print("wrote %s (%d B) + %s (%d B): %s · %s" % (PAGE, len(page.encode()), TSV, len(tsv.encode()),
                                                  " ".join("%s=%d" % (k, sum(1 for v in s.values() if v == k))
                                                           for k in STATUSES),
                                                  " ".join("%s=%s" % kv for kv in B["receipt"].items())))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
