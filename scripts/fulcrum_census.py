#!/usr/bin/env python3
"""THE FULCRUM-SHAPE CENSUS, BY MACHINE (objective O13, item 3, first cut).

Built ON TOP of items 1 and 2 (`scripts/results_catalogue.py`, `scripts/methods_catalogue.py`): the
parser, name index, Prop-valued set, binder walk, proof bodies and hypothesis STATUS are IMPORTED,
never forked. This script adds one thing: POLARITY. For every corpus Prop-valued name P (item 1's
set) it counts, over EVERY declaration in `Salt/` (not only audited ones):

  F-consumers     a result with a binder (explicit `( )` / instance `[ ]`, used section variable, or a
                  top-level premise of its conclusion) in which P occurs POSITIVELY:
                    direct  the binder's head is P                      `(h : P x)`, `P x → Q`
                    engine  P is a premise of a hypothesised implication `(hEngine : P x → Q)`
  ¬F-consumers    the same with P under `¬` / `Not` / `… → False`       `(h : ¬ P x)`, `(h : P x → False)`
  F-producers     item 2's producers of P, kinds kept apart: no hypothesis found (`!g` = guarded; P is DISCHARGED if one is not, else GUARDED),
                  conditional, witness (an `∃ w, … P w` conclusion, or an inhabitant in item 2's
                  INHABITANT_FILES: P at a chosen point, never a discharge)
  ¬F-producers    a result concluding `¬ P …` (no hypothesis found / conditional on another corpus Prop), or
                  concluding `False` with P among its premises (a refutation, `via False`)
  disjunction     a theorem whose conclusion is a top-level `∨` with P or ¬P as a disjunct, or a Prop
  sites           definition whose body is visibly such a disjunction (no unfolding at use sites); and
                  `by_cases` / `em` / `Classical.em` / `Decidable.em` / `Classical.byCases` on P in proofs

  FULCRUM-SHAPED  F-consumers >= 1 AND ¬F-consumers >= 1 (both horns deliver something)
  HALF-SHAPED     item 2 status OPEN, F-consumers >= 1, ¬F-consumers = 0 (the pull question: what would ¬P give?)
                  -- a SOCKET; the same shape at item 2 status FRAME is a HALF-SHAPED FRAME, counted and
                  listed but never ranked (¬P is "the parameters are out of range"). At item 2 status GUARDED or
                  AT-SOME-PARAMETER the same shape is counted in `neither`; the page prints how many.

Pure Python 3 stdlib, source-level only -- every limit is printed at the TOP of the page.

Usage:
  python3 scripts/fulcrum_census.py              write docs/FULCRUM-CENSUS.md
  python3 scripts/fulcrum_census.py --stdout     print the page instead
  python3 scripts/fulcrum_census.py --check      exit 1 if docs/FULCRUM-CENSUS.md is stale
  python3 scripts/fulcrum_census.py --self-test  run the fixture and the per-arm mutants
"""
from __future__ import annotations

import os
import re
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import results_catalogue as rc  # noqa: E402  (item 1)
import methods_catalogue as mc  # noqa: E402  (item 2; also memoises item 1's comment stripper)

REPO = rc.REPO
PAGE = os.path.join("docs", "FULCRUM-CENSUS.md")
COMMAND = "python3 scripts/fulcrum_census.py"
HALF_TOP = 40
SITE_CAP = 400          # disjunction / case-split rows printed (the count is always full)
NEG_TABLE_CAP = 150     # rows of the ¬F-activity table
EX_CAP = 3              # example names per cell

CONSUMER_KWS = ("theorem", "lemma", "def", "abbrev", "instance", "opaque", "irreducible_def")
POS, NEG = "+", "-"


# ---------------------------------------------------------------- polarity walk
def neg_inner(s: str):
    """If s is `¬ X` or `Not X` (after stripping parens), return X, else None."""
    s = rc.strip_parens(s)
    if s.startswith("¬"): return s[1:].strip()
    m = re.match(r"Not\b\s*", s)
    if m and s[m.end():].strip(): return s[m.end():].strip()
    return None


def flip(p): return NEG if p == POS else POS


def cut_arrows(t: str) -> list:
    """t cut at its depth-0 arrows, one below a quantifier too, where the premise is what stands between the quantifier's `,` and
    the arrow: `∃ c, P c ∧ ∀ x, A x → B x` asks `A x`, and gives `P c`. Not cut where a depth-0 `↔` stands in the same scope:
    `∃ c, A c ↔ B c → C c` is `∃ c, (A c ↔ (B c → C c))`, one part. Nor below a quantifier that a `¬` stands before:
    `¬ ∀ w, P w → Q w` has no premise. An arrow in a binder's own type is no cut: `∃ F : ℕ → ℝ, P F`."""
    if len(rc.split_scoped(t, "↔")) > 1: return [t]
    parts = rc.split_scoped(t, "→")
    if len(parts) > 1: return parts[:-1] + cut_arrows(parts[-1])
    q = rc.find_top(t, lambda s, i: s[i] in "∀∃λ" or (s.startswith("fun ", i) and not re.match(r"[\w'.]", s[i - 1:i] or " ")))
    c = rc.find_top(t, lambda s, i: i > q and s[i] == ",") if q >= 0 and t[q] in "∀∃" else -1
    if c < 0 or t[:q].rstrip().endswith("¬"): return [t]
    parts = cut_arrows(t[c + 1:].strip())
    return parts if len(parts) > 1 else [t]


def cut_parts(t: str) -> list:
    """`rc.arrow_parts` (a `↔` is not cut) with every other depth-0 arrow cut, one below a quantifier too: `∃ c, 0 < c ∧ ∀ x, A x → ¬ P x` gives
    the premise `A x` and the conclusion `¬ P x`. The page needs both; its LIMITS say what the cut gets wrong."""
    t = rc.strip_parens(t)
    q = rc.quantified(t)
    if q and q[0] == "∀":
        return [typ for _, _, typ in rc.parse_binders(q[1])[0] if typ] + cut_parts(q[2])
    parts = cut_arrows(t)
    return parts[:-1] + cut_parts(parts[-1]) if len(parts) > 1 else [t]


def asked(t: str) -> list:
    """What a conclusion of type t asks for: its premises, those in brackets and below any quantifier too:
    `∃ c, P c ∧ (Q c → R c) ∧ ∀ x, A x → B x` asks `Q c` and `A x`. Not walked: a `¬`, a `↔`, a `∨`, a premise."""
    t = rc.strip_parens(t)
    q = rc.quantified(t)
    if q: return ([typ for _, _, typ in rc.parse_binders(q[1])[0] if typ] if q[0] == "∀" else []) + asked(q[2])
    if len(rc.split_scoped(t, "↔")) > 1: return []
    parts = rc.split_scoped(t, "→")
    if len(parts) > 1: return parts[:-1] + asked(parts[-1])
    if len(rc.split_scoped(t, "∨")) > 1: return []
    conj = rc.split_scoped(t, "∧")
    return [p for c in conj for p in asked(c)] if len(conj) > 1 else []


def occurrences(t: str, pol: str, mode: str, d, props, out: list):
    """Record (P, polarity, mode) for every corpus Prop P reachable in type t by the polarity walk:
    leading ∀/→ (premises of THIS type become `engine` occurrences, positive: under a `¬` too, since
    `¬ (P → Q)` gives P and `¬ Q`), a final `False` (premises flip), `¬`/`Not` (flip), top-level `∧`
    (split, but not beside a `∨` or a `↔`; below a `¬` the `∨` is split and the `∧` is not), the body of any other quantifier (`∃ c, P c` gives P, at some c; as in
    `rc.hyp_heads`); the head is resolved against P."""
    parts = rc.arrow_parts(t)
    final = rc.strip_parens(parts[-1])
    if final == "False" and len(parts) > 1:
        for p in parts[:-1]: occurrences(p, flip(pol), mode, d, props, out)
        return
    for p in parts[:-1]: occurrences(p, POS, "engine", d, props, out)
    inner = neg_inner(final)
    if inner is not None:
        occurrences(inner, flip(pol), mode, d, props, out); return
    if len(rc.split_scoped(final, "↔")) > 1: return
    for op, gives in (("∨", pol == NEG), ("∧", pol == POS)):        # `A ∧ B` gives both, `¬ (A ∨ B)` gives `¬ A` and `¬ B`
        sides = rc.split_scoped(final, op)
        if len(sides) > 1:
            if gives:
                for c in sides: occurrences(c, pol, mode, d, props, out)
            return
    q = rc.quantified(final)
    if q:
        occurrences(q[2], pol, mode, d, props, out); return
    hs = rc.heads(final)
    if len(hs) == 1:
        r = rc.resolve(hs[0], d.ns, d.opens, props)
        if r: out.append((r, pol, mode))


def binder_types(d):
    """Item 1's binder population: explicit/instance binders, used section variables, top-level premises."""
    bs, concl = rc.split_decl(d)
    toks = set(rc.IDENT_RE.findall(d.stmt))
    used = [b for b in d.vars if b[0] in ("(", "[") and b[1] and any(n in toks or n in d.includes for n in b[1])]
    types = [typ for op, _, typ in used + bs if op in ("(", "[") and typ]
    final = None
    if concl is not None:
        types += asked(concl)
        final = rc.strip_parens(cut_parts(concl)[-1])
    return types, final


PROP_ONLY_DISJ = "prop-def body"
THM_DISJ = "theorem conclusion"
SPLIT_RE = re.compile(r"(?<![\w.'])(by_cases|Classical\.byCases|Classical\.em|Decidable\.em|em)(?![\w'])")


def case_split_targets(d, props):
    """(P, polarity, token, line) for every by_cases/em in d's proof body whose target head is a corpus Prop."""
    out = []
    body = getattr(d, "proof", "")
    for m in SPLIT_RE.finditer(body):
        rest = body[m.end():m.end() + 300]
        if m.group(1) == "by_cases":
            mm = re.match(r"\s*(?:[\w'.₀-₉]+\s*:\s*)?", rest)
            rest = rest[mm.end():]
        pol = POS
        rest = rest.lstrip().lstrip("(").lstrip()
        while True:
            if rest.startswith("¬"): pol = flip(pol); rest = rest[1:].lstrip().lstrip("(").lstrip(); continue
            mm = re.match(r"Not\b\s*\(?\s*", rest)
            if mm: pol = flip(pol); rest = rest[mm.end():]; continue
            break
        mm = rc.IDENT_RE.match(rest.lstrip("@"))
        if not mm: continue
        r = rc.resolve(mm.group(0), d.ns, d.opens, props)
        if r:
            ln = d.line + d.stmt.count("\n") + body.count("\n", 0, m.start())
            out.append((r, pol, m.group(1), ln))
    return out


def _iff_top(s: str) -> bool:
    """`∨` binds tighter than `↔`/`=`: `A ↔ B ∨ C` is not a disjunction."""
    return rc.find_top(s, lambda t, i: t.startswith("↔", i) or (t[i] == "=" and t[i - 1:i] not in ("≠", "≤", "≥", ":", "=")
                                                                and t[i + 1:i + 2] not in ("=", ">"))) >= 0


def census(decls, props, status, prod, condp, witness):
    C = {P: dict(fcons_d=[], fcons_e=[], ncons_d=[], ncons_e=[], nprod_u=[], nprod_c=[], nprod_f=[],
                 disj=[], split=[]) for P in props}
    neg_binder_results = []     # results whose ONLY view of a corpus Prop is under ¬ (item 1 cannot see it)
    sites = []                  # (kind, name, path, line, [(P, pol)])
    for n in sorted(decls):
        d = decls[n]
        if d.kw in ("structure", "class", "inductive") or n in props:
            if n in props and d.kw in ("def", "abbrev"):
                b = mc.def_body(d, decls)
                ds = rc.split_top(rc.strip_parens(b), "∨") if b and not _iff_top(rc.strip_parens(b)) else []
                if len(ds) > 1:
                    hit = []
                    for x in ds:
                        inner = neg_inner(x)
                        hs = rc.heads(inner if inner is not None else x)
                        r = rc.resolve(hs[0], d.ns, d.opens, props) if len(hs) == 1 else None
                        if r: hit.append((r, NEG if inner is not None else POS))
                    if hit:
                        sites.append((PROP_ONLY_DISJ, n, d.path, d.line, hit))
                        for P, pol in hit: C[P]["disj"].append(n)
            continue
        if d.kw not in CONSUMER_KWS: continue
        types, final = binder_types(d)
        occ = []
        for t in types: occurrences(t, POS, "direct", d, props, occ)
        refutation = final == "False"
        pos_direct = {P for P, pol, m in occ if pol == POS and m == "direct"}
        seen = set()
        for P, pol, mode in occ:
            if P == n or (P, pol, mode) in seen: continue
            seen.add((P, pol, mode))
            if refutation and pol == POS and mode == "direct":
                C[P]["nprod_f"].append(n); continue
            key = ("fcons_" if pol == POS else "ncons_") + ("d" if mode == "direct" else "e")
            C[P][key].append(n)
        if occ and not pos_direct and any(pol == NEG for _, pol, _ in occ):
            neg_binder_results.append(n)
        if final is not None and not refutation:
            inner = neg_inner(final)
            if inner is not None:
                cur = []
                for c in rc.split_top(rc.strip_parens(inner), "∧") if not rc.strip_parens(inner).startswith("∃") else []:
                    hs = rc.heads(c)
                    r = rc.resolve(hs[0], d.ns, d.opens, props) if len(hs) == 1 else None
                    if r and r not in cur: cur.append(r)
                for P in cur:
                    C[P]["nprod_u" if not (pos_direct - {P}) else "nprod_c"].append(n)
            ds = rc.split_top(final, "∨") if not _iff_top(final) else [final]
            if len(ds) > 1 and d.kw in ("theorem", "lemma"):
                hit = []
                for x in ds:
                    xi = neg_inner(x)
                    hs = rc.heads(xi if xi is not None else x)
                    r = rc.resolve(hs[0], d.ns, d.opens, props) if len(hs) == 1 else None
                    if r: hit.append((r, NEG if xi is not None else POS))
                if hit:
                    sites.append((THM_DISJ, n, d.path, d.line, hit))
                    for P, pol in hit: C[P]["disj"].append(n)
        for P, pol, tok, ln in case_split_targets(d, props):
            sites.append(("case split `%s`" % tok, n, d.path, ln, [(P, pol)]))
            if n not in C[P]["split"]: C[P]["split"].append(n)
    rows = {}
    for P in props:
        c = C[P]
        fc = sorted(set(c["fcons_d"]) | set(c["fcons_e"]))
        nc = sorted(set(c["ncons_d"]) | set(c["ncons_e"]))
        cls = "FULCRUM" if fc and nc else ("HALF" if status[P] == "OPEN" and fc else
                                           ("FRAME" if status[P] == "FRAME" and fc else "-"))
        rows[P] = dict(c, fc=fc, nc=nc, cls=cls, status=status[P],
                       fprod_u=[(x, g) for x, g in prod.get(P, [])], fprod_c=list(condp.get(P, [])),
                       fprod_w=list(witness.get(P, [])))
    return rows, sites, neg_binder_results


def build(files, ledgers):
    decls, props, audited, kinds, hyps = mc.load_corpus(files, ledgers)
    status, prod, condp, hang, witness, *_ = mc.hypothesis_status(decls, props, audited, kinds, hyps)
    rows, sites, negb = census(decls, props, status, prod, condp, witness)
    for P in rows: rows[P]["hang"] = len(hang.get(P, []))
    aud_uncond_neg = sorted(n for n in negb if n in audited and kinds.get(n) == rc.PLAIN)
    receipt = dict(decls=len(decls), props=len(props), audited=len(audited),
                   consumers_scanned=sum(1 for n, d in decls.items() if d.kw in CONSUMER_KWS and n not in props))
    return dict(decls=decls, rows=rows, sites=sites, negb=negb, aud_uncond_neg=aud_uncond_neg, receipt=receipt,
                audited=audited)


# ---------------------------------------------------------------- render
def loc(decls, n):
    d = decls.get(n)
    return "%s:%d" % (d.path, d.line) if d else "?"


def ex(decls, names, cap=EX_CAP):
    names = list(names)
    s = ", ".join("`%s` (%s)" % (rc.md_escape(n), loc(decls, n)) for n in names[:cap])
    return s + (" +%d" % (len(names) - cap) if len(names) > cap else "") if names else "-"


def render(B, base: str, digest: str) -> str:
    R, D, S = B["rows"], B["decls"], B["sites"]
    L = []
    A = L.append
    A("# THE FULCRUM-SHAPE CENSUS — by machine (O13 item 3, first cut)")
    A("")
    A("> **GENERATED — do not edit by hand.** Regenerate: `%s` · staleness gate: `%s --check` · self-test: "
      "`%s --self-test`." % (COMMAND, COMMAND, COMMAND))
    A("> Base: last commit touching `Salt/` = `%s` · source digest `%s` (item 1's digest: sha256 over every "
      "`Salt/**/*.lean`, sorted by path). Built on `scripts/results_catalogue.py` + `scripts/methods_catalogue.py` "
      "(imported)." % (base, digest))
    A("")
    A("⚠️ **Nothing here bears on twin primes until it does.** This is a CENSUS of candidates for the fulcrum sweep "
      "(QUEUE item 15 lane (a)); the seat prices each by class (A–D) before any Lean. A shape is not a result.")
    A("")
    A("## LIMITS — read these before any count below")
    A("")
    A("- **Source-level parse, no elaboration** (item 1's limits all apply: macros, `alias`, `to_additive`, "
      "notation are invisible; implicit `{}`/`⦃⦄` binders are NOT walked; section `variable`s count only when "
      "named in the statement or `include`d).")
    A("- **Polarity is SYNTACTIC.** `¬`, `Not`, and `… → False` flip; nothing else does. A P reached only through "
      "an unfolded definition, `↔`, `≠`-style sugar or `∨` inside a binder is NOT counted; `h : ∃ c, P c` is a direct use, "
      "of P at some c. `P x → False` in a "
      "BINDER is a ¬F-consumer; a declaration whose CONCLUSION is `False` is a refutation (¬F-producer `via False`) of "
      "the conjunction of its corpus premises, and its premises are not F-consumers.")
    A("- **Where a type is cut.** A premise is what stands before an arrow, below a quantifier too: the conclusion "
      "`∃ c, 0 < c ∧ ∀ x, A x → ¬ P x` asks `A` and concludes `¬ P`. What stands beside that `∀` (`0 < c`) is given by the "
      "theorem and is no use of it, unless it is an implication itself: `∃ c, (Q c → R c) ∧ …` asks Q. Such a ¬F-producer is `conditional` whenever `A` is a corpus Prop, though the result "
      "proves the `∃` outright. There is no cut beside a `↔`, in the type of a bound function (`∃ F : ℕ → ℝ, …`), in the body "
      "of a `fun`, or below a quantifier that stands under a `¬`: as a conclusion, `¬ ∀ w, P w → Q w` uses nothing and is a "
      "¬F-producer of Q, which fails at some w; as a hypothesis it gives P and `¬ Q` at some w, and counts for both.")
    A("- **`engine` occurrences** are premises of a hypothesised implication (`hEngine : P → Q`), recorded as "
      "uses of P, under a `¬` too (`¬ (P → Q)` gives P). Nested implications deeper than one level are walked with the same rule and are "
      "imprecise (the polarity of `((P → Q) → R)` is not flipped).")
    A("- **Consumers are counted over EVERY declaration in `Salt/`** (theorem/lemma/def/abbrev/instance/opaque, "
      "not Prop-valued definitions themselves), not only audited results. Item 2's `hang` column (audited "
      "conditional results only) is carried beside it.")
    A("- **F-producers are item 2's, verbatim** (no named hypothesis found, or `RiemannHypothesis` alone, which is guarded; `!g` guarded: P is DISCHARGED if one of them is not guarded, else GUARDED; conditional, at P's own arguments or under an `∃`; witness = a conclusion that gives P under an `∃` "
      "or an inhabitant in item 2's INHABITANT files, never a discharge). "
      "¬F-producers are this script's: `¬ P` conclusions (one level of `∧` under the `¬`; a `¬ P` in a conjunct, "
      "`… ∧ (Q → ¬ P)`, is left out: 105 theorems on 2026-12-22, 91 of them `¬ logChowla2Fails`), counted as `no hypothesis found` unless "
      "another corpus Prop sits as a direct positive binder.")
    A("- **Disjunction sites are VISIBLE ONLY:** a theorem conclusion that is a top-level `∨`, or a Prop-def body "
      "that is one. A theorem concluding a NAMED disjunction (e.g. `HeathBrownDichotomy`) is not unfolded — the "
      "Prop-def row carries it.")
    A("- **Case splits are a TOKEN SCAN** of proof bodies: `by_cases [h :] P`, `em P`, `Classical.em P`, "
      "`Decidable.em P`, `Classical.byCases P`, with P's head resolved against the corpus Prop set in the "
      "declaration's namespace/open context. A split on an unfolded or `have`-named proposition is invisible.")
    A("- **The classes are SHAPES, not verdicts.** FULCRUM-SHAPED says both polarities are consumed somewhere; it "
      "does not say the two horns are the SAME instance of P (arguments are not compared) nor that either horn "
      "is unconditional.")
    nb, au = B["negb"], B["aud_uncond_neg"]
    A("- **Regression guard on item 1's `¬`-binder walk:** %d declarations see a corpus Prop ONLY under `¬` "
      "in their binders; **%d of them are AUDITED results that item 1 classes `no-hypothesis-found`** (this census found "
      "31 on 2026-09-26, when item 1's walk read `¬ P` as head `Not`; item 1 now records such a binder as the "
      "hypothesis `¬P`). The residue listed at the foot is expected to be binders whose `¬P` sits in the binder's "
      "ANTECEDENT while the hypothesis is on some Q, in three shapes: `¬ P → Q`; `(∀ x, ¬ P x) → Q`; and a "
      "continuation `(… → ¬ P) → Q`, where `¬P` concludes a premise of the binder. Item 1 reads all three "
      "correctly and this census's positional polarity scan over-counts them (5 at 2026-09-26; 5 at 2026-10-27, "
      "each read at source: 1, 2 and 2 of the three shapes); a name whose `¬P` is NOT in its binder's antecedent "
      "is a regression." % (len(nb), len(au)))
    A("")
    r = B["receipt"]
    cls_n = defaultdict(int)
    for x in R.values(): cls_n[x["cls"]] += 1
    A("## Population receipt")
    A("")
    A("| declarations indexed | corpus Prop-valued names | consumer declarations scanned | audited results "
      "| FULCRUM-SHAPED | HALF-SHAPED SOCKETS | HALF-SHAPED FRAMES | neither | disjunction/case-split sites |")
    A("|---|---|---|---|---|---|---|---|---|")
    A("| %d | %d | %d | %d | %d | %d | %d | %d | %d |" % (r["decls"], r["props"], r["consumers_scanned"], r["audited"],
                                                      cls_n["FULCRUM"], cls_n["HALF"], cls_n["FRAME"], cls_n["-"],
                                                      len(S)))
    A("")
    A("Per-polarity totals over the %d Props: with F-consumers %d · with ¬F-consumers %d · with F-producers "
      "(any kind) %d · with ¬F-producers (any kind) %d." % (
          len(R), sum(1 for x in R.values() if x["fc"]), sum(1 for x in R.values() if x["nc"]),
          sum(1 for x in R.values() if x["fprod_u"] or x["fprod_c"] or x["fprod_w"]),
          sum(1 for x in R.values() if x["nprod_u"] or x["nprod_c"] or x["nprod_f"])))
    A("")
    A("`neither` holds %d GUARDED and %d AT-SOME-PARAMETER Props with an F-consumer and no ¬F-consumer. Every theorem that gives "
      "one of them asks for more, or shows it at chosen arguments or at a parameter that the theorem picks, so they are not "
      "proved as stated; HALF-SHAPED asks for status OPEN, and no table on this page lists them."
      % tuple(sum(1 for x in R.values() if x["cls"] == "-" and x["status"] == s and x["fc"]) for s in ("GUARDED", mc.SOME)))
    A("")
    fl = sorted((P for P, x in R.items() if x["cls"] == "FULCRUM"), key=lambda P: (-len(R[P]["nc"]) - len(R[P]["fc"]), P))
    A("## FULCRUM-SHAPED (%d) — both polarities consumed" % len(fl))
    A("")
    A("Counts: F-cons = F-consumers (direct/engine) · ¬F-cons = ¬F-consumers (direct/engine) · F-prod = "
      "no hypothesis found/conditional/witness · ¬F-prod = no hypothesis found/conditional/via False · sites = "
      "disjunction/case-split.")
    A("")
    A("| P | defined at | status | F-cons | ¬F-cons | F-prod | ¬F-prod | sites | ¬F-consumer examples | F-consumer examples |")
    A("|---|---|---|---|---|---|---|---|---|---|")
    for P in fl:
        x = R[P]
        A("| `%s` | %s | %s | %d (%d/%d) | %d (%d/%d) | %d/%d/%d | %d/%d/%d | %d/%d | %s | %s |" % (
            rc.md_escape(P), loc(D, P), x["status"], len(x["fc"]), len(set(x["fcons_d"])), len(set(x["fcons_e"])),
            len(x["nc"]), len(set(x["ncons_d"])), len(set(x["ncons_e"])),
            len(x["fprod_u"]), len(x["fprod_c"]), len(x["fprod_w"]),
            len(x["nprod_u"]), len(x["nprod_c"]), len(x["nprod_f"]), len(set(x["disj"])), len(x["split"]),
            ex(D, x["nc"]), ex(D, x["fc"])))
    A("")
    hl = sorted((P for P, x in R.items() if x["cls"] == "HALF"), key=lambda P: (-len(R[P]["fc"]), P))
    A("## HALF-SHAPED SOCKETS — top %d of %d by F-consumer count (status OPEN, not FRAME, no ¬F-consumer: "
      "*what would ¬P give?*)" % (min(HALF_TOP, len(hl)), len(hl)))
    A("")
    A("| # | P | defined at | status | F-cons (direct/engine) | audited hang (item 2) | witnesses (∃ / inhabitant) "
      "| cond. producers | ¬F-prod | sites | F-consumer examples |")
    A("|---|---|---|---|---|---|---|---|---|---|---|")
    for i, P in enumerate(hl[:HALF_TOP], 1):
        x = R[P]
        A("| %d | `%s` | %s | %s | %d (%d/%d) | %d | %s | %d | %d | %d | %s |" % (
            i, rc.md_escape(P), loc(D, P), x["status"], len(x["fc"]), len(set(x["fcons_d"])), len(set(x["fcons_e"])),
            x["hang"], ex(D, x["fprod_w"], 2), len(x["fprod_c"]),
            len(x["nprod_u"]) + len(x["nprod_c"]) + len(x["nprod_f"]),
            len(set(x["disj"])) + len(x["split"]), ex(D, x["fc"])))
    A("")
    frl = sorted((P for P, x in R.items() if x["cls"] == "FRAME"), key=lambda P: (-len(R[P]["fc"]), P))
    A("## HALF-SHAPED FRAMES (%d) — status FRAME (item 2's parameter-frame rule), no ¬F-consumer" % len(frl))
    A("")
    A("A FRAME is a bundle of order relations over its own parameters; ¬P is 'the parameters are out of range', "
      "never a fulcrum horn, so these are listed and not ranked. Name (F-consumers):")
    A("")
    A(", ".join("`%s` (%d)" % (rc.md_escape(P), len(R[P]["fc"])) for P in frl) if frl else "(none)")
    A("")
    nl = sorted((P for P, x in R.items() if x["cls"] != "FULCRUM" and (x["nprod_u"] or x["nprod_c"] or x["nprod_f"])),
                key=lambda P: (-(len(R[P]["nprod_u"]) + len(R[P]["nprod_c"]) + len(R[P]["nprod_f"])), P))
    A("## ¬F-PRODUCED, NOT FULCRUM-SHAPED (%d; first %d) — a ¬P is proved somewhere but nothing consumes it as a binder"
      % (len(nl), min(NEG_TABLE_CAP, len(nl))))
    A("")
    A("| P | status | class | F-cons | ¬F-prod (no hypothesis found/conditional/via False) | examples |")
    A("|---|---|---|---|---|---|")
    for P in nl[:NEG_TABLE_CAP]:
        x = R[P]
        A("| `%s` | %s | %s | %d | %d/%d/%d | %s |" % (rc.md_escape(P), x["status"], x["cls"], len(x["fc"]),
                                                  len(x["nprod_u"]), len(x["nprod_c"]), len(x["nprod_f"]),
                                                  ex(D, x["nprod_u"] + x["nprod_c"] + x["nprod_f"], 2)))
    A("")
    A("## DISJUNCTION AND CASE-SPLIT SITES (%d; first %d, ordered by path)" % (len(S), min(SITE_CAP, len(S))))
    A("")
    kinds = defaultdict(int)
    for s in S: kinds[s[0]] += 1
    A("By kind: " + " · ".join("%s %d" % kv for kv in sorted(kinds.items())) + ".")
    A("")
    A("| kind | declaration | file:line | P (polarity) |")
    A("|---|---|---|---|")
    for k, n, p, ln, hit in sorted(S, key=lambda s: (s[2], s[3], s[1], s[0]))[:SITE_CAP]:
        A("| %s | `%s` | %s:%d | %s |" % (k, rc.md_escape(n), p, ln,
                                          ", ".join("`%s`%s" % (rc.md_escape(P), "" if pol == POS else " (¬)")
                                                    for P, pol in hit)))
    A("")
    A("## Audited results item 1 classes `no-hypothesis-found` whose only corpus-Prop binder is under ¬ (%d)" % len(au))
    A("")
    for n in au:
        A("- `%s` (%s)" % (rc.md_escape(n), loc(D, n)))
    if not au: A("(none)")
    A("")
    return "\n".join(L) + "\n"


def generate():
    files, ledgers, digest = rc.load_repo()
    B = build(files, ledgers)
    base = rc.git("log", "-1", "--abbrev=8", "--format=%h", "--", "Salt") or "unknown"
    return render(B, base, digest), B


# ---------------------------------------------------------------- self-test
FIXTURE = {
    "Salt/Fx/Defs.lean": '''
namespace Salt.Fx
def FQ (C : ℕ) : Prop := ∀ Q : ℕ, ∃ q, Q < q ∧ C ≤ q
def NSZ : Prop := ∀ x : ℕ, ∃ y, x < y
def TPC : Prop := ∀ n : ℕ, ∃ p, n < p
def HBD : Prop := TPC ∨ NSZ
def HOpen : Prop := ∀ x : ℕ, ∃ y, x ≤ y
def HA (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n ≤ y
def HP : Prop := ∀ x : ℕ, ∃ y, x + 1 ≤ y
def HN (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y
def HR : Prop := ∀ x : ℕ, ∃ y, x + 2 < y
def HFr (X j : ℕ) : Prop := 3 ≤ X ∧ 4 ≤ 2 ^ j
def HGd (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 1
def HSome (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 2
def HRe (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 3
def HCe (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 4
def HNa (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 5
def HNb (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 6
def HNc (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 7
def HGv (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 8
def HBa (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 9
def HBb (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 10
def HBc (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 11
def HBd (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 12
def HEa (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 13
def HEb (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 14
def HEc (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 15
def HQa (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 16
def HQb (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 17
def HQc (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 18
def HQd (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 19
def HQe (n : ℕ) : Prop := ∀ x : ℕ, ∃ y, x + n < y + 20
end Salt.Fx
''',
    "Salt/Fx/Main.lean": '''
import Salt.Fx.Defs
namespace Salt.Fx
-- theorem fake (h : ¬ HOpen) : True := trivial
theorem not_fq {C : ℕ} (hC : 0 < C) (hnF : ¬ FQ C) : NSZ := sorry
theorem dich {C : ℕ} (hC : 0 < C) (hEngine : FQ C → TPC) : HBD := by
  by_cases hF : FQ C
  · exact Or.inl (hEngine hF)
  · exact Or.inr (not_fq hC hF)
theorem uses_open (h : HOpen) : True := trivial
theorem uses_frame (h : HFr 5 2) : True := trivial
theorem uses_open2 (h : HOpen) (h2 : HA 1) : True := trivial
theorem hgd_at : HGd 3 := sorry
theorem uses_gd (h : HGd 2) : True := trivial
theorem hsome_ex : ∃ n : ℕ, 1 ≤ n ∧ HSome n := sorry
theorem uses_some (h : HSome 2) : True := trivial
theorem neg_as_arrow (h : HA 1 → False) : True := trivial
theorem prem_neg : ¬ HP → True := fun _ => trivial
theorem prem_pos : HP → True := fun _ => trivial
theorem neg_prod : ¬ HN 3 := sorry
theorem refute (h : HR) : False := sorry
theorem neg_prod_ex : ∃ c : ℕ, 0 < c ∧ ∀ x : ℕ, x ≤ c → ¬ HRe x := sorry
theorem cons_ex : ∃ c : ℕ, 0 < c ∧ ∀ x : ℕ, HCe x → x ≤ c := sorry
theorem neg_all : ¬ ∀ F : ℕ → ℕ, HNa (F 0) → F 0 ≤ 3 := sorry
theorem neg_all2 : ¬ ∀ (F : ℕ → ℕ), HNa (F 0) → F 0 ≤ 3 := sorry
theorem uses_neg_all (h : ¬ ∀ x : ℕ, HNb x → HNc x) : True := trivial
theorem gives_ex : ∃ c : ℕ, HGv c ∧ ∀ x : ℕ, 3 ≤ x → x ≤ c := sorry
theorem uses_conj (h : HBa 1 ∧ ¬ HBb 1 ∧ ∀ x : ℕ, HBc x → x ≤ 3) : True := trivial
theorem uses_or (h : 1 ≤ 2 ∨ 1 ≤ 3 ∧ HBd 1) : True := trivial
theorem uses_iff (h : HBd 2 ∧ 1 ≤ 2 ↔ 1 ≤ 3) : True := trivial
theorem uses_not_ex (h : ¬ ∃ c : ℕ, HBb c) : True := trivial
theorem uses_ex (h : ∃ c : ℕ, 0 < c ∧ HEa c ∧ ∀ x : ℕ, HEb x → ∃ y : ℕ, HEc y) : True := trivial
theorem asks_last : ∃ c : ℕ, 0 < c ∧ (HQa c → c ≤ 3) := sorry
theorem asks_first : ∃ c : ℕ, (HQb c → c ≤ 3) ∧ ∀ x : ℕ, 3 ≤ x → x ≤ c := sorry
theorem uses_not_and (h : ¬ (HQc 1 ∧ 1 ≤ 2)) : True := trivial
theorem uses_not_or (h : ¬ (HQd 1 ∨ 1 ≤ 2)) : True := trivial
theorem asks_or : (HQe 1 → 1 ≤ 2) ∨ 2 ≤ 1 := sorry
theorem asks_iff : HQe 2 → 1 ≤ 2 ↔ 2 ≤ 3 := sorry
theorem disj : HOpen ∨ ¬ HA 2 := sorry
theorem iff_not_disj : HN 1 ↔ HOpen ∨ HP := sorry
theorem em_site : True := by
  rcases Classical.em (HOpen) with h | h <;> trivial
end Salt.Fx
''',
    "Salt/Fx/All.lean": '''
#audit_axioms Salt.Fx.not_fq Salt.Fx.dich Salt.Fx.uses_open
''',
}
# P -> (class, #F-cons, #¬F-cons, #¬F-prod, #disj sites, #case splits)
EXPECT = {
    "Salt.Fx.FQ": ("FULCRUM", 1, 1, 0, 0, 1),
    "Salt.Fx.HA": ("FULCRUM", 1, 1, 0, 1, 0),
    "Salt.Fx.HP": ("FULCRUM", 1, 1, 0, 0, 0),
    "Salt.Fx.HOpen": ("HALF", 2, 0, 0, 1, 1),
    "Salt.Fx.HN": ("-", 0, 0, 1, 0, 0),
    "Salt.Fx.HR": ("-", 0, 0, 1, 0, 0),
    # refuted, and assumed, below an `∃ c, … ∧ ∀ x, … → …`: the shape of most of the corpus's capstones
    "Salt.Fx.HRe": ("-", 0, 0, 1, 0, 0), "Salt.Fx.HCe": ("HALF", 1, 0, 0, 0, 0),
    "Salt.Fx.HNa": ("-", 0, 0, 0, 0, 0),       # `¬ ∀ F, P F → …` as a conclusion assumes neither P nor ¬P
    "Salt.Fx.HNb": ("HALF", 1, 0, 0, 0, 0),    # as a hypothesis it gives P and ¬Q, at some x
    "Salt.Fx.HNc": ("-", 0, 1, 0, 0, 0),
    "Salt.Fx.HGv": ("-", 0, 0, 0, 0, 0),       # given beside a `∀ x, A x → …` below an `∃`: not consumed
    "Salt.Fx.HBa": ("HALF", 1, 0, 0, 0, 0), "Salt.Fx.HBb": ("-", 0, 2, 0, 0, 0), "Salt.Fx.HBc": ("HALF", 1, 0, 0, 0, 0),
    "Salt.Fx.HBd": ("-", 0, 0, 0, 0, 0),       # neither `A ∨ B ∧ P` nor `P ∧ A ↔ B` gives P
    "Salt.Fx.HEa": ("HALF", 1, 0, 0, 0, 0), "Salt.Fx.HEb": ("HALF", 1, 0, 0, 0, 0), "Salt.Fx.HEc": ("HALF", 1, 0, 0, 0, 0),
    "Salt.Fx.HQa": ("HALF", 1, 0, 0, 0, 0), "Salt.Fx.HQb": ("HALF", 1, 0, 0, 0, 0),    # asked for in brackets, last or not
    "Salt.Fx.HQc": ("-", 0, 0, 0, 0, 0), "Salt.Fx.HQd": ("-", 0, 1, 0, 0, 0),    # `¬ (A ∧ B)` gives neither `¬ A` nor `¬ B`, `¬ (A ∨ B)` both
    "Salt.Fx.HQe": ("-", 0, 0, 0, 0, 0),       # in one side of a `∨` or of a `↔`: not asked by the theorem
    "Salt.Fx.TPC": ("HALF", 1, 0, 0, 1, 0),
    "Salt.Fx.NSZ": ("-", 0, 0, 0, 1, 0),
    "Salt.Fx.HFr": ("FRAME", 1, 0, 0, 0, 0),
    "Salt.Fx.HGd": ("-", 1, 0, 0, 0, 0),       # GUARDED with an F-consumer: in `neither`, and counted on the page
    "Salt.Fx.HSome": ("-", 1, 0, 0, 0, 0),     # AT-SOME-PARAMETER with an F-consumer: the same
}
EXPECT_PAGE = "`neither` holds 1 GUARDED and 1 AT-SOME-PARAMETER Props with an F-consumer and no ¬F-consumer."
EXPECT_KINDS = {  # (P, key) -> names
    ("Salt.Fx.FQ", "ncons_d"): ["Salt.Fx.not_fq"], ("Salt.Fx.FQ", "fcons_e"): ["Salt.Fx.dich"],
    ("Salt.Fx.HA", "ncons_d"): ["Salt.Fx.neg_as_arrow"], ("Salt.Fx.HP", "ncons_d"): ["Salt.Fx.prem_neg"],
    ("Salt.Fx.HRe", "nprod_u"): ["Salt.Fx.neg_prod_ex"], ("Salt.Fx.HNb", "fcons_e"): ["Salt.Fx.uses_neg_all"],
    ("Salt.Fx.HNc", "ncons_d"): ["Salt.Fx.uses_neg_all"], ("Salt.Fx.HBa", "fcons_d"): ["Salt.Fx.uses_conj"],
    ("Salt.Fx.HBb", "ncons_d"): ["Salt.Fx.uses_conj", "Salt.Fx.uses_not_ex"], ("Salt.Fx.HBc", "fcons_e"): ["Salt.Fx.uses_conj"],
    ("Salt.Fx.HEa", "fcons_d"): ["Salt.Fx.uses_ex"], ("Salt.Fx.HEb", "fcons_e"): ["Salt.Fx.uses_ex"],
    ("Salt.Fx.HEc", "fcons_d"): ["Salt.Fx.uses_ex"],
    ("Salt.Fx.HQa", "fcons_d"): ["Salt.Fx.asks_last"], ("Salt.Fx.HQb", "fcons_d"): ["Salt.Fx.asks_first"],
    ("Salt.Fx.HN", "nprod_u"): ["Salt.Fx.neg_prod"], ("Salt.Fx.HR", "nprod_f"): ["Salt.Fx.refute"],
}


def check_fixture(fx) -> list:
    ledgers = sorted(p for p in fx if p.endswith("All.lean"))
    B = build(fx, ledgers)
    R = B["rows"]
    errs = []
    for P, (cls, fc, nc, npd, dj, sp) in EXPECT.items():
        x = R.get(P)
        if x is None: errs.append("missing %s" % P); continue
        got = (x["cls"], len(x["fc"]), len(x["nc"]), len(x["nprod_u"]) + len(x["nprod_c"]) + len(x["nprod_f"]),
               len(set(x["disj"])), len(x["split"]))
        if got != (cls, fc, nc, npd, dj, sp): errs.append("%s: %s, want %s" % (P, got, (cls, fc, nc, npd, dj, sp)))
    for (P, k), ns in EXPECT_KINDS.items():
        if P in R and sorted(set(R[P][k])) != ns: errs.append("%s %s: %s, want %s" % (P, k, R[P][k], ns))
    if EXPECT_PAGE not in render(B, "fixture", "fixture"): errs.append("the page's counts in `neither` are not 1 and 1")
    if B["aud_uncond_neg"] != []: errs.append("aud_uncond_neg %s (item 1 ¬-walk regressed)" % B["aud_uncond_neg"])
    return errs


MUTANTS = [
    ("¬F-consumer arm (¬ binder): ¬ dropped", "Salt/Fx/Main.lean", "(hnF : ¬ FQ C)", "(hnF : FQ C)"),
    ("F-consumer arm (engine): premise dropped", "Salt/Fx/Main.lean", "(hEngine : FQ C → TPC)", "(hEngine : TPC)"),
    ("¬F-consumer arm (→ False binder)", "Salt/Fx/Main.lean", "(h : HA 1 → False)", "(h : HA 1 → True)"),
    ("¬F-consumer arm (conclusion premise)", "Salt/Fx/Main.lean", "prem_neg : ¬ HP → True", "prem_neg : HP → True"),
    ("F-consumer arm (conclusion premise)", "Salt/Fx/Main.lean", "prem_pos : HP → True", "prem_pos : True"),
    ("F-consumer arm (direct binder)", "Salt/Fx/Main.lean", "uses_open (h : HOpen)", "uses_open (h : 1 ≤ 2)"),
    ("¬F-producer arm (¬ conclusion)", "Salt/Fx/Main.lean", "neg_prod : ¬ HN 3", "neg_prod : HN 3"),
    ("¬F-producer arm (via False)", "Salt/Fx/Main.lean", "(h : HR) : False", "(h : HR) : True"),
    ("¬F-producer arm below an ∃: ¬ dropped", "Salt/Fx/Main.lean", "x ≤ c → ¬ HRe x", "x ≤ c → HRe x"),
    ("F-consumer arm below an ∃: premise dropped", "Salt/Fx/Main.lean", "HCe x → x ≤ c", "x ≤ c"),
    ("a ¬ over an implication: the ¬ dropped (a conclusion)", "Salt/Fx/Main.lean", "neg_all2 : ¬ ∀ (F", "neg_all2 : ∀ (F"),
    ("a ¬ over an implication: the ¬ dropped (a binder)", "Salt/Fx/Main.lean", "(h : ¬ ∀ x : ℕ, HNb x → HNc x)", "(h : ∀ x : ℕ, HNb x → HNc x)"),
    ("given beside a premise: the ∃ and its conjunct become a hypothesis", "Salt/Fx/Main.lean", "gives_ex : ∃ c : ℕ, HGv c ∧ ∀ x", "gives_ex (c : ℕ) (h : HGv c) : ∀ x"),
    ("a ∨ over an ∧: the ∨ becomes an ∧", "Salt/Fx/Main.lean", "(h : 1 ≤ 2 ∨ 1 ≤ 3 ∧ HBd 1)", "(h : 1 ≤ 2 ∧ 1 ≤ 3 ∧ HBd 1)"),
    ("disjunction arm (theorem)", "Salt/Fx/Main.lean", "HOpen ∨ ¬ HA 2", "HOpen ∧ ¬ HA 2"),
    ("disjunction arm (↔ exclusion): iff becomes a disjunction", "Salt/Fx/Main.lean",
     "HN 1 ↔ HOpen ∨ HP", "HN 1 ∨ HOpen ∨ HP"),
    ("disjunction arm (Prop-def body)", "Salt/Fx/Defs.lean", "def HBD : Prop := TPC ∨ NSZ",
     "def HBD : Prop := TPC ∧ NSZ"),
    ("case-split arm (by_cases)", "Salt/Fx/Main.lean", "by_cases hF : FQ C", "by_cases hF : 1 ≤ C"),
    ("case-split arm (Classical.em)", "Salt/Fx/Main.lean", "Classical.em (HOpen)", "Classical.em (1 ≤ 2)"),
    ("HALF class: a producer without a named hypothesis appears", "Salt/Fx/Main.lean", "end Salt.Fx",
     "theorem hopen_holds : HOpen := fun x => ⟨x, le_rfl⟩\nend Salt.Fx"),
    ("FULCRUM class: HOpen gains a ¬ consumer", "Salt/Fx/Main.lean", "end Salt.Fx",
     "theorem neg_open (h : ¬ HOpen) : True := trivial\nend Salt.Fx"),
    ("FRAME split: the frame gains an ∃ (becomes a socket)", "Salt/Fx/Defs.lean",
     "3 ≤ X ∧ 4 ≤ 2 ^ j", "3 ≤ X ∧ ∃ k, 4 ≤ 2 ^ k"),
    ("GUARDED in neither: its producer binds the argument (DISCHARGED)", "Salt/Fx/Main.lean",
     "hgd_at : HGd 3", "hgd_at (n : ℕ) : HGd n"),
    ("GUARDED in neither: its F-consumer turns negative (FULCRUM side)", "Salt/Fx/Main.lean",
     "uses_gd (h : HGd 2)", "uses_gd (h : ¬ HGd 2)"),
    ("AT-SOME-PARAMETER in neither: its supply loses the Prop (HALF)", "Salt/Fx/Main.lean",
     "hsome_ex : ∃ n : ℕ, 1 ≤ n ∧ HSome n", "hsome_ex : ∃ n : ℕ, 1 ≤ n"),
    ("comment stripping: commented ¬ consumer made live", "Salt/Fx/Main.lean",
     "-- theorem fake (h : ¬ HOpen) : True := trivial", "theorem fake (h : ¬ HOpen) : True := trivial"),
]


# this page cuts below a quantifier too: (type, its parts)
CUTS = [
    ("∃ c, A c → B c", ["A c", "B c"]),
    ("∃ c, 0 < c ∧ ∀ x, A x → ¬ P x", ["A x", "¬ P x"]),                                     # `0 < c` is given, not asked
    ("∃ c, 0 < c ∧ ∀ x, A x → ∃ y, B y → C y", ["A x", "B y", "C y"]),
    ("∃ c, A c ↔ B c → ¬ P c", ["∃ c, A c ↔ B c → ¬ P c"]),                                 # A c ↔ (B c → ¬ P c)
    ("0 < c ∧ ∃ x, A x → B x ↔ C x", ["0 < c ∧ ∃ x, A x → B x ↔ C x"]),
    ("∃ c, A c → ∀ᶠ x in f, B x ↔ C x → D x", ["A c", "∀ᶠ x in f, B x ↔ C x → D x"]),    # the first arrow is outside the ↔
    ("f = fun n => A n → B n", ["f = fun n => A n → B n"]),                                  # a function, no premise
    ("f = fun n => ∃ c, A c → B c", ["f = fun n => ∃ c, A c → B c"]),
    ("∃ F : ℕ → ℕ, P F → Q F", ["P F", "Q F"]),                                # `ℕ → ℕ` is a type
    ("∃ c, 0 < c ∧ ∃ F G : ℕ → ℕ, P F", ["∃ c, 0 < c ∧ ∃ F G : ℕ → ℕ, P F"]),
    ("g = fun F : ℕ → ℕ => A F", ["g = fun F : ℕ → ℕ => A F"]),
    ("¬ ∀ F : ℕ → ℕ, P F → Q F", ["¬ ∀ F : ℕ → ℕ, P F → Q F"]),
    ("¬ ∀ w, P w → Q w", ["¬ ∀ w, P w → Q w"]),                                             # the ¬ covers the arrow
    ("∃ c, 0 < c ∧ ¬ ∀ w, P w → Q w", ["∃ c, 0 < c ∧ ¬ ∀ w, P w → Q w"]),
    ("¬ A ∧ ∀ w, P w → Q w", ["P w", "Q w"]),                                     # the ¬ covers A alone
    ("A → ¬ ∀ w, P w → Q w", ["A", "¬ ∀ w, P w → Q w"]),
]


def check_cuts() -> list:
    return ["%r is cut into %r, want %r" % (t, cut_parts(t), want) for t, want in CUTS if cut_parts(t) != want]


def self_test() -> int:
    errs = check_fixture(dict(FIXTURE)) + rc.check_arrows(cut_parts) + check_cuts()
    if errs:
        print("SELF-TEST FAIL (clean fixture):"); [print("  " + e) for e in errs]; return 1
    print("clean fixture: %d Props + %d kind cells as expected" % (len(EXPECT), len(EXPECT_KINDS)))
    killed = 0
    for label, f, old, new in MUTANTS:
        fx = dict(FIXTURE)
        assert old in fx[f], "mutant anchor missing: " + label
        fx[f] = fx[f].replace(old, new, 1)
        e = check_fixture(fx)
        killed += bool(e)
        print("  mutant %-52s %s%s" % (label[:52], "KILLED" if e else "SURVIVED", (" (" + e[0][:70] + ")") if e else ""))
    print("mutants killed: %d / %d" % (killed, len(MUTANTS)))
    unread_ok, why = rc.main_refuses_unread(main, sys.modules[__name__], "fulcrum_census")
    print("main arm (unknown argument, --help, git failing, nothing listed, control): %s" % ("ok" if unread_ok else "FAIL (%s)" % why))
    verdict_ok, why = rc.main_refuses_stale(main, sys.modules[__name__], "fulcrum_census")
    print("main arm (--check current -> 0, stale -> 1): %s" % ("ok" if verdict_ok else "FAIL (%s)" % why))
    return 0 if killed == len(MUTANTS) and unread_ok and verdict_ok else 1


def main(argv):
    stop = rc.refuse_args("fulcrum_census", argv, __doc__)
    if stop is not None: return stop
    if "--self-test" in argv: return self_test()
    try:
        page, B = generate()
    except rc.Unread as e:
        return rc.refuse_unread("fulcrum_census", e)
    if "--check" in argv:
        try:
            cur = open(os.path.join(REPO, PAGE), encoding="utf-8").read()
        except OSError:
            cur = None
        if cur != page:
            print("STALE: %s differs from a fresh generation; run `%s`" % (PAGE, COMMAND)); return 1
        print("OK: %s is current" % PAGE); return 0
    if "--stdout" in argv:
        sys.stdout.write(page); return 0
    with open(os.path.join(REPO, PAGE), "w", encoding="utf-8") as f:
        f.write(page)
    n = defaultdict(int)
    for x in B["rows"].values(): n[x["cls"]] += 1
    print("wrote %s (%d B): FULCRUM=%d HALF=%d FRAME=%d neither=%d sites=%d" % (PAGE, len(page.encode()), n["FULCRUM"],
                                                                     n["HALF"], n["FRAME"], n["-"], len(B["sites"])))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
