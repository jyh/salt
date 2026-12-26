#!/usr/bin/env python3
"""O114: the vacuity census and gate for salt.

A theorem is VACUOUS when its hypotheses can never all hold; the kernel accepts it like any other.
This tool measures the corpus and gates new work in two tiers (design: METHODS §III.3 item 3, and
the O114 design note):

  TIER B, at the theorem: a NEW theorem that carries a hypothesis (a `Prop` binder, a `Subtype`
    binder, or a binder of an uninhabited proof-carrying structure) must be USED by some other
    declaration. A witness is such a use:
        theorem T_witness : <T's conclusion at x₀> := T x₀ (by norm_num) (by decide)
    An `example` is not a witness: it leaves nothing in the environment. A theorem that had a use and
    LOSES its last one is judged like a new one. Two lists exempt a theorem without a use:
    `scripts/vacuity/baseline-theorems.tsv` (the debt of 2026-12-01; one row stands for one theorem)
    and `scripts/vacuity/DECLARED-UNUSED.tsv` (none is wanted, with the reason). A row that exempts
    nothing is RED, because it would hide the day on which its theorem loses its use.
  TIER A, at the definition: every BUNDLE used as a hypothesis head (a `Salt` definition, structure
    or class whose type ends in `Prop`, or a `Salt` structure or class with a proof field) must have
    an unconditional inhabitant (`theorem B_sat : B p₀`, `def s₀ : S := …`, `∃ s : S, …`), or a row
    in `scripts/vacuity/DECLARED-OPEN.tsv` or in the baseline list, with its body unchanged;
    and no unconditional refutation (`¬ B p₁`) may match a hypothesis use at its parameters.

Subcommands:
  census --out PREFIX [--plants] [--no-salt]
      Elaborate `scripts/vacuity/Census.lean.in` against the built environment; write
      PREFIX-theorems.tsv and PREFIX-bundles.tsv. Locally through ../saltbuild.sh (the fleet lock);
      in CI through `lake env lean`. The route is printed.
  gate --head PREFIX [--base PREFIX] [--report-only] [--base-ref REF]
      Read a census at the head and print every verdict. Exempt from Tier B: a theorem with a row on
      one of the two lists, and one that had no use in the base census either (--base, main's table
      for the PR's base commit; each such theorem there stands for one here, as a row of the list does). Exit 1 on a RED (0 under --report-only), 2 when an
      input cannot be read or the head census does not look like this corpus (no rows, or under a third
      of the theorem names that Salt/*.lean declares: UNMEASURED, never GREEN).
  prune --from PREFIX
      Delete the rows of the theorem list that exempt nothing in that census (the gate's RED L). In a
      pull request the tables are the run's artifact `vacuity-census-<sha>`; no Lean is needed.
  baseline --from PREFIX --commit SHA
      Write the baseline files from a census at main. The 2026-12-01 ruling exempts the
      existing corpus; after that the files only SHRINK (the gate's --base-ref arm checks it).
  nested-baseline / gated-baseline --from PREFIX --commit SHA
      Write a report-only arm's baseline from a census, born green: the nested arm (bundles used only
      inside a conclusion) and the gated arm (bundles asserted only behind a Prop binder or under ∃/∧).
  plants [--with-salt]
      Red first: census the planted controls (scripts/vacuity/Plants.lean.in) and gate them against
      a constructed base; every designed verdict must come back, each RED at its own plant.
  selftest
      The gate's logic on synthetic tables, no Lean: each red arm fires on its plant, and a mutant
      of each arm is caught.
"""

from __future__ import annotations

import argparse
import collections
import csv
import glob
import os
import re
import resource
import subprocess
import time
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VDIR = os.path.join(ROOT, "scripts", "vacuity")
TEMPLATE = os.path.join(VDIR, "Census.lean.in")
PLANTS = os.path.join(VDIR, "Plants.lean.in")
REGISTRY = os.path.join(VDIR, "DECLARED-OPEN.tsv")
BL_THMS = os.path.join(VDIR, "baseline-theorems.tsv")
UNUSED = os.path.join(VDIR, "DECLARED-UNUSED.tsv")
BL_BUNS = os.path.join(VDIR, "baseline-bundles.tsv")
BL_NESTED = os.path.join(VDIR, "baseline-nested.tsv")
BL_GATED = os.path.join(VDIR, "baseline-gated.tsv")

LIMITS = """LIMITS (printed with every verdict):
  - Satisfiability at one point, not non-degeneracy: a witness at a degenerate point passes. The
    SINGLE lines below name the bundles whose only producer is one inhabitant at one point, each
    with how many of its uses are at closed arguments: a closed use names its point, which a reader
    can compare with the inhabitant's; the gate does not compare them. The ONE-POINT lines name the
    bundles green by one unconditional inhabitant that ALSO have conditional producers: the census
    does not discharge those producers' hypotheses, so Tier A read one point there too.
  - Data binders are assumed inhabited, except a `Salt` structure or class with a proof field, whose
    inhabitation is MEASURED (a closed declaration of it, `∃ x : S, …`, `Nonempty S`, or through
    another inhabited one). An empty data type of any other origin (an inductive with no constructor,
    a structure whose only proof hides inside a function field) is unseen.
  - "Used" is not "satisfiable": a vacuous theorem used by another vacuous theorem passes Tier B;
    Tier A cuts that chain at the bundles, and only there. A hypothesis whose head, read after its
    leading data binders, is not a bundle (a relation on the theorem's own binders, a connective,
    an analytic premise, a filter predicate), or that carries its own premise (`∀ x, P x → B x`),
    is gated by no tier, for a new theorem as for a baselined one: Tier B asks only for a use, and
    a use may pass the hypothesis on. (`∀ q, B q` with `B` a bundle IS read, as a use of `B`; the
    report-only gated arm lists a bundle that every use reaches through a premise, an `∃` or an `∧`;
    its walk never enters an `∨`, an `↔` or a `¬`.) The census COUNTS the ones that carry their own
    premise or an `∃`, `∧`, `∨` or `↔` head (the `nUnread` column and its VAC line, report-only); a
    relation or a non-bundle predicate is not counted, so that count is a lower bound.
  - Tier A reads a hypothesis's HEAD (after leading data binders): two satisfiable bundles that are
    jointly empty (`B₁ x ∧ B₂ x`) pass; that case stays with review.
  - A refutation matches only by its own data binders (wildcards) and equal closed arguments; an
    open compound argument (`¬ B (n + 1)`) is not matched. A binder repeated in a refutation
    (`¬ R n n`) does not match a use whose arguments there are numerals of one characteristic-zero type
    with different values (`R 3 4`); any other pair, open (`R x y`), closed but not decided (`R 3 (2 + 1)`)
    or in a type like `ZMod n`, still matches: a false RED A2, never a missed one.
  - The telescope unfolds `Salt` definitions (an `abbrev` included) and a leading `let`, never a core
    or mathlib definition: `s ⊆ t` reads as a conclusion. It stops after 8 unfolding steps: a
    hypothesis behind a chain of 9 definitions is not read, and the theorem is judged by the binders
    found before it (planted at 8 and at 9).
  - Bundles are `Salt` definitions, structures and classes whose type ends in `Prop`, and `Salt`
    structures and classes with a proof field; a `Prop` inductive that is not a structure is not
    counted, and a proof-carrying structure has no refutation form (`IsEmpty S` is not read).
  - A premise INSIDE a theorem's conclusion (`∃ c, ∀ x, x < 0 → …`) is not a hypothesis: Tier B reads
    only the statement's leading `∀`-telescope (with the unfolding above), so a premise under a leading
    `∃` or `∧` is closed to it. When that premise's head is a `Salt` bundle reached by the nested arm's
    walk (a leading `∃`, a top-level `∧`, data binders below them), that arm lists the bundle,
    report-only; Tier A gates it only if it also has a binder use. Otherwise (a premise whose head is
    not a bundle, as an inequality or an arithmetic residual, or one under `∨`, `↔` or a dependent
    `Prop` binder), NO arm reads it, and an unsatisfiable one passes. Planted as a pair:
    `vacPlant_conclArith` (inside, no arm) and `vacPlant_conclArithTop` (the same premise at the head
    of the statement: RED B). SpineFinal's `log_chowla_two_final(_xi)` carry one: superseded, used by
    no Lean declaration, and recorded as #249 in `docs/blueprints/flags.md` and in the flagship ERRATA.
  - Generated theorems are not censused: `congr_simp`, `hcongr_<n>`, a constructor's `inj`, `injEq`
    and `sizeOf_spec`, a definition's equation lemmas, and structure projections.
  - The statement hash is `Expr.hash`, 32 bits: a renamed constant inside a statement changes it; a
    toolchain change may change every hash (regenerate the baseline files then).
  - A row of the theorem list stands for ONE theorem without a use: the one it names, with the listed
    statement hash; or, when no theorem of that name and hash is left, one other with that hash (a rename;
    a collision of two hashes would read as one). A second theorem with a listed statement needs a use.
  - A row of DECLARED-UNUSED.tsv or DECLARED-OPEN.tsv is READ BY REVIEW: the gate checks that its cells
    are filled, that its theorem has no use (its bundle has one, and no inhabitant), and that the
    statement (the body) is the listed one, never that the words are true. A row that is new or
    changed is printed (DECLARED) by a run with --base-ref, not gated.
  - A row of DECLARED-OPEN.tsv holds the bundle's DEEP hash: of its type and body, and of those of
    every `Salt` definition, structure and inductive type that they name, through any number of names.
    Everything of core and mathlib enters by its name only. A theorem does not enter at all: which
    proof stands in a body is not read (what is proved is in the term where a value depends on it).
    A private definition has the name of its file in its own, so moving the file moves the hash.
  - The body hash of the baseline list is of the bundle's own type and body: a definition that the
    body NAMES can change under it unseen. (`TwinB_min := TwinTypeII` kept its body hash on
    2026-12-02, when the body of `TwinTypeII` changed.)
  - Two private theorems of one short name and one statement share a row of the theorem list, which
    has the short name: they can change places unseen.
  - A listed bundle is exempt while its body hash is the listed one, and the ratchet refuses a
    re-pinned or blanked hash (`--allow-repin REASON` for a toolchain regeneration, printed per
    row) and a list without the `bodyHash` column when the base's list has it (not lifted by
    --allow-repin); more uses of it are printed (GROWN), not gated. That a pull request did not
    re-pin a hash or drop the column is the ratchet's, so only a run with --base-ref checks it.
  - "Not vacuous, but practically so" has no gate (his ruling, 2026-12-01): an instance goes to him."""


# ---------------------------------------------------------------- reading tables

def read_tsv(path: str) -> list[dict[str, str]]:
    with open(path, encoding="utf-8") as f:
        lines = [ln for ln in f if ln.strip() and not ln.startswith("#")]
    cols = lines[0].rstrip("\n").split("\t") if lines else []
    if len(set(cols)) != len(cols):  # DictReader would take the last of two; the ratchet reads the first
        raise ValueError(f"{os.path.relpath(path, ROOT)}: a column twice in the header: {cols}")
    return list(csv.DictReader(lines, delimiter="\t", quoting=csv.QUOTE_NONE))  # a quote is a character: the ratchet cuts at tabs


def read_census(prefix: str) -> tuple[list[dict], list[dict]]:
    thms = read_tsv(prefix + "-theorems.tsv")
    buns = read_tsv(prefix + "-bundles.tsv")
    for r in thms:
        for k in ("nProp", "nSub", "nStr", "hidden", "uses"):
            r[k] = int(r.get(k) or 0)
    for k in ("bodyHash", "deepHash"):
        if buns and k not in buns[0]:
            raise ValueError(f"{prefix}-bundles.tsv has no {k} column, and a list is read by it")
    for r in buns:
        for k in ("arity", "uses", "usesClosed", "inhU", "inhC", "refU", "alarms"):
            r[k] = int(r[k])
        # the nested arm's columns: a census older than the arm has none, and the key stays ABSENT so the arm
        # reads UNMEASURED there (a reader takes 0 by .get); a present column reads as an int
        for k in ("usesNested", "alarmsNested"):
            if k in r:
                r[k] = int(r[k] or 0)
        # the gated arm's column, by the same rule: absent stays absent (the arm reads UNMEASURED there)
        if "usesGated" in r:
            r["usesGated"] = int(r["usesGated"] or 0)
    # the unread count's columns (row 529, report-only), by the same rule: absent stays absent
    for r in thms:
        for k in ("nUnread", "nUnreadGated"):
            if k in r:
                r[k] = int(r[k] or 0)
    return thms, buns


def read_bl_nested(path: str) -> dict[str, dict] | None:
    """The nested arm's baseline (bundle -> row), or None when the file does not exist."""
    if not os.path.exists(path):
        return None
    return {r["bundle"]: r for r in read_tsv(path)}


def nested_report(head_buns, registry, bl_nested):
    """THE NESTED ARM (O114, helm XF 2026-12-03), REPORT-ONLY: a bundle used as a hypothesis ONLY inside a
    theorem's conclusion (an antecedent under a leading `∃` or a top-level `∧`) is asked for nothing by Tier A,
    which reads binders. Listed: NEW = such a bundle with no unconditional inhabitant, no DECLARED-OPEN row and no
    baseline row; ALARM = a nested use that a refutation matches at its parameters (the vacuous shape, e.g. an
    empty supply); STALE = a baseline row whose bundle is inhabited, used as a binder, or no longer nested.
    Never gates: the caller prints it beside the verdict and the exit code ignores it."""
    bl, declared = bl_nested or {}, open_here(registry, head_buns)
    only = [b for b in head_buns if b.get("usesNested", 0) > 0 and b["uses"] == 0]
    new = sorted((b["bundle"], b["usesNested"], b.get("sampleNested", "")) for b in only
                 if b["inhU"] == 0 and b["bundle"] not in declared and b["bundle"] not in bl)
    listed = sorted(b["bundle"] for b in only if b["bundle"] in bl)
    alarms = sorted((b["bundle"], b["alarmsNested"], b.get("sampleNested", "")) for b in head_buns
                    if b.get("alarmsNested", 0) > 0 and b["bundle"] not in bl)
    by = {b["bundle"]: b for b in head_buns}
    stale = []
    for name in sorted(bl):
        b = by.get(name)
        if b is None or b.get("usesNested", 0) == 0:
            stale.append((name, "no nested use at the head"))
        elif b["uses"] > 0:
            stale.append((name, "now also used as a binder: Tier A reads it"))
        elif b["inhU"] > 0 and b.get("alarmsNested", 0) == 0:
            stale.append((name, f"now inhabited ({b['sampleInh']})"))
    return {"only": len(only), "new": new, "listed": listed, "alarms": alarms, "stale": stale}


def gated_report(head_buns, registry, bl_gated):
    """THE GATED ARM (O114 row 464, helm ledger 123), REPORT-ONLY: `hypHead` reads a hypothesis's head through its
    leading DATA binders only, so a bundle asserted behind a Prop binder (`∀ x, P x → B x`) or under `∃`/`∧`
    (`∃ y, B y`), binder or nested, is asked for nothing. Listed: NEW = a bundle whose EVERY hypothesis use is gated
    (no direct use, no nested use), with no unconditional inhabitant, no DECLARED-OPEN row and no baseline row;
    STALE = a baseline row whose bundle is inhabited, now read directly or nested, or no longer gated. No alarm: a
    refutation of `B` refutes `∀ x, P x → B x` only where `P` holds. Never gates."""
    bl, declared = bl_gated or {}, open_here(registry, head_buns)
    only = [b for b in head_buns if b.get("usesGated", 0) > 0 and b["uses"] == 0 and b.get("usesNested", 0) == 0]
    new = sorted((b["bundle"], b["usesGated"], b.get("sampleGated", "")) for b in only
                 if b["inhU"] == 0 and b["bundle"] not in declared and b["bundle"] not in bl)
    listed = sorted(b["bundle"] for b in only if b["bundle"] in bl)
    by = {b["bundle"]: b for b in head_buns}
    stale = []
    for name in sorted(bl):
        b = by.get(name)
        if b is None or b.get("usesGated", 0) == 0:
            stale.append((name, "no gated use at the head"))
        elif b["uses"] > 0 or b.get("usesNested", 0) > 0:
            stale.append((name, "now also read directly or nested: Tier A or the nested arm reads it"))
        elif b["inhU"] > 0:
            stale.append((name, f"now inhabited ({b['sampleInh']})"))
    return {"only": len(only), "new": new, "listed": listed, "stale": stale}


def rows_under(path: str, header: list[str]) -> list[list[str]]:
    """The cells of a list whose header must be exactly this one and whose rows must fill it: a list that is absent, or read
    under another header, would exempt nobody (or anybody) in silence. ValueError (the gate's UNMEASURED) otherwise."""
    with open(path, encoding="utf-8") as f:
        rows = [ln.rstrip("\n").split("\t") for ln in f if ln.strip() and not ln.startswith("#")]
    rel = os.path.relpath(path, ROOT)
    if not rows or rows[0] != header:
        raise ValueError(f"{rel}: the header is {rows[0] if rows else 'missing'}, not {header}")
    for c in rows[1:]:
        if len(c) != len(header) or not all(any(ch.isalnum() for ch in x) for x in c):  # "-" fills no cell
            raise ValueError(f"{rel}: a row without {len(header)} filled cells: {c}")
    return rows[1:]


def read_listed(path: str) -> list[tuple[str, str]]:
    """The theorem list: (statement hash, name) for each row."""
    return [(h, n) for h, n in rows_under(path, ["tyHash", "name"])]


UNUSED_COLS = ["theorem", "tyHash", "reason", "date"]


def read_unused(path: str) -> dict[str, str]:
    """The theorems declared to have no use, with the hash of the statement that the reason was written for. The name is the
    census's `name` column (a private theorem with its `_private.<module>.0.` prefix), so that a row stands for one theorem."""
    out: dict[str, str] = {}
    for name, tyhash, _reason, _date in rows_under(path, UNUSED_COLS):
        if name in out:
            raise ValueError(f"{os.path.relpath(path, ROOT)}: a second row for {name}")
        out[name] = tyhash
    return out


OPEN_COLS = ["bundle", "kind", "deepHash", "source", "nondegeneracy"]


def read_registry(path: str) -> dict[str, str]:
    """The bundles declared open, with the deep hash of the body that the row was written for."""
    out: dict[str, str] = {}
    for name, _kind, deephash, _source, _note in rows_under(path, OPEN_COLS):
        if name in out:
            raise ValueError(f"{os.path.relpath(path, ROOT)}: a second row for {name}")
        out[name] = deephash
    return out


def open_here(registry: dict[str, str], buns) -> set[str]:
    """The declared bundles that a row stands for: the body is the listed one, with all that it names."""
    return {b["bundle"] for b in buns if b["bundle"] in registry and registry[b["bundle"]] == b["deepHash"]}


def without_use(thms) -> list[dict]:
    return [r for r in thms if r["class"] in HYP_CLASSES and r["uses"] == 0]


def declared_here(unused: dict[str, str], thms) -> set[str]:
    """The declared theorems that a row exempts: no use, and the listed statement."""
    return {r["name"] for r in without_use(thms) if unused.get(r["name"]) == r["tyHash"]}


def read_bl_bundles(path: str) -> dict[str, dict]:
    """The listed bundles, by name; each row carries its listed `uses` and `bodyHash` (empty: not pinned)."""
    if not os.path.exists(path):
        return {}
    return {r["bundle"]: r for r in read_tsv(path)}


HYP_CLASSES = ("H", "SUB", "STR")


_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |nonrec )*(?:theorem|lemma)\s+([^\s:({\[]+)", re.M)


def coverage(head_thms, root: str) -> tuple[int, int]:
    """(held, named): of the last names of the theorems that Salt/**/*.lean declares, how many the census holds. The source
    is asked and not the theorem list, because the list is short and the gate prunes it. 0.65 on 2026-12-23: the census holds
    the theorems with a hypothesis only. A name in a comment does no harm: this judges no theorem."""
    named: set[str] = set()
    for f in glob.glob(os.path.join(root, "Salt", "**", "*.lean"), recursive=True):
        with open(f, encoding="utf-8") as fh:
            named |= {n.split(".")[-1] for n in _DECL.findall(fh.read())}
    return len(named & {r["user"].split(".")[-1] for r in head_thms}), len(named)


def settle(listed: list[tuple[str, str]], head_thms, declared=()) -> tuple[set[str], list[tuple[str, str]]]:
    """Which theorem without a use each row of the list stands for. Returns (the theorems that have a row, by the census's
    `name`; the rows that stand for none). A theorem on the other list (`declared`) takes no row."""
    idle: dict[str, list] = collections.defaultdict(list)
    for r in without_use(head_thms):
        if r["name"] not in declared:
            idle[r["tyHash"]].append(r)
    here = {(r["tyHash"], r["user"]) for r in head_thms}
    has: set[str] = set()
    dead, left = [], []
    for h, n in listed:
        r = next((r for r in idle[h] if r["user"] == n and r["name"] not in has), None)
        if r:
            has.add(r["name"])
        else:
            (dead if (h, n) in here else left).append((h, n))
    for h, n in left:  # no theorem here has the row's name and statement: a rename takes the row
        r = next((r for r in idle[h] if r["name"] not in has), None)
        if r:
            has.add(r["name"])
        else:
            dead.append((h, n))
    return has, dead


# ---------------------------------------------------------------- the gate

def evaluate(head_thms, head_buns, base_rows, registry, bl_bundles, listed=(), unused=None):
    """Pure verdict logic. Returns a dict of lists; every list is printed by the caller. `base_rows` are the theorems that a
    base census holds without a use and that the list does not have: each is read as one more row, and none is ever dead."""
    red_b, unread = [], []
    unused = unused or {}
    declared = declared_here(unused, head_thms)
    has_row, dead_rows = settle([*listed, *base_rows], head_thms, declared)
    of_base = collections.Counter(base_rows)
    for r in head_thms:
        if r["class"] == "FAIL":
            unread.append(r)
        elif r["class"] in HYP_CLASSES and r["uses"] == 0 and r["name"] not in has_row and r["name"] not in declared:
            red_b.append(r)
    now = {r["name"]: r["tyHash"] for r in without_use(head_thms)}
    stale_unused = [(n, f"its statement has changed (listed {unused[n]}, now {now[n]}), and the reason was written for the old one"
                     if n in now else "it has a use, or no theorem with a hypothesis has this name")
                    for n in sorted(set(unused) - declared)]
    hashes = {r["tyHash"] for r in head_thms}
    stale_thms = []
    for h, n in dead_rows[::-1]:  # the base's rows come last
        if of_base[(h, n)] > 0:
            of_base[(h, n)] -= 1
        else:
            stale_thms.insert(0, (n, "it has a use, another row, or a row in DECLARED-UNUSED.tsv" if h in hashes
                                  else "no theorem has its statement"))
    red_a1, red_a2, stale_reg, stale_bl, grown = [], [], [], [], []
    used, declared_open = {}, open_here(registry, head_buns)
    for b in head_buns:
        used[b["bundle"]] = b
        if b["alarms"] > 0:
            red_a2.append(b)
        if b["uses"] > 0 and b["inhU"] == 0 and b["bundle"] not in declared_open:
            listed = bl_bundles.get(b["bundle"])
            if listed is None:
                red_a1.append(b)
            elif (listed.get("bodyHash") or "") not in ("", str(b.get("bodyHash", ""))):
                red_a1.append({**b, "why": f"its body changed since the baseline (listed {listed['bodyHash']}, "
                                           f"now {b.get('bodyHash', '')})"})
            elif (listed.get("uses") or "").isdigit() and b["uses"] > int(listed["uses"]):
                grown.append((b["bundle"], int(listed["uses"]), b["uses"]))
    for name in sorted(registry):
        b = used.get(name)
        if b is None or b["uses"] == 0:
            stale_reg.append((name, "not used as a hypothesis at the head"))
        elif b["inhU"] > 0:
            stale_reg.append((name, f"now inhabited ({b['sampleInh']})"))
        elif name not in declared_open:
            stale_reg.append((name, f"its body, or a definition that it names, has changed (listed {registry[name]}, now {b['deepHash']}), and the row was written for the old one"))
    for name in sorted(bl_bundles):
        b = used.get(name)
        if b is None or b["uses"] == 0:
            stale_bl.append((name, "not used as a hypothesis at the head"))
        elif b["inhU"] > 0:
            stale_bl.append((name, f"now inhabited ({b['sampleInh']})"))
        elif name in declared_open:
            stale_bl.append((name, "it has a row in DECLARED-OPEN.tsv"))
    # a parametrised bundle used as a hypothesis whose ONLY producer is one unconditional inhabitant: Tier A
    # read that one point for it and nothing else (disclosed with the verdict, never gated; no degeneracy judged)
    single = sorted((b["bundle"], b["module"], b["sampleInh"], b["usesClosed"], b["uses"]) for b in head_buns
                    if b["arity"] > 0 and b["uses"] > 0 and b["inhU"] == 1 and b["inhC"] == 0)
    # the same, where conditional producers exist too: their hypotheses are not discharged by the census,
    # so the one inhabitant is still the only point Tier A read (disclosed, never gated)
    one_point = sorted((b["bundle"], b["module"], b["sampleInh"], b["inhC"], b["usesClosed"], b["uses"])
                       for b in head_buns
                       if b["arity"] > 0 and b["uses"] > 0 and b["inhU"] == 1 and b["inhC"] > 0)
    return {"red_b": red_b, "unread": unread, "red_a1": red_a1, "red_a2": red_a2,
            "stale_reg": stale_reg, "stale_bl": stale_bl, "grown": grown, "single": single,
            "one_point": one_point, "stale_unused": stale_unused, "stale_thms": stale_thms}


def ratchet(base_ref: str, paths: tuple[str, str] = (BL_THMS, BL_BUNS), allow_repin: str | None = None) -> list[str]:
    """The baseline files only shrink: keys in the files the gate READ that are absent from the
    committed lists at base_ref are RED. Each read file is compared with the committed list at the
    default path, whatever path the gate was given."""
    added = []
    for path, default in zip(paths, (BL_THMS, BL_BUNS)):
        rel = os.path.relpath(default, ROOT)
        ok = subprocess.run(["git", "-C", ROOT, "rev-parse", "--verify", "--quiet", f"{base_ref}^{{commit}}"],
                            capture_output=True, text=True)
        if ok.returncode != 0:
            added.append(f"{rel}: the base ref {base_ref} does not resolve")
            continue
        p = subprocess.run(["git", "-C", ROOT, "show", f"{base_ref}:{rel}"], capture_output=True, text=True)
        if p.returncode != 0:
            # the base is a real commit and the file is not in it: this range INTRODUCES the list
            print(f"INTRODUCED {rel}: absent at {base_ref}, so this range writes the first list (not a ratchet red)")
            continue
        # a bundle's KEY is its name, the first column; the others are information (uses, conditional inhabitants) and may
        # change. A theorem's row is compared WHOLE: with the name edited it would exempt another theorem of that statement,
        # and a rename needs no edit (`settle` hands the row on when its theorem is gone). Rows are COUNTED: one stands for one
        key = (lambda ln: ln) if default == BL_THMS else (lambda ln: ln.split("\t")[0])
        old = collections.Counter(key(ln) for ln in p.stdout.splitlines() if ln and not ln.startswith("#"))
        try:
            with open(path, encoding="utf-8") as f:
                new = [ln.rstrip("\n") for ln in f if ln.strip() and not ln.startswith("#")]
        except OSError as e:
            added.append(f"{os.path.relpath(path, ROOT)}: cannot be read ({e})")
            continue
        shown = rel if os.path.abspath(path) == default else f"{os.path.relpath(path, ROOT)} (read in place of {rel})"
        for ln in new:
            old[key(ln)] -= 1
            if old[key(ln)] < 0:
                added.append(f"{shown}: a row added or edited since {base_ref}{' (a rename needs no edit)' if default == BL_THMS else ''}: {ln[:160]}")
        # a kept bundle's body hash is a PIN: a pull request that changes the body may not re-pin it
        if default == BL_BUNS:
            olines = [ln for ln in p.stdout.splitlines() if ln.strip() and not ln.startswith("#")]
            ohdr = olines[0].split("\t") if olines else []
            nhdr = new[0].split("\t") if new else []
            # the PIN'S COLUMN is part of the pin: a list that drops or renames it reads every row as
            # unpinned, so when the base list has the column, a read list with any row must have it too
            # (exact name); --allow-repin does not lift this, since a regeneration writes the column
            if "bodyHash" in ohdr and "bodyHash" not in nhdr and len(new) > 1:
                added.append(f"{shown}: the bodyHash column is gone (the list at {base_ref} has it; the header "
                             f"read is {'|'.join(nhdr)[:120]}), so every pin would read as unpinned")
            elif "bodyHash" in ohdr and "bodyHash" in nhdr:
                oi, ni = ohdr.index("bodyHash"), nhdr.index("bodyHash")
                pins = {c[0]: c[oi] for c in (ln.split("\t") for ln in olines[1:]) if len(c) > oi}
                for c in (ln.split("\t") for ln in new[1:]):
                    was, now = pins.get(c[0], ""), (c[ni] if len(c) > ni else "")
                    if was and now != was:
                        msg = f"{shown}: {c[0]} re-pinned since {base_ref} (bodyHash {was} -> {now or 'blank'})"
                        if allow_repin:
                            print(f"REPIN  {msg} (allowed: {allow_repin})")
                        else:
                            added.append(msg)
    return added


def declared_since(base_ref: str, path: str, default: str, cols: list[str]) -> list[str]:
    """The rows of a read list of declarations that the committed list (`default`) at base_ref does not have: a reviewer reads each."""
    rel = os.path.relpath(default, ROOT)
    p = subprocess.run(["git", "-C", ROOT, "show", f"{base_ref}:{rel}"], capture_output=True, text=True)
    new = ["\t".join(c) for c in rows_under(path, cols)]
    if p.returncode != 0:
        return [f"{rel} is not at {base_ref}: all {len(new)} rows are new, and each needs a reader"]
    old = set(p.stdout.splitlines())
    return [f"{rel}: new or changed since {base_ref}, and needs a reader: {ln}" for ln in new if ln not in old]


def witness_template(r: dict) -> str:
    u = r["user"].split(".")[-1]
    return f"theorem {u}_witness : <its conclusion at a concrete point> := {r['user']} <args> (by norm_num)"


def cmd_gate(a) -> int:
    try:
        head_thms, head_buns = read_census(a.head)
        listed, unused = read_listed(a.baseline_theorems), read_unused(a.unused)
        reference = (f"the theorem list ({len(listed)} rows, {os.path.relpath(a.baseline_theorems, ROOT)}), "
                     f"{len(unused)} theorems declared to have no use")
        base_rows: list[tuple[str, str]] = []
        if a.base:
            base_thms, _ = read_census(a.base)
            idle = [r for r in without_use(base_thms) if r["name"] not in declared_here(unused, base_thms)]
            base_rows = list((collections.Counter((r["tyHash"], r["user"]) for r in idle) - collections.Counter(listed)).elements())
            reference += f", base census {a.base} ({len(base_rows)} more theorems without a use)"
        registry = read_registry(a.registry)
        bl_buns = read_bl_bundles(a.baseline_bundles)
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity gate: UNMEASURED: cannot read an input: {e}")
        return 2
    print(f"vacuity gate: head {a.head}; reference: {reference}")
    print(f"vacuity gate: {len(head_thms)} theorem rows, {len(head_buns)} bundle rows, "
          f"{len(registry)} DECLARED-OPEN rows, {len(bl_buns)} baselined bundles")
    # a census that read nothing, or another tree, is never GREEN: it must hold this corpus's theorems
    held, named = coverage(head_thms, a.root)
    print(f"vacuity gate: coverage: the head census holds {held} of the {named} theorem names that Salt/*.lean declares")
    if not head_thms or not head_buns or not named or held * 3 < named:
        print("vacuity gate: UNMEASURED: the head census has no rows, or holds under a third of the declared theorem "
              "names: it is not a census of this corpus (a wrong tree, --no-salt, or a run that read nothing)")
        return 2
    v = evaluate(head_thms, head_buns, base_rows, registry, bl_buns, listed, unused)
    for r in v["red_b"]:
        print(f"RED B  {r['user']} ({r['module']}): a {r['class']} theorem with no use, new or without its last one. Add a witness, e.g.\n"
              f"         {witness_template(r)}\n"
              f"         or delete it; or, when none is wanted, a row for {r['name']} in {os.path.relpath(a.unused, ROOT)} (tyHash {r['tyHash']})")
    for b in v["red_a1"]:
        why = b.get("why") or "no DECLARED-OPEN row for this body, no baseline row"
        print(f"RED A1 {b['bundle']} ({b.get('kind', 'DEF')}, {b['module']}): used as a hypothesis {b['uses']}x "
              f"(e.g. {b['sampleUse']}), no unconditional inhabitant; {why}. Add `theorem …_sat : {b['bundle']} <p₀>` "
              f"(for a structure: a closed `def` of it, or `∃ s : {b['bundle']}, …`) or a row in "
              f"{os.path.relpath(a.registry, ROOT)} (deepHash {b['deepHash']})")
    for b in v["red_a2"]:
        print(f"RED A2 {b['bundle']} ({b['module']}): {b['alarms']} hypothesis use(s) refuted AT THEIR PARAMETERS "
              f"(e.g. {b['sampleAlarm']} against {b['sampleRef']}): every theorem on such a use is vacuous")
    for r in v["unread"]:
        print(f"RED U  {r['user']} ({r['module']}): the census could not read its telescope, so it cannot be judged")
    # a row that exempts nothing hides the day its theorem loses its use, or its bundle its inhabitant
    dead = [(what, *x) for what, key in (("baseline theorem", "stale_thms"), ("DECLARED-UNUSED", "stale_unused"),
                                         ("DECLARED-OPEN", "stale_reg"), ("baseline bundle", "stale_bl")) for x in v[key]]
    for what, name, why in dead:
        print(f"RED L  {what} {name}: {why}. Its row exempts nothing: delete it{', or read it again for the new one' if 'has changed' in why else ''}")
    if v["stale_thms"]:
        print(f"         (`python3 scripts/vacuity_census.py prune --from {a.head}` deletes the theorem list's {len(v['stale_thms'])})")
    for name, was, now in v["grown"]:
        print(f"GROWN  baseline bundle {name}: {was} hypothesis uses listed, {now} at the head (reported, not gated)")
    nred = len(v["red_b"]) + len(v["red_a1"]) + len(v["red_a2"]) + len(v["unread"]) + len(dead)
    added = []
    if a.base_ref:
        added = ratchet(a.base_ref, (a.baseline_theorems, a.baseline_bundles), a.allow_repin)
        for ln in added:
            print(f"RED R  {ln}")
        nred += len(added)
        for ln in declared_since(a.base_ref, a.unused, UNUSED, UNUSED_COLS) + declared_since(a.base_ref, a.registry, REGISTRY, OPEN_COLS):
            print(f"DECLARED  {ln}")
    print(LIMITS)
    print(f"  - MEASURED at this head: {len(v['single'])} parametrised bundle(s) used as hypotheses are green by"
          f" ONE unconditional inhabitant and no conditional producer, so Tier A read one point for each:")
    for name, mod, inh, closed, uses in v["single"]:
        print(f"SINGLE {name} ({mod}): its one producer is {inh}; {closed} of its {uses} uses are at closed arguments")
    print(f"  - MEASURED at this head: {len(v['one_point'])} more are green by ONE unconditional inhabitant beside"
          f" conditional producers whose hypotheses the census does not discharge:")
    for name, mod, inh, ncond, closed, uses in v["one_point"]:
        print(f"ONE-POINT {name} ({mod}): its one unconditional inhabitant is {inh}, beside {ncond} conditional"
              f" producer(s); {closed} of its {uses} uses are at closed arguments")
    verdict = "RED" if nred else "GREEN"
    print(f"vacuity gate: {verdict}: B={len(v['red_b'])} A1={len(v['red_a1'])} A2={len(v['red_a2'])}"
          f" U={len(v['unread'])} L={len(dead)}{' R=' + str(len(added)) if a.base_ref else ''} grown={len(v['grown'])}"
          f"{' (REPORT-ONLY: exit 0)' if a.report_only and nred else ''}")
    print_nested(head_buns, registry, getattr(a, "baseline_nested", BL_NESTED))
    print_gated(head_buns, registry, getattr(a, "baseline_gated", BL_GATED))
    return 0 if (nred == 0 or a.report_only) else 1


def print_nested(head_buns, registry, path) -> None:
    """The nested arm's lines, printed beside the verdict and never part of it (report-only)."""
    bl = read_bl_nested(path)
    if not any("usesNested" in b for b in head_buns):
        print("vacuity gate: NESTED (report-only): UNMEASURED: the head census has no usesNested column "
              "(a census older than the arm)")
        return
    n = nested_report(head_buns, registry, bl)
    for name, k, sample in n["new"]:
        print(f"NESTED-NEW {name}: used as a hypothesis {k}x ONLY inside a conclusion (e.g. {sample}), no "
              f"unconditional inhabitant, no DECLARED-OPEN row, no nested baseline row (report-only)")
    for name, k, sample in n["alarms"]:
        print(f"NESTED-ALARM {name}: {k} nested use(s) refuted AT THEIR PARAMETERS (e.g. {sample}) (report-only)")
    for name, why in n["stale"]:
        print(f"NESTED-STALE {name}: {why} (report-only)")
    src = "baseline ABSENT" if bl is None else f"baseline {len(bl)} rows ({os.path.relpath(path, ROOT)})"
    print(f"vacuity gate: NESTED (report-only, never in the exit code): {n['only']} bundle(s) used only nested; "
          f"new={len(n['new'])} alarm={len(n['alarms'])} stale={len(n['stale'])} listed={len(n['listed'])}; {src}")


# ---------------------------------------------------------------- running the census

def run_census(out: str, plants: bool, salt: bool, root: str = ROOT, edit: tuple[str, str] | None = None) -> int:
    with open(TEMPLATE, encoding="utf-8") as f:
        src = f.read()
    plant_src = ""
    if plants:
        with open(PLANTS, encoding="utf-8") as f:
            plant_src = f.read()
        if edit:
            if plant_src.count(edit[0]) != 1:
                print(f"vacuity census: the plants do not hold {edit[0]!r} once")
                return 2
            plant_src = plant_src.replace(*edit)
    if src.count("--@PLANTS@") != 1 or '"@OUT@"' not in src:
        print("vacuity census: the template lost a marker (--@PLANTS@ or @OUT@)")
        return 2
    src = src.replace("--@PLANTS@", plant_src).replace('"@OUT@"', '"' + os.path.abspath(out) + '"')
    if not salt:
        src = src.replace("import Salt\n", "", 1)
    for stale in (out + "-theorems.tsv", out + "-bundles.tsv"):
        if os.path.exists(stale):
            os.unlink(stale)  # a clean run is THIS run's tables, never an earlier run's
    fd, scratch = tempfile.mkstemp(prefix="ScratchVacuity", suffix=".lean", dir=root)
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(src)
    # Every Lean invocation on a fleet box goes through ../saltbuild.sh (the fleet lock and caps); CI
    # has no wrapper and runs lake directly. The route is printed, as blueprint_lint does. A LINKED
    # WORKTREE with no wrapper beside it takes its MAIN checkout's (scripts/salt_route.py).
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from salt_route import lean_wrapper
    wrapper = lean_wrapper(root)
    if wrapper is not None:
        cmd = [wrapper, os.path.basename(scratch)]
        print(f"vacuity census: via {wrapper} in {root}")
    else:
        lake = os.path.expanduser("~/.elan/bin/lake")
        cmd = [lake if os.path.exists(lake) else "lake", "env", "lean", os.path.basename(scratch)]
        print(f"vacuity census: via bare {cmd[0]} (no ../saltbuild.sh beside this checkout or its main checkout; expected in CI)")
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=root, capture_output=True, text=True)
    finally:
        os.unlink(scratch)
    secs = time.monotonic() - t0
    # ru_maxrss of the largest waited-for descendant: bytes on macOS, KiB on Linux
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    gib = rss / 2**30 if sys.platform == "darwin" else rss / 2**20
    text = p.stdout + p.stderr
    for ln in text.splitlines():
        if ln.startswith("VAC ") or "saltbuild EXIT=" in ln or re.search(r":[0-9]+:[0-9]+: error(\([^)]*\))?:|^error: .*:[0-9]+:[0-9]+:", ln):
            print(ln)
    tagged = len(re.findall(r":[0-9]+:[0-9]+: error(\([^)]*\))?:|^error: .*:[0-9]+:[0-9]+:", text, re.M))
    m = re.search(r"saltbuild EXIT=(\d+)", text)
    rc = int(m.group(1)) if m else p.returncode
    print(f"vacuity census: rc={rc} tagged-errors={tagged} (plain 'error' lines: {text.count('error')}); "
          f"wall {secs:.0f} s, peak child RSS {gib:.2f} GiB (the largest process the run waited for)")
    ok = (rc == 0 and tagged == 0 and "VAC END" in text and os.path.exists(out + "-theorems.tsv")
          and os.path.exists(out + "-bundles.tsv"))
    if not ok:
        print("vacuity census: FAILED (the tables were not written by a clean run)")
        print(text[-4000:])
    return 0 if ok else 1


def cmd_census(a) -> int:
    return run_census(a.out, a.plants, not a.no_salt, os.path.abspath(a.root))


def cmd_prune(a) -> int:
    """Delete the theorem list's rows that exempt nothing; the comments, the header and the order stay."""
    try:
        thms, _ = read_census(a.src)
        listed, unused = read_listed(a.baseline_theorems), read_unused(a.unused)
        held, named = coverage(thms, a.root)
        if not named or held * 3 < named:
            raise ValueError(f"the census holds {held} of the {named} theorem names that Salt/*.lean declares")
        with open(a.baseline_theorems, encoding="utf-8") as f:
            lines = f.readlines()
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity prune: refused, nothing written: {e}")
        return 2
    dead = collections.Counter("\t".join(row) for row in settle(listed, thms, declared_here(unused, thms))[1])
    kept = []
    for ln in lines:
        k = ln.rstrip("\n")
        if dead[k] > 0:
            dead[k] -= 1
        else:
            kept.append(ln)
    with open(a.baseline_theorems, "w", encoding="utf-8") as f:
        f.writelines(kept)
    print(f"vacuity prune: {len(lines) - len(kept)} of the list's {len(listed)} rows deleted")
    return 0


def cmd_baseline(a) -> int:
    try:
        thms, buns = read_census(a.src)
        unused = read_unused(UNUSED)
        rows_read = len(thms) + len(buns)
        thms, buns = ([r for r in part if r["module"] != "PLANTS"] for part in (thms, buns))
        planted = rows_read - len(thms) - len(buns)
        held, named = coverage(thms, a.root)
        if not named or held * 3 < named or not buns:
            raise ValueError(f"the census holds {held} of the {named} theorem names that Salt/*.lean declares, and {len(buns)} bundles")
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity baseline: refused, nothing written: {e}")
        return 2
    if planted:
        print(f"vacuity baseline: {planted} PLANTS rows left out")
    hdr = (f"# O114 baseline list, from the vacuity census at salt {a.commit}. It ONLY SHRINKS:\n"
           f"# the gate's --base-ref arm refuses an added line. Regenerate it only on a toolchain change.\n"
           + "".join(f"# {n}\n" for n in (a.note or [])))
    declared = declared_here(unused, thms)
    rows = sorted(((r["tyHash"], r["user"]) for r in without_use(thms) if r["name"] not in declared), key=lambda t: (t[1], t[0]))
    with open(BL_THMS, "w", encoding="utf-8") as f:
        f.write(hdr + "tyHash\tname\n")
        for h, n in rows:
            f.write(f"{h}\t{n}\n")
    brows = sorted((b for b in buns if b["uses"] > 0 and b["inhU"] == 0), key=lambda b: b["bundle"])
    with open(BL_BUNS, "w", encoding="utf-8") as f:
        f.write(hdr + "bundle\tkind\tuses\tinhC\tbodyHash\n")
        for b in brows:
            f.write(f"{b['bundle']}\t{b.get('kind', 'DEF')}\t{b['uses']}\t{b['inhC']}\t{b.get('bodyHash', '')}\n")
    print(f"vacuity baseline: {len(rows)} theorem rows, {len(brows)} bundle rows, at {a.commit}")
    return 0


# ---------------------------------------------------------------- red first

# The DESIGNED verdicts of the plants, written before any run (scripts/vacuity/Plants.lean.in).
PLANT_NEW = {"vacPlant_orphan", "vacPlant_witnessed", "vacPlant_exampleOnly", "vacPlant_renamed",
             "vacPlant_changed", "vacPlant_privOrphan", "vacPlant_subOrphan", "vacPlant_hidden",
             "vacPlant_strOrphan", "vacPlant_abbrev", "vacPlant_let", "vacPlant_chain", "vacPlant_conclArithTop"}
PLANT_EXPECT = {
    "red_b": {"vacPlant_orphan", "vacPlant_exampleOnly", "vacPlant_changed", "vacPlant_privOrphan",
              "vacPlant_subOrphan", "vacPlant_hidden", "vacPlant_strOrphan", "vacPlant_abbrev", "vacPlant_let",
              "vacPlant_chain",
              # the premise of vacPlant_conclArith at the head of the statement: Tier B reads it
              "vacPlant_conclArithTop"},
    "red_a1": {"VacBunOpen", "VacBunOr", "VacStrEmpty", "VacBunStrOnly", "VacPStr", "VacBunMoved", "VacStrSub"},
    "red_a2": {"VacBunRef": 2, "VacBunEmpty": 1, "VacBunImp": 1, "VacBunNe": 3, "VacBunTri": 1, "VacBunU": 1},
    "class": {"vacPlant_orphan": "H", "vacPlant_subOrphan": "SUB", "vacPlant_hidden": "H",
              "vacPlant_privOrphan": "H", "vacPlant_witnessed": "H", "vacPlant_strOrphan": "STR",
              "vacBun_strInh": "STR", "vacPlant_abbrev": "H", "vacPlant_let": "H", "vacPlant_chain": "H",
              "vacPlant_strSub": "STR", "vacBun_refStr": "STR", "vacPlant_deep8": "H",
              "vacPlant_conclArithTop": "H"},
    "hidden": {"vacPlant_hidden": 2, "vacPlant_abbrev": 2, "vacPlant_let": 1, "vacPlant_orphan": 0,
               "vacPlant_chain": 2, "vacPlant_deep8": 2, "vacPlant_conclArithTop": 0},
    "absent": {"vacPlant_closed", "vacPlant_ref", "vacPlant_witnessed_w", "vacBun_satInh", "vacBun_imp",
               "vacBun_exInh", "vacBun_orInh",
               # a binder of an INHABITED proof-carrying structure is data
               "vacPlant_strOk", "vacPlant_strExt", "vacPlant_strWrap", "vacStrExt_exists",
               # generated theorems
               "VacStrEmpty.mk.inj", "VacStrEmpty.mk.injEq", "VacStrEmpty.mk.sizeOf_spec",
               "VacStrEmpty.hn", "VacPStr.lt", "vacF.congr_simp", "vacG.eq_def",
               # inhabited through `Nonempty`, and through an `Inhabited` instance (round 4)
               "vacPlant_strNe", "vacStrNe_nonempty", "vacPlant_strInh",
               # behind a chain of 9 definitions the telescope stops (round 4): no hypothesis is read
               "vacPlant_deep9",
               # an unsatisfiable arithmetic premise inside the conclusion (no bundle): closed to Tier B,
               # no arm reads it (a declared gap, LIMITS; its sibling vacPlant_conclArithTop is RED B)
               "vacPlant_conclArith",
               # an ∃ over a TYPE with the antecedent's binder typed by that witness: read in scope, no FAIL row
               "vacPlant_nestedFvar", "vacPlant_gatedFvar"},
    "uses": {"vacPlant_witnessed": 1, "vacPlant_exampleOnly": 0},
    "kind": {"VacStrEmpty": "STR", "VacStrOk": "STR", "VacStrExt": "STR", "VacStrWrap": "STR",
             "VacPStr": "PSTR", "VacBunOpen": "DEF", "VacStrSub": "STR", "VacStrNe": "STR",
             "VacStrInh": "STR"},
    # inhabited: VacStrOk by a closed def, VacStrExt by `∃ s : VacStrExt`, VacStrWrap only through VacStrOk
    "inhabited": {"VacStrOk", "VacStrExt", "VacStrWrap", "VacStrNe", "VacStrInh"},
    # a refutation stated over an uninhabited structure is not unconditional, so it is not recorded
    "refU": {"VacBunRefStr": 0, "VacBunEmpty": 1, "VacBunNe": 1, "VacBunTri": 1, "VacBunU": 1},
    "conditional_only": {"VacBunStrOnly"},
    "grown": {"VacBunOld"},
    # the unread count (report-only, row 529): (nUnread, nUnreadGated) per theorem. The zeros are the binders it
    # must NOT count: a bare relation (vacPlant_orphan, vacPlant_unreadNeg's `¬` and `≠`) and a bundle head
    # (vacBun_useSat).
    "unread": {"vacPlant_unreadPrem": (1, 0), "vacPlant_unreadConn": (4, 0), "vacPlant_unreadDeep": (1, 0),
               "vacPlant_gatedBin": (1, 1), "vacPlant_unreadNeg": (0, 0), "vacPlant_orphan": (0, 0),
               "vacBun_useSat": (0, 0)},
}
PLANT_DEEP = ("VacBunDeep", "VacBunDeepS", "VacBunTrade")  # these move in the second run, and no other
# the second run: another value for a definition that two of PLANT_DEEP name through others, two definitions that trade
# their bodies (a sum of hashes without the names would not see it), and another name for a definition that only LENDS a proof
PLANT_EDIT = ("def vacDeepLeaf : Nat := 1\ndef vacTradeA : Nat := 1\ndef vacTradeB : Nat := 2\ndef vacLender : ",
              "def vacDeepLeaf : Nat := 2\ndef vacTradeA : Nat := 2\ndef vacTradeB : Nat := 1\ndef vacLenderNew : ")
PLANT_REGISTRY = ("VacBunDeclared", "VacBunRef", "VacBunEmpty", "VacBunImp", "VacBunRefStr", "VacBunLent", *PLANT_DEEP)  # each at its own deep hash


def check_edited(buns, edited) -> list[str]:
    """Two runs of the plants, the second with PLANT_EDIT: only the deep hashes of PLANT_DEEP move (VacBunLent's stays, though
    the definition that lent it a proof has another name), and a row that was written for the first run reads RED in the second."""
    one, two = ({b["bundle"]: b for b in t if b["module"] == "PLANTS"} for t in (buns, edited))
    bad = [] if one and one.keys() == two.keys() else [f"edited run: other bundles ({len(one)} and {len(two)})"]
    if "VacBunLent" not in one:
        bad.append("edited run: no VacBunLent, so nothing says that a lent proof stays out of the hash")
    for n in sorted(one.keys() & two.keys()):
        if one[n]["bodyHash"] != two[n]["bodyHash"]:
            bad.append(f"edited run: the body hash of {n} moved")
        if (one[n]["deepHash"] != two[n]["deepHash"]) != (n in PLANT_DEEP):
            bad.append(f"edited run: the deep hash of {n} {'stayed' if n in PLANT_DEEP else 'moved'}")
    v = evaluate([], list(two.values()), [], {n: one.get(n, {}).get("deepHash", "") for n in PLANT_REGISTRY}, {})
    if {n for n, why in v["stale_reg"] if "has changed" in why} != set(PLANT_DEEP) or not set(PLANT_DEEP) <= {b["bundle"] for b in v["red_a1"]}:
        bad.append(f"edited run: the rows of {', '.join(PLANT_DEEP)} should read RED A1 and RED L, and no other row changed; read {v['stale_reg']}")
    return bad


def check_plants(thms, buns) -> list[str]:
    """Gate the plants against a CONSTRUCTED base and compare with PLANT_EXPECT. Returns failures."""
    pt = [r for r in thms if r["module"] == "PLANTS"]
    pb = [b for b in buns if b["module"] == "PLANTS"]
    byuser = {r["user"]: r for r in pt}
    bad = []
    for n, c in PLANT_EXPECT["class"].items():
        if byuser.get(n, {}).get("class") != c:
            bad.append(f"class {n}: expected {c}, read {byuser.get(n, {}).get('class')}")
    for n in PLANT_EXPECT["absent"]:
        if n in byuser:
            bad.append(f"{n} should not be a table row (class {byuser[n]['class']})")
    for n, u in PLANT_EXPECT["uses"].items():
        if byuser.get(n, {}).get("uses") != u:
            bad.append(f"uses {n}: expected {u}, read {byuser.get(n, {}).get('uses')}")
    for n, h in PLANT_EXPECT["hidden"].items():
        if byuser.get(n, {}).get("hidden") != h:
            bad.append(f"hidden {n}: expected {h}, read {byuser.get(n, {}).get('hidden')}")
    bybun = {b["bundle"]: b for b in pb}
    for n, k in PLANT_EXPECT["kind"].items():
        if bybun.get(n, {}).get("kind") != k:
            bad.append(f"kind {n}: expected {k}, read {bybun.get(n, {}).get('kind')}")
    for n in PLANT_EXPECT["inhabited"]:
        if not bybun.get(n, {}).get("inhU"):
            bad.append(f"{n} should be inhabited (inhU > 0), read {bybun.get(n, {}).get('inhU')}")
    for n, k in PLANT_EXPECT["refU"].items():
        if bybun.get(n, {}).get("refU") != k:
            bad.append(f"refU {n}: expected {k}, read {bybun.get(n, {}).get('refU')}")
    for n in PLANT_EXPECT["conditional_only"]:
        b = bybun.get(n, {})
        if b.get("inhU") != 0 or not b.get("inhC"):
            bad.append(f"{n} should have conditional inhabitants only, read inhU {b.get('inhU')} inhC {b.get('inhC')}")
    # the listed bundles: VacBunOld at its own body hash and fewer uses (GROWN, green); VacBunMoved at a
    # hash that is not its own (RED A1, changed). An unread hash would make both plants test nothing.
    old_h = bybun.get("VacBunOld", {}).get("bodyHash", "")
    if not old_h or old_h == "0":
        bad.append(f"VacBunOld has no body hash in the table ({old_h!r}): the body-hash plants test nothing")
    bl_buns = {"VacBunOld": {"bundle": "VacBunOld", "uses": "0", "bodyHash": old_h},
               "VacBunMoved": {"bundle": "VacBunMoved", "uses": "1", "bodyHash": "0"}}
    rb = byuser.get("vacPlant_renameBase")
    if rb is None or byuser.get("vacPlant_renamed", {}).get("tyHash") != rb["tyHash"]:
        bad.append("the rename pair does not share a statement hash: the rename plant tests nothing")
    # the base: every plant except the NEW ones; the rename's old name; the changed theorem's old hash
    old = [r for r in pt if r["user"] not in PLANT_NEW]
    base = [(r["tyHash"], r["user"]) for r in without_use(old)]
    head = [r for r in pt if r["user"] != "vacPlant_renameBase"]
    if byuser.get("vacPlant_changed", {}).get("tyHash") in {r["tyHash"] for r in old}:
        bad.append("vacPlant_changed's hash is in the base: the changed-statement plant tests nothing")
    reg = {n: bybun.get(n, {}).get("deepHash", "") for n in PLANT_REGISTRY}
    v = evaluate(head, pb, base, reg, bl_buns)
    other = evaluate(head, pb, base, {**reg, "VacBunDeclared": "0"}, bl_buns)
    if "VacBunDeclared" not in {b["bundle"] for b in other["red_a1"]} or "VacBunDeclared" not in dict(other["stale_reg"]):
        bad.append("VacBunDeclared, declared for another body, should read RED A1 and RED L")
    got_b = {r["user"] for r in v["red_b"]}
    if got_b != PLANT_EXPECT["red_b"]:
        bad.append(f"RED B: expected {sorted(PLANT_EXPECT['red_b'])}, read {sorted(got_b)}")
    got_a1 = {b["bundle"] for b in v["red_a1"]}
    if got_a1 != PLANT_EXPECT["red_a1"]:
        bad.append(f"RED A1: expected {sorted(PLANT_EXPECT['red_a1'])}, read {sorted(got_a1)}")
    got_a2 = {b["bundle"]: b["alarms"] for b in v["red_a2"]}
    if got_a2 != PLANT_EXPECT["red_a2"]:
        bad.append(f"RED A2: expected {PLANT_EXPECT['red_a2']}, read {got_a2}")
    moved = [b for b in v["red_a1"] if b["bundle"] == "VacBunMoved"]
    if not moved or "changed since the baseline" not in moved[0].get("why", ""):
        bad.append(f"VacBunMoved should read RED A1 as changed since the baseline, read {moved}")
    got_g = {n for n, _, _ in v["grown"]}
    if got_g != PLANT_EXPECT["grown"]:
        bad.append(f"GROWN: expected {sorted(PLANT_EXPECT['grown'])}, read {sorted(got_g)}")
    print(f"vacuity plants: RED B {sorted(got_b)}; RED A1 {sorted(got_a1)}; RED A2 {got_a2}; "
          f"GROWN {sorted(got_g)}; stale {v['stale_reg'] + v['stale_bl']}")
    # the nested arm (report-only): exactly the two nested plants are NEW, and exactly the refuted one ALARMS
    if any("usesNested" in b for b in pb):
        nv = nested_report(pb, {}, {})
        if {x[0] for x in nv["new"]} != {"VacBunNested", "VacBunNestedEmpty", "VacBunTy"}:
            bad.append(f"nested NEW: expected VacBunNested, VacBunNestedEmpty, VacBunTy; read {sorted(x[0] for x in nv['new'])}")
        if {x[0] for x in nv["alarms"]} != {"VacBunNestedEmpty"}:
            bad.append(f"nested ALARM: expected VacBunNestedEmpty; read {sorted(x[0] for x in nv['alarms'])}")
    else:
        bad.append("the census has no usesNested column: the nested plants test nothing")
    # the gated arm (report-only): exactly the three uninhabited gated plants are NEW; the inhabited one is used
    # only gated and is not NEW
    if any("usesGated" in b for b in pb):
        gv = gated_report(pb, {}, {})
        if {x[0] for x in gv["new"]} != {"VacBunGatedBin", "VacBunGated", "VacBunGatedEx", "VacBunTyG"}:
            bad.append(f"gated NEW: expected VacBunGatedBin, VacBunGated, VacBunGatedEx, VacBunTyG; read {sorted(x[0] for x in gv['new'])}")
        gi = [b for b in pb if b["bundle"] == "VacBunGatedInh"]
        if not gi or gi[0].get("usesGated", 0) == 0 or gi[0]["inhU"] == 0:
            bad.append(f"gated: VacBunGatedInh should be used gated and inhabited, read {gi}")
    else:
        bad.append("the census has no usesGated column: the gated plants test nothing")
    # the unread count (report-only, row 529): each plant's two counts, the must-not-count zeros included
    if any("nUnread" in r for r in pt):
        for n, (u, g) in PLANT_EXPECT["unread"].items():
            r = byuser.get(n, {})
            if (r.get("nUnread"), r.get("nUnreadGated")) != (u, g):
                bad.append(f"unread {n}: expected ({u}, {g}), read ({r.get('nUnread')}, {r.get('nUnreadGated')})")
    else:
        bad.append("the census has no nUnread column: the unread plants test nothing")
    return bad


def read_bl_gated(path: str) -> dict[str, dict] | None:
    """The gated arm's baseline (bundle -> row), or None when the file does not exist (the nested reader's rule)."""
    return read_bl_nested(path)


def print_gated(head_buns, registry, path) -> None:
    """The gated arm's lines, printed beside the verdict and never part of it (report-only)."""
    bl = read_bl_gated(path)
    if not any("usesGated" in b for b in head_buns):
        print("vacuity gate: GATED (report-only): UNMEASURED: the head census has no usesGated column "
              "(a census older than the arm)")
        return
    g = gated_report(head_buns, registry, bl)
    for name, k, sample in g["new"]:
        print(f"GATED-NEW {name}: asserted by {k} hypothesis use(s) ONLY behind a Prop binder or under ∃/∧ "
              f"(e.g. {sample}), no unconditional inhabitant, no DECLARED-OPEN row, no gated baseline row (report-only)")
    for name, why in g["stale"]:
        print(f"GATED-STALE {name}: {why} (report-only)")
    src = "baseline ABSENT" if bl is None else f"baseline {len(bl)} rows ({os.path.relpath(path, ROOT)})"
    print(f"vacuity gate: GATED (report-only, never in the exit code): {g['only']} bundle(s) used only gated; "
          f"new={len(g['new'])} stale={len(g['stale'])} listed={len(g['listed'])}; {src}")


def cmd_gated_baseline(a) -> int:
    """Born green: the gated arm's baseline is the census's own list at one commit."""
    try:
        _, buns = read_census(a.src)
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity gated-baseline: cannot read the census: {e}")
        return 2
    if not any("usesGated" in b for b in buns):
        print("vacuity gated-baseline: the census has no usesGated column (run the census with the arm)")
        return 2
    g = gated_report(buns, read_registry(REGISTRY), {})
    names = sorted(x[0] for x in g["new"])
    by = {b["bundle"]: b for b in buns}
    lines = ["# O114 gated arm baseline (REPORT-ONLY; row 464, helm ledger 123): bundles asserted by a hypothesis ONLY",
             "# behind a Prop binder or under an exists/and, with no unconditional inhabitant and no DECLARED-OPEN row.",
             "# Born from the census of " + a.commit + "; it shrinks as witnesses land. Written by",
             "# `vacuity_census.py gated-baseline`.",
             "bundle\tusesGated\tsampleGated"]
    for name in names:
        b = by[name]
        lines.append(f"{name}\t{b['usesGated']}\t{b.get('sampleGated', '')}")
    with open(BL_GATED, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"vacuity gated-baseline: wrote {len(names)} rows to {os.path.relpath(BL_GATED, ROOT)} "
          f"({g['only']} bundle(s) used only gated)")
    return 0


def cmd_nested_baseline(a) -> int:
    """Born green: the nested arm's baseline is the census's own list at one commit."""
    try:
        _, buns = read_census(a.src)
    except (OSError, KeyError, ValueError) as e:
        print(f"vacuity nested-baseline: cannot read the census: {e}")
        return 2
    if not any("usesNested" in b for b in buns):
        print("vacuity nested-baseline: the census has no usesNested column (run the census with the arm)")
        return 2
    n = nested_report(buns, read_registry(REGISTRY), {})
    names = sorted({x[0] for x in n["new"]} | {x[0] for x in n["alarms"]})
    by = {b["bundle"]: b for b in buns}
    lines = ["# O114 nested arm baseline (REPORT-ONLY; helm XF 2026-12-03): bundles used as a hypothesis ONLY",
             "# inside a theorem's conclusion with no unconditional inhabitant and no DECLARED-OPEN row, and bundles",
             "# with a nested use refuted at its parameters. Born from the census of " + a.commit + "; it shrinks as",
             "# witnesses land. Written by `vacuity_census.py nested-baseline`.",
             "bundle	usesNested	alarmsNested	sampleNested"]
    for name in names:
        b = by[name]
        lines.append(f"{name}	{b['usesNested']}	{b['alarmsNested']}	{b.get('sampleNested', '')}")
    with open(BL_NESTED, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"vacuity nested-baseline: wrote {len(names)} rows to {os.path.relpath(BL_NESTED, ROOT)} "
          f"({len(n['new'])} uninhabited only-nested, {len(n['alarms'])} with a nested alarm)")
    return 0


def cmd_plants(a) -> int:
    if a.src:
        out = a.src  # a census already run with --plants: judge its PLANTS rows
    else:
        out = os.path.join(tempfile.mkdtemp(prefix="vacuity-plants-"), "plants")
        rc = run_census(out, plants=True, salt=a.with_salt) or run_census(out + "-edited", plants=True, salt=False, edit=PLANT_EDIT)
        if rc != 0:
            return rc
    thms, buns = read_census(out)
    bad = check_plants(thms, buns) + check_edited(buns, read_census(out + "-edited")[1])
    for b in bad:
        print(f"PLANT FAIL {b}")
    print(f"vacuity plants: {'PASS' if not bad else 'FAIL'} ({len(bad)} failures); tables at {out}-*.tsv")
    return 0 if not bad else 1


def cmd_selftest(_a) -> int:
    """Each arm on a synthetic table, then a mutant of each arm: the arm must fire, the mutant must not."""
    T = lambda u, c, uses, h: {"user": u, "name": u, "module": "M", "class": c, "nProp": 1, "nSub": 0, "nStr": 0,
                               "hidden": 0, "uses": uses, "tyHash": h}
    B = lambda n, uses, inh, alarms, bh="7", dh="d7": {"bundle": n, "kind": "DEF", "module": "M", "arity": 1, "uses": uses,
                                             "usesClosed": 0, "inhU": inh, "inhC": 0, "refU": 1 if alarms else 0,
                                             "alarms": alarms, "bodyHash": bh, "deepHash": dh, "sampleUse": "u",
                                             "sampleInh": "i" if inh else "", "sampleRef": "r",
                                             "sampleAlarm": "a" if alarms else ""}
    thms = [T("new_orphan", "H", 0, "1"), T("old_orphan", "H", 0, "2"), T("new_used", "H", 3, "3"),
            T("sub_orphan", "SUB", 0, "4"), T("unread", "FAIL", 0, "5"), T("str_orphan", "STR", 0, "6")]
    buns = [B("Open", 2, 0, 0), B("Inh", 2, 1, 0), B("Decl", 1, 0, 0), B("Old", 1, 0, 0), B("Refd", 1, 0, 1),
            B("GoneDecl", 0, 0, 0), B("Moved", 1, 0, 0, bh="8"), B("Grew", 5, 0, 0),
            dict(B("Pt", 2, 1, 0), inhC=2)]
    reg = {"Decl": "d7", "Refd": "d7", "GoneDecl": "d7"}
    bl = {"Old": {"uses": "1", "bodyHash": "7"}, "Moved": {"uses": "1", "bodyHash": "7"},
          "Grew": {"uses": "2", "bodyHash": "7"}}
    OLD = [("2", "old_orphan")]
    v = evaluate(thms, buns, OLD, reg, bl)
    fails = []
    want = {"red_b": {"new_orphan", "sub_orphan", "str_orphan"}, "red_a1": {"Open", "Moved"}, "red_a2": {"Refd"},
            "unread": {"unread"}, "grown": {"Grew"}, "single": {"Inh"}, "one_point": {"Pt"}}
    got = {"red_b": {r["user"] for r in v["red_b"]}, "red_a1": {b["bundle"] for b in v["red_a1"]},
           "red_a2": {b["bundle"] for b in v["red_a2"]}, "unread": {r["user"] for r in v["unread"]},
           "grown": {n for n, _, _ in v["grown"]}, "single": {s[0] for s in v["single"]},
           "one_point": {s[0] for s in v["one_point"]}}
    for k in want:
        if want[k] != got[k]:
            fails.append(f"{k}: expected {sorted(want[k])}, read {sorted(got[k])}")
    if [n for n, _ in v["stale_reg"]] != ["GoneDecl"]:
        fails.append(f"stale registry: expected ['GoneDecl'], read {v['stale_reg']}")
    # mutants: drop the reference set (old_orphan must turn RED), the registry (Decl must), the baseline
    # (Old must), the body pin (Moved must turn GREEN, so the arm is what made it red)
    m1 = evaluate(thms, buns, [], reg, bl)
    if "old_orphan" not in {r["user"] for r in m1["red_b"]}:
        fails.append("mutant 1 (empty reference): old_orphan stayed green")
    m2 = evaluate(thms, buns, OLD, {}, bl)
    if "Decl" not in {b["bundle"] for b in m2["red_a1"]}:
        fails.append("mutant 2 (empty registry): Decl stayed green")
    m5 = evaluate(thms, buns, OLD, {**reg, "Decl": "7"}, bl)
    if "Decl" not in {b["bundle"] for b in m5["red_a1"]} or "Decl" not in dict(m5["stale_reg"]):
        fails.append("mutant 5 (a row for another body): Decl stayed green")
    m3 = evaluate(thms, buns, OLD, reg, {})
    if "Old" not in {b["bundle"] for b in m3["red_a1"]}:
        fails.append("mutant 3 (empty baseline): Old stayed green")
    m4 = evaluate(thms, buns, OLD, reg, {**bl, "Moved": {"uses": "1", "bodyHash": ""}})
    if "Moved" in {b["bundle"] for b in m4["red_a1"]}:
        fails.append("mutant 4 (body unpinned): Moved stayed red, so the body arm did not make it red")
    # mutants of the SINGLE arm's inputs: Inh with a conditional producer, a second inhabitant, no parameter,
    # no use; each must take it off the list, so each condition is what keeps it there
    for k, val in (("inhC", 1), ("inhU", 2), ("arity", 0), ("uses", 0)):
        mb = [dict(b, **{k: val}) if b["bundle"] == "Inh" else b for b in buns]
        if evaluate(thms, mb, OLD, reg, bl)["single"]:
            fails.append(f"mutant SINGLE ({k} = {val}): Inh stayed on the SINGLE list")
    # and of the ONE-POINT arm's: no conditional producer (it belongs to SINGLE then), a second inhabitant,
    # no parameter, no use; each must take Pt off the list
    for k, val in (("inhC", 0), ("inhU", 2), ("arity", 0), ("uses", 0)):
        mb = [dict(b, **{k: val}) if b["bundle"] == "Pt" else b for b in buns]
        if "Pt" in {s[0] for s in evaluate(thms, mb, OLD, reg, bl)["one_point"]}:
            fails.append(f"mutant ONE-POINT ({k} = {val}): Pt stayed on the ONE-POINT list")
    import contextlib, io
    # coverage: how many of the theorem names that the sources declare a census holds
    with tempfile.TemporaryDirectory() as td:
        os.makedirs(os.path.join(td, "Salt", "A"))
        with open(os.path.join(td, "Salt", "A", "B.lean"), "w", encoding="utf-8") as f:
            f.write("theorem new_orphan : P\n@[simp] private lemma N.old_orphan (h : Q) : P\n  theorem gone: P\ndef new_used := 1\n")
        if coverage([], td) != (0, 3) or coverage(thms, td) != (2, 3):
            fails.append(f"coverage: expected (0, 3) and (2, 3), read {coverage([], td)} and {coverage(thms, td)}")
        # `baseline` over a census that holds too little refuses and leaves both lists as they are: it emptied them, rc 0.
        # Two more declared names make five, so that one name held is under a third and the two of `thms` are not
        with open(os.path.join(td, "Salt", "A", "C.lean"), "w", encoding="utf-8") as f:
            f.write("theorem c1 : P\ntheorem c2 : P\n")
        global BL_THMS, BL_BUNS, UNUSED
        lists = BL_THMS, BL_BUNS, UNUSED
        BL_THMS, BL_BUNS, UNUSED = (os.path.join(td, f"{n}.tsv") for n in "tbu")
        with open(UNUSED, "w", encoding="utf-8") as f:
            f.write("\t".join(UNUSED_COLS) + "\n")
        plant = lambda rows: [dict(r, module="PLANTS") for r in rows]
        kept = [["kept"], ["kept"]]
        written = [["tyHash\tname", "1\tnew_orphan", "2\told_orphan", "6\tstr_orphan", "4\tsub_orphan"],
                   ["bundle\tkind\tuses\tinhC\tbodyHash"]
                   + [f"{n}\tDEF\t{k}\t0\t{h}" for n, k, h in (("Decl", 1, 7), ("Grew", 5, 7), ("Moved", 1, 8),
                                                              ("Old", 1, 7), ("Open", 2, 7), ("Refd", 1, 7))]]
        try:
            for what, rows_t, rows_b, want_b in (
                    ("no rows", [], [], (2, kept)), ("no bundle", thms, [], (2, kept)), ("no theorem", [], buns, (2, kept)),
                    ("one declared name of five", thms[:1], buns, (2, kept)),
                    ("planted bundles only", thms, plant(buns), (2, kept)),
                    ("all its rows, and planted ones", thms + plant([T("p", "H", 0, "9")]), buns + plant([B("P", 1, 0, 0)]), (0, written))):
                for p in (BL_THMS, BL_BUNS):
                    with open(p, "w", encoding="utf-8") as f: f.write("kept\n")
                for part, rows_x in (("theorems", rows_t), ("bundles", rows_b)):
                    cols = list((thms if part == "theorems" else buns)[0])
                    with open(os.path.join(td, f"c-{part}.tsv"), "w", encoding="utf-8") as f:
                        f.write("\n".join(["\t".join(cols)] + ["\t".join(str(r.get(c, "")) for c in cols) for r in rows_x]) + "\n")
                said = io.StringIO()
                try:
                    with contextlib.redirect_stdout(said):
                        rc_b = cmd_baseline(argparse.Namespace(src=os.path.join(td, "c"), commit="x", note=None, root=td))
                except Exception as e:
                    rc_b = type(e).__name__
                got_b = (rc_b, [[ln for ln in open(p, encoding="utf-8").read().splitlines() if not ln.startswith("#")]
                                for p in (BL_THMS, BL_BUNS)])
                if got_b != want_b or rc_b == 2 and "theorem names that Salt" not in said.getvalue():
                    fails.append(f"baseline over a census with {what}: {got_b}, want {want_b}; it said {said.getvalue().strip()!r}")
        finally:
            BL_THMS, BL_BUNS, UNUSED = lists
    # the gate's own exits, on tables written to disk: an empty census is UNMEASURED (rc 2), a census of
    # another tree (under a third of the declared names) is UNMEASURED, and an UNREAD row is RED (rc 1)
    THDR = "name\tuser\tmodule\tclass\tnProp\tnSub\tnStr\thidden\tuses\ttyHash\n"
    BHDR = ("bundle\tkind\tmodule\tarity\tuses\tusesClosed\tinhU\tinhC\trefU\talarms\tbodyHash\t"
            "sampleUse\tsampleInh\tsampleRef\tsampleAlarm\tdeepHash\n")
    UHDR = "theorem\ttyHash\treason\tdate\n"
    RHDR = "bundle\tkind\tdeepHash\tsource\tnondegeneracy\n"
    BROW = "Inh\tDEF\tM\t1\t1\t0\t1\t0\t0\t0\t7\tu\ti\t\t\td7\n"

    def gate_rc(rows: list[str], listed: list[tuple[str, str]], report_only: bool = False, base_rows: list[str] | None = None,
                bundle_rows: str = BROW, registry: str | None = RHDR, missing_head: bool = False,
                out: list | None = None, declares: tuple = ("x1", "x2"), unused: str = "", bl_text: str | None = None,
                bundles: str | None = None, bhdr: str = BHDR, base_ref: str | None = None) -> int:
        with tempfile.TemporaryDirectory() as td:
            pre = os.path.join(td, "t")
            os.makedirs(os.path.join(td, "Salt"))
            with open(os.path.join(td, "Salt", "X.lean"), "w", encoding="utf-8") as f:
                f.write("".join(f"theorem {n} : True\n" for n in declares))
            un = os.path.join(td, "unused.tsv")
            if unused is not None:
                with open(un, "w", encoding="utf-8") as f:
                    f.write(unused or UHDR)
            bb = os.path.join(td, "none.tsv")
            if bundles is not None:
                bb = os.path.join(td, "bb.tsv")
                with open(bb, "w", encoding="utf-8") as f:
                    f.write(bundles)
            if not missing_head:
                with open(pre + "-theorems.tsv", "w", encoding="utf-8") as f:
                    f.write(THDR + "".join(rows))
                with open(pre + "-bundles.tsv", "w", encoding="utf-8") as f:
                    f.write(bhdr + bundle_rows)
            base = None
            if base_rows is not None:
                base = os.path.join(td, "b")
                with open(base + "-theorems.tsv", "w", encoding="utf-8") as f:
                    f.write(THDR + "".join(base_rows))
                with open(base + "-bundles.tsv", "w", encoding="utf-8") as f:
                    f.write(BHDR + BROW)
            bl = os.path.join(td, "bl.tsv")
            with open(bl, "w", encoding="utf-8") as f:
                f.write(bl_text or "tyHash\tname\n" + "".join(f"{h}\t{n}\n" for h, n in listed))
            reg = os.path.join(td, "none.tsv")
            if registry is not None:
                reg = os.path.join(td, "reg.tsv")
                with open(reg, "w", encoding="utf-8") as f:
                    f.write(registry)
            ns = argparse.Namespace(head=pre, base=base, registry=reg, baseline_theorems=bl,
                                    baseline_bundles=bb, report_only=report_only, unused=un, root=td,
                                    base_ref=base_ref, allow_repin=None)
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cmd_gate(ns)
            if out is not None:
                out.append(buf.getvalue())
            return rc
    row = lambda c, h: f"x{h}\tx{h}\tM\t{c}\t1\t0\t0\t0\t1\t{h}\n"
    if gate_rc([], []) != 2:
        fails.append("gate: an empty census was not UNMEASURED (rc 2)")
    if gate_rc([row("H", "1")], [], declares=("x1", "x2", "x3", "x4")) != 2:
        fails.append("gate: a census holding 1 of 4 declared names was not UNMEASURED (rc 2)")
    if gate_rc([row("H", "1")], [], declares=("x1", "x2", "x3")) != 0:
        fails.append("gate: a census holding 1 of 3 declared names was not measured (rc 0)")
    if gate_rc([row("H", "1")], [], declares=()) != 2:
        fails.append("gate: a tree that declares no theorem was not UNMEASURED (rc 2)")
    if gate_rc([row("H", "1"), row("H", "2")], []) != 0:
        fails.append("gate: a full census with nothing new did not read GREEN (rc 0)")
    gout: list = []
    gate_rc([row("H", "1"), row("H", "2")], [], out=gout)
    if "SINGLE Inh (M): its one producer is i; 0 of its 1 uses are at closed arguments\n" not in "".join(gout):
        fails.append("gate: the SINGLE line for Inh (one inhabitant, no conditional producer) was not printed")
    # the closed-use count is read from the bundle row, not fixed: 2 of 3 in this row
    gout = []
    gate_rc([row("H", "1"), row("H", "2")], [], out=gout,
            bundle_rows="Inh\tDEF\tM\t1\t3\t2\t1\t0\t0\t0\t7\tu\ti\t\t\n")
    if "SINGLE Inh (M): its one producer is i; 2 of its 3 uses are at closed arguments\n" not in "".join(gout):
        fails.append("gate: the SINGLE line did not print the row's closed uses (2 of 3)")
    # a ONE-POINT row (inhU 1, inhC 3) prints its line, with its counts read from the row, and no SINGLE line
    gout = []
    if gate_rc([row("H", "1"), row("H", "2")], [], out=gout,
               bundle_rows="Pt\tDEF\tM\t1\t4\t1\t1\t3\t0\t0\t7\tu\tp\t\t\n") != 0:
        fails.append("gate: a ONE-POINT row turned the verdict RED (it is disclosed, never gated)")
    if ("ONE-POINT Pt (M): its one unconditional inhabitant is p, beside 3 conditional producer(s); "
            "1 of its 4 uses are at closed arguments\n") not in "".join(gout) or "SINGLE Pt" in "".join(gout):
        fails.append("gate: the ONE-POINT line for Pt (inhU 1, inhC 3, 1 of 4 closed) was not printed alone")
    if gate_rc([row("H", "1"), row("H", "2"), row("FAIL", "9")], []) != 1:
        fails.append("gate: an UNREAD row did not read RED (rc 1)")
    orphan, used_o = "o\to\tM\tH\t1\t0\t0\t0\t0\t77\n", "o\to\tM\tH\t1\t0\t0\t0\t1\t77\n"
    if gate_rc([row("H", "1"), row("H", "2"), orphan], []) != 1:
        fails.append("gate: a new orphan did not read RED (rc 1)")
    if gate_rc([row("H", "1"), row("H", "2"), orphan], [], report_only=True) != 0:
        fails.append("gate: --report-only did not turn a RED into rc 0")
    if gate_rc([], [], report_only=True) != 2:
        fails.append("gate: --report-only turned UNMEASURED into a pass (must stay rc 2)")
    if gate_rc([row("H", "1"), row("H", "2"), orphan], [], base_rows=[orphan]) != 0:
        fails.append("gate: a statement without a use in the --base census still read RED (the base is not read)")
    if gate_rc([row("H", "1"), row("H", "2"), orphan], [], base_rows=[used_o]) != 1:
        fails.append("gate: a theorem that had a use in the --base census lost it and did not read RED (rc 1)")
    # one theorem without a use at the base stands for one at the head: its twin's last use is not covered by it, listed or not
    otwin, utwin = orphan.replace("o\to", "o2\to2"), used_o.replace("o\to", "o2\to2")
    for what, listed_, base_, rc_ in (("the twin of a listed theorem", [("77", "o")], [orphan, utwin], 1), ("the twin of a theorem", [], [orphan, utwin], 1),
                                      ("neither of two", [], [orphan, otwin], 0), ("neither of two, one listed", [("77", "o")], [orphan, otwin], 0)):
        if gate_rc([row("H", "1"), row("H", "2"), orphan, otwin], listed_, base_rows=base_) != rc_:
            fails.append(f"gate: --base: {what} lost its last use: the exit was not {rc_}")
    # the base's row for a listed theorem is not a second row: with that theorem gone, one of two that lose their use is red
    third, uthird = orphan.replace("o\to", "o3\to3"), used_o.replace("o\to", "o3\to3")
    if gate_rc([row("H", "1"), row("H", "2"), otwin, third], [("77", "o")], base_rows=[orphan, utwin, uthird]) != 1:
        fails.append("gate: --base: a listed theorem that is gone exempted two others")
    if gate_rc([row("H", "1"), row("H", "2")], [], base_rows=[orphan]) != 0:
        fails.append("gate: --base: a theorem of the base that is gone read RED")
    if gate_rc([], [], missing_head=True) != 2:
        fails.append("gate: an unreadable head did not exit rc 2")
    if gate_rc([row("H", "1"), row("H", "2")], [], bundle_rows="") != 2:
        fails.append("gate: a head with no bundle rows was not refused (rc 2)")
    # the two lists that exempt a theorem without a use, and the rows that exempt nothing (RED L): (what, the census rows beside
    # x1 and x2, the list, DECLARED-UNUSED's rows, the exit, the lines that must be printed, one that must not be)
    twin, used_twin = orphan.replace("o\to", "o2\to2"), used_o.replace("o\to", "o2\to2")
    priv = orphan.replace("o\to", "_private.M.0.o\to")
    no_row = "RED B  o (M)"
    for what, rows_, listed_, un_, rc_, must, never in (
        ("a listed theorem without a use", [orphan], [("77", "o")], "", 0, [], "RED "),
        ("a listed theorem that has a use", [used_o], [("77", "o")], "", 1, ["RED L  baseline theorem o: it has a use"], "RED B"),
        ("a row whose statement no theorem has", [], [("77", "o")], "", 1, ["RED L  baseline theorem o: no theorem has"], "RED B"),
        ("a rename: the row's theorem is gone", [orphan], [("77", "gone")], "", 0, [], "RED "),
        ("a copy beside a listed theorem with a use", [used_twin, orphan], [("77", "o2")], "", 1,
         [no_row, "RED L  baseline theorem o2"], "RED B  o2"),
        ("two theorems and one row", [orphan, twin], [("77", "o")], "", 1, ["RED B  o2 (M)"], "RED L"),
        ("two theorems and two rows, one of them a rename", [orphan, twin], [("77", "gone"), ("77", "o")], "", 0, [], "RED "),
        ("a theorem and two rows for it", [orphan], [("77", "o"), ("77", "o")], "", 1, ["RED L  baseline theorem o:"], "RED B"),
        ("a listed name with another statement", [orphan], [("78", "o")], "", 1, [no_row, "RED L  baseline theorem o: no"], "RED A"),
        ("a declared theorem without a use", [orphan], [], "o\t77\twhy\td\n", 0, [], "RED "),
        ("a declared theorem that has a use", [used_o], [], "o\t77\twhy\td\n", 1, ["RED L  DECLARED-UNUSED o: it has a use"], "RED B"),
        ("a declared theorem that is not there", [], [], "o\t77\twhy\td\n", 1, ["RED L  DECLARED-UNUSED o:"], "RED B"),
        ("a declared theorem with another statement", [orphan], [], "o\t78\twhy\td\n", 1,
         [no_row, "RED L  DECLARED-UNUSED o: its statement has changed (listed 78, now 77)"], "RED A"),
        ("a theorem on both lists", [orphan], [("77", "o")], "o\t77\twhy\td\n", 1, ["RED L  baseline theorem o:"], "RED B"),
        ("a private theorem declared by its short name", [priv], [], "o\t77\twhy\td\n", 1, [no_row, "RED L  DECLARED-UNUSED o:"], "RED A"),
        ("a private theorem declared by its full name", [priv], [], "_private.M.0.o\t77\twhy\td\n", 0, [], "RED "),
    ):
        gout = []
        rc = gate_rc([row("H", "1"), row("H", "2"), *rows_], listed_, unused=UHDR + un_, out=gout)
        text = "".join(gout).split("LIMITS (printed")[0]
        if rc != rc_ or not all(m in text for m in must) or never in text:
            fails.append(f"lists: {what}: rc {rc}, expected {rc_} with {must} and without {never!r}")
    full = [row("H", "1"), row("H", "2")]
    for what, kw in (("a DECLARED-UNUSED row with no reason", {"unused": UHDR + "o\t77\t \td\n"}),
                     ("a second DECLARED-UNUSED row for one theorem", {"unused": UHDR + "o\t77\ta\td\no\t77\tb\td\n"}),
                     ("a DECLARED-UNUSED row with no statement hash", {"unused": UHDR + "o\ta\td\n"}),
                     ("another DECLARED-UNUSED header", {"unused": "theorem\treason\tdate\no\ta\td\n"}),
                     ("no DECLARED-UNUSED file", {"unused": None}),
                     ("a DECLARED-OPEN row with no source", {"registry": RHDR + "X\tOPEN\t7\t \tn\n"}),
                     ("a DECLARED-OPEN row with a mark for its source", {"registry": RHDR + "X\tOPEN\t7\t-\tn\n"}),
                     ("a DECLARED-UNUSED row with a mark for its reason", {"unused": UHDR + "o\t77\t?\td\n"}),
                     ("a second DECLARED-OPEN row for one bundle", {"registry": RHDR + "X\tOPEN\td7\ts\tn\nX\tOPEN\td8\ts\tn\n"}),
                     ("a DECLARED-OPEN list without the body hash", {"registry": "bundle\tkind\tsource\tnondegeneracy\nX\tOPEN\ts\tn\n"}),
                     ("no DECLARED-OPEN file", {"registry": None}),
                     ("a census without the body hash", {"bhdr": BHDR.replace("bodyHash", "hash")}),
                     ("a census without the deep hash", {"bhdr": BHDR.replace("deepHash", "hash")}),
                     ("another header of the theorem list", {"bl_text": "hash\tname\n77\to\n"}),
                     ("a theorem list with no header", {"bl_text": "# nothing\n"}),
                     ("a theorem list row with no name", {"bl_text": "tyHash\tname\n77\t\n"})):
        if gate_rc([*full, orphan], [], report_only=True, **kw) != 2:
            fails.append(f"lists: {what} was not UNMEASURED (rc 2)")
    # DECLARED-OPEN (bundles with no inhabitant): what, the row's hash, a baseline list, the exit, the lines that must be printed, one that must not be
    un_inh, blist = BROW.replace("\t1\t0\t0\t0\t7", "\t0\t0\t0\t0\t7"), "bundle\tkind\tuses\tinhC\tbodyHash\nInh\tDEF\t1\t0\t7\n"
    changed = "RED L  DECLARED-OPEN Inh: its body, or a definition that it names, has changed (listed d8, now d7)"
    for what, h, brow, bl_, rc_, must, never in (
        ("a declared bundle", "d7", un_inh, None, 0, [], "RED "),
        ("a declared bundle with another body", "d8", un_inh, None, 1, ["RED A1 Inh (DEF, M)", "(deepHash d7)", changed], "RED B"),
        ("a declared bundle listed with its body hash", "7", un_inh, None, 1, ["RED A1 Inh (DEF, M)"], "RED B"),
        ("the same, on the baseline list too", "d8", un_inh, blist, 1, [changed], "RED A"),
        ("a bundle on both lists", "d7", un_inh, blist, 1, ["RED L  baseline bundle Inh: it has a row in DECLARED-OPEN.tsv"], "RED A"),
        ("a declared bundle with an inhabitant", "d7", BROW, None, 1, ["RED L  DECLARED-OPEN Inh: now inhabited (i)"], "RED A"),
    ):
        gout = []
        rc = gate_rc(full, [], registry=RHDR + f"Inh\tOPEN\t{h}\ts\tn\n", bundle_rows=brow, bundles=bl_, out=gout)
        text = "".join(gout).split("LIMITS (printed")[0]
        if rc != rc_ or not all(m in text for m in must) or never in text:
            fails.append(f"lists: {what}: rc {rc}, expected {rc_} with {must} and without {never!r}")
    for twice in ("bundle\tbundle", "bundle\t\"bundle\""):  # quoted, the second is another name to the ratchet and the same to a csv reader
        if gate_rc([row("H", "1"), row("H", "2")], [], bundle_rows=BROW.replace("\t1\t0\t0\t0\t7", "\t0\t0\t0\t0\t7"), report_only=False,
                   bundles=twice + "\tkind\tuses\tinhC\tbodyHash\nOld\tInh\tDEF\t1\t0\t7\n") == 0:
            fails.append(f"lists: a bundle list headed {twice!r} exempted the name in its second column (the ratchet reads the first)")
    if gate_rc(full, [], bundles="bundle\tkind\tuses\tinhC\tbodyHash\nInh\tDEF\t1\t0\t7\n") != 1:
        fails.append("lists: a baseline row of an inhabited bundle did not read RED (rc 1)")
    # prune deletes the rows that exempt nothing and only those; on a foreign census it writes nothing
    PL = "# a comment\ntyHash\tname\n1\tx1\n77\to\n77\to\n78\tgone\n"
    for declares, rc_, want_l in ((("x1",), 0, "# a comment\ntyHash\tname\n77\to\n"), (("a", "b", "c", "d"), 2, PL)):
        with tempfile.TemporaryDirectory() as td:
            os.makedirs(os.path.join(td, "Salt"))
            for name, text in (("Salt/X.lean", "".join(f"theorem {n} : True\n" for n in declares)), ("l.tsv", PL), ("u.tsv", UHDR),
                               ("t-theorems.tsv", THDR + row("H", "1") + orphan), ("t-bundles.tsv", BHDR + BROW)):
                with open(os.path.join(td, name), "w", encoding="utf-8") as f:
                    f.write(text)
            with contextlib.redirect_stdout(io.StringIO()):
                rc = cmd_prune(argparse.Namespace(src=os.path.join(td, "t"), baseline_theorems=os.path.join(td, "l.tsv"),
                                                  unused=os.path.join(td, "u.tsv"), root=td))
            with open(os.path.join(td, "l.tsv"), encoding="utf-8") as f:
                left = f.read()
            if (rc, left) != (rc_, want_l):
                fails.append(f"prune: rc {rc} (expected {rc_}), and the list read {left!r}")
    # the ratchet reads the file the gate reads: a key added to a copy of the theorem list is RED
    rel = os.path.relpath(BL_THMS, ROOT)
    have_head = subprocess.run(["git", "-C", ROOT, "cat-file", "-e", f"HEAD:{rel}"], capture_output=True).returncode == 0
    nratchet = 0
    if have_head and os.path.exists(BL_THMS):
        with tempfile.TemporaryDirectory() as td:
            cp = os.path.join(td, "theorems.tsv")
            with open(BL_THMS, encoding="utf-8") as f:
                body = f.read()
            with open(cp, "w", encoding="utf-8") as f:
                f.write(body + "selftest-key\tselftest_planted\n")
            got_r = ratchet("HEAD", (cp, BL_BUNS))
            if not any("selftest-key" in ln for ln in got_r):
                fails.append(f"ratchet: a key added to the file the gate reads stayed green ({got_r})")
            with open(cp, "w", encoding="utf-8") as f:
                f.write(body)
            if ratchet("HEAD", (cp, BL_BUNS)):
                fails.append("ratchet: an unchanged copy read red")
            again = next(ln for ln in body.splitlines()[::-1] if ln.strip())
            with open(cp, "w", encoding="utf-8") as f:
                f.write(body.rstrip("\n") + "\n" + again + "\n")
            if not any(again in ln for ln in ratchet("HEAD", (cp, BL_BUNS))):
                fails.append("ratchet: a second row with a listed statement stayed green")
            first = next(ln for ln in body.splitlines() if ln[:1].isdigit())
            with open(cp, "w", encoding="utf-8") as f:
                f.write(body.replace(first + "\n", first.split("\t")[0] + "\tselftest_other_name\n", 1))
            if not any("selftest_other_name" in ln for ln in ratchet("HEAD", (cp, BL_BUNS))):
                fails.append("ratchet: a row whose name was edited, to exempt another theorem of its statement, stayed green")
            nratchet = 4
    # a run with --base-ref prints the new rows of both lists of declarations
    if have_head:
        gout = []
        gate_rc(full, [], registry=RHDR + "Inh\tOPEN\td7\ts\tn\n", unused=UHDR + "o\t77\twhy\td\n", base_ref="HEAD", out=gout)
        for default in (UNUSED, REGISTRY):
            if f"DECLARED  {os.path.relpath(default, ROOT)}" not in "".join(gout):
                fails.append(f"declared: the gate did not print a new row of {os.path.relpath(default, ROOT)}")
    # a row that a list of declarations gains, or whose hash or words change, is printed for a reader; an unchanged list prints none
    for default, cols, planted in ((UNUSED, UNUSED_COLS, "selftest_planted\t1\twhy\td"), (REGISTRY, OPEN_COLS, "selftest_planted\tOPEN\t1\ts\tn")):
        lrel = os.path.relpath(default, ROOT)
        in_head = subprocess.run(["git", "-C", ROOT, "show", f"HEAD:{lrel}"], capture_output=True, text=True)
        if not have_head or not os.path.exists(default):
            continue
        with open(default, encoding="utf-8") as f:
            body = f.read()
        last = body.rstrip("\n").split("\n")[-1].split("\t")
        edited = "\t".join(last[:cols.index("deepHash" if "deepHash" in cols else "tyHash")] + ["12345"] + last[-2:])
        with tempfile.TemporaryDirectory() as td:
            cp = os.path.join(td, "list.tsv")
            def since(text: str) -> list[str]:
                with open(cp, "w", encoding="utf-8") as f:
                    f.write(text)
                return declared_since("HEAD", cp, default, cols)
            for what, text, want_s in (("added", body + planted + "\n", planted), ("with another hash", body.replace("\t".join(last), edited), edited)):
                if not any(want_s in ln or "each needs a reader" in ln for ln in since(text)):
                    fails.append(f"declared: {lrel}: a row {what} was not printed")
            if in_head.returncode == 0:
                try:
                    if since(in_head.stdout):
                        fails.append(f"declared: {lrel}: an unchanged list printed a row")
                except ValueError:
                    pass  # the committed list has another header: this change gives it a new one
    brel = os.path.relpath(BL_BUNS, ROOT)
    have_bhead = subprocess.run(["git", "-C", ROOT, "cat-file", "-e", f"HEAD:{brel}"], capture_output=True).returncode == 0
    if have_head and have_bhead and os.path.exists(BL_BUNS):
        with open(BL_BUNS, encoding="utf-8") as f:
            blines = f.read().splitlines(keepends=True)
        hdr_i = next(i for i, ln in enumerate(blines) if ln.strip() and not ln.startswith("#"))
        cols = blines[hdr_i].rstrip("\n").split("\t")
        hi = cols.index("bodyHash") if "bodyHash" in cols else -1
        first = blines[hdr_i + 1].rstrip("\n").split("\t")
        def bundle_copy(edit) -> list[str]:
            with tempfile.TemporaryDirectory() as td:
                cp = os.path.join(td, "bundles.tsv")
                with open(cp, "w", encoding="utf-8") as f:
                    f.write(edit("".join(blines)))
                with contextlib.redirect_stdout(io.StringIO()):
                    return ratchet("HEAD", (BL_THMS, cp))
        if not any("selftest-bundle" in ln for ln in bundle_copy(lambda t: t + "selftest-bundle\tDEF\t1\t0\t1\n")):
            fails.append("ratchet: a key added to the bundle list stayed green")
        if hi >= 0 and first[hi]:
            old_row = "\t".join(first)
            for new_h, what in (("12345", "re-pinned"), ("", "blanked")):
                new_row = "\t".join(first[:hi] + [new_h] + first[hi + 1:])
                got_p = bundle_copy(lambda t: t.replace(old_row, new_row, 1))
                if not any("re-pinned" in ln for ln in got_p):
                    fails.append(f"ratchet: a {what} body hash on {first[0]} stayed green ({got_p})")
            with tempfile.TemporaryDirectory() as td:
                cp = os.path.join(td, "bundles.tsv")
                with open(cp, "w", encoding="utf-8") as f:
                    f.write("".join(blines).replace(old_row, "\t".join(first[:hi] + ["12345"] + first[hi + 1:]), 1))
                with contextlib.redirect_stdout(io.StringIO()):
                    if ratchet("HEAD", (BL_THMS, cp), allow_repin="selftest"):
                        fails.append("ratchet: --allow-repin did not let a re-pin through")
            # --allow-repin lifts a re-pin, never an ADDED key (round 4, U3)
            with tempfile.TemporaryDirectory() as td:
                cp = os.path.join(td, "bundles.tsv")
                with open(cp, "w", encoding="utf-8") as f:
                    f.write("".join(blines).replace(old_row, "\t".join(first[:hi] + ["12345"] + first[hi + 1:]), 1)
                            + "selftest-bundle\tDEF\t1\t0\t1\n")
                with contextlib.redirect_stdout(io.StringIO()):
                    got_k = ratchet("HEAD", (BL_THMS, cp), allow_repin="selftest")
                if not any("selftest-bundle" in ln for ln in got_k):
                    fails.append(f"ratchet: --allow-repin let an added key through ({got_k})")
            nratchet += 5
        else:
            print("vacuity selftest: SKIP the re-pin arms (the committed bundle list's first row has no body hash)")
        if hi >= 0:
            # the pin's COLUMN (round 4, U1): dropped (header and cells) or renamed, it is RED, and
            # --allow-repin does not lift it
            def drop_col(t: str) -> str:
                out = []
                for ln in t.splitlines(keepends=True):
                    if ln.strip() and not ln.startswith("#"):
                        c = ln.rstrip("\n").split("\t")
                        ln = "\t".join(c[:hi] + c[hi + 1:]) + "\n"
                    out.append(ln)
                return "".join(out)
            hdr_old = blines[hdr_i]
            hdr_new = hdr_old.replace("bodyHash", "bodyhash", 1)
            for edit, what, allow in ((drop_col, "dropped", None), (lambda t: t.replace(hdr_old, hdr_new, 1), "renamed", None),
                                      (drop_col, "dropped under --allow-repin", "selftest")):
                with tempfile.TemporaryDirectory() as td:
                    cp = os.path.join(td, "bundles.tsv")
                    with open(cp, "w", encoding="utf-8") as f:
                        f.write(edit("".join(blines)))
                    with contextlib.redirect_stdout(io.StringIO()):
                        got_c = ratchet("HEAD", (BL_THMS, cp), allow_repin=allow)
                if not any("bodyHash column is gone" in ln for ln in got_c):
                    fails.append(f"ratchet: the bodyHash column {what} stayed green ({got_c[:2]})")
            nratchet += 3
        else:
            print("vacuity selftest: SKIP the column arms (the committed bundle list has no bodyHash column)")
    else:
        print("vacuity selftest: SKIP the ratchet arms (the theorem list is not committed at HEAD here)")
    # the nested arm (report-only): an only-nested bundle with no inhabitant is NEW; a baseline row, a registry row
    # or an inhabitant silences it; a nested alarm is listed; a baseline row whose bundle became a binder is STALE.
    # Each mutant must flip its own arm.
    NB = lambda n, uses, inh, un, an: dict(B(n, uses, inh, 0), usesNested=un, alarmsNested=an, sampleNested="s")
    nbuns = [NB("NestOnly", 0, 0, 2, 0), NB("NestInh", 0, 1, 1, 0), NB("NestReg", 0, 0, 1, 0),
             NB("NestBl", 0, 0, 3, 0), NB("NestAlarm", 0, 0, 2, 2), NB("NestNowBinder", 1, 0, 1, 0),
             NB("Plain", 2, 0, 0, 0)]
    nv = nested_report(nbuns, {"NestReg": "d7"}, {"NestBl": {}, "NestNowBinder": {}})
    nwant = {"new": {"NestOnly", "NestAlarm"}, "alarms": {"NestAlarm"}, "stale": {"NestNowBinder"}}
    ngot = {"new": {x[0] for x in nv["new"]}, "alarms": {x[0] for x in nv["alarms"]},
            "stale": {x[0] for x in nv["stale"]}}
    for k in nwant:
        if nwant[k] != ngot[k]:
            fails.append(f"nested {k}: expected {sorted(nwant[k])}, read {sorted(ngot[k])}")
    if nv["only"] != 5:
        fails.append(f"nested only: expected 5, read {nv['only']}")
    for nreg, what in (({}, "empty registry"), ({"NestReg": "7"}, "a row for another body")):
        nm1 = nested_report(nbuns, nreg, {"NestBl": {}, "NestNowBinder": {}})
        if "NestReg" not in {x[0] for x in nm1["new"]}:
            fails.append(f"nested mutant 1 ({what}): NestReg stayed silent")
    nm2 = nested_report(nbuns, {"NestReg": "d7"}, {})
    if "NestBl" not in {x[0] for x in nm2["new"]}:
        fails.append("nested mutant 2 (empty baseline): NestBl stayed silent")
    nm3 = nested_report([dict(b, usesNested=0, alarmsNested=0) for b in nbuns], {"NestReg": "d7"}, {"NestBl": {}})
    if nm3["new"] or nm3["alarms"]:
        fails.append(f"nested mutant 3 (no nested column values): still reported {nm3['new']} {nm3['alarms']}")
    # the gated arm (report-only): a bundle used ONLY gated with no inhabitant is NEW; a registry row, a baseline row
    # or an inhabitant silences it; a direct or nested use takes it off the arm; a baseline row whose bundle is now
    # read directly is STALE. Each mutant must flip its own arm.
    GB = lambda n, uses, inh, un, ug: dict(B(n, uses, inh, 0), usesNested=un, alarmsNested=0, sampleNested="s",
                                           usesGated=ug, sampleGated="g")
    gbuns = [GB("GateOnly", 0, 0, 0, 2), GB("GateInh", 0, 1, 0, 1), GB("GateReg", 0, 0, 0, 1),
             GB("GateBl", 0, 0, 0, 3), GB("GateAlsoDirect", 1, 0, 0, 1), GB("GateAlsoNested", 0, 0, 1, 1),
             GB("GateNowDirect", 1, 0, 0, 2), GB("Plain", 2, 0, 0, 0)]
    gv = gated_report(gbuns, {"GateReg": "d7"}, {"GateBl": {}, "GateNowDirect": {}})
    gwant = {"new": {"GateOnly"}, "listed": {"GateBl"}, "stale": {"GateNowDirect"}}
    ggot = {"new": {x[0] for x in gv["new"]}, "listed": set(gv["listed"]), "stale": {x[0] for x in gv["stale"]}}
    for k in gwant:
        if gwant[k] != ggot[k]:
            fails.append(f"gated {k}: expected {sorted(gwant[k])}, read {sorted(ggot[k])}")
    if gv["only"] != 4:
        fails.append(f"gated only: expected 4, read {gv['only']}")
    for greg, what in (({}, "empty registry"), ({"GateReg": "7"}, "a row for another body")):
        gm1 = gated_report(gbuns, greg, {"GateBl": {}, "GateNowDirect": {}})
        if "GateReg" not in {x[0] for x in gm1["new"]}:
            fails.append(f"gated mutant 1 ({what}): GateReg stayed silent")
    gm2 = gated_report(gbuns, {"GateReg": "d7"}, {})
    if "GateBl" not in {x[0] for x in gm2["new"]}:
        fails.append("gated mutant 2 (empty baseline): GateBl stayed silent")
    gm3 = gated_report([dict(b, usesGated=0) for b in gbuns], {"GateReg": "d7"}, {"GateBl": {}})
    if gm3["new"] or gm3["only"]:
        fails.append(f"gated mutant 3 (no gated column values): still reported {gm3['new']}")
    # the arm's ABSENCE: a census older than the arm (no nested columns) must read UNMEASURED, never a count;
    # read_census must leave the column absent for that line to be reachable
    with tempfile.TemporaryDirectory() as td:
        pre = os.path.join(td, "old")
        with open(pre + "-theorems.tsv", "w", encoding="utf-8") as f:
            f.write("name\tuser\tmodule\tclass\tnProp\tnSub\tnStr\thidden\tuses\ttyHash\n")
        with open(pre + "-bundles.tsv", "w", encoding="utf-8") as f:
            f.write("bundle\tkind\tmodule\tarity\tuses\tusesClosed\tinhU\tinhC\trefU\talarms\tbodyHash"
                    "\tsampleUse\tsampleInh\tsampleRef\tsampleAlarm\tdeepHash\n"
                    "Old\tDEF\tM\t1\t1\t0\t0\t0\t0\t0\t7\tu\t[anonymous]\t[anonymous]\t[anonymous]\td7\n")
        _, obuns = read_census(pre)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            print_nested(obuns, {}, os.path.join(td, "absent.tsv"))
        if "UNMEASURED" not in out.getvalue():
            fails.append(f"nested absent column: a census older than the arm read "
                         f"{out.getvalue().strip()[:70]!r}, not UNMEASURED")
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            print_gated(obuns, {}, os.path.join(td, "absent.tsv"))
        if "UNMEASURED" not in out.getvalue():
            fails.append(f"gated absent column: a census older than the arm read "
                         f"{out.getvalue().strip()[:70]!r}, not UNMEASURED")
    for f in fails:
        print(f"SELFTEST FAIL {f}")
    print(f"vacuity selftest: {'PASS' if not fails else 'FAIL'} (gated arm: 3 arms + 4 mutants + the absent column; nested arm: 3 arms + 4 mutants + the absent column; 7 arms, 9 mutants, coverage, 19 gate exits, 40 arms of the lists, 2 of prune, 6 of baseline, the SINGLE line and its closed uses, the ONE-POINT line and 4 mutants, "
          f"{nratchet} ratchet arms)")
    return 0 if not fails else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sp = ap.add_subparsers(dest="cmd", required=True)
    c = sp.add_parser("census")
    c.add_argument("--out", required=True)
    c.add_argument("--plants", action="store_true")
    c.add_argument("--no-salt", action="store_true")
    c.add_argument("--root", default=ROOT, help="the salt tree whose BUILT environment is read (default: this one)")
    c.set_defaults(fn=cmd_census)
    g = sp.add_parser("gate")
    g.add_argument("--head", required=True)
    g.add_argument("--base")
    g.add_argument("--registry", default=REGISTRY)
    g.add_argument("--baseline-theorems", default=BL_THMS)
    g.add_argument("--unused", default=UNUSED)
    g.add_argument("--root", default=ROOT, help="the salt tree whose sources name the corpus (default: this one)")
    g.add_argument("--baseline-bundles", default=BL_BUNS)
    g.add_argument("--baseline-nested", default=BL_NESTED)
    g.add_argument("--baseline-gated", default=BL_GATED)
    g.add_argument("--report-only", action="store_true")
    g.add_argument("--base-ref")
    g.add_argument("--allow-repin", metavar="REASON",
                   help="a toolchain regeneration: re-pinned bundle hashes print as REPIN, not RED")
    g.set_defaults(fn=cmd_gate)
    pr = sp.add_parser("prune", help="delete the theorem list's rows that exempt nothing in a census")
    pr.add_argument("--from", dest="src", required=True)
    pr.add_argument("--baseline-theorems", default=BL_THMS)
    pr.add_argument("--unused", default=UNUSED)
    pr.add_argument("--root", default=ROOT)
    pr.set_defaults(fn=cmd_prune)
    f = sp.add_parser("baseline")
    f.add_argument("--from", dest="src", required=True)
    f.add_argument("--commit", required=True)
    f.add_argument("--note", action="append", help="a header line (repeatable): what the commit is, relative to main")
    f.add_argument("--root", default=ROOT)
    f.set_defaults(fn=cmd_baseline)
    nb = sp.add_parser("nested-baseline",
                       help="write the nested arm's baseline from a census (every bundle used only nested, "
                            "uninhabited and unregistered, and every nested alarm)")
    nb.add_argument("--from", dest="src", required=True)
    nb.add_argument("--commit", required=True)
    nb.set_defaults(fn=cmd_nested_baseline)
    gb = sp.add_parser("gated-baseline",
                       help="write the gated arm's baseline from a census (every bundle asserted only behind a Prop "
                            "binder or under exists/and, uninhabited and unregistered)")
    gb.add_argument("--from", dest="src", required=True)
    gb.add_argument("--commit", required=True)
    gb.set_defaults(fn=cmd_gated_baseline)
    p = sp.add_parser("plants")
    p.add_argument("--with-salt", action="store_true")
    p.add_argument("--from", dest="src", help="judge the tables of an earlier run (PREFIX and PREFIX-edited)")
    p.set_defaults(fn=cmd_plants)
    s = sp.add_parser("selftest")
    s.set_defaults(fn=cmd_selftest)
    a = ap.parse_args()
    return a.fn(a)


if __name__ == "__main__":
    sys.exit(main())
