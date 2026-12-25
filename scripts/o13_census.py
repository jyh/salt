#!/usr/bin/env python3
"""THE O13 REACH CENSUS, AS A COMMITTED INSTRUMENT (objective O13, STATUS row 44).

The rung-4 census (docs/exploration/o13-rung4-census-2026-10-24.md) ran from an uncommitted Lean
scratch with its roots typed by hand and one twin test, a NAME heuristic: a constant whose name
extends the root's with `standoff` or `sevenEighths`. Addendum 4 found three twins that heuristic
misses (`siegelWalfisz_holds` -> `siegelWalfisz_of_standoff` and two more), and at main 91c92dc0 it
also over-matches: a prefix collision credits superseded `logChowla2_ineffective` with
`logChowla2_ineffective_v7_of_standoff`, a twin of another statement. This script makes the census
reproducible, reads the twins RESULTS already records, and narrows the name test to the exact
suffixes `<root>_of_standoff` / `<root>_of_sevenEighths`:

  gen    read docs/RESULTS.md and write a Lean scratch: every table row's Lean name is a root, its
         File:line column gives the import, and RESULTS §10's "the conclusion of `X`" pairs each
         §10 row with the root `X` it twins. Extra roots (a paper's citations) come from --names.
  parse  read the saltbuild log of that scratch and print the classes and totals. Exit 0 only if
         every REACHES row is by design or is owed by name and not past its date (OWED_BY_NAME);
         exit 1 on an owed row; exit 2 if the log is not a clean
         run of THIS scratch (no `saltbuild EXIT=0` / `o13-ci EXIT=0`, a tagged error, a control that did not print,
         a count that does not match the manifest) or OWED_BY_NAME has a defect; exit 2 also, with the reason
         on stderr, for a call it cannot read (an argument it does not know, a --today that is no day, a log
         or a manifest that cannot be read): a refused call never leaves with 1, an owed row's code.

The build between them is `../saltbuild.sh <scratch>` (never bare lake, never piped). A scratch run cannot
build its dependencies, so build the scratch's imports first, through the build arm in the same tree
(`../saltbuild.sh <every module the scratch imports>`):
  python3 scripts/o13_census.py gen [--names FILE --import MOD ...] [--out Scratch.lean]
  ../saltbuild.sh Scratch.lean > census.log 2>&1
  python3 scripts/o13_census.py parse census.log [--manifest Scratch.lean.json] [--today YYYY-MM-DD]
  python3 scripts/o13_census.py texnames papers/witness/main.tex > names.txt   (read it, then --names)
  python3 scripts/o13_census.py --self-test
In CI (.github/workflows/reach_census.yml) the scratch runs under `lake env lean` and the step appends
its own exit line, `o13-ci EXIT=<rc>`, which parse reads exactly as it reads the wrapper's. The
red-first plant is `gen --drop-by-design NAME`: that BY_DESIGN row is left out of the scratch, so the
run must read it REACHES-OWED (rc 1); parse prints the plant above the verdict so a planted red is
never read as a real one.

Classes, per root (the walk is `Salt.SW.StandoffCert.closureOf`, the relation behind
`#assert_not_reaches`; the targets are its three Siegel names):
  FREE                the closure contains none of the three targets
  TWIN-EXISTS         it reaches one, and a twin's closure contains none of them and no sorryAx;
                      the twin's source is printed: (§10) from the RESULTS map, (name) from the heuristic
  REACHES-BY-DESIGN   it reaches one, no twin, and the row is [SUPERSEDED] or in BY_DESIGN below
  REACHES-OWED        it reaches one, no twin, and nothing above explains it
  OWED-BY-NAME        (parse only) a REACHES-OWED row that OWED_BY_NAME below lists, read on or before
                      its date: printed with its date and its owner, and not counted as owed
  MISSING             the root (or a §10 twin) is not in the environment the scratch built

LIMITS, printed with every verdict:
  - The roots are RESULTS's table rows (and --names); a result with no row is not walked. An
    undotted name resolves only to constants declared in a Salt/SaltC1/Keller module, so a bare
    binder or an undotted core axiom (`propext`) named in prose reads UNRESOLVED rather than walking
    a foreign constant; a dotted one (`Classical.choice`, `Quot.sound`) resolves and is walked.
  - "Reaches" is constant reference over types and values, the relation `#print axioms` uses. FREE
    means free of the three names only, not of any other hypothesis, and says nothing on effectivity.
  - `L1_lower_siegel` is effective; a REACHES row is not by itself a claim of ineffectivity.
  - A FREE root whose closure holds `sorryAx` is reported (SORRY) and read as owed.
  - A §10 twin is matched by its row's words; a row that names its source differently is missed and
    the root reads REACHES. A (name) twin is matched by the exact suffix only, and its STATEMENT is
    not compared with the root's (the §10 rows' `#assert_conclusion_is` certificates do that for
    §10 twins); every claimed twin's closure is walked.
  - OWED-BY-NAME is read by `parse` and by a date, so one log can read rc 0 today and rc 1 after a
    listed row's date; the day used is printed. The walk is not told of the list (it prints
    REACHES-OWED for a listed row as for any other), and a listed row's twin is still owed.
"""
from __future__ import annotations

import contextlib
import datetime
import io
import json
import os
import re
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RESULTS = os.path.join(ROOT, "docs", "RESULTS.md")

# REACHES rows left by design, with the record that leaves them (census addenda 4 and 6).
BY_DESIGN = {
    "Salt.SW.dh_repulsion_ordered":
        "Deuring-Heilbronn: a standoff form assumes away its subject (census addendum 6)",
    "Salt.HB.dh_repulsion_tall_at":
        "Deuring-Heilbronn: a standoff form assumes away its subject (census addendum 6)",
    "Salt.SW.dh_repulsion_tall":
        "Deuring-Heilbronn, the flagship paper's Theorem rep: as dh_repulsion_tall_at (addenda 6, 7, 10)",
    "Salt.HB.heathBrownDichotomy_of_N7":
        "the crown dichotomy, satisfied through its Siegel arm (O76; census addendum 4)",
}

# REACHES rows with no twin YET, owed BY NAME: a debt with a date, not a design. An entry is
#   full Lean name: (the last day, UTC, on which the row is not counted as owed; who owes the twin; why)
# `parse` reads a listed row's REACHES-OWED line as OWED-BY-NAME through that day and prints it; from
# the next day the row is counted as owed again, so an entry is re-dated by an edit here or it turns
# the census red. The list gives nothing else: a listed row whose closure holds sorryAx, a MISSING
# row, a TWIN-REACHES, and every name that is not listed read as they did. A listed name that this
# walk does not read REACHES-OWED (its twin landed, or its RESULTS row is not there yet) is printed,
# never red. The Lean scratch does not read this list, so `gen` does not move when it does.
OWED_BY_NAME: dict = {}

ISODAY = re.compile(r"^\d{4}-\d{2}-\d{2}$")


def day(text):
    """The date a `YYYY-MM-DD` text names, or None (another form, or no such day)."""
    if not (isinstance(text, str) and ISODAY.match(text)):
        return None
    try:
        return datetime.date.fromisoformat(text)
    except ValueError:
        return None


def owed_list_defects(owed) -> list:
    """What is wrong with an OWED_BY_NAME list ([] if nothing). `parse` refuses a list with a defect."""
    bad = []
    for k, v in owed.items():
        if "." not in k or k != k.strip() or " " in k:
            bad.append(f"{k!r}: not a full dotted Lean name")
        if k in BY_DESIGN:
            bad.append(f"{k}: also in BY_DESIGN (a row is left by design or owed, not both)")
        if not (isinstance(v, tuple) and len(v) == 3):
            bad.append(f"{k}: the entry is not (date, owner, why)")
            continue
        if day(v[0]) is None:
            bad.append(f"{k}: {v[0]!r} is not a day written YYYY-MM-DD")
        if not (isinstance(v[1], str) and v[1].strip()):
            bad.append(f"{k}: no owner")
        if not (isinstance(v[2], str) and v[2].strip()):
            bad.append(f"{k}: no reason")
    return bad


# The control the item exists for: the twin the name heuristic missed must be found through §10.
CONTROL_TWIN = ("Salt.SW.siegelWalfisz_holds", "Salt.SW.siegelWalfisz_of_standoff")

NAME = re.compile(r"`([^`]+)`")
CELL = re.compile(r"(?<!\\)\|")  # a cell boundary; `\|` inside a cell is the table's escaped pipe
CONCL = re.compile(r"the conclusion of `([^`]+)`")
PATH = re.compile(r"^((?:Salt|SaltC1|Keller)[A-Za-z0-9_/]*)\.lean:\d+$")


def parse_results(text: str):
    """Rows of every RESULTS table: (name, section, superseded, module, statement)."""
    rows, section = [], ""
    for line in text.splitlines():
        if line.startswith("## "):
            section = line[3:].split(" ", 1)[0].rstrip(".")
            continue
        if not line.startswith("| `"):
            continue
        cells = CELL.split(line)
        if len(cells) < 5:
            continue
        stmt, path = cells[2], cells[3]
        names = [n.strip() for n in NAME.findall(cells[1]) if n.strip()]
        pm = PATH.match(path.strip())
        for name in names[:1] + [qualify(names[0], n) for n in names[1:]]:
            rows.append({
                "name": name,
                "section": section,
                "superseded": "[SUPERSEDED" in stmt,
                "module": pm.group(1).replace("/", ".") if pm else None,
                "statement": stmt,
            })
    return rows


def qualify(first: str, name: str) -> str:
    """A further name of column 1 in full, as results_lint reads it: a bare one shares the first name's namespace
    (`Salt.HB.a` / `b` names Salt.HB.b). Every name of column 1 is a root (kent's NOTE 6 on #1011: the second name
    of `Salt.HB.fl_dim4_lower` / `fl_dim4_upper` was no root)."""
    return first.rsplit(".", 1)[0] + "." + name if "." in first and "." not in name else name


def twin_map(rows):
    """§10's map, unconditional root -> [twin], and the §10 rows whose source did not resolve."""
    names = [r["name"] for r in rows]
    tm, unresolved = {}, []
    for r in rows:
        if r["section"] != "10":
            continue
        m = CONCL.search(r["statement"])
        if not m:
            continue
        x = m.group(1)
        cands = [n for n in names if n == x or n.endswith("." + x)]
        cands = [n for n in cands if n != r["name"]]
        if len(cands) != 1:
            # not a RESULTS row (or ambiguous): Lean matches it by the root's last component
            unresolved.append((r["name"], x, cands))
            tm.setdefault(x, []).append(r["name"])
            continue
        tm.setdefault(cands[0], []).append(r["name"])
    return tm, unresolved


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


ELAB = r'''
open Lean Elab Command Salt.SW.StandoffCert

elab "#o13_census" : command => do
  let env ← getEnv
  let all : Array Name := env.constants.fold (init := #[]) fun acc n _ => acc.push n
  let ownMod (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => let m := env.header.moduleNames[i.toNat]!
                (`Salt).isPrefixOf m || (`SaltC1).isPrefixOf m || (`Keller).isPrefixOf m
    | none => false
  let resolveS (s : String) : List Name :=
    if s.contains '.' then
      let n := s.toName
      if (env.find? n).isSome then [n] else []
    else
      -- an undotted name resolves only to a constant DECLARED in this repository's modules
      -- (never a Mathlib or core constant that happens to share the last component)
      (all.filter fun n => (match n with
        | .str _ t => t == s
        | _ => false) && !n.isInternal && ownMod n).toList
  let nameTwins (root : Name) : List Name := Id.run do
    let L := root.getString!
    let mut r : List Name := []
    for n in all do
      match n with
      | .str _ s =>
        if s == L ++ "_of_standoff" || s == L ++ "_of_sevenEighths" then
          r := n :: r
      | _ => pure ()
    return r
  let isFree (t : Name) : CommandElabM Bool := do
    let st ← closureOf t
    return targets.all (!st.visited.contains ·) && !st.visited.contains ``sorryAx
  let mut nF : Nat := 0; let mut nT : Nat := 0; let mut nD : Nat := 0; let mut nO : Nat := 0
  let mut nM : Nat := 0; let mut nU : Nat := 0; let mut nEntries : Nat := 0
  let mut nRoots : Nat := 0  -- distinct constants walked; an entry resolving to nothing is not one
  let mut seen : NameSet := {}
  -- a RESULTS row marked SUPERSEDED is by design under any tag it is reached by
  let superseded : List Name := (o13Roots.filter fun (_, t) => (t.splitOn "SUPERSEDED").length > 1).map
    fun (s, _) => s.toName
  for (s, tag) in o13Roots do
    nEntries := nEntries + 1
    let hits := resolveS s
    if hits.isEmpty then
      if tag == "NAMES" then
        logInfo m!"O13 UNRESOLVED {s} [{tag}]"
        nU := nU + 1
      else
        logInfo m!"O13 MISSING {s} [{tag}]"
        nM := nM + 1
    for root in hits do
      if seen.contains root then
        continue
      seen := seen.insert root
      nRoots := nRoots + 1
      let st ← closureOf root
      let reached := targets.filter st.visited.contains
      let sorryIn := st.visited.contains ``sorryAx
      if reached.isEmpty then
        logInfo m!"O13 FREE {root} [{tag}] closure={st.count} sorryAx={sorryIn}"
        nF := nF + 1
        continue
      let keyHit (k : String) : Bool :=
        if k.contains '.' then k.toName == root else (match root with
          | .str _ t => t == k
          | _ => false)
      let pairs := o13TwinMap.filter (keyHit ·.1)
      let mut mapped : List Name := []
      for (_, ts) in pairs do
        let hs := resolveS ts
        if hs.isEmpty then
          logInfo m!"O13 MISSING-TWIN {ts} (§10, of {root})"
          nM := nM + 1
        mapped := mapped ++ hs
      let mut freeTw : List String := []
      for t in mapped do
        if ← isFree t then freeTw := freeTw ++ [s!"{t} (§10)"]
        else logInfo m!"O13 TWIN-REACHES {t} (§10, of {root})"
      for t in nameTwins root do
        if !mapped.contains t then
          if ← isFree t then freeTw := freeTw ++ [s!"{t} (name)"]
      let first := match reached with
        | t :: _ => render (pathTo st root t)
        | [] => "-"
      if !freeTw.isEmpty then
        logInfo m!"O13 TWIN-EXISTS {root} [{tag}] targets={render reached} twins={", ".intercalate freeTw}"
        nT := nT + 1
      else
        match o13ByDesign.find? (·.1.toName == root) with
        | some (_, why) =>
          logInfo m!"O13 REACHES-BY-DESIGN {root} [{tag}] targets={render reached} why={why} path={first}"
          nD := nD + 1
        | none =>
          if (tag.splitOn "SUPERSEDED").length > 1 || superseded.contains root then
            logInfo m!"O13 REACHES-BY-DESIGN {root} [{tag}] targets={render reached} why=superseded row path={first}"
            nD := nD + 1
          else
            logInfo m!"O13 REACHES-OWED {root} [{tag}] targets={render reached} sorryAx={sorryIn} path={first}"
            nO := nO + 1
  logInfo m!"O13 TOTAL entries={nEntries} roots={nRoots} FREE={nF} TWIN-EXISTS={nT} REACHES-BY-DESIGN={nD} REACHES-OWED={nO} MISSING={nM} UNRESOLVED={nU}"

#assert_targets_exist
#assert_reaches __CTRL_ROOT__ Salt.SW.siegel_theorem
#assert_not_reaches __CTRL_TWIN__ Salt.SW.siegel_theorem
#o13_census
'''


DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)\s+"
                  r"([^\s:({\[]+)", re.M)


def decl_index():
    """Last name component -> the modules (Salt/, SaltC1/) whose source declares it."""
    idx = {}
    for top in ("Salt", "SaltC1"):
        for d, _, fs in os.walk(os.path.join(ROOT, top)):
            for f in fs:
                if not f.endswith(".lean"):
                    continue
                path = os.path.join(d, f)
                mod = os.path.relpath(path, ROOT)[:-5].replace(os.sep, ".")
                for m in DECL.finditer(open(path, encoding="utf-8", errors="replace").read()):
                    idx.setdefault(m.group(1).split(".")[-1], set()).add(mod)
    return idx


def drop_by_design(names):
    """BY_DESIGN without `names`; a name that is not a BY_DESIGN key is refused (a void plant)."""
    unknown = [n for n in names if n not in BY_DESIGN]
    if unknown:
        raise KeyError(f"not a BY_DESIGN row: {' '.join(unknown)}")
    return {k: v for k, v in BY_DESIGN.items() if k not in names}


def gen(args):
    out, names_file, imports, drops = "Scratch.lean", None, [], []
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--out":
            out = args[i + 1]; i += 2
        elif a == "--names":
            names_file = args[i + 1]; i += 2
        elif a == "--import":
            imports.append(args[i + 1]); i += 2
        elif a == "--drop-by-design":
            drops.append(args[i + 1]); i += 2
        else:
            sys.exit(f"o13_census gen: unknown argument {a}")
    try:
        by_design = drop_by_design(drops)
    except KeyError as e:
        sys.exit(f"o13_census gen: --drop-by-design: {e.args[0]}")
    rows = parse_results(open(RESULTS, encoding="utf-8").read())
    tm, unresolved = twin_map(rows)
    mods = {r["module"] for r in rows if r["module"]} | set(imports) | {"Salt.SW.StandoffCert"}
    roots = [(r["name"], f"RESULTS §{r['section']}" + (" SUPERSEDED" if r["superseded"] else ""))
             for r in rows]
    unlocated = []
    if names_file:
        idx = decl_index()
        for line in open(names_file, encoding="utf-8"):
            n = line.split("#", 1)[0].strip()
            if not n:
                continue
            roots.append((n, "NAMES"))
            hit = idx.get(n.split(".")[-1])
            if hit:
                mods |= hit
            else:
                unlocated.append(n)
    mods = sorted(mods)
    pairs = [(k, t) for k, ts in sorted(tm.items()) for t in ts]
    L = [f"import {m}" for m in mods]
    L.append("")
    L.append("/-- Generated by scripts/o13_census.py gen; do not edit or commit. -/")
    L.append("def o13Roots : List (String × String) := [")
    L.append(",\n".join(f"  ({lean_str(n)}, {lean_str(t)})" for n, t in roots))
    L.append("]")
    L.append("def o13TwinMap : List (String × String) := [")
    L.append(",\n".join(f"  ({lean_str(k)}, {lean_str(t)})" for k, t in pairs))
    L.append("]")
    L.append("def o13ByDesign : List (String × String) := [")
    L.append(",\n".join(f"  ({lean_str(k)}, {lean_str(v)})" for k, v in sorted(by_design.items())))
    L.append("]")
    L.append(ELAB.replace("__CTRL_ROOT__", CONTROL_TWIN[0]).replace("__CTRL_TWIN__", CONTROL_TWIN[1]))
    with open(out, "w", encoding="utf-8") as f:
        f.write("\n".join(L))
    manifest = {"roots": len(roots), "results_rows": len(rows), "twin_pairs": len(pairs),
                "imports": len(mods), "unresolved_s10": unresolved,
                "control": list(CONTROL_TWIN), "dropped_by_design": drops}
    with open(out + ".json", "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=1)
    print(f"o13_census gen: {out}: {len(roots)} roots ({len(rows)} RESULTS rows), "
          f"{len(pairs)} §10 twin pairs, {len(mods)} imports")
    if unlocated:
        print(f"  --names with no declaring file found in source ({len(unlocated)}; they read UNRESOLVED "
              f"unless an import brings them): {' '.join(unlocated)}")
    for name, x, cands in unresolved:
        print(f"  §10 source not a RESULTS row: {name} names `{x}` (RESULTS matches {cands or 'none'}); "
              f"paired by the root's last component")
    if CONTROL_TWIN[1] not in tm.get(CONTROL_TWIN[0], []):
        print(f"  CONTROL ABSENT from the map: {CONTROL_TWIN[0]} -> {CONTROL_TWIN[1]}")
        return 2
    return 0


ERR = re.compile(r":[0-9]+:[0-9]+: error(\([^)]*\))?:|^error: .*:[0-9]+:[0-9]+:")
LINE = re.compile(r"O13 (FREE|TWIN-EXISTS|REACHES-BY-DESIGN|REACHES-OWED|MISSING|MISSING-TWIN|TWIN-REACHES|"
                  r"UNRESOLVED) ")
TOTAL = re.compile(r"O13 TOTAL entries=(\d+) roots=(\d+) FREE=(\d+) TWIN-EXISTS=(\d+) REACHES-BY-DESIGN=(\d+) "
                   r"REACHES-OWED=(\d+) MISSING=(\d+) UNRESOLVED=(\d+)")
# a REACHES-OWED row as the walk prints it, whole: the root, its tag, and whether its closure holds sorryAx
OWEDROW = re.compile(r"^O13 REACHES-OWED (\S+) \[[^\]]*\] targets=.* sorryAx=(true|false) path=")
ROWNAME = re.compile(r"^O13 ([A-Z-]+) (\S+) ")


def classify_log(text: str, manifest: dict, owed_by_name=None, today=None):
    """(rc, report lines). rc 0 clean, 1 owed rows, 2 the log is not a clean run of this scratch.

    `owed_by_name` is OWED_BY_NAME unless given; `today` (a date) is the UTC day unless given."""
    out, bad = [], []
    listed = OWED_BY_NAME if owed_by_name is None else owed_by_name
    given = today is not None
    if today is None:
        today = datetime.datetime.now(datetime.timezone.utc).date()
    defects = owed_list_defects(listed)
    if defects:
        bad += [f"OWED_BY_NAME: {d}" for d in defects]
        listed = {}  # a list with a defect covers nothing
    exits = re.findall(r"^(?:saltbuild|o13-ci) EXIT=(\d+)$", text, re.M)
    if exits != ["0"]:
        bad.append(f"EXIT lines (saltbuild / o13-ci) {exits or 'none'}, want exactly one EXIT=0")
    for n in manifest.get("dropped_by_design", []):
        out.append(f"PLANT: {n} was dropped from BY_DESIGN for this run (red-first); its REACHES-OWED "
                   f"is the plant, not a finding")
    nerr = sum(1 for ln in text.splitlines() if ERR.search(ln))
    if nerr:
        bad.append(f"{nerr} tagged error line(s)")
    root, twin = manifest["control"]
    if f"CERT P+ {root} REACHES Salt.SW.siegel_theorem" not in text:
        bad.append(f"positive control did not print: {root} REACHES siegel_theorem")
    if f"CERT OK: {twin} does NOT reach Salt.SW.siegel_theorem" not in text:
        bad.append(f"control did not print: {twin} does NOT reach siegel_theorem")
    if text.count("CERT T  target present:") != 3:
        bad.append("the three targets were not all reported present")
    totals = TOTAL.findall(text)
    if len(totals) != 1:
        bad.append(f"{len(totals)} TOTAL lines, want 1")
    tw = [ln for ln in text.splitlines() if f"O13 TWIN-EXISTS {root} " in ln]
    if not (len(tw) == 1 and f"{twin} (§10)" in tw[0]):
        bad.append(f"map control: {root} did not class TWIN-EXISTS through {twin} (§10)")
    lines = [ln[ln.index("O13 "):] for ln in text.splitlines() if LINE.search(ln)]
    counts = {}
    for ln in lines:
        k = LINE.search(ln).group(1)
        counts[k] = counts.get(k, 0) + 1
    if totals:
        e, n, f, t, d, o, m, u = map(int, totals[0])
        if e != manifest["roots"]:
            bad.append(f"TOTAL entries={e}, manifest {manifest['roots']}")
        per = (counts.get("FREE", 0), counts.get("TWIN-EXISTS", 0),
               counts.get("REACHES-BY-DESIGN", 0), counts.get("REACHES-OWED", 0))
        if per != (f, t, d, o):
            bad.append(f"per-row counts {per} disagree with TOTAL {(f, t, d, o)}")
        out.append(f"TOTAL entries={e} roots={n} (distinct constants walked) FREE={f} TWIN-EXISTS={t} REACHES-BY-DESIGN={d} "
                   f"REACHES-OWED={o} MISSING={m} UNRESOLVED={u} (a --names entry that names no "
                   f"declaration: a binder, a namespace, a tool; read the list)")
    # OWED BY NAME: a listed root's REACHES-OWED row, whole and sorry-free, read on or before its date
    in_date, past = {}, {}
    for ln in lines:
        m = OWEDROW.match(ln)
        name = m.group(1) if m else None
        if name in listed and m.group(2) == "false":
            (in_date if today <= day(listed[name][0]) else past)[name] = ln
    seen_as = {}
    for ln in lines:
        m = ROWNAME.match(ln)
        if m:
            seen_as.setdefault(m.group(2), []).append(m.group(1))
    out.append(f"OWED BY NAME: {len(listed)} name(s) listed, {len(in_date)} owed and not past its date "
               f"(not counted as owed), {len(past)} past; read on {today.isoformat()} "
               f"({'given by --today' if given else 'the UTC day of this run'})")
    for n in sorted(listed):
        due, owner, why = listed[n]
        if n in in_date:
            out.append(f"  OWED-BY-NAME until {due} ({owner}: {why}): {in_date[n]}")
        elif n in past:
            out.append(f"  PAST ITS DATE {due} ({owner}: {why}): {n} is counted as owed")
        else:
            got = ", ".join(seen_as.get(n, []))
            got = f"reads it {got}" if got else "has no row of this name"
            out.append(f"  LISTED, NOT READ AS OWED BY NAME: {n} (until {due}; {owner}): this walk {got}; "
                       f"the list covers a whole, sorry-free REACHES-OWED row only")
    for k in ("REACHES-OWED", "MISSING", "MISSING-TWIN", "TWIN-REACHES", "UNRESOLVED",
              "REACHES-BY-DESIGN", "TWIN-EXISTS"):
        for ln in lines:
            if ln.startswith(f"O13 {k} ") and ln not in in_date.values():
                out.append("  " + ln)
    out.append("LIMITS: roots are RESULTS rows and --names only; FREE = free of the three Siegel "
               "names only, not of other hypotheses, and silent on effectivity; L1_lower_siegel is "
               "effective; a §10 twin is matched by its row's words; a (name) twin is the exact suffix "
               "`<root>_of_standoff`/`_of_sevenEighths`, statement not compared; OWED-BY-NAME is read by "
               "parse on the day printed above (the same log can read red after a listed row's date), "
               "and a listed row's twin is still owed.")
    if bad:
        return 2, ["NOT A CLEAN RUN: " + b for b in bad] + out
    # a FREE closure holding sorryAx certifies nothing (the twin test already demands no sorryAx)
    sorry_free = [ln for ln in lines if ln.startswith("O13 FREE ") and "sorryAx=true" in ln]
    for ln in sorry_free:
        out.insert(1, "  SORRY " + ln)
    owed = counts.get("REACHES-OWED", 0) - len(in_date) + counts.get("MISSING", 0) \
        + counts.get("MISSING-TWIN", 0) + counts.get("TWIN-REACHES", 0) + len(sorry_free)
    return (1 if owed else 0), out


def refuse(text):
    """A call this script cannot read: the reason on stderr and code 2. Never 1, which says an owed row."""
    sys.stderr.write(text + "\n")
    sys.exit(2)


def parse_args(args):
    """(log, manifest, today or None) from `parse`'s arguments; anything else is refused (code 2)."""
    usage = "o13_census parse: LOG [--manifest FILE] [--today YYYY-MM-DD]"
    if not args or args[0].startswith("--"):
        refuse(usage)
    log, man, today = args[0], "Scratch.lean.json", None
    i = 1
    while i < len(args):
        if args[i] == "--manifest" and i + 1 < len(args):
            man = args[i + 1]
        elif args[i] == "--today" and i + 1 < len(args):
            today = day(args[i + 1])
            if today is None:
                refuse(f"o13_census parse: --today {args[i + 1]!r} is not a day written YYYY-MM-DD")
        else:
            refuse(usage)
        i += 2
    return log, man, today


def parse(args):
    log, man, today = parse_args(args)
    try:
        with open(log, encoding="utf-8", errors="replace") as fh:
            text = fh.read()
    except OSError as e:
        refuse(f"o13_census parse: the log cannot be read: {e}")
    try:
        with open(man, encoding="utf-8") as fh:
            manifest = json.load(fh)
    except (OSError, ValueError) as e:
        refuse(f"o13_census parse: the manifest {man} cannot be read: {e}")
    control = manifest.get("control") if isinstance(manifest, dict) else None
    if not (isinstance(control, list) and len(control) == 2 and "roots" in manifest):
        refuse(f"o13_census parse: {man} is not a manifest that gen wrote (it has no roots or no control pair)")
    rc, lines = classify_log(text, manifest, today=today)
    print("\n".join(lines))
    print(f"o13_census parse: rc {rc}")
    return rc


def self_test():
    rows = parse_results(
        "## 3. SW\n| T | S | F | D | C | A |\n|---|\n"
        "| `Salt.SW.siegelWalfisz_holds` | SW. | Salt/SW/A.lean:1 | d | c | 3 |\n"
        "| `Salt.X.old` | [SUPERSEDED → new] old. | Salt/X.lean:2 | d | c | 3 |\n"
        "## 10. ladder\n| T | S | F | D | C | A |\n|---|\n"
        "| `Salt.SW.siegelWalfisz_of_standoff` | Under h, with `\\|q − p\\| ≤ C`: the conclusion of "
        "`siegelWalfisz_holds`. "
        "| Salt/SW/B.lean:3 | d | c | 3 |\n"
        "| `Salt.SW.lost_of_standoff` | Under h: the conclusion of `nowhere`. | Salt/SW/B.lean:9 | d | c | 3 |\n")
    ok = True

    def check(what, cond):
        nonlocal ok
        print(f"  {'ok ' if cond else 'BAD'} {what}")
        ok = ok and cond

    check("four rows parsed", len(rows) == 4)
    two = parse_results("## 7. HB\n| T | S | F | D | C | A |\n|---|\n"
                        "| `Salt.HB.lo` / `hi` | Both ends. | Salt/HB/C.lean:4 | d | c | 3 |\n"
                        "| `Salt.HB.mid` / `Salt.Other.far` | Two. | Salt/HB/C.lean:9 | d | c | 3 |\n")
    check("every name of column 1 is a root, a bare further name in the first's namespace",
          [r["name"] for r in two] == ["Salt.HB.lo", "Salt.HB.hi", "Salt.HB.mid", "Salt.Other.far"])
    check("... each with its row's module and section", all(r["module"] == "Salt.HB.C" and r["section"] == "7" for r in two))
    check("SUPERSEDED read from the statement", rows[1]["superseded"])
    check("module from File:line", rows[0]["module"] == "Salt.SW.A")
    check("an escaped pipe stays inside its cell", rows[2]["module"] == "Salt.SW.B")
    tm, unres = twin_map(rows)
    check("§10 map pairs the control", tm.get(CONTROL_TWIN[0]) == [CONTROL_TWIN[1]])
    check("an unresolvable §10 source is reported", [u[1] for u in unres] == ["nowhere"])
    check("... and still paired, by its short name", tm.get("nowhere") == ["Salt.SW.lost_of_standoff"])
    man = {"roots": 3, "control": list(CONTROL_TWIN)}
    good = ("CERT T  target present: a\nCERT T  target present: b\nCERT T  target present: c\n"
            f"CERT P+ {CONTROL_TWIN[0]} REACHES Salt.SW.siegel_theorem — path\n"
            f"CERT OK: {CONTROL_TWIN[1]} does NOT reach Salt.SW.siegel_theorem (closure 9)\n"
            "x.lean:1:0: info: O13 FREE Salt.A.a [RESULTS §1] closure=3 sorryAx=false\n"
            f"x.lean:1:0: info: O13 TWIN-EXISTS {CONTROL_TWIN[0]} [RESULTS §3] targets=t "
            f"twins={CONTROL_TWIN[1]} (§10)\n"
            "x.lean:1:0: info: O13 REACHES-BY-DESIGN Salt.X.old [RESULTS §8 SUPERSEDED] why=superseded row\n"
            "x.lean:1:0: info: O13 TOTAL entries=3 roots=3 FREE=1 TWIN-EXISTS=1 REACHES-BY-DESIGN=1 "
            "REACHES-OWED=0 MISSING=0 UNRESOLVED=0\nsaltbuild EXIT=0\n")
    check("a clean log reads rc 0", classify_log(good, man)[0] == 0)
    owed = good.replace("REACHES-BY-DESIGN Salt.X.old", "REACHES-OWED Salt.X.old").replace(
        "REACHES-BY-DESIGN=1 REACHES-OWED=0", "REACHES-BY-DESIGN=0 REACHES-OWED=1")
    check("an owed row reads rc 1", classify_log(owed, man)[0] == 1)
    check("a FREE root holding sorryAx reads rc 1",
          classify_log(good.replace("closure=3 sorryAx=false", "closure=3 sorryAx=true"), man)[0] == 1)
    for what, mut in [
        ("EXIT=1 reads rc 2", good.replace("EXIT=0", "EXIT=1")),
        ("a tagged error reads rc 2", good + "x.lean:3:4: error(lean.unknownIdentifier): no\n"),
        ("a lake-order error reads rc 2", good + "error: x.lean:3:4: no\n"),
        ("a missing positive control reads rc 2", good.replace("CERT P+", "CERT P-")),
        ("the control found by name only reads rc 2", good.replace(" (§10)", " (name)")),
        ("an entry count off the manifest reads rc 2", good.replace("entries=3", "entries=4")),
        ("per-row counts off the TOTAL read rc 2", good.replace("O13 FREE Salt.A.a", "O13 FREEX")),
    ]:
        check(what, classify_log(mut, man)[0] == 2)
    ci = good.replace("saltbuild EXIT=0", "o13-ci EXIT=0")
    check("the CI exit line reads as the wrapper's (rc 0)", classify_log(ci, man)[0] == 0)
    check("a CI EXIT=1 reads rc 2", classify_log(ci.replace("EXIT=0", "EXIT=1"), man)[0] == 2)
    check("two exit lines read rc 2", classify_log(good + "o13-ci EXIT=0\n", man)[0] == 2)
    check("an exit line quoted mid-line is not an exit line",
          classify_log(good.replace("saltbuild EXIT=0", "said saltbuild EXIT=0"), man)[0] == 2)
    prc, pout = classify_log(owed, dict(man, dropped_by_design=["Salt.X.old"]))
    check("a planted owed row reads rc 1 and prints the plant",
          prc == 1 and any(ln.startswith("PLANT: Salt.X.old") for ln in pout))
    # OWED BY NAME. Every arm gives its own list, and its own day but for the one arm that reads the clock.
    D = datetime.date
    row = ("x.lean:1:0: info: O13 REACHES-OWED {} [RESULTS §3] targets=Salt.SW.siegel_theorem "
           "sorryAx=false path={}, Salt.SW.siegel_theorem\n")

    def with_rows(*names):
        """`good` with one REACHES-OWED row for each name, and its manifest."""
        t = good.replace("x.lean:1:0: info: O13 TOTAL entries=3", "".join(row.format(n, n) for n in names)
                         + f"x.lean:1:0: info: O13 TOTAL entries={3 + len(names)}")
        t = t.replace("roots=3", f"roots={3 + len(names)}").replace("REACHES-OWED=0", f"REACHES-OWED={len(names)}")
        return t, dict(man, roots=3 + len(names))

    def rc_of(log_man, lst, today):
        return classify_log(log_man[0], log_man[1], owed_by_name=lst, today=today)

    A, B = "Salt.Y.a_holds", "Salt.Y.b_holds"
    until = "2026-12-29"
    LA = {A: (until, "the owner", "its twin is written, not built")}
    one = with_rows(A)
    check("OWED-BY-NAME: the row is owed when no list names it", rc_of(one, {}, D(2026, 12, 23))[0] == 1)
    r, o = rc_of(one, LA, D(2026, 12, 23))
    check("OWED-BY-NAME: a listed row before its date reads rc 0, printed with its date and owner",
          r == 0 and sum(1 for ln in o if ln.startswith(f"  OWED-BY-NAME until {until} (the owner: ")
                         and f"O13 REACHES-OWED {A} " in ln) == 1
          and not any(ln.startswith(f"  O13 REACHES-OWED {A} ") for ln in o))
    check("OWED-BY-NAME: on its date it still reads rc 0", rc_of(one, LA, D(2026, 12, 29))[0] == 0)
    r, o = rc_of(one, LA, D(2026, 12, 30))
    check("OWED-BY-NAME: the day after its date it reads rc 1, printed PAST ITS DATE and as an owed row",
          r == 1 and any(ln.startswith(f"  PAST ITS DATE {until} ") and f" {A} " in ln for ln in o)
          and any(ln.startswith(f"  O13 REACHES-OWED {A} ") for ln in o))
    two = with_rows(A, B)
    r, o = rc_of(two, LA, D(2026, 12, 23))
    check("OWED-BY-NAME: a second owed row that is not listed reads rc 1, and it alone is printed as owed",
          r == 1 and [ln for ln in o if ln.startswith("  O13 REACHES-OWED ")] ==
          ["  " + row.format(B, B)[len("x.lean:1:0: info: "):].rstrip("\n")])
    check("OWED-BY-NAME: both listed read rc 0",
          rc_of(two, dict(LA, **{B: (until, "the owner", "as the first")}), D(2026, 12, 23))[0] == 0)
    r, o = rc_of(two, dict(LA, **{B: ("2026-12-24", "the owner", "an earlier date")}), D(2026, 12, 25))
    check("OWED-BY-NAME: one row past its date and one before it read rc 1, the second still not counted",
          r == 1 and any(ln.startswith("  OWED-BY-NAME until ") and f" {A} " in ln for ln in o)
          and any(ln.startswith("  PAST ITS DATE 2026-12-24 ") and f" {B} " in ln for ln in o))
    sorry = (one[0].replace(f"sorryAx=false path={A}", f"sorryAx=true path={A}"), one[1])
    r, o = rc_of(sorry, LA, D(2026, 12, 23))
    check("OWED-BY-NAME: a listed row whose closure holds sorryAx stays owed (rc 1), and the list says so",
          r == 1 and any(ln.startswith("  LISTED, NOT READ AS OWED BY NAME: " + A) and "REACHES-OWED" in ln
                         for ln in o))
    check("OWED-BY-NAME: a listed row that is not whole (no sorryAx field) stays owed",
          rc_of((one[0].replace(f" sorryAx=false path={A}", f" path={A}"), one[1]), LA, D(2026, 12, 23))[0] == 1)
    check("OWED-BY-NAME: a row whose name extends a listed name is owed",
          rc_of(with_rows(A + "_v2"), LA, D(2026, 12, 23))[0] == 1)
    check("OWED-BY-NAME: a row whose name a listed name extends is owed",
          rc_of(one, {A + "_v2": LA[A]}, D(2026, 12, 23))[0] == 1)
    check("OWED-BY-NAME: a listed name under another namespace is owed",
          rc_of(with_rows("Salt.Z.a_holds"), LA, D(2026, 12, 23))[0] == 1)
    check("OWED-BY-NAME: a MISSING row of a listed name stays owed",
          rc_of((good.replace("x.lean:1:0: info: O13 TOTAL entries=3 roots=3",
                              f"x.lean:1:0: info: O13 MISSING {A} [RESULTS §3]\n"
                              "x.lean:1:0: info: O13 TOTAL entries=4 roots=3").replace("MISSING=0", "MISSING=1"),
                 dict(man, roots=4)), LA, D(2026, 12, 23))[0] == 1)
    check("OWED-BY-NAME: a TWIN-REACHES line that names a listed name stays owed",
          rc_of((good.replace("x.lean:1:0: info: O13 TOTAL",
                              f"x.lean:1:0: info: O13 TWIN-REACHES {A} (§10, of Salt.X.r)\n"
                              "x.lean:1:0: info: O13 TOTAL"), man), LA, D(2026, 12, 23))[0] == 1)
    r, o = rc_of((good, man), {"Salt.A.a": (until, "the owner", "listed and free"),
                               "Salt.Y.later": (until, "the owner", "its RESULTS row is not there yet")},
                 D(2026, 12, 30))
    check("OWED-BY-NAME: a listed name that the walk reads FREE, or does not read at all, is printed "
          "and never red, even past its date",
          r == 0 and any(ln.startswith("  LISTED, NOT READ AS OWED BY NAME: Salt.A.a ") and "reads it FREE;" in ln
                         for ln in o)
          and any(ln.startswith("  LISTED, NOT READ AS OWED BY NAME: Salt.Y.later ")
                  and "has no row of this name" in ln for ln in o))
    r, o = rc_of(one, {}, D(2026, 12, 23))
    check("OWED-BY-NAME: the verdict always says how many names are listed and the day it read",
          any(ln.startswith("OWED BY NAME: 0 name(s) listed, 0 owed") and "2026-12-23 (given by --today)" in ln
              for ln in o)
          and any(ln.startswith("OWED BY NAME: ") and "the UTC day of this run" in ln
                  for ln in classify_log(good, man)[1]))
    check("OWED-BY-NAME: a list with a defect covers nothing, its sound entries included",
          not any(ln.startswith("  OWED-BY-NAME until ") for ln in
                  rc_of(two, dict(LA, **{B: (until, " ", "an entry with no owner")}), D(2026, 12, 23))[1]))
    now = datetime.datetime.now(datetime.timezone.utc).date()
    two_days = datetime.timedelta(days=2)
    check("OWED-BY-NAME: with no day given, the day is this run's (a date two days on is inside, two days back is past)",
          classify_log(one[0], one[1], owed_by_name={A: ((now + two_days).isoformat(), "the owner", "why")})[0] == 0
          and classify_log(one[0], one[1], owed_by_name={A: ((now - two_days).isoformat(), "the owner", "why")})[0] == 1)
    kd = sorted(BY_DESIGN)[0]
    for what, lst in [
        ("a name that BY_DESIGN holds", {kd: (until, "the owner", "why")}),
        ("a date that is no day", {A: ("2026-02-30", "the owner", "why")}),
        ("a date in another form", {A: ("12/29/2026", "the owner", "why")}),
        ("a date with no dashes", {A: ("20261229", "the owner", "why")}),
        ("no owner", {A: (until, " ", "why")}),
        ("no reason", {A: (until, "the owner", "")}),
        ("an undotted name", {"a_holds": (until, "the owner", "why")}),
        ("an entry of two parts", {A: (until, "the owner")}),
    ]:
        r, o = rc_of(one, lst, D(2026, 12, 23))
        check(f"OWED-BY-NAME: a list with {what} is refused (rc 2)",
              r == 2 and any(ln.startswith("NOT A CLEAN RUN: OWED_BY_NAME: ") for ln in o))
    check("OWED-BY-NAME: the list in this file has no defect", owed_list_defects(OWED_BY_NAME) == [])
    check("parse reads --manifest and --today in either order",
          parse_args(["c.log", "--today", "2026-12-29", "--manifest", "m.json"]) == ("c.log", "m.json", D(2026, 12, 29))
          and parse_args(["c.log", "--manifest", "m.json"]) == ("c.log", "m.json", None)
          and parse_args(["c.log"]) == ("c.log", "Scratch.lean.json", None))

    def left_with(call, argv):
        """(the exit code, what stderr got) of a call that leaves; ("returned", its value); ("raised", the kind)."""
        err = io.StringIO()
        try:
            with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
                value = call(argv)
        except SystemExit as e:
            return e.code, err.getvalue()
        except Exception as e:  # an arm reads a traceback as BAD, it does not end the self-test
            return "raised", type(e).__name__
        return "returned", value

    for what, argv in [("a --today that is no day", ["c.log", "--today", "2026-02-30"]),
                       ("a --today with no value", ["c.log", "--today"]),
                       ("an argument it does not know", ["c.log", "--no-owed-by-name"]),
                       ("a flag where the log should be", ["--manifest"]),
                       ("no argument", [])]:
        code, said = left_with(parse_args, argv)
        check(f"parse refuses {what} with code 2 and the reason on stderr (never 1, an owed row's code)",
              code == 2 and said.startswith("o13_census parse: "))
    code, said = left_with(main, ["parsee", "c.log"])
    check("a command it does not know is refused with code 2", code == 2 and said.startswith("o13_census: unknown "))
    with tempfile.TemporaryDirectory() as td:
        def put(name, text):
            with open(os.path.join(td, name), "w", encoding="utf-8") as fh:
                fh.write(text)
            return os.path.join(td, name)
        lg, mn, day0 = put("c.log", owed), put("m.json", json.dumps(man)), ["--today", "2026-12-23"]
        import subprocess
        glg = put("g.log", good)
        check("parse of files: an owed row leaves with 1 and a clean log with 0 (the controls of the refusals below)",
              left_with(parse, [lg, "--manifest", mn] + day0) == ("returned", 1)
              and left_with(parse, [glg, "--manifest", mn] + day0) == ("returned", 0))
        c_ok = subprocess.run([sys.executable, os.path.abspath(__file__), "parse", glg, "--manifest", mn] + day0, capture_output=True, text=True).returncode
        c_bad = subprocess.run([sys.executable, os.path.abspath(__file__), "parse", lg, "--manifest", mn] + day0, capture_output=True, text=True).returncode
        check(f"CLI verdict: parse clean -> rc 0, owed row -> rc 1 (got {(c_ok, c_bad)})", (c_ok, c_bad) == (0, 1))
        for what, argv in [
            ("a log that is not there", [os.path.join(td, "no.log"), "--manifest", mn]),
            ("a manifest that is not there", [lg, "--manifest", os.path.join(td, "no.json")]),
            ("a manifest that is not JSON", [lg, "--manifest", lg]),
            ("a manifest that is a list", [lg, "--manifest", put("l.json", "[]")]),
            ("a manifest with no control", [lg, "--manifest", put("n.json", json.dumps({"roots": 3}))]),
            ("a manifest whose control is one name", [lg, "--manifest", put("o.json", json.dumps(dict(man, control=["a"])))]),
            ("a manifest with no roots", [lg, "--manifest", put("r.json", json.dumps({"control": man["control"]}))]),
        ]:
            code, said = left_with(parse, argv + day0)
            check(f"parse refuses {what} with code 2 (never 1, an owed row's code)",
                  code == 2 and said.startswith("o13_census parse: "))
    k0 = sorted(BY_DESIGN)[0]
    check("a plant drops exactly its row",
          k0 not in drop_by_design([k0]) and len(drop_by_design([k0])) == len(BY_DESIGN) - 1)
    try:
        drop_by_design(["Salt.not_by_design"]); refused = False
    except KeyError:
        refused = True
    check("a plant naming no BY_DESIGN row is refused", refused)
    print("o13_census self-test:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


TEXMACRO = re.compile(r"\\(?:leaninline|leanname)\{((?:[^{}]|\{[^{}]*\})*)\}")
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_.'₀-₉αβγδεζηθικλμνξπρστυφχψωΞΛΦΨΩ]*$")


def texnames(args):
    """Every identifier a .tex file cites in \\leaninline{} or \\leanname{}, one per line, deduped."""
    if len(args) != 1:
        sys.exit("o13_census texnames FILE.tex")
    text = open(args[0], encoding="utf-8").read()
    seen = []
    for m in TEXMACRO.finditer(text):
        body = re.sub(r"\\allowbreak\s*", "", m.group(1)).replace("\\_", "_")
        body = re.sub(r"\([^)]*\.lean[^)]*\)", " ", body)
        for tok in re.split(r"[\s,]+", body):
            if IDENT.match(tok) and tok not in seen:
                seen.append(tok)
    print("\n".join(seen))
    print(f"# texnames: {len(seen)} identifiers from {len(TEXMACRO.findall(text))} macros in {args[0]}; "
          "an identifier outside the two macros is not read", file=sys.stderr)
    return 0


def main(argv):
    if not argv or argv[0] in ("-h", "--help"):
        print(__doc__)
        return 0
    if argv[0] == "--self-test":
        return self_test()
    if argv[0] == "gen":
        return gen(argv[1:])
    if argv[0] == "parse":
        return parse(argv[1:])
    if argv[0] == "texnames":
        return texnames(argv[1:])
    refuse(f"o13_census: unknown command {argv[0]}")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
