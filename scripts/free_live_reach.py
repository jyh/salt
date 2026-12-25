#!/usr/bin/env python3
"""free_live_reach.py -- does any headline's closure reach a free-shaped statement? (O114, the live-reach arm)

THE QUESTION. `scripts/free_constants_baseline.tsv` lists the statements whose real constant is chosen after their
variables (`scripts/check_free_constants.py`: shapes `last` and `nested`). Such a constant is chosen PER POINT: the
statement is not a uniform estimate, and a proof that consumes it as one has proved less than it says. The rule
(O114): a headline whose closure reaches a per-point statement with no uniform rebuild is refused. This script asks
the kernel's environment, not the text: it walks the transitive constant closure of every headline in
`scripts/headline_theorems.py` (HEADLINES) with `Salt.SW.StandoffCert.closureOf`, the relation behind
`#assert_not_reaches` and `#print axioms`, and reports every baseline statement found in one.

  gen    write a Lean scratch that imports the headlines' and the baseline's modules and runs the walk.
  parse  read the log of that scratch and print, per baseline line, the headlines whose closure holds it.
         rc 0: no LIVE per-point line is OWED · rc 1: one is · rc 2: the log is not a clean run of THIS scratch
         (no single `saltbuild EXIT=0` / `flr-ci EXIT=0`, a tagged error, the control did not fire, a count that does
         not match the manifest, a log or manifest that cannot be read, a bad argument: never rc 1, the OWED code).
         With --report-only the verdict and its rc are printed and the exit is 0.

A LIVE line is OWED unless (a) it is listed in NOT_PER_POINT below (read by elaborated type as not chosen per point),
or (b) UNIFORM_REBUILD names a statement with the constant outside the variables AND that statement is in the same
headline's closure (the live chain carries the uniform form beside it).

THE CONTROL. CONTROL is a statement known by source to be on a headline's chain (the uniform rebuild the live Chen
count uses); it must read reached, or the walk proves nothing and parse reads rc 2.

  python3 scripts/free_live_reach.py gen [--out FreeLiveReach.lean]
  ../saltbuild.sh <every module the scratch imports>      # a scratch cannot build its imports
  ../saltbuild.sh FreeLiveReach.lean > flr.log 2>&1        # never piped
  python3 scripts/free_live_reach.py parse flr.log [--manifest FreeLiveReach.lean.json] [--report-only] [--planted]
  python3 scripts/free_live_reach.py --self-test
THE PLANT rides the same walk: gen adds CONTROL as one more line, `PLANT::<CONTROL>`, of class `free`, resolved by its
full name and walked by the same code as every baseline line. A clean parse requires it LIVE (else rc 2: the walk
proves nothing) and leaves it out of the verdict; `parse --planted` counts it as a baseline line, so the same log must
then read rc 1 naming it. That is the red-first arm, with no second walk; parse prints the plant above the verdict.
In CI (.github/workflows/reach_census.yml) the scratch runs under `lake env lean` and the step appends `flr-ci EXIT=<rc>`.

LIMITS, printed with every verdict:
  - The roots are HEADLINES only. A statement used by an open program's frontier theorem, and by no headline, reads
    not live; this is not a census of every consumer.
  - "Reaches" is constant reference over types and values; a closure that holds a statement for a reason other than
    its bound (a definition it unfolds, a lemma of its proof) still reads LIVE. Read the printed path.
  - The baseline is the census of free-SHAPED statements by text (check_free_constants.py's limits apply); a per-point
    constant that is not free-shaped is not in the population.
  - A baseline line resolves to the one constant its module declares with that written name; zero or two hits read
    UNRESOLVED and count as not a clean run.
"""
from __future__ import annotations

import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import check_free_constants as fc  # noqa: E402
import headline_theorems as ht  # noqa: E402

CONTROL = "Salt.Chen.count_bound_uniformK"

# Baseline lines read by elaborated type as NOT chosen per point (O114 row 566's census, main 2d50a299): the
# `∃` mentions none of the variables before it. A limit (`∃ A, Tendsto … (𝓝 A)`) is per point and is NOT listed.
# Each key is a baseline key, path::name.
NOT_PER_POINT = {
    "Salt/MR/FlatDoorStandoff.lean::s16_bandLaneWinL_holdsU_of_standoff": "its ∃ mentions no variable before it",
    "Salt/MR/FlatDoorStandoff.lean::xiCarveWidth_of_siegel_of_standoff": "its ∃ mentions no variable before it",
    "Salt/SW/StandoffGate.lean::not_fulcrum_siegelFree_SW": "its ∃ mentions no variable before it",
}

# A per-point line whose bound a headline uses through a uniform restatement: baseline key -> the uniform statement.
UNIFORM_REBUILD = {
}

STANDOFF = "Salt.SW.StandoffCert"

ELAB = r'''
open Lean Elab Command Salt.SW.StandoffCert

/-- the module a tracked path declares (`Salt/Chen/Foo.lean` ↦ `Salt.Chen.Foo`) -/
def flrModOf (path : String) : Name :=
  let stem := (path.splitOn ".lean").headD path
  (stem.splitOn "/").foldl (fun n s => Name.str n s) Name.anonymous

def flrUser (n : Name) : String := ((privateToUserName? n).getD n).toString (escape := false)

elab "#free_live_reach" : command => do
  let env ← getEnv
  let mods : NameSet := flrRows.foldl (fun s r => s.insert (flrModOf r.1)) {}
  let mut cands : Array (Name × Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.allImportedModuleNames[i.toNat]!
      if mods.contains m then cands := cands.push (m, n)
  let mut rows : Array (String × Name) := #[]
  for (path, short) in flrRows do
    let m := flrModOf path
    let hits := cands.filter fun (m', n) =>
      m' == m && !((privateToUserName? n).getD n).isInternal &&
        (flrUser n == short || (flrUser n).endsWith ("." ++ short))
    if h : hits.size = 1 then
      rows := rows.push (path ++ "::" ++ short, hits[0].2)
    else
      logInfo m!"FLR UNRESOLVED {path}::{short} hits={hits.size}"
  for (key, nm) in flrExtra do
    if (env.find? nm).isSome then rows := rows.push (key, nm)
    else logInfo m!"FLR UNRESOLVED {key} hits=0"
  let mut live : NameMap (Array Name) := {}
  let mut rebuildIn : NameMap (Array Name) := {}
  let mut ctrlHit : Array Name := #[]
  for h in flrHeadlines do
    if (env.find? h).isNone then
      logInfo m!"FLR HEADLINE-MISSING {h}"
      continue
    let s ← closureOf h
    logInfo m!"FLR HEADLINE {h} closure={s.count}"
    if s.visited.contains flrControl then ctrlHit := ctrlHit.push h
    for r in flrRebuilds do
      if s.visited.contains r then rebuildIn := rebuildIn.insert r ((rebuildIn.getD r #[]).push h)
    for (_, n) in rows do
      if s.visited.contains n then
        live := live.insert n ((live.getD n #[]).push h)
        logInfo m!"FLR PATH {n} <- {h}: {render (pathTo s h n)}"
  logInfo m!"FLR CONTROL {flrControl} reached-by={ctrlHit.size} {render ctrlHit.toList}"
  for r in flrRebuilds do
    logInfo m!"FLR REBUILD {r} reached-by={(rebuildIn.getD r #[]).size} {render (rebuildIn.getD r #[]).toList}"
  let mut nlive : Nat := 0
  for (key, n) in rows do
    let hs := live.getD n #[]
    if hs.size > 0 then nlive := nlive + 1
    logInfo m!"FLR ROW {key} name={n} live={hs.size} {render hs.toList}"
  logInfo m!"FLR TOTAL rows={flrRows.length + flrExtra.length} resolved={rows.size} live={nlive} headlines={flrHeadlines.length}"

#free_live_reach
'''


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_name(s: str) -> str:
    return "`" + ".".join(("«%s»" % p) if not re.match(r"^[A-Za-z_][A-Za-z0-9_'₀-₉]*$", p) else p
                          for p in s.split("."))


def module_of(path: str) -> str:
    return path[:-len(".lean")].replace("/", ".")


def gen(args):
    out, plants = "FreeLiveReach.lean", [CONTROL]
    i = 0
    while i < len(args):
        if args[i] == "--out":
            out = args[i + 1]; i += 2
        else:
            sys.exit(f"free_live_reach gen: unknown argument {args[i]}")
    rows, bad = fc.load_baseline(ROOT)
    if bad:
        for ln, msg in bad:
            print(f"  baseline line {ln}: {msg}")
        return 2
    for k in list(NOT_PER_POINT) + list(UNIFORM_REBUILD):
        if k not in rows:
            print(f"  {k}: named in NOT_PER_POINT / UNIFORM_REBUILD and not a baseline line")
            return 2
    keys = sorted(rows)
    heads = [n for _, n, _ in ht.HEADLINES]
    mods = sorted({module_of(k.split("::")[0]) for k in keys} | {module_of(p) for _, _, p in ht.HEADLINES}
                  | {STANDOFF})
    rebuilds = sorted(set(UNIFORM_REBUILD.values()))
    L = [f"import {m}" for m in mods]
    L.append("")
    L.append("/-- Generated by scripts/free_live_reach.py gen; do not edit or commit. -/")
    L.append("def flrRows : List (String × String) := [")
    L.append(",\n".join(f"  ({lean_str(k.split('::')[0])}, {lean_str(k.split('::')[1])})" for k in keys))
    L.append("]")
    L.append("def flrExtra : List (String × Lean.Name) := [")
    L.append(",\n".join(f"  ({lean_str('PLANT::' + p)}, {lean_name(p)})" for p in plants))
    L.append("]")
    L.append("def flrHeadlines : List Lean.Name := [" + ", ".join(lean_name(h) for h in heads) + "]")
    L.append("def flrRebuilds : List Lean.Name := [" + ", ".join(lean_name(r) for r in rebuilds) + "]")
    L.append(f"def flrControl : Lean.Name := {lean_name(CONTROL)}")
    L.append(ELAB)
    with open(out, "w", encoding="utf-8") as f:
        f.write("\n".join(L))
    classes = {k: rows[k][1] for k in keys}
    classes.update({"PLANT::" + p: "free" for p in plants})
    manifest = {"rows": len(keys) + len(plants), "headlines": heads, "imports": len(mods), "control": CONTROL,
                "classes": classes, "plants": plants, "not_per_point": NOT_PER_POINT,
                "uniform_rebuild": UNIFORM_REBUILD}
    with open(out + ".json", "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=1, ensure_ascii=False)
    print(f"free_live_reach gen: {out}: {len(keys)} baseline lines, {len(plants)} planted, {len(heads)} headlines, "
          f"{len(mods)} imports")
    return 0


ERR = re.compile(r":[0-9]+:[0-9]+: error(\([^)]*\))?:|^error: .*:[0-9]+:[0-9]+:")
ROW = re.compile(r"FLR ROW (\S+) name=(\S+) live=(\d+) ?(.*)$")
TOTAL = re.compile(r"FLR TOTAL rows=(\d+) resolved=(\d+) live=(\d+) headlines=(\d+)")
CTRL = re.compile(r"FLR CONTROL (\S+) reached-by=(\d+)")
REBUILD = re.compile(r"FLR REBUILD (\S+) reached-by=(\d+) ?(.*)$")

LIMITS = ("LIMITS: roots are the HEADLINES only (a frontier theorem that no headline uses reads not live); "
          "reach is constant reference over types and values, so a LIVE line may be held for a reason other than its "
          "bound (read its PATH); the population is the free-SHAPED baseline by text, so a per-point constant that is "
          "not free-shaped is not seen.")


def split_heads(s: str):
    return [h.strip() for h in s.split(",") if h.strip()]


def classify_log(text: str, manifest: dict, planted: bool = False):
    """(rc, report lines). rc 0 nothing owed, 1 a live per-point line is owed, 2 not a clean run of this scratch.
    The PLANT:: lines must read live in every reading; they enter the verdict only when `planted`."""
    out, bad = [], []
    exits = re.findall(r"^(?:saltbuild|flr-ci) EXIT=(\d+)$", text, re.M)
    if exits != ["0"]:
        bad.append(f"EXIT lines (saltbuild / flr-ci) {exits or 'none'}, want exactly one EXIT=0")
    if planted:
        for p in manifest.get("plants", []):
            out.append(f"PLANT: {p} is read as a baseline line of class free (red-first, --planted); its OWED is the "
                       f"plant, not a finding")
    nerr = sum(1 for ln in text.splitlines() if ERR.search(ln))
    if nerr:
        bad.append(f"{nerr} tagged error line(s)")
    if "FLR UNRESOLVED" in text:
        bad.append(f"{text.count('FLR UNRESOLVED')} baseline line(s) UNRESOLVED")
    if "FLR HEADLINE-MISSING" in text:
        bad.append(f"{text.count('FLR HEADLINE-MISSING')} headline(s) MISSING from the environment")
    c = CTRL.findall(text)
    if len(c) != 1 or c[0][0] != manifest["control"] or int(c[0][1]) < 1:
        bad.append(f"control {manifest['control']} did not read reached ({c or 'no CONTROL line'})")
    nhead = sum(1 for ln in text.splitlines() if "FLR HEADLINE " in ln)
    if nhead != len(manifest["headlines"]):
        bad.append(f"{nhead} HEADLINE lines, manifest {len(manifest['headlines'])}")
    rows = {}
    for ln in text.splitlines():
        m = ROW.search(ln)
        if m:
            rows[m.group(1)] = (m.group(2), int(m.group(3)), split_heads(m.group(4)))
    totals = TOTAL.findall(text)
    if len(totals) != 1:
        bad.append(f"{len(totals)} TOTAL lines, want 1")
    else:
        n, r, lv, h = map(int, totals[0])
        if n != manifest["rows"] or r != manifest["rows"] or len(rows) != manifest["rows"]:
            bad.append(f"TOTAL rows={n} resolved={r}, {len(rows)} ROW lines, manifest {manifest['rows']}")
        if lv != sum(1 for v in rows.values() if v[1] > 0):
            bad.append(f"TOTAL live={lv} disagrees with the ROW lines")
    rebuild_in = {}
    for ln in text.splitlines():
        m = REBUILD.search(ln)
        if m:
            rebuild_in[m.group(1)] = set(split_heads(m.group(3)))
    for p in manifest.get("plants", []):
        got = rows.get("PLANT::" + p)
        if not got or got[1] < 1:
            bad.append(f"the plant PLANT::{p} did not read live ({got[1] if got else 'no ROW line'}): "
                       f"the walk cannot see a live line")
    owed, excused = [], []
    for key, (name, nlive, heads) in sorted(rows.items()):
        if nlive == 0 or (key.startswith("PLANT::") and not planted):
            continue
        cls = manifest["classes"].get(key, "?")
        if key in manifest.get("not_per_point", {}):
            excused.append(f"  LIVE not-per-point {key} ({cls}) in {', '.join(heads)}: "
                           f"{manifest['not_per_point'][key]}")
            continue
        rb = manifest.get("uniform_rebuild", {}).get(key)
        if rb and set(heads) <= rebuild_in.get(rb, set()):
            excused.append(f"  LIVE rebuilt {key} ({cls}) in {', '.join(heads)}: its uniform form {rb} is in each")
            continue
        why = f"; its rebuild {rb} is not in every one" if rb else ""
        owed.append(f"  OWED {key} ({cls}) = {name}: in the closure of {', '.join(heads)}{why}")
    real = {k: v for k, v in rows.items() if not k.startswith("PLANT::")}
    nl = sum(1 for v in real.values() if v[1] > 0)
    out.append(f"TOTAL baseline lines walked={len(real)} headlines={nhead} LIVE={nl} OWED={len(owed)} "
               f"(control {manifest['control']} reached by {c[0][1] if c else 0}; plant live in "
               f"{rows.get('PLANT::' + manifest['control'], ('', 0))[1]})")
    out += owed + excused
    plant_names = {rows[k][0] for k in rows if k.startswith("PLANT::")}
    for ln in text.splitlines():
        if "FLR PATH " in ln and (planted or ln[ln.index("FLR PATH ") + 9:].split(" ")[0] not in plant_names):
            out.append("  " + ln[ln.index("FLR PATH "):])
    out.append(LIMITS)
    if bad:
        return 2, ["NOT A CLEAN RUN: " + b for b in bad] + out
    return (1 if owed else 0), out


def parse(args):
    # Every failure to READ (no log, no manifest, a manifest that is not JSON, a bad argument) is rc 2, never
    # rc 1: rc 1 is the OWED code, and an instrument failure must not read as a finding (math's LOW-1 on #958).
    usage = "free_live_reach parse: LOG [--manifest FILE] [--report-only] [--planted]"
    if not args:
        print("NOT A CLEAN RUN: " + usage)
        return 2
    log, man, report_only, planted = args[0], "FreeLiveReach.lean.json", False, False
    i = 1
    while i < len(args):
        if args[i] == "--manifest" and i + 1 < len(args):
            man = args[i + 1]; i += 2
        elif args[i] == "--report-only":
            report_only = True; i += 1
        elif args[i] == "--planted":
            planted = True; i += 1
        else:
            print(f"NOT A CLEAN RUN: a bad argument {args[i]!r}; " + usage)
            return 2
    try:
        text = open(log, encoding="utf-8", errors="replace").read()
        manifest = json.load(open(man, encoding="utf-8"))
        rc, lines = classify_log(text, manifest, planted)
    except (OSError, ValueError, KeyError, TypeError) as e:
        rc, lines = 2, [f"NOT A CLEAN RUN: cannot read the log or the manifest ({type(e).__name__}: {e})", LIMITS]
    print("\n".join(lines))
    print(f"free_live_reach parse{' --planted' if planted else ''}: rc {rc}"
          + (" (REPORT-ONLY: exit 0)" if report_only else ""))
    return 0 if report_only else rc


def self_test():
    fails = []

    def check(what, ok):
        print(("ok   " if ok else "FAIL ") + what)
        if not ok:
            fails.append(what)

    P = "PLANT::" + CONTROL
    man = {"rows": 4, "headlines": ["H.a", "H.b"], "control": CONTROL, "plants": [CONTROL],
           "classes": {"A.lean::x": "free", "A.lean::y": "free", "B.lean::z": "unread", P: "free"},
           "not_per_point": {}, "uniform_rebuild": {}}
    good = ("x.lean:9:0: info: FLR HEADLINE H.a closure=10\n"
            f"x.lean:9:0: info: FLR PATH {CONTROL} <- H.a: H.a, {CONTROL}\n"
            "x.lean:9:0: info: FLR HEADLINE H.b closure=12\n"
            f"x.lean:9:0: info: FLR CONTROL {CONTROL} reached-by=1 H.a\n"
            "x.lean:9:0: info: FLR ROW A.lean::x name=A.x live=0 \n"
            "x.lean:9:0: info: FLR ROW A.lean::y name=A.y live=0 \n"
            "x.lean:9:0: info: FLR ROW B.lean::z name=B.z live=0 \n"
            f"x.lean:9:0: info: FLR ROW {P} name={CONTROL} live=1 H.a\n"
            "x.lean:9:0: info: FLR TOTAL rows=4 resolved=4 live=1 headlines=2\n"
            "saltbuild EXIT=0\n")
    rc, out = classify_log(good, man)
    check("a clean log with nothing live reads rc 0, and the plant stays out of the verdict",
          rc == 0 and not any("OWED" in o and "PLANT" in o for o in out) and not any("FLR PATH" in o for o in out))
    rc, out = classify_log(good, man, planted=True)
    check("the same log --planted reads rc 1, OWED naming the plant, with the PLANT banner",
          rc == 1 and any(f"OWED {P}" in o for o in out) and out[0].startswith("PLANT: " + CONTROL))
    live = good.replace("name=A.y live=0 ", "name=A.y live=1 H.b").replace("live=1 headlines", "live=2 headlines")
    rc, out = classify_log(live, man)
    check("a live per-point line reads rc 1 and names it", rc == 1 and any("OWED A.lean::y" in o for o in out))
    m2 = dict(man, not_per_point={"A.lean::y": "a limit inside its ∃"})
    check("a live line listed NOT_PER_POINT reads rc 0", classify_log(live, m2)[0] == 0)
    m3 = dict(man, uniform_rebuild={"A.lean::y": "U.u"})
    check("a declared rebuild in the same closure reads rc 0",
          classify_log(live + "x.lean:9:0: info: FLR REBUILD U.u reached-by=1 H.b\n", m3)[0] == 0)
    check("a declared rebuild NOT in that closure reads rc 1",
          classify_log(live + "x.lean:9:0: info: FLR REBUILD U.u reached-by=1 H.a\n", m3)[0] == 1)
    check("a plant that did not read live reads rc 2 (the walk sees nothing)",
          classify_log(good.replace(f"name={CONTROL} live=1 H.a", f"name={CONTROL} live=0 ")
                       .replace("live=1 headlines", "live=0 headlines"), man)[0] == 2)
    check("EXIT=1 reads rc 2", classify_log(good.replace("EXIT=0", "EXIT=1"), man)[0] == 2)
    check("a CI exit line reads as the wrapper's", classify_log(good.replace("saltbuild EXIT", "flr-ci EXIT"), man)[0] == 0)
    check("two exit lines read rc 2", classify_log(good + "flr-ci EXIT=0\n", man)[0] == 2)
    check("no exit line reads rc 2", classify_log(good.replace("saltbuild EXIT=0\n", ""), man)[0] == 2)
    check("a tagged error (lean order) reads rc 2",
          classify_log(good + "x.lean:3:4: error(lean.unknownIdentifier): no\n", man)[0] == 2)
    check("a tagged error (lake order) reads rc 2", classify_log(good + "error: x.lean:3:4: no\n", man)[0] == 2)
    check("a control not reached reads rc 2",
          classify_log(good.replace("reached-by=1 H.a", "reached-by=0 "), man)[0] == 2)
    check("a missing control line reads rc 2",
          classify_log("\n".join(l for l in good.split("\n") if "CONTROL" not in l), man)[0] == 2)
    check("an UNRESOLVED line reads rc 2", classify_log(good + "x: info: FLR UNRESOLVED A.lean::w hits=0\n", man)[0] == 2)
    check("a missing ROW line reads rc 2",
          classify_log(good.replace("x.lean:9:0: info: FLR ROW B.lean::z name=B.z live=0 \n", ""), man)[0] == 2)
    check("a missing HEADLINE line reads rc 2",
          classify_log(good.replace("x.lean:9:0: info: FLR HEADLINE H.b closure=12\n", ""), man)[0] == 2)
    check("a TOTAL live count that disagrees reads rc 2",
          classify_log(good.replace("live=1 headlines", "live=2 headlines"), man)[0] == 2)
    import contextlib
    import io
    import tempfile

    def parse_rc(argv):
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                rc = parse(argv)
        except BaseException as e:  # a crash or a sys.exit is this arm's FAIL, whatever its code
            return ("crash", f"{type(e).__name__}: {e}")
        return (rc, buf.getvalue())

    with tempfile.TemporaryDirectory() as td:
        lg, mf, bad = os.path.join(td, "flr.log"), os.path.join(td, "m.json"), os.path.join(td, "bad.json")
        open(lg, "w", encoding="utf-8").write(good)
        json.dump(man, open(mf, "w", encoding="utf-8"))
        open(bad, "w", encoding="utf-8").write("{not json")
        r = parse_rc([lg, "--manifest", mf])
        check("parse of a clean log and manifest on disk reads rc 0", r[0] == 0)
        nolog = os.path.join(td, "absent.log")
        outs = [parse_rc([nolog, "--manifest", mf]), parse_rc([nolog, "--manifest", mf, "--planted"]),
                parse_rc([lg, "--manifest", os.path.join(td, "absent.json")]), parse_rc([lg, "--manifest", bad]),
                parse_rc([lg, "--manifest"]), parse_rc([lg, "--bogus"]), parse_rc([])]
        check("a missing log, a missing or non-JSON manifest, or a bad argument reads rc 2 NOT A CLEAN RUN, never 1",
              all(o[0] == 2 and "NOT A CLEAN RUN" in o[1] for o in outs))
        import subprocess
        lg_bad = os.path.join(td, "live.log")
        open(lg_bad, "w", encoding="utf-8").write(live)
        c_ok = subprocess.run([sys.executable, os.path.abspath(__file__), "parse", lg, "--manifest", mf], capture_output=True, text=True).returncode
        c_bad = subprocess.run([sys.executable, os.path.abspath(__file__), "parse", lg_bad, "--manifest", mf], capture_output=True, text=True).returncode
        check(f"CLI verdict: parse clean -> rc 0, live per-point -> rc 1 (got {(c_ok, c_bad)})", (c_ok, c_bad) == (0, 1))
    print("free_live_reach self-test: " + ("PASS" if not fails else f"FAIL ({len(fails)})"))
    return 1 if fails else 0


def main(argv):
    if argv[:1] == ["--self-test"]:
        return self_test()
    if argv[:1] == ["gen"]:
        return gen(argv[1:])
    if argv[:1] == ["parse"]:
        return parse(argv[1:])
    sys.exit(__doc__)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
