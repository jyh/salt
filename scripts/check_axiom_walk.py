#!/usr/bin/env python3
"""Asks Lean on which axioms every declaration under Salt/ rests, whether or not an audit line or a blueprint card asks for it.

  python3 scripts/check_axiom_walk.py               the tracked files under Salt/ and Salt.lean, after a build
  python3 scripts/check_axiom_walk.py --self-test   small modules with one planted fault each; every fault must be found

scripts/axiom_walk.lean does the walk: from every constant stored in the compiled files through all that it uses, in a type, a
value or a proof, down through mathlib and Lean's own library. This script judges the one line of JSON that the walk prints. It
fails (rc 1) when a declaration rests on an axiom other than propext, Classical.choice and Quot.sound, or is such an axiom; when
the walk did not see every file; when it found no constant; or when it could not find a constant that another one uses.

It runs on a hosted runner only (GITHUB_ACTIONS=true) and refuses elsewhere (rc 2): the walk imports every compiled file of the
tree in one process, and the memory that this takes is not yet measured. Each run prints its time and the most memory it held.

What it does not see: an `example` (Lean stores none); a proof that Lean was told not to check (`debug.skipKernelTC`, or a program
that adds a declaration past the kernel), for the compiled files are believed and not checked again; a file that is not tracked;
SaltC1, which has its own workflow. It does not judge what a statement means.

The walk and the planted faults come from github.com/jyh/saltworks (scripts/axiom_walk.lean, scripts/check_lean_build.py).
"""
import json
import os
import pathlib
import resource
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
USUAL = "propext, Classical.choice, Quot.sound"
WALK = "scripts/axiom_walk.lean"


def judge_walk(walk, files, on_purpose=None):
    """(problems, summary) for what the walk printed about `files`; `on_purpose` is {file: {declaration: axiom}}, empty for this tree."""
    bad = []
    if walk["modules"] != len(files):
        bad.append(f"the walk saw {walk['modules']} of {len(files)} files")
    if not walk["constants"]:
        bad.append("the walk found no constant in the compiled files: nothing was checked")
    if walk["missing"]:
        bad.append(f"the walk could not find {len(walk['missing'])} constant(s) that others use, first {walk['missing'][0]}")
    meant = {(axiom, name, f) for f, names in (on_purpose or {}).items() for name, axiom in names.items()}
    found = [(axiom, name, m.replace(".", "/") + ".lean") for axiom, resting in walk["axioms"].items() for name, m in resting]
    for axiom in walk["axioms"]:
        more = [f"{name} ({f})" for a, name, f in found if a == axiom and (a, name, f) not in meant]
        if more:
            bad.append(f"{len(more)} declaration(s) rest on {axiom}: {', '.join(more[:5])}{', ...' if len(more) > 5 else ''}")
    for axiom, name, f in sorted(meant - set(found)):
        bad.append(f"{name} of {f} is meant to rest on {axiom}, and the walk does not find it there")
    return bad, f"{walk['constants']} constants in them, {walk['walked']} walked with those that they use"


def run_walk(files, lean=("lake", "env", "lean"), env=None):
    """What the walk of `files` printed, or None (its own words are then on the screen)."""
    start = time.time()
    run = subprocess.run([*lean, "--run", WALK, *files], cwd=ROOT, capture_output=True, text=True, env=env)
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / (2**20 if sys.platform == "darwin" else 2**10)
    print(f"the walk: rc {run.returncode}, {time.time() - start:.0f} s, at most {peak:.0f} MB resident in one child of this script "
          "(the compiled files that it maps are counted)")
    try:
        return json.loads(run.stdout) if run.returncode == 0 else print((run.stdout + run.stderr)[-3000:])
    except ValueError:
        return print((run.stdout + run.stderr)[-3000:])


# Small modules, each with one fault that no audit line names, and one without. Twin1 and Twin2 hold the same two statements, and
# each proves one of them: Lean's import keeps one proof of each and says nothing.
PLANTS = {
    "Clean": "theorem clean (p : Prop) : p ∨ ¬p := Classical.em p\npartial def loop (n : Nat) : Nat := loop (n + 1)\n"
             "unsafe def wild (n : Nat) : Nat := wild (n + 1)\ninductive Tree | leaf | node (l r : Tree)\n"
             "def half (n : Nat) : Nat := if _ : n = 0 then 0 else half (n / 2)\ntermination_by n\ndecreasing_by omega\n"
             "theorem half_zero : half 0 = 0 := by unfold half; rfl\n",
    "Native": "theorem native : (10 : Nat) < 20 := by native_decide\n",
    "Axiom": "axiom bad : (1 : Nat) = 2\n",
    "Uses": "import Axiom\ndef inValue : Nat := (fun _ : (1 : Nat) = 2 => 0) bad\ntheorem inType : inValue = inValue := rfl\n"
            "theorem inProof : (1 : Nat) = 2 := bad\ninductive InConstructor | mk (h : inValue = 0)\ntheorem sound : (1 : Nat) = 1 := rfl\n",
    "Quiet": "set_option warn.sorry false in\ntheorem quiet : (1 : Nat) = 2 := sorry\n",
    "Twin1": "theorem twinA : (1 : Nat) = 1 := rfl\nset_option warn.sorry false in\ntheorem twinB : (2 : Nat) = 2 := sorry\n",
    "Twin2": "set_option warn.sorry false in\ntheorem twinA : (1 : Nat) = 1 := sorry\ntheorem twinB : (2 : Nat) = 2 := rfl\n",
    "Parts": "module\nset_option warn.sorry false in\npublic theorem parts : (1 : Nat) = 2 := sorry\n",
}
PLANTED = {
    "Native": {"native"}, "Axiom": {"bad"}, "Uses": {"inValue", "inType", "inProof", "InConstructor"}, "Quiet": {"quiet"},
    "Twin1": {"twinA", "twinB"}, "Twin2": {"twinA", "twinB"}, "Parts": {"parts"},
}


def self_test():
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp).resolve()
        env = {**os.environ, "LEAN_PATH": str(d)}
        for name, text in PLANTS.items():
            src = d / f"{name}.lean"
            src.write_text(text, encoding="utf-8")
            subprocess.run(["lean", f"--root={d}", "-o", src.with_suffix(".olean"), "-i", src.with_suffix(".ilean"), src], env=env, check=True)
        walk = run_walk([name + ".lean" for name in PLANTS], ("lean",), env)
    if walk is None:
        print("FAIL  the walk of the planted modules did not end")
        return 1
    # by module; a name with a dot is one that Lean made beside a declaration (an inductive's recursor, the axiom of `native_decide`)
    resting = [(name, module) for found in walk["axioms"].values() for name, module in found]
    found = {m: {name for name, module in resting if module == m and "." not in name} for _, m in resting}
    red = 0
    for name in PLANTS:
        ok = found.get(name) == PLANTED.get(name)
        red += not ok
        print(("ok    " if ok else "FAIL  ") + name + ("" if ok else f": found {found.get(name)}, planted {PLANTED.get(name)}"))
    bad, summary = judge_walk(walk, [name + ".lean" for name in PLANTS], {"Quiet.lean": {"quiet": "sorryAx"}})
    ok = len(bad) == 3 and not any("quiet" in b for b in bad)
    red += not ok
    print(("ok    " if ok else "FAIL  ") + "the three axioms are three problems, without the one that is meant" + ("" if ok else f": {bad}"))
    short, _ = judge_walk({**walk, "modules": walk["modules"] - 1}, [name + ".lean" for name in PLANTS], {"Quiet.lean": {"quiet": "sorryAx"}})
    ok = len(short) == 4 and short[0].startswith("the walk saw ")
    red += not ok
    print(("ok    " if ok else "FAIL  ") + "a walk that saw one file fewer is a problem" + ("" if ok else f": {short}"))
    with tempfile.TemporaryDirectory() as td:
        bdir = pathlib.Path(td) / "bin"
        bdir.mkdir()
        (bdir / "git").write_text("#!/bin/sh\nprintf 'Salt.lean\\0Salt/A.lean\\0'\n", encoding="utf-8")
        (bdir / "git").chmod(0o755)
        lstub = bdir / "lake"
        cenv = {**os.environ, "GITHUB_ACTIONS": "true", "PATH": f"{bdir}{os.pathsep}{os.environ.get('PATH', '')}"}
        ok_j = json.dumps({"modules": 2, "constants": 1, "walked": 1, "missing": [], "axioms": {}})
        bad_j = json.dumps({"modules": 2, "constants": 1, "walked": 1, "missing": [], "axioms": {"sorryAx": [["bad", "Salt.A"]]}})
        lstub.write_text("#!/bin/sh\nprintf '%s\\n' '" + ok_j + "'\n", encoding="utf-8")
        lstub.chmod(0o755)
        c_ok = subprocess.run([sys.executable, os.path.abspath(__file__)], env=cenv, capture_output=True, text=True).returncode
        lstub.write_text("#!/bin/sh\nprintf '%s\\n' '" + bad_j + "'\n", encoding="utf-8")
        lstub.chmod(0o755)
        c_bad = subprocess.run([sys.executable, os.path.abspath(__file__)], env=cenv, capture_output=True, text=True).returncode
    cli_ok = (c_ok, c_bad) == (0, 1)
    red += not cli_ok
    print(("ok    " if cli_ok else "FAIL  ") + f"CLI verdict: clean walk -> rc 0, sorryAx walk -> rc 1" + ("" if cli_ok else f": got {(c_ok, c_bad)}"))
    print(f"check_axiom_walk self-test: {len(PLANTS) + 3 - red} of {len(PLANTS) + 3}; {summary}")
    return 1 if red else 0


def main(argv):
    if os.environ.get("GITHUB_ACTIONS") != "true":
        print("check_axiom_walk: REFUSED (rc 2): this runs on a hosted runner only. The walk imports every compiled file of the tree in one "
              "process and its memory is not yet measured; read the last run of the `Axiom walk` workflow instead.", file=sys.stderr)
        return 2
    if argv == ["--self-test"]:
        return self_test()
    if argv:
        sys.exit(__doc__)
    listed = subprocess.run(["git", "ls-files", "-z", "--", "Salt.lean", "Salt/"], cwd=ROOT, capture_output=True, text=True, check=True)
    files = sorted(f for f in listed.stdout.split("\0") if f.endswith(".lean"))
    if len(files) < 2:
        print(f"PROBLEM: git lists {len(files)} tracked .lean file(s) under Salt/ with Salt.lean: a walk of nothing is not a pass")
        return 1
    walk = run_walk(files)
    if walk is None:
        print("PROBLEM: the walk did not end, or what it printed is not its one line")
        return 1
    bad, summary = judge_walk(walk, files)
    for b in bad:
        print(f"PROBLEM: {b}")
    print(f"check_axiom_walk: {'RED' if bad else 'GREEN'}: {len(files)} tracked files under Salt/ with Salt.lean, {summary}"
          + ("" if bad else f"; no declaration in them rests on an axiom beyond {USUAL}, and none is one"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
