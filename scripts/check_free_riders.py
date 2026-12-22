#!/usr/bin/env python3
"""check_free_riders.py -- a statement that one of its own constants can satisfy is listed, and a new one is refused.

THE CLASS. `theorem t : ∃ K : ℝ, 0 < K ∧ (e^(-100) ≤ K → P)` exports only the sign of K. A witness K < e^(-100) makes
the antecedent false, so the statement holds whatever P says: its proof may build the K it wants, and the statement
does not export it. scripts/check_free_constants.py reads a constant that is the LAST quantifier; here the constant is
bound first and is used in an antecedent of the body, which that gate does not see.

WHAT IS READ. Every tracked .lean file under Salt/ and SaltC1/, as TEXT, with check_free_constants.py's reader: each
`theorem` and `lemma`, its statement after the first colon outside brackets. The statement is walked from the left:
`∀` binders, antecedents, `∃` binders, and each conjunct of an `∃` body. Two shapes, for a constant v bound by an `∃`:
  RIDER  an antecedent in the scope of v is a plain relation with v on one side (`E ≤ v`, `v ≤ E`, `<`, `≥`, `>`), and
         names no variable bound by a `∀` after v (that is the ordinary threshold `∃ x₀, ∀ x, x₀ ≤ x → …`; a
         function-valued v is read even so, because a function can be taken large at every argument).
  ORDER  an antecedent is `w ≤ v`, `w < v`, `v ≤ w` or `v < w` for a variable w bound by a `∀` after v; a later
         antecedent H names w and is more than a sign condition; what follows H does not name w; and everything H
         names besides w was chosen before v or together with it, with no `∀` between. `∃ δ₀ R, 0 < δ₀ ∧ ∀ δ ≤ δ₀,
         Door R δ → P`: at a fixed R the door may fail for small δ, and then a small δ₀ satisfies the statement.
  A bound on v in the rider's own direction, written as a conjunct beside it (`1/4 ≤ v` beside `E ≤ v`), takes v out
  of both shapes. A sign condition (`0 < v`, `0 ≤ v`) is not such a bound.
A statement of either shape is RIDER-SHAPED. That is a shape, not a verdict.

THE BASELINE  scripts/free_riders_baseline.tsv, one rider-shaped statement per line, TAB-separated:
    <tracked .lean path>::<declaration name>  shape  class
  shape: `rider`, `order` or `rider+order`. class:
    free      a lemma of the corpus proves the statement's exact type from a choice of its constants. The line above
              reads `# kernel: <path>::<lemma>`, and the lemma's statement must hold `type_of% @<declaration name>`;
    unread    rider-shaped, not yet read by a person. Not a verdict either way;
    ordinary  read by a person: that constant alone does not satisfy the statement. The line above reads
              `# read: <why>`.
  The file is the census of main at its birth. It shrinks when a statement is re-stated or deleted.

REFUSALS (each printed with its class; exit 1):
  NEW-RIDER-SHAPED  a rider-shaped statement with no baseline line. Export the bound the rider asks for (a conjunct
                    beside it), or put the constant before the variables; or, when the shape is intended, add its line.
  STALE-BASELINE    a baseline line whose statement is no longer rider-shaped at that path and name: delete the line.
  BAD-BASELINE      a malformed line, an unknown shape or class, a key listed twice, a shape that differs from the one
                    read, a class whose comment is missing, or a `# kernel:` lemma that is not there or does not hold
                    the statement's `type_of%`.
  DUPLICATE-KEY     two rider-shaped statements of one file share a name.

DECLARED LIMITS (printed beside every verdict):
  * TEXT, not elaboration: check_free_constants.py's reading limits hold here too. A rider inside a definition, under a
    disjunction, a negation or an iff, or in an antecedent that is not a plain relation is not seen.
  * Any written bound on v in the rider's direction, however weak, takes v out of the shape.
  * The shape does not say the statement is free: the rider's other side may depend on v's partners, or H may hold for
    every w. THIS GATE kernel-checks no class: it reads that the `# kernel:` lemma is there and names the statement, and
    the lemma's own build checks the rest.
  * A baselined statement edited into another rider-shaped statement of the same shape keeps its line.

Exit: 0 clean, 1 findings, 2 usage or an input that cannot be read.
Usage: check_free_riders.py [--root DIR] [--list] [--explain] [--self-test]
  --list     print the rider-shaped statements read, in the baseline's first two columns
  --explain  the same, with the constant and the antecedent that make each one rider-shaped
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_free_constants as fc  # noqa: E402  (its reader, reused, not forked)

BASELINE = "scripts/free_riders_baseline.tsv"
SHAPES = ("rider", "order", "rider+order")
CLASSES = ("free", "unread", "ordinary")
IDENT = r"[^\W\d][\w'₀-₉]*"
REL = re.compile(r"\s(≤|<|≥|>)\s")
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


def binders(text):
    """([(name, is a function)], [relation written in the binder]) of a `∀` or `∃` binder text."""
    out, rels, depth, start, groups, rest = [], [], 0, 0, [], []
    for i, ch in enumerate(text):
        if ch in fc.OPEN:
            if depth == 0:
                start = i
            depth += 1
        elif ch in fc.CLOSE:
            depth -= 1
            if depth == 0 and text[start] in "({":
                groups.append(text[start + 1:i])
        elif depth == 0:
            rest.append(ch)
    if not groups or re.match(r"\s*" + IDENT, "".join(rest)):
        groups = [text]                                     # `C : ℝ`, `x ≥ x₀`, `ξ ∈ S`, `x y`
    for g in groups:
        c = fc.split_top(g, ":")
        head, ty = (g, "") if c is None else (g[:c], g[c + 1:])
        m = re.match(r"^\s*(" + IDENT + r"(?:\s+" + IDENT + r")*)\s*([≤<≥>])\s*(.+)$", head, re.S)
        if m:
            got = m.group(1).split()
            rels += [f"{n} {m.group(2)} {m.group(3).strip()}" for n in got]
        else:
            got = re.split(r"[∈⊆]", head)[0].split()
        out += [(n, "→" in ty) for n in got if re.fullmatch(IDENT, n) and n != "_"]
    return out, rels


def is_sign(small, v):
    """`0 ≤ v` and `0 < v`, also with a type ascription on the 0."""
    return re.fullmatch(r"\(?\s*0\s*(:[^()]*)?\)?", small) is not None


def walk(text, scope, exported, ants, out):
    """Walk one proposition. scope: [(kind 'A'|'E', name, is a function)] in binding order; exported: [(small, large)]
    conjuncts beside and above; ants: [(antecedent, scope length when met)]; out: {(shape, v, antecedent)}."""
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
                    judge(ants, scope, exported, t, out)
                continue
            conj = fc.split_all_top(fc.unparen(t), "∧")
            # `A ∧ B ∧ ∀ x, P ∧ Q` and `A ∧ B → C`: a quantifier or an arrow takes the rest of the text
            parts = []
            for i, c in enumerate(conj):
                if c.strip().lstrip("¬ ")[:1] in ("∀", "∃"):
                    parts.append("∧".join(conj[i:]))
                    break
                parts.append(c)
            if fc.split_top(fc.unparen(t), "→") is not None and not any(p.strip().lstrip("¬ ")[:1] in ("∀", "∃") for p in parts):
                parts = [t]
            here = exported + [r for r in (relation(x) for x in rels + parts) if r]
            for p in parts:
                if relation(p) is None and not p.strip().startswith("¬"):
                    walk(p, scope, here, ants, out)
            return
        a = fc.split_top(t, "→")
        if a is None:
            for c in (fc.split_all_top(t, "∧") if fc.top_has(t, "∧") else []):
                if re.search(r"[∀∃→]", c):
                    walk(c, scope, exported, ants, out)
            return
        for c in fc.split_all_top(fc.unparen(t[:a]), "∧"):
            ants.append(" ".join(c.split()))
            judge(ants, scope, exported, t[a + 1:], out)
        t = t[a + 1:].strip()


def free_side(v, side, exported):
    """True when no exported conjunct bounds v on that side by more than its sign."""
    for small, large in exported:
        if side == "lower" and names(v, large) and not is_sign(small, v):
            return False
        if side == "upper" and names(v, small):
            return False
    return True


def judge(ants, scope, exported, rest, out):
    """Read the newest antecedent: is it a rider on an `∃`-bound v, or the H of an ORDER shape?"""
    ant = ants[-1]
    pos = {}
    for i, (_k, n, _f) in enumerate(scope):
        pos[n] = i                                          # the innermost binding of a name wins
    ev = [(n, i, scope[i][2]) for n, i in pos.items() if scope[i][0] == "E"]
    r = relation(ant)
    if r:
        for v, i, fun in ev:
            later = [n for n, j in pos.items() if j > i and scope[j][0] == "A"]
            if not fun and any(names(n, ant) for n in later):
                continue
            for side, mine, other in (("lower", r[1], r[0]), ("upper", r[0], r[1])):
                if names(v, mine) and not names(v, other) and free_side(v, side, exported):
                    out.add(("rider", v, ant))
    for past in ants[:-1]:
        q = relation(past)
        if not q:
            continue
        for v, i, _fun in ev:
            for side, mine, w in (("lower", q[1], q[0]), ("upper", q[0], q[1])):
                w = fc.unparen(w)
                if fc.unparen(mine) != v or w not in pos or scope[pos[w]][0] != "A" or pos[w] < i:
                    continue
                if not names(w, ant) or names(w, rest) or not free_side(v, side, exported):
                    continue
                if r and (is_sign(r[0], w) and r[1] == w):
                    continue
                used = [pos[n] for n in pos if n not in (v, w) and names(n, ant) and pos[n] > i]
                if any(scope[j][0] == "A" or any(scope[m][0] == "A" for m in range(i, j)) for j in used):
                    continue
                out.add(("order", v, ant))


def rider_shape(sig):
    """(shape or None, sorted reasons) for the text after a theorem's name."""
    _b, concl = fc.statement(sig)
    if concl is None or "∃" not in concl:
        return None, []
    out = set()
    walk(concl, [], [], [], out)
    got = {s for s, _v, _a in out}
    return ("+".join(s for s in ("rider", "order") if s in got) or None), sorted(out)


def read_tree(root):
    """-> ({key: (shape, line, reasons)}, [duplicate keys], files read, theorems read)."""
    found, dups, n_thm = {}, [], 0
    files = fc.tracked(root)
    for f in files:
        try:
            with open(os.path.join(root, f), encoding="utf-8") as fh:
                text = fh.read()
        except OSError as e:
            print(f"check_free_riders: cannot read {f}: {e}", file=sys.stderr)
            sys.exit(2)
        for name, line, sig in fc.theorems(fc.strip_comments(text)):
            n_thm += 1
            shape, why = rider_shape(sig)
            if shape:
                key = f"{f}::{name}"
                if key in found:
                    dups.append((key, line))
                else:
                    found[key] = (shape, line, why)
    return found, dups, len(files), n_thm


def kernel_lemma(root, ref, target):
    """None when `ref` (`path::lemma`) is a tracked lemma whose statement holds `type_of% @target`; else what is wrong."""
    path, _, lemma = ref.partition("::")
    if path not in fc.tracked(root):
        return f"`{path}` is not a tracked file"
    with open(os.path.join(root, path), encoding="utf-8") as fh:
        hits = [sig for n, _l, sig in fc.theorems(fc.strip_comments(fh.read())) if n == lemma]
    if not hits:
        return f"`{path}` has no theorem `{lemma}`"
    said = re.findall(r"type_of%\s*@?([\w.'₀-₉]+)", fc.statement(hits[0])[1] or "")
    return None if any(x.split(".")[-1] == target for x in said) else f"`{lemma}` does not state `type_of% @{target}`"


def load_baseline(root, kernels=True):
    """-> ({key: (shape, class, line number)}, [(line number, message)]). `kernels=False` parses only: the `# kernel:`
    lemma is not looked up. The catalogues read the file that way; this gate's own run looks every lemma up."""
    rows, bad, above = {}, [], ""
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
            wrong = kernel_lemma(root, note[len(want):].strip(), c[0].split("::")[1])
            if wrong:
                bad.append((i, f"{c[0]}: the `# kernel:` lemma: {wrong}"))
    return rows, bad


LIMITS = [
    "  LIMITS: text, not elaboration (check_free_constants.py's reading limits hold); a rider inside a definition, under a",
    "    disjunction, a negation or an iff is not seen; any written bound on the constant in the rider's direction, however",
    "    weak, takes it out; the shape is not a verdict, and this gate kernel-checks no class (it reads that a `# kernel:`",
    "    lemma is there and names the statement); a baselined statement edited into another of the same shape keeps its line.",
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
theorem in_proof (X : ℝ) : f X ≤ g X := by
  have h : ∃ K : ℝ, 0 < K ∧ (2 ≤ K → P) := sorry
  exact foo
end Fx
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
    arm("O1 δ₀ chosen together with the regime, also as a bounded binder, or under an outer one: order",
        S("door_only", "door_bb", "door_outer"), ("order",) * 3)
    arm("O2 a `∀` between δ₀ and the regime, or the regime chosen after δ: not rider-shaped", S("budget_head", "regime_last"), (None, None))
    arm("O3 δ₀ bounded below by a conjunct, a conclusion that names δ, H a sign condition alone, and H without δ: not rider-shaped",
        S("pinned", "uniform", "sign_only", "h_without_w"), (None,) * 4)
    arm("O4 the regime in a second `∃` with no `∀` between; the large side (`N₀ ≤ n`)", S("two_exists", "large_side"), ("order", "order"))
    arm("O5 H written as a `∀` statement", S("door_written"), ("order",))
    arm("O6 H names a variable of a `∀` after δ₀", S("other_variable"), (None,))
    arm("B1 both shapes at once", S("both"), ("rider+order",))
    arm("P1 an `∃` in the proof, in a docstring and in an `example` is not read", (shapes.get("in_proof"), "in_prose" in shapes, len(shapes)), (None, False, 40))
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
