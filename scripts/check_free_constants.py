#!/usr/bin/env python3
"""check_free_constants.py -- a theorem whose real constant is its LAST quantifier is listed, and a new one is refused.

THE CLASS. `theorem t (X : ℝ) … : ∃ C : ℝ, 0 ≤ C ∧ A X ≤ B X + C` chooses C after X. Whatever A and B are, a large
C satisfies it: the statement says nothing of order 1, although its proof may have found one C for every X and its
docstring may say "O(1)". The honest form puts the constant outside: `∃ C, 0 ≤ C ∧ ∀ X, … → A X ≤ B X + C`. The
kernel accepts both; only the second can be consumed for its content. The vacuity census (scripts/vacuity_census.py)
does not read this class: it counts hypothesis bundles nobody inhabits, and here the hypotheses are fine and the
CONCLUSION is free.

WHAT IS READ. Every tracked .lean file under Salt/ and SaltC1/, as TEXT: comments blanked (block comments nest),
each `theorem` and `lemma` from its name to its `:=`, the statement after the first colon outside brackets.
  LAST    the conclusion (leading `∀ …,` binders and hypothesis arrows passed) opens with `∃`, the statement has at
          least one binder, and the body of that `∃` is not uniform: no `∀` stands in it outside brackets, and no
          bracketed conjunct of it holds a `∀` with no premise before it. A `∀` deeper inside (under a premise, in a `Finset.filter`) does
          not count; until 2026-12-21 it did, and ten free statements passed unseen.
  NESTED  the statement is not LAST, and its innermost `∃` stands under a `∀` of the conclusion, with a body that
          is not uniform in the same sense, every conjunct of which names a witness.
  In both: every written type of the `∃` binders is ℝ (one is written), and SOME witness has no conjunct that bounds
  it. A conjunct bounds `v` when, at bracket depth 0, it is `v ≤ …`, `v < …`, `v = …`, `… = v`, `|v| ≤ …`, `|v| < …`,
  or an equation that mentions v; or when it is the same upper bound written the other way round, `… ≥ v`, `… > v`,
  `… ≥ |v|`, `… > |v|`, with no `→`, `∨`, `↔`, `->` or `\\/` at depth 0. A sign condition or any other lower bound
  (`0 ≤ v`, `0 < v`, `1 ≤ v`, `v ≥ 0`, `v > …`) does not bound it, and neither does `v = v`, `v ≤ v` or `v ≥ v`.
A statement that is LAST or NESTED in this sense is FREE-SHAPED. That is a shape, not a verdict.

THE BASELINE  scripts/free_constants_baseline.tsv, one free-shaped statement per line, TAB-separated:
    <tracked .lean path>::<declaration name>  shape  class
  shape: `last` or `nested`. class, assigned by a reader at the census of 2026-12-03:
    free        the unbounded constant stands on the slack side of the statement's one inequality, or its size can
                make the antecedent false: the witness alone satisfies the statement;
    positivity  `∃ c > 0, c * E ≤ F`: the witness is free, and the statement still says F is positive;
    probe       a declared consumability probe of that shape;
    ordinary    a witness with two-sided bounds, a threshold handed to a named predicate, a limit;
    unread      free-shaped, and not settled by a reader (its comment says what is open).
  The file is the census of main at its birth. It shrinks when a statement is re-stated with its constant outside.
  It sits beside the other text gates' baselines and NOT under scripts/vacuity/: the Lean workflow's path filter
  watches that directory, and an edit of this file needs no Lean build (scripts/lean_ci_paths_check.py holds the arm).

REFUSALS (each printed with its class; exit 1):
  NEW-FREE-SHAPED  a free-shaped statement with no baseline line. Re-state it with the constant outside the
                   quantifiers, or, when the shape is intended, add its line with a class a reader assigned.
  STALE-BASELINE   a baseline line whose statement is no longer free-shaped at that path and name (re-stated,
                   renamed, moved or deleted): delete the line. The file cannot rot silently.
  BAD-BASELINE     a malformed line, an unknown shape or class, a key listed twice, or a shape that differs from the
                   one read.
  DUPLICATE-KEY    two free-shaped statements of one file share a name (two namespaces): the key cannot tell them
                   apart.

DECLARED LIMITS (printed beside every verdict):
  * TEXT, not elaboration: a witness with no written type is not taken for ℝ; a theorem with no colon outside
    brackets before its `:=` is not read; notation that hides an `∃` is not seen; a string literal that holds `--`
    or `/-` is read as a comment.
  * a free constant that is neither the last quantifier nor the innermost `∃` under a `∀` is not seen.
  * a constant bound AFTER a finite set, with a `∀` over that set after it, is not seen: a maximum over the set
    satisfies it (`hband_discharge`, `lam_abs_le_sharp`; witnesses in FreeWitnessesFibre.lean, FreeWitnessesRel.lean).
  * "free" assumes the constant's multiplier is positive under the statement's hypotheses. THIS GATE kernel-checks no
    class; a baseline line with a `# kernel:` comment names a lemma whose own build checks that line's class, and this
    gate neither reads nor runs it.
  * an equation that names a witness, or a bound whose other side names it, is taken for a bound on it, vacuous or
    not (`v + 0 = v`, `v + 1 ≥ v`); only `v = v`, `v ≤ v` and `v ≥ v` are refused.
  * a baselined statement edited into ANOTHER free-shaped statement keeps its line; a moved file re-keys its lines.
  * an `example` is not censused (nothing can consume one).

Exit: 0 clean, 1 findings, 2 usage or an input that cannot be read.
Usage: check_free_constants.py [--root DIR] [--list] [--names CLASS[,CLASS…]] [--self-test]
  --list    print the free-shaped statements read, in the baseline's first two columns (to build or re-key the file)
  --names   print the bare declaration names of the baseline lines of the given classes, one per line (for a
            generated page that marks them)
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

BASELINE = "scripts/free_constants_baseline.tsv"
DIRS = ("Salt", "SaltC1")
SHAPES = ("last", "nested")
CLASSES = ("free", "positivity", "probe", "ordinary", "unread")
OPEN, CLOSE = "([{⟨", ")]}⟩"
NAME = r"[^\s:({\[]+"
MODS = r"(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*"
ATTR = r"(?:@\[[^\]]*\]\s*)*"
KINDS = "theorem|lemma|def|abbrev|instance|irreducible_def|structure|class|inductive|opaque|axiom|example"
DECL = re.compile(r"^" + ATTR + MODS + r"(" + KINDS + r")\b\s*(" + NAME + r")?", re.M)
STOP = re.compile(r"^(?:end\b|section\b|namespace\b|open\b|variable\b|omit\b|set_option\b|attribute\b|#\w+)", re.M)


def strip_comments(s):
    """Blank every comment character except newlines. Block comments nest; `--` runs to the end of its line."""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        two = s[i:i + 2]
        if two == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif two == "-/" and depth:
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if s[i] == "\n" else " ")
            i += 1
        elif two == "--":
            j = s.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def theorems(flat):
    """[(name, line, text after the name up to the next declaration or stop line)] for every theorem and lemma."""
    marks = [(m.start(), m.end(), m.group(1), m.group(2) or "") for m in DECL.finditer(flat)]
    stops = sorted([m[0] for m in marks] + [m.start() for m in STOP.finditer(flat)] + [len(flat)])
    res = []
    for pos, after, kind, name in marks:
        if kind in ("theorem", "lemma") and name:
            end = min(p for p in stops if p > pos)
            res.append((name, flat.count("\n", 0, pos) + 1, flat[after:end]))
    return res


def split_top(text, want):
    """Index of the first `want` outside brackets (':' not followed by '=', ':=', ',' or '→'), else None."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif depth == 0:
            if want == ":" and ch == ":" and text[i + 1:i + 2] != "=":
                return i
            if want == ":=" and text.startswith(":=", i):
                return i
            if want in (",", "→") and ch == want:
                return i
    return None


def split_all_top(text, ch):
    parts, depth, last = [], 0, 0
    for i, c in enumerate(text):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0 and c == ch:
            parts.append(text[last:i])
            last = i + 1
    parts.append(text[last:])
    return parts


def top_has(text, chars):
    depth = 0
    for ch in text:
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif depth == 0 and ch in chars:
            return True
    return False


CONNECTIVES = ("→", "∨", "↔", "->", "\\/")          # at depth 0 the conjunct is no plain relation; `<->` holds `->`


def top_holds(text, tokens):
    """True when one of `tokens` starts outside brackets."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif depth == 0 and any(text.startswith(t, i) for t in tokens):
            return True
    return False


def unparen(s):
    """Strip parentheses that enclose the WHOLE text, never a leading group."""
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        for i, c in enumerate(s):
            depth += c == "("
            depth -= c == ")"
            if depth == 0:
                break
        if i != len(s) - 1:
            break
        s = s[1:-1].strip()
    return s


def statement(sig):
    """(binders, conclusion) of the text after a declaration's name; conclusion None when no colon is found."""
    c = split_top(sig, ":")
    e = split_top(sig, ":=")
    if c is None or (e is not None and e < c):
        return "", None
    rest = sig[c + 1:]
    e2 = split_top(rest, ":=")
    return " ".join(sig[:c].split()), " ".join((rest if e2 is None else rest[:e2]).split())


def uniform_in(body):
    """does the body of an `∃` quantify universally AFTER its witness, so that one witness must serve every value?
    A `∀` outside brackets does, and so does a conjunct that opens with one once its own brackets are taken off
    (`0 ≤ C ∧ (∀ X, f X ≤ C)`). A `∀` deeper inside does not: in `(1 ≤ C → ∀ y, f y ≤ C)` the size of C can make the
    premise false, and in `Finset.filter (fun a => ∀ i, …)` it is part of a term."""
    return top_has(body, "∀") or conj_uniform(body)


def conj_uniform(text):
    """a conjunct, at any depth of bracketed conjunctions, that holds a `∀` with no premise before it. An arrow AFTER
    the `∀` belongs to the quantifier (`(0 ≤ C ∧ ∀ X, 1 ≤ X → f X ≤ C)` is uniform); one BEFORE it is a premise."""
    text = unparen(text)
    depth, cut = 0, None
    for i, ch in enumerate(text):
        depth += (ch in OPEN) - (ch in CLOSE)
        if depth == 0 and ch == "∀":
            cut = i
            break
    if top_holds(text if cut is None else text[:cut], CONNECTIVES):
        return False
    if cut is not None:
        return True
    parts = split_all_top(text, "∧")
    return len(parts) > 1 and any(conj_uniform(c) for c in parts)


def last_exists(binders, concl):
    """(∃ binder text, ∃ body) when the conclusion's quantifiers END in an `∃` that opens it; else None."""
    had = bool(binders)
    while True:
        if concl.startswith("∀"):
            k = split_top(concl, ",")
            if k is None:
                break
            concl, had = concl[k + 1:].strip(), True
            continue
        a = split_top(concl, "→")
        if a is not None and not concl.startswith("∃"):
            concl, had = concl[a + 1:].strip(), True
            continue
        break
    if not concl.startswith("∃") or not had:
        return None
    k = split_top(concl, ",")
    if k is None:
        return None
    ex, body = concl[1:k].strip(), concl[k + 1:].strip()
    return None if uniform_in(body) else (ex, body)


def innermost_exists(concl):
    """(∃ binder text, ∃ body) of the LAST `∃` of the text, its body cut at the bracket that closes its group."""
    k = concl.rfind("∃")
    if k < 0 or "∀" not in concl[:k]:
        return None
    tail = concl[k + 1:]
    depth, end = 0, len(tail)
    for i, ch in enumerate(tail):
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
            if depth < 0:
                end = i
                break
    tail = tail[:end]
    c = split_top(tail, ",")
    if c is None:
        return None
    ex, body = tail[:c].strip(), tail[c + 1:].strip()
    return None if uniform_in(body) else (ex, body)


def witnesses(ex):
    """[(name, written type or '')] of an ∃ binder text: `C : ℝ`, `B C : ℝ`, `(K : ℝ) (N₀ : ℕ)`, `x`."""
    out = []
    groups = re.findall(r"[(\[{]([^()\[\]{}]*)[)\]}]", ex)
    rest = re.sub(r"[(\[{][^()\[\]{}]*[)\]}]", " ", ex)
    for g in groups + [rest]:
        if ":" in g:
            names, ty = g.split(":", 1)
            out += [(n, ty.strip()) for n in names.split()]
        else:
            out += [(n, "") for n in g.split()]
    return out


def names_it(v, text):
    return re.search(r"(?<![\w'.])" + re.escape(v) + r"(?![\w'])", text) is not None


def bounded(v, conjuncts):
    V = re.escape(v)
    for c in conjuncts:
        c = unparen(c)
        if re.fullmatch(rf"{V}\s*(=|≤|≥)\s*{V}", c):                # `v = v`, `v ≤ v`, `v ≥ v` say nothing of v
            continue
        if re.match(rf"^{V}\s*(≤|<|=)", c) or re.match(rf"^\|{V}\|\s*(≤|<)", c) or re.search(rf"=\s*{V}$", c):
            return True
        if (re.search(rf"(?<!=)(≥|>)\s*{V}$", c) or re.search(rf"(≥|>)\s*\|{V}\|$", c)) and not top_holds(c, CONNECTIVES):
            return True                                             # the same bounds written the other way round
        if top_has(c, "=") and names_it(v, c) and not top_has(c, "≤<≥>→"):
            return True
    return False


def free_shape(sig):
    """'last', 'nested' or None for the text after a theorem's name."""
    binders, concl = statement(sig)
    if concl is None:
        return None
    r, shape = last_exists(binders, concl), "last"
    if r is None:                                   # not LAST: the nested rule reads the innermost `∃`
        r, shape = innermost_exists(concl), "nested"
    if r is None:
        return None
    ex, body = r
    ws = witnesses(ex)
    typed = [t for _n, t in ws if t]
    if not typed or any(t != "ℝ" for t in typed):
        return None
    conj = split_all_top(body, "∧")
    if all(bounded(n, conj) for n, _t in ws):
        return None
    if shape == "nested" and not all(any(names_it(n, x) for n, _t in ws) for x in conj):
        return None
    return shape


def tracked(root):
    try:
        out = subprocess.run(["git", "-C", root, "ls-files", "--", *DIRS], capture_output=True, text=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError) as e:
        print(f"check_free_constants: cannot list tracked files under {root}: {e}", file=sys.stderr)
        sys.exit(2)
    return [f for f in out.split("\n") if f.endswith(".lean")]


def read_tree(root):
    """-> ({key: (shape, line)}, [duplicate keys], files read, theorems read)."""
    found, dups, n_thm = {}, [], 0
    files = tracked(root)
    for f in files:
        try:
            text = open(os.path.join(root, f), encoding="utf-8").read()
        except OSError as e:
            print(f"check_free_constants: cannot read {f}: {e}", file=sys.stderr)
            sys.exit(2)
        for name, line, sig in theorems(strip_comments(text)):
            n_thm += 1
            shape = free_shape(sig)
            if shape:
                key = f"{f}::{name}"
                if key in found:
                    dups.append((key, line))
                else:
                    found[key] = (shape, line)
    return found, dups, len(files), n_thm


def load_baseline(root):
    """-> ({key: (shape, class, line number)}, [(line number, message)])."""
    rows, bad = {}, []
    p = os.path.join(root, BASELINE)
    if not os.path.exists(p):
        return rows, [(0, f"{BASELINE} is missing")]
    for i, ln in enumerate(open(p, encoding="utf-8").read().split("\n"), 1):
        if not ln or ln.startswith("#"):
            continue
        c = ln.split("\t")
        if len(c) != 3 or "::" not in c[0]:
            bad.append((i, f"expected `path::name TAB shape TAB class`: {ln[:100]}"))
        elif c[1] not in SHAPES or c[2] not in CLASSES:
            bad.append((i, f"unknown shape or class: {c[1]} {c[2]}"))
        elif c[0] in rows:
            bad.append((i, f"listed twice: {c[0]}"))
        else:
            rows[c[0]] = (c[1], c[2], i)
    return rows, bad


LIMITS = [
    "  LIMITS: text, not elaboration (an untyped witness is not taken for ℝ; a theorem with no colon outside brackets is",
    "    not read; an `example` is not censused); a free constant that is neither the last quantifier nor the innermost",
    "    `∃` under a `∀` is not seen, nor is one bound after a finite set that a later `∀` ranges over (a maximum over the",
    "    set satisfies it); `free` assumes the constant's multiplier is positive, and this gate kernel-checks no",
    "    class (a baseline `# kernel:` comment names a lemma whose own build does; the gate does not read it);",
    "    a baselined statement edited into another free-shaped statement keeps its line; an equation that names a witness,",
    "    or a bound whose other side names it, is taken for a bound, vacuous or not (only `v = v`, `v ≤ v`, `v ≥ v` are refused).",
]


def check(root):
    found, dups, n_files, n_thm = read_tree(root)
    rows, bad = load_baseline(root)
    findings = [(BASELINE, i, "BAD-BASELINE", msg) for i, msg in bad]
    for key, line in dups:
        findings.append((key.split("::")[0], line, "DUPLICATE-KEY", f"a second free-shaped statement named {key.split('::')[1]} in this file"))
    for key, (shape, line) in sorted(found.items()):
        if key not in rows:
            findings.append((key.split("::")[0], line, "NEW-FREE-SHAPED",
                             f"{key.split('::')[1]} ({shape}): a real constant with no bound is chosen after every variable; "
                             f"put the `∃` outside the quantifiers, or add `{key}\\t{shape}\\t<class>` to {BASELINE}"))
        elif rows[key][0] != shape:
            findings.append((BASELINE, rows[key][2], "BAD-BASELINE", f"{key} is listed `{rows[key][0]}` and reads `{shape}`"))
    for key, (_shape, _cls, i) in sorted(rows.items()):
        if key not in found:
            findings.append((BASELINE, i, "STALE-BASELINE", f"{key} is no longer free-shaped at that path and name: delete the line"))
    by_class = {c: sum(1 for r in rows.values() if r[1] == c) for c in CLASSES}
    by_shape = {s: sum(1 for v in found.values() if v[0] == s) for s in SHAPES}
    summary = (f"files {n_files} | theorems and lemmas {n_thm} | free-shaped {len(found)} (last {by_shape['last']}, nested {by_shape['nested']}) | "
               f"baseline {len(rows)} (" + ", ".join(f"{c} {by_class[c]}" for c in CLASSES) + ")")
    return findings, summary, found, rows


FIXTURE = """namespace Fx
/-- docstring: theorem in_prose (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ f X ≤ C -/
theorem free_add (X : ℝ) (hX : 1 ≤ X) : ∃ C : ℝ, 0 ≤ C ∧ f X ≤ g X + C := sorry
theorem free_mul' (X : ℝ) : ∃ K : ℝ, 0 < K ∧ |f X| ≤ K * g X := sorry
theorem free_pair (x : ℕ) : ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ (g x ≤ h x ^ B → f x ≤ C * g x) := sorry
theorem outside : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → f X ≤ g X + C := sorry
theorem outside_k (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → f k X ≤ g X + C := sorry
theorem bounded_err (F A Δ : ℝ) : ∃ ε : ℝ, F ^ 2 = A * (1 + ε) ∧ |ε| ≤ 4 * Δ := sorry
theorem two_sided (a b : ℝ) : ∃ σ : ℝ, a ≤ σ ∧ σ ≤ b ∧ P σ := sorry
theorem eq_only (A : ℝ) : ∃ e : ℝ, A = 2 * e + 1 := sorry
theorem abs_only (Δ : ℝ) : ∃ e : ℝ, |e| ≤ 4 * Δ ∧ P e := sorry
theorem lt_only (b : ℝ) : ∃ s : ℝ, s < b ∧ P s := sorry
theorem rev_le (X : ℝ) : ∃ C : ℝ, 10 ≥ C ∧ f X ≤ C := sorry
theorem rev_lt (b : ℝ) : ∃ s : ℝ, b > s ∧ P s := sorry
theorem rev_abs (Δ : ℝ) : ∃ e : ℝ, 4 * Δ ≥ |e| ∧ P e := sorry
theorem rev_abs_lt (Δ : ℝ) : ∃ e : ℝ, (4 * Δ > |e|) ∧ P e := sorry
theorem lower_ge (X : ℝ) : ∃ C : ℝ, C ≥ 0 ∧ C ≥ f X := sorry
theorem lower_gt (X : ℝ) : ∃ C : ℝ, C > 0 ∧ C > |f X| := sorry
theorem self_eq (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ C = C ∧ f X ≤ C := sorry
theorem rev_arrow (X : ℝ) : ∃ c : ℝ, 0 < c ∧ (1 ≤ X → f X ≥ c) := sorry
theorem rev_or (X : ℝ) : ∃ c : ℝ, 0 < c ∧ (X < 1 ∨ f X > c) := sorry
theorem rev_iff (X : ℝ) : ∃ c : ℝ, 0 < c ∧ (1 ≤ X ↔ f X ≥ c) := sorry
theorem fun_tail (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ Q X fun _ => C := sorry
theorem rev_mul (X : ℝ) : ∃ c : ℝ, 0 < c ∧ f X ≥ c * g X := sorry
theorem rev_arrow_ascii (X : ℝ) : ∃ c : ℝ, 0 < c ∧ (1 ≤ X -> f X ≥ c) := sorry
theorem rev_or_ascii (X : ℝ) : ∃ c : ℝ, 0 < c ∧ (X < 1 \\/ f X > c) := sorry
theorem rev_iff_ascii (X : ℝ) : ∃ c : ℝ, 0 < c ∧ (1 ≤ X <-> f X ≥ c) := sorry
theorem rev_inner (X : ℝ) : ∃ C : ℝ, g (X ≤ 1 ∨ P X) (1 ≤ X -> Q X) ≥ C ∧ f X ≤ C := sorry
theorem self_ge (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ C ≥ C ∧ f X ≤ C := sorry
theorem self_le (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ C ≤ C ∧ f X ≤ C := sorry
theorem nat_witness (N : ℕ) : ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q := sorry
theorem untyped (X : ℝ) : ∃ C, 0 ≤ C ∧ f X ≤ C := sorry
theorem no_binder : ∃ C : ℝ, 0 ≤ C ∧ f 1 ≤ C := sorry
theorem via_forall : ∀ X : ℝ, 1 ≤ X → ∃ C : ℝ, 0 ≤ C ∧ f X ≤ C := sorry
theorem via_forall_bare : ∀ X : ℝ, ∃ C : ℝ, 0 ≤ C ∧ f X ≤ C := sorry
theorem mixed (X : ℝ) : ∃ c C : ℝ, c ≤ 1 ∧ 0 ≤ C ∧ c * f X ≤ C := sorry
/-
theorem in_block (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ f X ≤ C := sorry
-/
theorem cut_by_comment (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ -- the bound := follows
    C ≤ 1 ∧ f X ≤ C := sorry
theorem nested_free (g : ℕ → ℝ) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ C : ℝ, 0 ≤ C ∧ f X ≤ g 1 + C := sorry
theorem nested_bounded : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * f X ≤ g X := sorry
theorem nested_other : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ C : ℝ, 0 ≤ C ∧ f X ≤ C ∧ Q X := sorry
theorem nested_uniform : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, h y ≤ C * X := sorry
theorem under_premise (X : ℝ) : ∃ K : ℝ, 0 < K ∧ (1 ≤ K → ∀ y : ℝ, f y ≤ g X) := sorry
theorem in_filter (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ |∑ a ∈ s.filter (fun a => ∀ i, r i ∣ a i), f a| ≤ C * X := sorry
theorem uniform_paren (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (∀ X : ℝ, 1 ≤ X → f k X ≤ C) := sorry
theorem uniform_paren2 (k : ℕ) : ∃ C : ℝ, (∀ X : ℝ, f k X ≤ C) ∧ 0 ≤ C := sorry
theorem uniform_paren3 (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ (0 < k ∧ ∀ X : ℝ, f k X ≤ C) := sorry
theorem uniform_whole (k : ℕ) : ∃ C : ℝ, (0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → f k X ≤ C) := sorry
theorem uniform_top (k : ℕ) : ∃ C : ℝ, 0 < k → ∀ X : ℝ, f k X ≤ C := sorry
theorem premise_conj (X : ℝ) : ∃ K : ℝ, 0 < K ∧ (0 < X ∧ 1 ≤ K → ∀ y : ℝ, f y ≤ g X) := sorry
theorem nested_premise : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ K : ℝ, 0 < K ∧ (1 ≤ K → ∀ y : ℝ, f y ≤ g X) := sorry
theorem nocolon := fun x : Nat => x
example (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ f X ≤ C := sorry
theorem after_example (X : ℝ) : f X ≤ g X := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ f X ≤ C := sorry
  exact foo
end Fx
"""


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


def _self_test_inner():
    arms = []

    def arm(label, got, want):
        arms.append((label, got == want, got, want))

    shapes = {n: free_shape(sig) for n, _l, sig in theorems(strip_comments(FIXTURE))}
    arm("T1 the names read: a prime is part of a name, a docstring holds no declaration, an example is none",
        sorted(shapes), sorted(["free_add", "free_mul'", "free_pair", "outside", "outside_k", "bounded_err", "two_sided",
                                "eq_only", "abs_only", "lt_only", "nat_witness",
                                "rev_le", "rev_lt", "rev_abs", "rev_abs_lt", "lower_ge", "lower_gt", "self_eq",
                                "rev_arrow", "rev_or", "rev_iff", "fun_tail", "rev_mul",
                                "rev_arrow_ascii", "rev_or_ascii", "rev_iff_ascii", "self_ge", "self_le", "rev_inner",
                                "untyped", "no_binder", "via_forall", "via_forall_bare", "mixed", "cut_by_comment",
                                "nested_free", "nested_bounded", "nested_other", "nested_uniform",
                                "under_premise", "in_filter", "uniform_paren", "uniform_paren2", "nested_premise",
                                "uniform_paren3", "uniform_whole", "uniform_top", "premise_conj",
                                "nocolon", "after_example"]))
    arm("T2 a constant chosen after X, added or multiplied on the slack side: last", (shapes["free_add"], shapes["free_mul'"]), ("last", "last"))
    arm("T3 two constants, one able to falsify the antecedent: last", shapes["free_pair"], "last")
    arm("T4 the constant OUTSIDE the quantifier is not free-shaped, with or without a binder before it", (shapes["outside"], shapes["outside_k"]), (None, None))
    arm("T5 an error term with its bound written, and a two-sided witness: not free-shaped", (shapes["bounded_err"], shapes["two_sided"]), (None, None))
    arm("T5b each bounding form alone: an equation that names the witness, `|v| ≤`, `v <`", (shapes["eq_only"], shapes["abs_only"], shapes["lt_only"]), (None, None, None))
    arm("T5c the same bounds written the other way round (`… ≥ v`, `… > v`, `… ≥ |v|`, `… > |v|`): not free-shaped",
        (shapes["rev_le"], shapes["rev_lt"], shapes["rev_abs"], shapes["rev_abs_lt"]), (None, None, None, None))
    arm("T5d a LOWER bound written `v ≥ …` or `v > …` does not bound: last", (shapes["lower_ge"], shapes["lower_gt"]), ("last", "last"))
    arm("T5e `v = v` is no bound: last", shapes["self_eq"], "last")
    arm("T5f `… ≥ v` under an arrow, a disjunction or an iff, and the `>` of `=>`, do not bound: last",
        (shapes["rev_arrow"], shapes["rev_or"], shapes["rev_iff"], shapes["fun_tail"]), ("last", "last", "last", "last"))
    arm("T5g `… ≥ v * …` is not `… ≥ v` (the witness must END the conjunct): last", shapes["rev_mul"], "last")
    arm("T5h `… ≥ v` under the ASCII connectives `->`, `\\/`, `<->` does not bound: last",
        (shapes["rev_arrow_ascii"], shapes["rev_or_ascii"], shapes["rev_iff_ascii"]), ("last", "last", "last"))
    arm("T5i `v ≥ v` and `v ≤ v` are no bound: last", (shapes["self_ge"], shapes["self_le"]), ("last", "last"))
    arm("T5j a connective INSIDE brackets does not stop the mirror: not free-shaped", shapes["rev_inner"], None)
    arm("T6 a natural-number witness, an untyped witness, a statement with no binder: not read as free", (shapes["nat_witness"], shapes["untyped"], shapes["no_binder"]), (None, None, None))
    arm("T7 a `∀` written in the conclusion is a binder, with or without an arrow after it: last",
        (shapes["via_forall"], shapes["via_forall_bare"]), ("last", "last"))
    arm("T7b two witnesses, one bounded and one not: last (SOME witness is free)", shapes["mixed"], "last")
    arm("T7c a `:=` inside a line comment does not cut the statement (the bound after it is read)", shapes["cut_by_comment"], None)
    arm("T8 the innermost `∃` under a `∀`: nested", shapes["nested_free"], "nested")
    arm("T9 nested with a bound on the witness, with a conjunct that names no witness, or uniform in a later `∀`: not free-shaped",
        (shapes["nested_bounded"], shapes["nested_other"], shapes["nested_uniform"]), (None, None, None))
    arm("T9b a `∀` inside brackets, under a premise the witness can falsify or in a filter: last, and nested",
        (shapes["under_premise"], shapes["in_filter"], shapes["nested_premise"], shapes["premise_conj"]),
        ("last", "last", "nested", "last"))
    arm("T9c a bracketed conjunct `(∀ …)`, first or second: uniform, not free-shaped",
        (shapes["uniform_paren"], shapes["uniform_paren2"]), (None, None))
    arm("T9d the `∀` inside a bracketed conjunction, or the whole body in brackets with an arrow after its `∀`: uniform",
        (shapes["uniform_paren3"], shapes["uniform_whole"]), (None, None))
    arm("T9e a `∀` outside brackets, after a premise that does not name the witness: uniform", shapes["uniform_top"], None)
    arm("T10 no colon, and an `∃` inside a PROOF after an example: not free-shaped", (shapes["nocolon"], shapes["after_example"]), (None, None))
    scratch = tempfile.mkdtemp(prefix="free-constants-selftest-")
    try:
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        git = lambda *a: subprocess.run(["git", "-C", scratch, *a], capture_output=True, text=True, env=env, check=True)
        os.makedirs(os.path.join(scratch, "Salt"))
        os.makedirs(os.path.dirname(os.path.join(scratch, BASELINE)))
        src, base = os.path.join(scratch, "Salt", "Fx.lean"), os.path.join(scratch, BASELINE)
        open(src, "w", encoding="utf-8").write(FIXTURE)
        git("init", "-q")
        git("add", "Salt/Fx.lean")

        def run(lines):
            open(base, "w", encoding="utf-8").write("".join(x + "\n" for x in lines))
            f, _s, _found, _rows = check(scratch)
            return sorted({c for _p, _l, c, _m in f})

        good = ["# header", "Salt/Fx.lean::free_add\tlast\tfree", "Salt/Fx.lean::free_mul'\tlast\tfree", "Salt/Fx.lean::free_pair\tlast\tfree",
                "Salt/Fx.lean::via_forall\tlast\tfree", "Salt/Fx.lean::via_forall_bare\tlast\tfree", "Salt/Fx.lean::mixed\tlast\tpositivity",
                "Salt/Fx.lean::lower_ge\tlast\tfree", "Salt/Fx.lean::lower_gt\tlast\tfree", "Salt/Fx.lean::self_eq\tlast\tfree",
                "Salt/Fx.lean::rev_arrow\tlast\tpositivity", "Salt/Fx.lean::rev_or\tlast\tpositivity", "Salt/Fx.lean::rev_iff\tlast\tordinary",
                "Salt/Fx.lean::fun_tail\tlast\tordinary", "Salt/Fx.lean::rev_mul\tlast\tpositivity",
                "Salt/Fx.lean::rev_arrow_ascii\tlast\tpositivity", "Salt/Fx.lean::rev_or_ascii\tlast\tpositivity",
                "Salt/Fx.lean::rev_iff_ascii\tlast\tordinary", "Salt/Fx.lean::self_ge\tlast\tfree", "Salt/Fx.lean::self_le\tlast\tfree",
                "Salt/Fx.lean::under_premise\tlast\tfree", "Salt/Fx.lean::in_filter\tlast\tfree",
                "Salt/Fx.lean::premise_conj\tlast\tfree",
                "Salt/Fx.lean::nested_premise\tnested\tfree", "Salt/Fx.lean::nested_free\tnested\tunread"]
        arm("G1 the baseline that lists exactly what is read: clean", run(good), [])
        cli_ok = subprocess.run([sys.executable, os.path.abspath(__file__), "--root", scratch], capture_output=True, text=True).returncode
        arm("G2 a free-shaped statement with no line: NEW-FREE-SHAPED", run(good[:-1]), ["NEW-FREE-SHAPED"])
        cli_bad = subprocess.run([sys.executable, os.path.abspath(__file__), "--root", scratch], capture_output=True, text=True).returncode
        arm("G9 CLI verdict: clean -> rc 0, new free-shaped -> rc 1", (cli_ok, cli_bad), (0, 1))
        arm("G3 a line whose statement is not free-shaped: STALE-BASELINE", run(good + ["Salt/Fx.lean::outside\tlast\tfree"]), ["STALE-BASELINE"])
        arm("G4 a line listed `last` that reads `nested`: BAD-BASELINE", run(good[:-1] + ["Salt/Fx.lean::nested_free\tlast\tfree"]), ["BAD-BASELINE"])
        arm("G5 an unknown class, two columns, a key twice: BAD-BASELINE each",
            (run(good[:-1] + ["Salt/Fx.lean::nested_free\tnested\tfine"]), run(good[:-1] + ["Salt/Fx.lean::nested_free\tnested"]),
             run(good + [good[1]])), (["BAD-BASELINE", "NEW-FREE-SHAPED"], ["BAD-BASELINE", "NEW-FREE-SHAPED"], ["BAD-BASELINE"]))
        os.remove(base)
        f, _s, _found, _rows = check(scratch)
        arm("G6 no baseline file: BAD-BASELINE, and every statement NEW", sorted({c for _p, _l, c, _m in f}), ["BAD-BASELINE", "NEW-FREE-SHAPED"])
        open(src, "a", encoding="utf-8").write("namespace Fy\ntheorem free_add (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ f X ≤ C := sorry\nend Fy\n")
        arm("G7 a second free-shaped statement of the same name in one file: DUPLICATE-KEY", run(good), ["DUPLICATE-KEY"])
        open(os.path.join(scratch, "Salt", "Untracked.lean"), "w", encoding="utf-8").write("theorem t (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ f X ≤ C := sorry\n")
        arm("G8 an untracked file is not read", run(good), ["DUPLICATE-KEY"])
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    bad = sum(1 for a in arms if not a[1])
    for label, ok, got, want in arms:
        print(f"{'ok  ' if ok else 'FAIL'} {label}" + ("" if ok else f"\n       got  {got!r}\n       want {want!r}"))
    print(f"check_free_constants --self-test: {'PASS' if not bad else 'FAIL'} ({len(arms)} arms, {bad} failed)")
    return 1 if bad else 0


def main(argv=None):
    ap = argparse.ArgumentParser(description="list theorems whose real constant is their last quantifier; refuse a new one")
    ap.add_argument("--root", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--names")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args(argv)
    if a.self_test:
        return self_test()
    root = os.path.abspath(a.root)
    if a.names is not None:
        rows, bad = load_baseline(root)
        if bad:
            print(f"check_free_constants: {BASELINE}: {bad[0][1]}", file=sys.stderr)
            return 2
        want = set(a.names.split(","))
        for key, (_shape, cls, _i) in sorted(rows.items()):
            if cls in want:
                print(key.split("::")[1])
        return 0
    findings, summary, found, _rows = check(root)
    if a.list:
        for key, (shape, _line) in sorted(found.items()):
            print(f"{key}\t{shape}")
        return 0
    for path, line, cls, msg in findings:
        print(f"{path}:{line}: {cls}: {msg}")
    print(f"check_free_constants: {'FAIL' if findings else 'OK'} ({len(findings)} finding(s)) | {summary}")
    print("\n".join(LIMITS))
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
