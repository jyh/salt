/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.LS.AnalyticLS
import Salt.LS.ArithmeticLS
import Salt.LS.CharLS

/-!
# COMPREHENSIBILITY CERTIFICATE — the large sieve: analytic, arithmetic and character forms

**Anchor (row 8 of `docs/CERT-ANCHORS-0811.md`), Nature draft
`${SEAT_DIR}/briefs/2026-08-11-nature-draft-v0.md`** — named by path per M0, and pinned by
PHRASE because line numbers into that file have rotted once already:

* `:201` — *"no public artifact in any proof assistant proves … **the large sieve
  inequality** …"* (fallen: the 2026-08-17 survey delta, row 7)
* `:205` — the adversary sentence: *"the two live external Bombieri–Vinogradov
  formalization projects **take Siegel–Walfisz and the large sieve as axioms**"* (fallen, row 7)

**Landed declarations certified:** `Salt.LS.analytic_LS` (`Salt/LS/AnalyticLS.lean:58`),
`Salt.LS.arithmetic_LS` (`Salt/LS/ArithmeticLS.lean:92`)
and `Salt.LS.char_LS` (`Salt/LS/CharLS.lean:277`).

## What the second anchor makes this certificate about

The first anchor is an absence claim about the literature; **no Lean theorem can support
or refute it, and none here tries.** The second gave this file its job: the adversaries
*took the large sieve as an axiom* (one proved it by 07-09: delta row 7). **So the fact worth
certifying is not that a large-sieve-shaped statement exists here, but that it is PROVED,
with the constants written down.**

🔑 ***ALL THREE CERTIFICATES THEREFORE CARRY THEIR CONSTANTS IN THE STATEMENT — `δ⁻¹ + 13N`
and `Q² + 13N`, explicit numerals, no `O(·)` and no named constant.*** *An axiom can be
stated with any constant one likes; a proof cannot. The `13` is where the difference
between assuming and proving becomes visible to a reader.*

## Direction and scope

**Direction: SAME PROPOSITION** — `analytic_LS`'s `expSum` and `Spaced` are unfolded to
the exponential sum and the circle-separation condition they abbreviate, so only mathlib
primitives and the LS atoms `e`, `dist₁` remain; `arithmetic_LS` is unfolded down to
`Complex.exp`; `char_LS` is restated verbatim.
Nothing is strengthened.

⚠️ **NOT CLAIMED.** These are the *inequalities*. Bombieri–Vinogradov itself is a
separate landed rung and is not certified here; nor is any statement about what other
projects do or do not assume — that is the anchor's sentence, not a theorem.

## Axioms

MEASURED at the landing (`#print axioms` below), not asserted.
-/

open Salt.LS

namespace Salt.Certs

/-- ⭐ **THE ANALYTIC LARGE SIEVE, FULLY UNFOLDED.** For points `α` that are `δ`-separated
on the circle `ℝ/ℤ` (with `0 < δ ≤ 1/2`), the squared exponential sums at those points
total at most `(δ⁻¹ + 13N)` times the coefficients' energy.

**Both opaque names are gone**: `expSum N a α` is written as `∑_{n<N} aₙ e(nα)`, and
`Spaced δ α` as the separation condition `δ ≤ dist₁ (α r) (α s)` for `r ≠ s`. -/
theorem cert_analytic_large_sieve {R N : ℕ} {δ : ℝ} {α : Fin R → ℝ} (a : ℕ → ℂ)
    (hsp : ∀ r s, r ≠ s → δ ≤ dist₁ (α r) (α s)) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ r, ‖∑ n ∈ Finset.range N, a n * e (n * α r)‖ ^ 2
      ≤ (δ⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 :=
  analytic_LS a hsp hδ hδ2

/-- ⛔ **RULE 6 — WITNESS KIND: NON-DEGENERACY** (declared per the council amendment of
2026-08-12; `saltworks/docs/cert-layer-design-0811.md`, rule 6).

**What this witness proves:** not merely that the spacing hypothesis is inhabited, but that
it is inhabited by a point where the hypothesis has CONTENT. *This is the amendment's exact
case, and the degenerate point is real rather than hypothetical: at `R = 1` the condition
`∀ r s, r ≠ s → …` holds vacuously — there is no pair to test — so a satisfiability witness
could discharge rule 6 while certifying nothing.* **The witness therefore uses `R = 2`: two
genuinely separated points `{0, 1/2}` at the extreme admissible `δ = 1/2`.**

*Recorded because the amendment postdates this file: the non-degeneracy reasoning was
already here, but the KIND was not declared, and "every cert must say what its witness
proves" is a claim about the docstring, not about the witness.* -/
theorem cert_analytic_large_sieve_witness :
    ∃ (δ : ℝ) (α : Fin 2 → ℝ), (0 < δ) ∧ (δ ≤ 1/2) ∧
    (∀ r s, r ≠ s → δ ≤ dist₁ (α r) (α s)) := by
  refine ⟨1/2, ![0, 1/2], by norm_num, le_refl _, ?_⟩
  intro r s hrs
  fin_cases r <;> fin_cases s <;> simp_all [dist₁, round_eq] <;> norm_num

/-- **The large sieve at the fractions `a/q`.** The points are the fractions `a/q` with `q ≤ Q`,
`0 ≤ a < q` and `a` prime to `q`:
`∑_{q ≤ Q} ∑_{a} |∑_{n < N} c_n · e^{2πi·n·a/q}|² ≤ (Q² + 13N) · ∑_{n < N} |c_n|²`. -/
theorem cert_arithmetic_large_sieve {N Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.range q with a.Coprime q,
        ‖∑ n ∈ Finset.range N, c n * Complex.exp (2 * Real.pi * Complex.I * (n * a / q))‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) (arithmetic_LS hQ c)
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr (Finset.filter_congr fun a _ => Nat.coprime_comm) fun a _ => ?_
  refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
  have h : (((n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) = (n : ℂ) * a / q := by
    push_cast
    ring
  rw [e, h]

open Classical in
/-- ⭐ **THE CHARACTER LARGE SIEVE.** Summing over moduli `q ≤ Q` and primitive characters
mod `q`, weighted by `q/φ(q)`, the squared character sums total at most `(Q² + 13N)` times
the coefficients' energy.

*Already primitive — restated verbatim so the constant `Q² + 13N` sits beside the analytic
form's `δ⁻¹ + 13N` where a reader can compare them.* -/
theorem cert_char_large_sieve {N Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.range N, c n * χ (n : ZMod q)‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 :=
  char_LS hQ c

/-- **RULE 6 — WITNESS KIND: SATISFIABILITY** (declared per the 2026-08-12 amendment).

**What this witness proves:** that the single hypothesis `2 ≤ Q` is inhabited, at `Q = 2`.
*That is all it proves, and the amendment's point is to say so rather than let a reader
assume more.* Recorded even though it is trivial: **"obviously satisfiable" is the
judgement the rule exists to replace.**

📏 **THE NON-DEGENERACY QUESTION, NOW MEASURED — it was never a judgement.** An earlier
version of this docstring flagged it as a sufficiency call and left it for a fresh head.
*That was the wrong classification: "how many primitive characters exist for `q ≤ 2`" is a
MEASUREMENT, and the two `example`s below settle it in the kernel.*

**Result: at `Q = 2` exactly ONE modulus contributes.** Level 1's trivial character *is*
primitive, and **no character mod 2 is primitive** — every `χ : DirichletCharacter ℂ 2` is
the trivial one (the unit group `(ZMod 2)ˣ` is trivial), whose conductor is `1 ≠ 2`.
*So the `q = 2` inner sum runs over an EMPTY filter and the `Q = 2` instance is the THIN
END of the range.*

⚖️ **The witness is kept at `Q = 2` and the thinness is RECORDED rather than hidden** —
the same disposition the fleet settled on for `cert_vaughan`: **forced is not
non-degenerate**, and a reader who reaches for the smallest admissible point should find
out here why it is thin instead of rediscovering it. *A reader wanting the inequality's
full shape should take a larger `Q`; **whether specific larger `q` contribute is NOT
measured here** and is not asserted.*

📌 **THAT REMAINING GAP IS ATTEMPTED AND PRICED, not merely flagged.** *After `Q = 2` turned
out to be a two-`decide` MEASUREMENT rather than the judgement I had filed it as, I tried the
same on the other side and it is genuinely harder: exhibiting a primitive character at some
`q ≥ 3` needs a concrete nontrivial character (mathlib supplies `ZMod.χ₄`, `χ₈` as
`MulChar _ ℤ`) transported into `ℂ`, plus a conductor computation — for `q = 4`, `conductor ∣
4` with `≠ 1` (else the character is trivial) and `≠ 2` (else it factors through the trivial
`(ZMod 2)ˣ`). **Class B at least, not a two-liner.** Recorded with its route so the next
reader inherits a price rather than an open question.*

**None of this is a soundness question —
`cert_char_large_sieve` holds for every `Q ≥ 2` either way.** -/
theorem cert_char_large_sieve_witness : (2 : ℕ) ≤ 2 := le_refl 2

/-- **THE `Q = 2` MEASUREMENT, part 1 — level 1 DOES contribute.** Its trivial character is
primitive, so `q = 1` is a live index of the outer sum. -/
theorem cert_char_large_sieve_level_one_primitive :
    DirichletCharacter.IsPrimitive (1 : DirichletCharacter ℂ 1) :=
  DirichletCharacter.isPrimitive_one_level_one

/-- **THE `Q = 2` MEASUREMENT, part 2 — level 2 does NOT.** Every character mod 2 is the
trivial one, since `(ZMod 2)ˣ` is trivial, and the trivial character's conductor is `1`;
primitivity at level 2 would need conductor `2`. *Hence the `q = 2` inner sum runs over an
empty filter, and `Q = 2` leaves exactly one contributing modulus.* -/
theorem cert_char_large_sieve_level_two_not_primitive (χ : DirichletCharacter ℂ 2) :
    ¬ DirichletCharacter.IsPrimitive χ := by
  intro h
  rw [DirichletCharacter.isPrimitive_def] at h
  have h1 : χ = 1 := by
    ext a
    have ha : a = 1 := Subsingleton.elim a 1
    subst ha
    simp
  rw [h1, DirichletCharacter.conductor_one] at h
  exact absurd h (by norm_num)

#print axioms cert_analytic_large_sieve
#print axioms cert_arithmetic_large_sieve
#print axioms cert_char_large_sieve
#print axioms cert_analytic_large_sieve_witness
#print axioms cert_char_large_sieve_witness
#print axioms cert_char_large_sieve_level_one_primitive
#print axioms cert_char_large_sieve_level_two_not_primitive

end Salt.Certs
