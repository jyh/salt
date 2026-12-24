/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.MVCore2

/-!
# COMPREHENSIBILITY CERTIFICATE — Hilbert's inequality for separated points

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorem certified:
`Salt.MR.mvHilbertUniform_holds` — the inequality of Montgomery and Vaughan, in its form with one
gap `δ` for all the points.

## WHAT IT SAYS
Take finitely many real numbers `λ_i`, any two of them at least `δ` apart, and a complex number
`x_i` for each. In the double sum of `x_j · conj(x_i)/(λ_j − λ_i)` over the pairs `i ≠ j` the terms
near the diagonal are large and have both signs. **The sum is at most `π/δ` times `∑ |x_i|²`,
however many points there are.** For `λ_i = i` and `δ = 1` this is Hilbert's inequality.

## WHAT IT DOES NOT SAY
* It takes one gap for all the points. Montgomery and Vaughan also have a form in which each point
  has its own gap; that form is not stated here.
* It does not say that `π` is the best constant.

## DIRECTION (rule 3)
**Same proposition**: the name `MVHilbertUniform` is unfolded, and the sum over `j` with `i` erased
is written as the sum over `j ≠ i`.

## WITNESS (rule 6)
`cert_hilbert_inequality_witness`: the points `0` and `1` are `1` apart.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Finset
open scoped ComplexConjugate

/-- **Hilbert's inequality for separated points (Montgomery–Vaughan).** If the real numbers `l i`,
`i ∈ s`, are pairwise at least `δ > 0` apart, then
`|∑_{i ≠ j} x_j · conj(x_i)/(l_j − l_i)| ≤ (π/δ) · ∑ |x_i|²`. -/
theorem cert_hilbert_inequality (s : Finset ℕ) (l : ℕ → ℝ) (x : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |l i - l j|) :
    ‖∑ i ∈ s, ∑ j ∈ s with j ≠ i, x j * conj (x i) / ((l j : ℂ) - l i)‖
      ≤ Real.pi / δ * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  simp only [filter_ne']
  exact Salt.MR.mvHilbertUniform_holds s l x δ hδ hl

/-- The conditions of `cert_hilbert_inequality` can be met with a pair to test: two points at
distance `1`. -/
theorem cert_hilbert_inequality_witness :
    ∀ i ∈ ({0, 1} : Finset ℕ), ∀ j ∈ ({0, 1} : Finset ℕ), i ≠ j → (1 : ℝ) ≤ |(i : ℝ) - j| := by
  intro i hi j hj hij
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all

end Salt.Certs
