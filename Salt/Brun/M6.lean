/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib

/-!
# M6 — summability bridge (blueprint milestone)

Analytic facts feeding the final Abel-summation step from the counting bound
`twinPrimeCounting N = O(N/(log N)²)` to convergence of `Σ 1/p` over twin
primes. The main assembly (N6.2, `N6_2` in `Salt/Brun/N6.lean`) also needs the counting
bound (N5.3, `Salt/Brun/M5BigO.lean`), still downstream of the M1 fundamental theorem when
this file was written; this file holds the self-contained integrability fact (N6.1).
-/

open MeasureTheory Filter Real Set Topology

/-- N6.1: `t ↦ 1/(t·(log t)²)` is integrable near `+∞`. Its antiderivative
`g t = -(log t)⁻¹` is differentiable on `[2, ∞)`, has nonnegative derivative
`g' t = 1/(t·(log t)²)` there, and tends to `0` at infinity; so
`integrableOn_Ioi_deriv_of_nonneg'` makes `g'` integrable on `(2, ∞)`, a
member of `atTop`. -/
theorem integrableAtFilter_inv_id_mul_log_sq :
    IntegrableAtFilter (fun t => 1 / (t * Real.log t ^ 2)) atTop := by
  refine ⟨Ioi 2, Ioi_mem_atTop 2, integrableOn_Ioi_deriv_of_nonneg'
    (g := fun t => -(Real.log t)⁻¹) (fun x hx => ?_) (fun x hx => ?_)
    (by simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.neg)⟩
  · have hx : (2 : ℝ) ≤ x := hx
    have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact ((Real.hasDerivAt_log (by positivity)).inv hl).neg.congr_deriv
      (by rw [neg_div, neg_neg, one_div, mul_inv, div_eq_mul_inv])
  · have hx : (2 : ℝ) < x := hx
    have := Real.log_pos (by linarith : (1 : ℝ) < x)
    positivity
