/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Entropy.Chowla.ChowlaFailure
import Salt.Entropy.Chowla.ShiftFork
import Salt.Entropy.Chowla.MRTDoor
import Salt.MR.M4Window
import Salt.Entropy.Chowla.Diverge

/-!
# O114 witnesses: the Chowla failure Props and the MRT door

PURELY ADDITIVE: no landed declaration is touched.

Three hypothesis bundles of the Chowla spine had no unconditional inhabitant. Each is a
statement about concrete numbers, so each has one:

* `logChowla2Fails eps x ω` says the Liouville two-point log-correlation over `(x/ω, x]` exceeds
  `eps · log ω`. At `x = ω = 8` the sum is exactly `-121/280`, and `1/10 · log 8 < 121/280`.
  The point is inside the range its consumer `singleCorr_of_fails_h_one` asks for
  (`2 ≤ log ω`), and the witness is used through it. A failure at one small scale is no
  counterexample to Chowla, which is asymptotic.
* `logChowlaFails 1` is `logChowla2Fails` by the module's `rfl` compat, at the same point.
* `MRTUniformity R δ` at `δ = 1` is the trivial bound, at every regime: a window sum of `H`
  terms of modulus at most one, integrated against a probability measure. The door's content
  is a small `δ`; this point only shows the family is not empty. It is used through
  `mrtUniformity_implies_xi`, and that consequence is used in turn at the unconditional regime
  `chowlaRegime_exists` gives.
-/

namespace Salt.MR

open Salt.Entropy.Chowla MeasureTheory

/-- `λ` at `2, …, 9`, in `ℝ`, from `λ(p) = -1` at primes and complete multiplicativity. -/
theorem liouville_two_to_nine :
    (ArithmeticFunction.liouville 2 : ℝ) = -1 ∧ (ArithmeticFunction.liouville 3 : ℝ) = -1 ∧
    (ArithmeticFunction.liouville 4 : ℝ) = 1 ∧ (ArithmeticFunction.liouville 5 : ℝ) = -1 ∧
    (ArithmeticFunction.liouville 6 : ℝ) = 1 ∧ (ArithmeticFunction.liouville 7 : ℝ) = -1 ∧
    (ArithmeticFunction.liouville 8 : ℝ) = -1 ∧ (ArithmeticFunction.liouville 9 : ℝ) = 1 := by
  have p2 : ArithmeticFunction.liouville 2 = -1 := liouville_prime (by norm_num)
  have p3 : ArithmeticFunction.liouville 3 = -1 := liouville_prime (by norm_num)
  have p5 : ArithmeticFunction.liouville 5 = -1 := liouville_prime (by norm_num)
  have p7 : ArithmeticFunction.liouville 7 = -1 := liouville_prime (by norm_num)
  have m4 : ArithmeticFunction.liouville 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, liouville_mul, p2]; norm_num
  have m6 : ArithmeticFunction.liouville 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, liouville_mul, p2, p3]; norm_num
  have m8 : ArithmeticFunction.liouville 8 = -1 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, liouville_mul, p2, m4]; norm_num
  have m9 : ArithmeticFunction.liouville 9 = 1 := by
    rw [show (9 : ℕ) = 3 * 3 by norm_num, liouville_mul, p3]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    push_cast [p2, p3, m4, p5, m6, p7, m8, m9] <;> norm_num

/-- The Liouville two-point log-correlation over `(8/8, 8]` is exactly `-121/280`. -/
theorem liouville_corr_sum_eight :
    ∑ n ∈ Finset.Ioc (8 / 8) 8,
      (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + 1) : ℝ) / (n : ℝ)
      = -121 / 280 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := liouville_two_to_nine
  rw [show (8 / 8 : ℕ) = 1 by norm_num, show Finset.Ioc (1 : ℕ) 8 = {2, 3, 4, 5, 6, 7, 8} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num [h2, h3, h4, h5, h6, h7, h8, h9]

/-- `2 ≤ log 8`: `log 8 = 3 · log 2` and `log 2 > 0.6931471803`. -/
theorem two_le_log_eight : 2 ≤ Real.log ((8 : ℕ) : ℝ) := by
  have h8 : ((8 : ℕ) : ℝ) = 2 ^ 3 := by norm_num
  rw [h8, Real.log_pow]
  have := Real.log_two_gt_d9
  push_cast
  linarith

/-- `log 8 < 2.08`: `log 8 = 3 · log 2` and `log 2 < 0.6931471808`. -/
theorem log_eight_lt : Real.log ((8 : ℕ) : ℝ) < 2.08 := by
  have h8 : ((8 : ℕ) : ℝ) = 2 ^ 3 := by norm_num
  rw [h8, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

/-- **Witness.** `logChowla2Fails` holds at `eps = 1/10`, `x = ω = 8`. -/
theorem logChowla2Fails_witness : logChowla2Fails (1 / 10) 8 8 := by
  unfold logChowla2Fails
  rw [liouville_corr_sum_eight]
  have := log_eight_lt
  rw [show |(-121 / 280 : ℝ)| = 121 / 280 by norm_num]
  push_cast
  linarith

/-- **Witness, used through its consumer.** `singleCorr_of_fails_h_one` at the witness. -/
theorem singleCorr_at_witness :
    ((1 / 10 : ℚ) : ℝ) / 2 ≤
      |∫ n, (ArithmeticFunction.liouville n : ℝ)
        * (ArithmeticFunction.liouville (n + 1) : ℝ) ∂(logMeasure 8 8)| :=
  singleCorr_of_fails_h_one (1 / 10) (by norm_num) (by norm_num) le_rfl two_le_log_eight
    logChowla2Fails_witness

/-- **Witness.** `logChowlaFails 1` at the same point, by the module's `rfl` compat. -/
theorem logChowlaFails_one_witness : logChowlaFails 1 (1 / 10) 8 8 :=
  logChowla2Fails_witness

/-- **Witness.** `MRTUniformity R 1` at every regime: the trivial bound. -/
theorem mrtUniformity_one (R : ChowlaRegime) : MRTUniformity R 1 := by
  intro H _ _ α
  haveI := isProbabilityMeasure_logMeasure R.hx R.hω
  have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := logMeasure R.x R.ω)
    (f := fun n => ‖windowExpSum H n α‖) (C := (H : ℝ))
    (Filter.Eventually.of_forall fun n => by
      simpa only [norm_norm] using norm_windowExpSum_le H n α)
  rw [probReal_univ, mul_one] at h
  rw [one_mul]
  exact le_trans (Real.le_norm_self _) h

/-- **Witness, used through its consumer.** `mrtUniformity_implies_xi` at `δ = 1`. -/
theorem mrtUniformityXi_one (R : ChowlaRegime) : MRTUniformityXi R 1 :=
  mrtUniformity_implies_xi R 1 (mrtUniformity_one R)

/-- **Witness, used.** `mrtUniformityXi_one` at the unconditional regime `chowlaRegime_exists`
gives. -/
theorem mrtUniformityXi_one_witness : ∃ R : ChowlaRegime, MRTUniformityXi R 1 := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, mrtUniformityXi_one R⟩

end Salt.MR
