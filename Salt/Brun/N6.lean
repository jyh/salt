/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib
import Salt.Brun
import Salt.Brun.Upper
import Salt.Brun.M6

/-!
# N6.2 — Brun's theorem by partial summation

Write `A(t) = π₂(t)` for the number of twin primes `p ≤ t`. Partial summation
(`summable_mul_of_bigO_atTop'`) bounds `∑_{p ≤ N} 1/p` by `A(N)/N + ∫₁^N A(t)/t² dt`.
Here `A(N)/N ≤ 1`, and `A(t)/t² = O(1/(t log² t))` by Selberg's bound
(`Salt.BrunUpper.twinCountingBigO`), which is integrable at infinity (N6.1). So the sum of
the reciprocals of the twin primes converges.
-/

open Filter Asymptotics MeasureTheory Set Finset

namespace Salt.N6

/-- The indicator of the twin-prime leaders: `1` at `p` when `p` and `p + 2` are prime. -/
noncomputable def twinInd (n : ℕ) : ℝ := if n.Prime ∧ (n + 2).Prime then 1 else 0

/-- Summing the twin indicator over `[1, n]` counts the twin primes up to `n`. -/
lemma sum_twinInd (n : ℕ) : ∑ k ∈ Icc 1 n, ‖twinInd k‖ = twinPrimeCounting n := by
  simp only [twinInd, apply_ite norm, norm_one, norm_zero, sum_boole, twinPrimeCounting,
    Nat.count_eq_card_filter_range]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨⟨h.2.1.one_lt.le, by omega⟩, h.2⟩⟩

/-- For `t > 0`, the derivative of `x ↦ ‖1/x‖` at `t` is `-1/t²`. -/
lemma deriv_norm_inv {t : ℝ} (ht : 0 < t) : deriv (fun x : ℝ => ‖x⁻¹‖) t = -(t ^ 2)⁻¹ := by
  have h : (fun x : ℝ => ‖x⁻¹‖) =ᶠ[nhds t] fun x => x⁻¹ := by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact Real.norm_of_nonneg (inv_nonneg.2 hx.le)
  rw [h.deriv_eq, deriv_inv]

/-- **N6.2.** Brun's theorem: the sum of the reciprocals of the twin primes converges. -/
theorem N6_2 : BrunStatement := by
  have hf_diff : ∀ t ∈ Ici (1 : ℝ), DifferentiableAt ℝ (fun x : ℝ => ‖x⁻¹‖) t := fun t ht => by
    have ht0 : t ≠ 0 := by have : (1 : ℝ) ≤ t := ht; positivity
    exact (differentiableAt_inv ht0).norm ℝ (inv_ne_zero ht0)
  have hf_int : LocallyIntegrableOn (deriv fun x : ℝ => ‖x⁻¹‖) (Ici 1) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    refine ((continuous_pow 2).continuousOn.inv₀ fun t ht => ?_).neg.congr fun t ht => ?_
    · have : (1 : ℝ) ≤ t := ht; positivity
    · exact deriv_norm_inv (zero_lt_one.trans_le ht)
  have h_bdd : (fun n : ℕ => ‖(n : ℝ)⁻¹‖ * ∑ k ∈ Icc 1 n, ‖twinInd k‖) =O[atTop]
      fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    have hsum : ∑ k ∈ Icc 1 n, ‖twinInd k‖ ≤ n := by
      refine (sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (by simp)
      unfold twinInd; split_ifs <;> simp
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity), norm_inv, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (inv_mul_le_one_of_le₀ le_rfl
      (Nat.cast_nonneg n))
  have hg₁ : (fun t : ℝ => deriv (fun x : ℝ => ‖x⁻¹‖) t * ∑ k ∈ Icc 1 ⌊t⌋₊, ‖twinInd k‖)
      =O[atTop] fun t => 1 / (t * Real.log t ^ 2) := by
    simp_rw [sum_twinInd]
    have hderiv : (fun t : ℝ => deriv (fun x : ℝ => ‖x⁻¹‖) t) =O[atTop] fun t => (t ^ 2)⁻¹ :=
      IsBigO.of_bound 1 (by
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [deriv_norm_inv ht, norm_neg, one_mul])
    refine (hderiv.mul Salt.BrunUpper.twinCountingBigO).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp
  have hsum := summable_mul_of_bigO_atTop' twinInd hf_diff hf_int h_bdd hg₁
    integrableAtFilter_inv_id_mul_log_sq
  refine hsum.congr fun n => ?_
  unfold twinInd
  split_ifs with h
  · rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime} from h), mul_one, one_div]
  · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime ∧ (p + 2).Prime} from h), mul_zero]

/-! ## N6.3 — Brun's constant -/

/-- **Brun's constant**: the value of the (now known to be convergent) sum
of reciprocals of twin primes. -/
noncomputable def brunConstant : ℝ :=
  ∑' n, Set.indicator {p : ℕ | p.Prime ∧ (p + 2).Prime} (fun n => (1 : ℝ) / n) n

/-- **N6.3.** Brun's constant is positive (witnessed by the twin prime
pair `3, 5`). -/
theorem brunConstant_pos : 0 < brunConstant := by
  unfold brunConstant
  apply Summable.tsum_pos N6_2
  · intro i
    apply Set.indicator_nonneg
    intro a _
    positivity
  · have h3 : (3 : ℕ) ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
      constructor <;> norm_num
    rw [Set.indicator_of_mem h3]
    norm_num

end Salt.N6
