/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib

/-!
# Integrals over the simplex

The simplex of size `r` in `ℝ^k` is `{t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ r}`. This file has a Beta
integral on an interval and two facts about integrals over the simplex. Every statement is in
Mathlib's words, except the name `simplexR` of the set.

* `integral_pow_mul_sub_pow`: the Beta integral at natural exponents,
  `∫ t in 0..s, t ^ a * (s - t) ^ n = a! * n! / (a + n + 1)! * s ^ (a + n + 1)`.
* `integral_simplexR_succ`: one coordinate, the `i`-th, is taken out of the simplex; a continuous
  function is integrated first over the other coordinates.
* `integral_simplexR_monomial`: Dirichlet's integral, a monomial times a power of `r - ∑ i, t i`.

`Salt/TwinBar/LeastKSimplex.lean` uses them.
-/

open MeasureTheory Set
open scoped Nat

namespace Salt.TwinBar

/-- The Beta integral at natural exponents, on `[0, s]`. -/
theorem integral_pow_mul_sub_pow (s : ℝ) (n : ℕ) : ∀ a : ℕ,
    ∫ t in (0 : ℝ)..s, t ^ a * (s - t) ^ n
      = (a ! : ℝ) * (n ! : ℝ) / ((a + n + 1)! : ℝ) * s ^ (a + n + 1) := by
  induction n with
  | zero =>
    intro a
    have h1 : ((a + 0 + 1)! : ℝ) = (a + 1) * (a ! : ℝ) := by
      rw [add_zero, Nat.factorial_succ]; push_cast; ring
    have h2 : (a ! : ℝ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
    have h3 : (a + 1 : ℝ) ≠ 0 := by positivity
    rw [h1]
    simp only [pow_zero, mul_one, integral_pow, add_zero, Nat.factorial_zero, Nat.cast_one]
    rw [zero_pow (Nat.succ_ne_zero a), sub_zero]
    field_simp
  | succ n ih =>
    intro a
    have hd : ∀ t ∈ uIcc (0:ℝ) s, HasDerivAt (fun t : ℝ => t ^ (a + 1) * (s - t) ^ (n + 1))
        ((a + 1 : ℝ) * (t ^ a * (s - t) ^ (n + 1))
          - (n + 1 : ℝ) * (t ^ (a + 1) * (s - t) ^ n)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * t ^ a) t := by
        simpa using hasDerivAt_pow (a + 1) t
      have h0 : HasDerivAt (fun t : ℝ => s - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub s
      have h2 : HasDerivAt (fun t : ℝ => (s - t) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (s - t) ^ n * (-1)) t :=
        (h0.pow (n + 1)).congr_deriv (by simp)
      refine (h1.mul h2).congr_deriv ?_
      push_cast
      ring
    have hc1 : Continuous fun t : ℝ => (a + 1 : ℝ) * (t ^ a * (s - t) ^ (n + 1)) := by fun_prop
    have hc2 : Continuous fun t : ℝ => (n + 1 : ℝ) * (t ^ (a + 1) * (s - t) ^ n) := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hc1.sub hc2).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih (a + 1),
      sub_self,
      zero_pow (Nat.succ_ne_zero n), zero_pow (Nat.succ_ne_zero a),
      show a + 1 + n + 1 = a + (n + 1) + 1 by omega] at h
    have h3 : (a + 1 : ℝ) ≠ 0 := by positivity
    have h4 : ((a + 1)! : ℝ) = (a + 1) * (a ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h5 : ((n + 1)! : ℝ) = (n + 1) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h4] at h
    rw [h5]
    generalize ((a + (n + 1) + 1)! : ℝ) = D at h ⊢
    refine mul_left_cancel₀ h3 ?_
    linear_combination h

/-- The simplex `t i ≥ 0`, `∑ t i ≤ r`. -/
def simplexR (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ r}

/-- The simplex is compact: a closed part of the cube `[0, r]^k`. -/
lemma isCompact_simplexR (k : ℕ) (r : ℝ) : IsCompact (simplexR k r) := by
  refine (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (0:ℝ)) (b := r)).of_isClosed_subset
    ?_ ?_
  · have h1 : IsClosed {t : Fin k → ℝ | ∀ i, 0 ≤ t i} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h1.inter (isClosed_le (continuous_finset_sum _ fun i _ => continuous_apply i)
      continuous_const)
  · intro t ht i _
    exact ⟨ht.1 i, (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)).trans ht.2⟩

/-- A point with the coordinate `u` put in at the place `i` lies in the simplex of size `r` exactly
when `0 ≤ u` and the rest lies in the simplex of size `r - u`. -/
lemma insertNth_mem_simplexR {k : ℕ} (i : Fin (k + 1)) (r u : ℝ) (s : Fin k → ℝ) :
    i.insertNth (α := fun _ => ℝ) u s ∈ simplexR (k + 1) r ↔ 0 ≤ u ∧ s ∈ simplexR k (r - u) := by
  simp only [simplexR, mem_setOf_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

/-- The simplex of a negative size is empty. -/
lemma simplexR_eq_empty {k : ℕ} {r : ℝ} (hr : r < 0) : simplexR k r = ∅ := by
  ext t
  simp only [simplexR, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun h => hr.trans_le (Finset.sum_nonneg fun i _ => h i)

/-- One coordinate of the simplex taken out, the `i`-th. -/
theorem integral_simplexR_succ {k : ℕ} (i : Fin (k + 1)) {r : ℝ} (hr : 0 ≤ r)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : ContinuousOn F (simplexR (k + 1) r)) :
    ∫ t in simplexR (k + 1) r, F t
      = ∫ u in (0:ℝ)..r, ∫ s in simplexR k (r - u), F (i.insertNth (α := fun _ => ℝ) u s) := by
  have hm : ∀ (j : ℕ) (ρ : ℝ), MeasurableSet (simplexR j ρ) :=
    fun j ρ => (isCompact_simplexR j ρ).measurableSet
  have hint : Integrable ((simplexR (k + 1) r).indicator F) :=
    (integrable_indicator_iff (hm _ _)).mpr (hF.integrableOn_compact (isCompact_simplexR _ _))
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm
  have hsec : ∀ (u : ℝ), (∫ s, (simplexR (k + 1) r).indicator F
        (i.insertNth (α := fun _ => ℝ) u s))
      = (Icc 0 r).indicator
          (fun u => ∫ s in simplexR k (r - u), F (i.insertNth (α := fun _ => ℝ) u s)) u := by
    intro u
    by_cases hu : u ∈ Icc 0 r
    · rw [indicator_of_mem hu, ← integral_indicator (hm _ _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ simplexR k (r - u)
      · simp only [indicator_of_mem hs]
        exact indicator_of_mem ((insertNth_mem_simplexR i r u s).mpr ⟨hu.1, hs⟩) F
      · simp only [indicator_of_notMem hs]
        exact indicator_of_notMem (fun h => hs ((insertNth_mem_simplexR i r u s).mp h).2) F
    · rw [indicator_of_notMem hu]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
      refine indicator_of_notMem (fun h => ?_) F
      obtain ⟨h0, hs⟩ := (insertNth_mem_simplexR i r u s).mp h
      rcases lt_or_ge r u with h1 | h1
      · rw [simplexR_eq_empty (by linarith)] at hs
        exact hs
      · exact hu ⟨h0, h1⟩
  rw [← integral_indicator (hm _ _), ← hp.integral_comp' (g := (simplexR (k + 1) r).indicator F)]
  rw [Measure.volume_eq_prod, integral_prod]
  · calc _ = ∫ u, ∫ s, (simplexR (k + 1) r).indicator F
          (i.insertNth (α := fun _ => ℝ) u s) := rfl
      _ = _ := by
          rw [integral_congr_ae (Filter.Eventually.of_forall hsec),
            integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
            intervalIntegral.integral_of_le hr]
  · exact (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint

/-- **Dirichlet's integral**: a monomial times a power of the slack, over the simplex. -/
theorem integral_simplexR_monomial (n : ℕ) : ∀ (k : ℕ) (a : Fin k → ℕ) {r : ℝ}, 0 ≤ r →
    ∫ t in simplexR k r, (∏ i, t i ^ a i) * (r - ∑ i, t i) ^ n
      = (∏ i, ((a i)! : ℝ)) * (n ! : ℝ) / ((k + ∑ i, a i + n)! : ℝ) * r ^ (k + ∑ i, a i + n) := by
  intro k
  induction k with
  | zero =>
    intro a r hr
    have h0 : simplexR 0 r = univ := by
      ext t; simp [simplexR, hr]
    have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [h0, Measure.restrict_univ, integral_unique]
    have hv : (volume (univ : Set (Fin 0 → ℝ))).toReal = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    simp [hn, Measure.real, hv]
  | succ k ih =>
    intro a r hr
    rw [integral_simplexR_succ 0 hr (by fun_prop)]
    have hstep : ∀ u ∈ uIcc (0:ℝ) r,
        (∫ s in simplexR k (r - u), (∏ i, (Fin.insertNth (α := fun _ => ℝ) 0 u s) i ^ a i)
          * (r - ∑ i, (Fin.insertNth (α := fun _ => ℝ) 0 u s) i) ^ n)
        = ((∏ i : Fin k, ((a i.succ)! : ℝ)) * (n ! : ℝ) / ((k + ∑ i : Fin k, a i.succ + n)! : ℝ))
          * (u ^ a 0 * (r - u) ^ (k + ∑ i : Fin k, a i.succ + n)) := by
      intro u hu
      rw [uIcc_of_le hr] at hu
      have h := ih (fun i => a i.succ) (r := r - u) (by linarith [hu.2])
      calc _ = ∫ s in simplexR k (r - u),
            u ^ a 0 * ((∏ i, s i ^ a i.succ) * (r - u - ∑ i, s i) ^ n) := by
            congr 1; funext s
            simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.insertNth_zero', Fin.cons_zero,
              Fin.cons_succ]
            rw [sub_sub]; ring
        _ = _ := by rw [integral_const_mul, h]; ring
    rw [intervalIntegral.integral_congr hstep, intervalIntegral.integral_const_mul,
      integral_pow_mul_sub_pow, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hM : ((k + ∑ i : Fin k, a i.succ + n)! : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    rw [show k + 1 + (a 0 + ∑ i : Fin k, a i.succ) + n
      = a 0 + (k + ∑ i : Fin k, a i.succ + n) + 1 by omega]
    have hD : ((a 0 + (k + ∑ i : Fin k, a i.succ + n) + 1)! : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    field_simp

end Salt.TwinBar
