import Mathlib
open MeasureTheory Set

/-- The simplex `t i ≥ 0`, `∑ t i ≤ r`. -/
def simplexR (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ r}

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

lemma insertNth_mem_simplexR {k : ℕ} (i : Fin (k + 1)) (r u : ℝ) (s : Fin k → ℝ) :
    i.insertNth (α := fun _ => ℝ) u s ∈ simplexR (k + 1) r ↔ 0 ≤ u ∧ s ∈ simplexR k (r - u) := by
  simp only [simplexR, mem_setOf_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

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
#print axioms integral_simplexR_succ
