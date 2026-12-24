import Mathlib
open MeasureTheory Set
open scoped Nat

def simplexR (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ r}
theorem integral_pow_mul_sub_pow (s : ℝ) (n : ℕ) : ∀ a : ℕ,
    ∫ t in (0:ℝ)..s, t ^ a * (s - t) ^ n
      = (a ! : ℝ) * (n ! : ℝ) / ((a + n + 1)! : ℝ) * s ^ (a + n + 1) := sorry
theorem integral_simplexR_succ {k : ℕ} (i : Fin (k + 1)) {r : ℝ} (hr : 0 ≤ r)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : ContinuousOn F (simplexR (k + 1) r)) :
    ∫ t in simplexR (k + 1) r, F t
      = ∫ u in (0:ℝ)..r, ∫ s in simplexR k (r - u), F (i.insertNth (α := fun _ => ℝ) u s) := sorry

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
#print axioms integral_simplexR_monomial
