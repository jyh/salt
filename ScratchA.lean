import Mathlib
open MeasureTheory Set intervalIntegral
open scoped Nat

/-- The Beta integral at natural exponents, on `[0, s]`. -/
theorem integral_pow_mul_sub_pow (s : ℝ) (n : ℕ) : ∀ a : ℕ,
    ∫ t in (0:ℝ)..s, t ^ a * (s - t) ^ n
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
    have h := integral_eq_sub_of_hasDerivAt hd ((hc1.sub hc2).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih (a + 1), sub_self,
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
#print axioms integral_pow_mul_sub_pow
