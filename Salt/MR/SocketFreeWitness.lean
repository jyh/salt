/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.PortNonVacuous

/-!
# `socket_nonvacuous` is satisfied at height `3` by Cauchy–Schwarz (O114)

`socket_nonvacuous` (`PortNonVacuous.lean`) states that there are `C, c > 0` such that every `q` has
a `T ≥ 3` with `HalaszPrimesChi C c q T`, and it was called the certificate that the gated pair row
delivers the socket. It puts no lower bound on `T` beyond `3`, and at `T = 3` the socket asks
nothing of the row: `P ≤ 3^10` bounds the number of primes in the block, and with
`c = (log 3)^(3/4)·(log log 3)^4` the decay factor is at least `exp (−log P)`, so `P` times it is at
least `1`. What is left is Cauchy–Schwarz.

`socket_nonvacuous_isFree` has exactly the landed statement's type, and its proof names neither the
landed theorem nor the gated row, nor any bound for a character sum.

What this does not say: the landed proof is not wrong, and the height it finds is past all the
gates. The statement that says so is `halaszPrimesChi_eventually` (`PortNonVacuous.lean`): for each
`q` the socket holds at every `T` from some height on, with the same `C` and `c`.
-/

namespace Salt.MR

open Finset

/-- `HalaszPrimesChi` at height `3`, for every modulus, by Cauchy–Schwarz. -/
theorem halaszPrimesChi_three (q : ℕ) [NeZero q] :
    HalaszPrimesChi (118098 * 59049)
      ((Real.log 3) ^ ((3 : ℝ) / 4) * (Real.log (Real.log 3)) ^ (4 : ℕ)) q 3 := by
  intro P hP hPT ℰ _ _ S hS a
  have hPT' : P ≤ 59049 := hPT.trans (by norm_num)
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hll : 0 < Real.log (Real.log 3) := Real.log_pos h3
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hL3 : Real.log 3 ≤ Real.log ((q : ℝ) * 3) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hP0 : 0 < P := by linarith
  have hlP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlP' : Real.log P ≤ 59049 := (Real.log_le_self hP0.le).trans hPT'
  set c : ℝ := (Real.log 3) ^ ((3 : ℝ) / 4) * (Real.log (Real.log 3)) ^ (4 : ℕ) with hc
  set D : ℝ := (Real.log ((q : ℝ) * 3)) ^ ((3 : ℝ) / 4)
    * (Real.log (Real.log ((q : ℝ) * 3))) ^ (4 : ℕ) with hD
  have hc0 : 0 < c := mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos hll 4)
  have hcD : c ≤ D :=
    mul_le_mul (Real.rpow_le_rpow (by linarith) hL3 (by norm_num))
      (pow_le_pow_left₀ hll.le (Real.log_le_log (by linarith) hL3) 4)
      (pow_nonneg hll.le 4) (Real.rpow_nonneg (by linarith) _)
  have hD0 : 0 < D := hc0.trans_le hcD
  -- the decay factor pays at most `P`
  have hexp : 1 ≤ P * Real.exp (-c * Real.log P / D) := by
    have h : -Real.log P ≤ -c * Real.log P / D := by
      rw [le_div_iff₀ hD0]
      nlinarith [mul_le_mul_of_nonneg_right hcD hlP.le]
    calc (1 : ℝ) = P * Real.exp (-Real.log P) := by
          rw [Real.exp_neg, Real.exp_log hP0, mul_inv_cancel₀ hP0.ne']
      _ ≤ P * Real.exp (-c * Real.log P / D) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hP0.le
  have hsq : 1 ≤ (Real.log ((q : ℝ) * 3)) ^ 2 := one_le_pow₀ (h3.le.trans hL3)
  -- the block holds at most `2 · 3^10` primes
  have hcard : (S.card : ℝ) ≤ 118098 := by
    have hsub : S ⊆ Finset.Icc 1 118098 := fun n hn => by
      obtain ⟨hp, _, h2⟩ := hS n hn
      have h4 : (n : ℝ) ≤ 118098 := by linarith
      exact Finset.mem_Icc.mpr ⟨hp.one_lt.le, by exact_mod_cast h4⟩
    have h5 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h5
    exact_mod_cast h5
  have hA : 0 ≤ ∑ n ∈ S, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hterm : ∀ r ∈ ℰ,
      ‖∑ n ∈ S, (n : ℂ) ^ (-(r.2 : ℂ) * Complex.I) * chiBarCoeff q r.1 a n‖ ^ 2
        ≤ 118098 * ∑ n ∈ S, ‖a n‖ ^ 2 := by
    intro r _
    have h1 : ‖∑ n ∈ S, (n : ℂ) ^ (-(r.2 : ℂ) * Complex.I) * chiBarCoeff q r.1 a n‖
        ≤ ∑ n ∈ S, ‖a n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn0 : 0 < n := (hS n hn).1.pos
      have hre : (-(r.2 : ℂ) * Complex.I).re = 0 := by simp
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn0, hre, Real.rpow_zero, one_mul]
      exact norm_chiBarCoeff_le r.1 a n
    calc ‖∑ n ∈ S, (n : ℂ) ^ (-(r.2 : ℂ) * Complex.I) * chiBarCoeff q r.1 a n‖ ^ 2
        ≤ (∑ n ∈ S, ‖a n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (S.card : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 118098 * ∑ n ∈ S, ‖a n‖ ^ 2 := mul_le_mul_of_nonneg_right hcard hA
  have hE : (0 : ℝ) ≤ (ℰ.card : ℝ) := Nat.cast_nonneg _
  -- the bracket is at least the number of pairs
  have hbr : (ℰ.card : ℝ) ≤ P + (ℰ.card : ℝ) * P * Real.exp (-c * Real.log P / D)
      * (Real.log ((q : ℝ) * 3)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ P * Real.exp (-c * Real.log P / D) * (Real.log ((q : ℝ) * 3)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hexp hsq
    have h2 := mul_le_mul_of_nonneg_left h1 hE
    calc (ℰ.card : ℝ) = (ℰ.card : ℝ) * 1 := (mul_one _).symm
      _ ≤ (ℰ.card : ℝ) * (P * Real.exp (-c * Real.log P / D) * (Real.log ((q : ℝ) * 3)) ^ 2) := h2
      _ = (ℰ.card : ℝ) * P * Real.exp (-c * Real.log P / D)
          * (Real.log ((q : ℝ) * 3)) ^ 2 := by ring
      _ ≤ _ := le_add_of_nonneg_left hP0.le
  set B : ℝ := P + (ℰ.card : ℝ) * P * Real.exp (-c * Real.log P / D)
      * (Real.log ((q : ℝ) * 3)) ^ 2 with hB
  have hB0 : 0 ≤ B := hE.trans hbr
  have hdiv : (ℰ.card : ℝ) ≤ 59049 * B / Real.log P := by
    rw [le_div_iff₀ hlP]
    calc (ℰ.card : ℝ) * Real.log P ≤ B * 59049 :=
          mul_le_mul hbr hlP' hlP.le hB0
      _ = 59049 * B := mul_comm _ _
  calc ∑ r ∈ ℰ, ‖∑ n ∈ S, (n : ℂ) ^ (-(r.2 : ℂ) * Complex.I) * chiBarCoeff q r.1 a n‖ ^ 2
      ≤ ∑ _r ∈ ℰ, 118098 * ∑ n ∈ S, ‖a n‖ ^ 2 := Finset.sum_le_sum hterm
    _ = (ℰ.card : ℝ) * (118098 * ∑ n ∈ S, ‖a n‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (59049 * B / Real.log P) * (118098 * ∑ n ∈ S, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hdiv (mul_nonneg (by norm_num) hA)
    _ = 118098 * 59049 * B / Real.log P * ∑ n ∈ S, ‖a n‖ ^ 2 := by ring

/-- `socket_nonvacuous` is satisfied by `T = 3` at every modulus. -/
theorem socket_nonvacuous_isFree : type_of% @socket_nonvacuous := by
  have h3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  exact ⟨118098 * 59049, (Real.log 3) ^ ((3 : ℝ) / 4) * (Real.log (Real.log 3)) ^ (4 : ℕ),
    by norm_num, mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos (Real.log_pos h3) 4),
    fun q _ => ⟨3, le_rfl, halaszPrimesChi_three q⟩⟩

end Salt.MR

#audit_axioms Salt.MR.halaszPrimesChi_three Salt.MR.socket_nonvacuous_isFree
