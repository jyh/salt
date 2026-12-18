/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.RegisterRepair

/-!
# Point-free lemmas lifted out of the `DoorRowCarried` witness files (O114)

Each of these was a `private` lemma of an inhabitant file (`DoorRowCarriedW/Door.lean`,
`DoorRowCarriedW/Exit.lean`, with copies in `DoorRowCarriedLW.lean` and
`DoorRowCarriedT0W.lean`). None of them reads the witness point, so they live here, where a
consumer reaches them without importing a witness.

* `not_memS_two_pow`: no power of two `2^n` (`n ≠ 0`) is in `MemS (calP A G) (calQK A G M) 2`
  once `A ≥ 2` (then `calP A G 1 ≥ 4 > 2`, so block 1 holds no prime factor of `2^n`).
* `four_cofkRConst_le_gradeCR2`: `4·cofkRConst Cb ≤ gradeCR2 Cb` at every `Cb ≥ 0`.
* `mertens_window_arith`: the arithmetic step behind a block-window Mertens bound.
* `exp_hundred_le`, `vkDebitConst_one_le`, `vkMidDebit_one_le`: the VK constants at `q = 1`.
* `le_of_mem_ramI`: a block index of `ramI H P Q` is at most `H·log Q`.

Two more copies were re-proofs of corpus lemmas and are replaced by them at their call sites:
`calP_le_calQK` (`SeamCalibrationK`) and `ramI_card_le` (`USetPrice`).
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-- No power of two `2^n`, `n ≠ 0`, is in `MemS (calP A G) (calQK A G M) 2` once `A ≥ 2`:
`calP A G 1 = 2^A ≥ 4`, so block 1 holds no prime factor of `2^n` and its count is `0`. -/
theorem not_memS_two_pow (A G M n : ℕ) (hA : 2 ≤ A) (hn : n ≠ 0) :
    ¬ MemS (calP A G) (calQK A G M) 2 (2 ^ n) := by
  intro hS
  have h1 := hS 1 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
  have hP : 4 ≤ calP A G 1 := by
    rw [calP, calE_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA
  have hn2 : ¬(calP A G 1 ≤ 2 ∧ 2 ≤ calQK A G M 1) := by omega
  have hempty : BlockPrimeDivs (calP A G 1) (calQK A G M 1) (2 ^ n) = ∅ := by
    rw [BlockPrimeDivs, Nat.primeFactors_prime_pow hn Nat.prime_two,
      Finset.filter_singleton, if_neg hn2]
  rw [blockOmega, hempty, Finset.card_empty] at h1
  omega

/-- `4·cofkRConst Cb ≤ gradeCR2 Cb` at every `Cb ≥ 0` (the `DoorRowCarried` witness reads it at
conjunct 91).
With `C₁ = gradeAbsConstC (1/e) Cb`, the left side is `1492992·C₁ + 995328·C_far*₂ + 4479036`
and the right `6e^{13}·C₁ + 12·C_far* + 12·C_far*₂ + 60`; it closes off `e^{13} ≥ 4·10^5`,
`C₁ ≥ 50·C_far*₂` (`e^{48/e} ≥ e^{24/e}`, `(log 4 + 4)² ≤ 36`) and `C₁ ≥ 395136`
(`rhsCSF ≥ 1`, `π ≤ 4`). -/
theorem four_cofkRConst_le_gradeCR2 {Cb : ℝ} (hCb0 : 0 ≤ Cb) : 4 * cofkRConst Cb ≤ gradeCR2 Cb := by
  -- `rhsCSF ≥ 1`
  have hcpeel : 0 ≤ cpeel := by
    rw [cpeel]; exact tsum_nonneg (fun p => by positivity)
  have hlog4e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog4le : Real.log 4 ≤ 2 := by rw [hlog4e]; linarith [Real.log_two_lt_d9]
  have hCSF : 1 ≤ rhsCSF := by
    rw [rhsCSF]
    have h1 : 1 ≤ Real.exp (6 * Real.exp 3 * (1 + (Real.log 4 + 4))) :=
      Real.one_le_exp (mul_nonneg (by positivity) (by linarith))
    have h2 : 1 ≤ Real.exp (cpeel + (Real.log 4 + cpeel)) := Real.one_le_exp (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  -- the exponent `c = 1/e`
  have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ht0 : (0 : ℝ) < 1 / Real.exp 1 := by positivity
  have hc1 : 2 * (1 / Real.exp 1) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  have hd0 : (0 : ℝ) < 1 - 2 * (1 / Real.exp 1) := by linarith
  have hd1 : 1 - 2 * (1 / Real.exp 1) ≤ 1 := by linarith
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
  have hpiinv : (1 : ℝ) / 4 ≤ 1 / Real.pi := one_div_le_one_div_of_le hpi0 hpi
  have hE0 : (0 : ℝ) < Real.exp (24 / Real.exp 1) := Real.exp_pos _
  have h2448 : 24 / Real.exp 1 ≤ 1 / Real.exp 1 * 48 := by
    have h : 24 / Real.exp 1 = 24 * (1 / Real.exp 1) := by ring
    rw [h]; nlinarith
  have hEw : Real.exp (24 / Real.exp 1)
      ≤ Real.exp (1 / Real.exp 1 * 48) / (1 - 2 * (1 / Real.exp 1)) := by
    rw [le_div_iff₀ hd0]
    have h1 : Real.exp (24 / Real.exp 1) ≤ Real.exp (1 / Real.exp 1 * 48) :=
      Real.exp_le_exp.mpr h2448
    nlinarith [mul_le_mul_of_nonneg_left hd1 hE0.le]
  have hw : (1 : ℝ) ≤ Real.exp (1 / Real.exp 1 * 48) / (1 - 2 * (1 / Real.exp 1)) :=
    le_trans (Real.one_le_exp (by positivity)) hEw
  have hz : (1580544 : ℝ) ≤ 1580544 * (1 + Cb) := by nlinarith
  -- `C₁ ≥ 395136`
  have hC₁lo : (395136 : ℝ) ≤ gradeAbsConstC (1 / Real.exp 1) Cb := by
    unfold gradeAbsConstC
    have h1 : 1 / 4 * 1 ≤ 1 / Real.pi * rhsCSF :=
      mul_le_mul hpiinv hCSF (by norm_num) (by positivity)
    have h2 : 1 / 4 * 1 * 1 ≤ 1 / Real.pi * rhsCSF
        * (Real.exp (1 / Real.exp 1 * 48) / (1 - 2 * (1 / Real.exp 1))) :=
      mul_le_mul h1 hw (by norm_num) (by linarith)
    have h3 : 1 / 4 * 1 * 1 * 1580544 ≤ 1 / Real.pi * rhsCSF
        * (Real.exp (1 / Real.exp 1 * 48) / (1 - 2 * (1 / Real.exp 1)))
        * (1580544 * (1 + Cb)) :=
      mul_le_mul h2 hz (by norm_num) (by linarith)
    linarith
  -- `C₁ ≥ 50·C_far*₂`
  have hA : (Real.log 4 + 4) ^ 2 ≤ 36 := by nlinarith
  have hF : 50 * farCStar2 ≤ gradeAbsConstC (1 / Real.exp 1) Cb := by
    have hK : (0 : ℝ) ≤ 1 / Real.pi * rhsCSF := by
      exact mul_nonneg (by positivity) rhsCSF_pos.le
    have hin : 36000 * Real.exp (24 / Real.exp 1) * (Real.log 4 + 4) ^ 2
        ≤ Real.exp (1 / Real.exp 1 * 48) / (1 - 2 * (1 / Real.exp 1))
          * (1580544 * (1 + Cb)) := by
      have h1 := mul_le_mul hEw hz (by norm_num) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hA hE0.le]
    have hl : 50 * farCStar2 = 1 / Real.pi * rhsCSF
        * (36000 * Real.exp (24 / Real.exp 1) * (Real.log 4 + 4) ^ 2) := by
      rw [farCStar2]; ring
    have hr : gradeAbsConstC (1 / Real.exp 1) Cb = 1 / Real.pi * rhsCSF
        * (Real.exp (1 / Real.exp 1 * 48) / (1 - 2 * (1 / Real.exp 1))
          * (1580544 * (1 + Cb))) := by
      rw [gradeAbsConstC]; ring
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_left hin hK
  -- the comparison
  have he13 : (400000 : ℝ) ≤ Real.exp 13 := by
    exact_mod_cast Salt.Tactic.le_exp_nat_of_le_pow 13 (by norm_num)
  have hC0 : (0 : ℝ) ≤ gradeAbsConstC (1 / Real.exp 1) Cb := by linarith
  have hprod := mul_le_mul_of_nonneg_left he13 hC0
  rw [cofkRConst, cofkRSconst, gradeCR2, cSq]
  nlinarith [farCStar_nonneg, farCStar2_nonneg]

/-- The arithmetic step of a block-window Mertens bound: with `m, E ≥ 1` and `l ≥ 0.69`,
`log(mEl) − log(El) + 12/(mEl) + 12/(El) + 1/2 ≤ log m + 37`. -/
theorem mertens_window_arith {m E l : ℝ} (hm : 1 ≤ m) (hE : 1 ≤ E) (hl : 0.69 ≤ l) :
    Real.log (m * E * l) - Real.log (E * l) + 12 / (m * E * l) + 12 / (E * l) + 1 / 2
      ≤ Real.log m + 37 := by
  have hp : 0.69 ≤ E * l := by nlinarith
  have hq : E * l ≤ m * E * l := by nlinarith
  have h1 : Real.log (m * E * l) = Real.log m + Real.log (E * l) := by
    rw [mul_assoc]
    exact Real.log_mul (by linarith : (0 : ℝ) < m).ne' (by linarith : (0 : ℝ) < E * l).ne'
  have h2 : 12 / (E * l) ≤ 18 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : 12 / (m * E * l) ≤ 18 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- `e^100 ≤ 3·10^43`, from `e ≤ 68/25`. -/
theorem exp_hundred_le : Real.exp 100 ≤ 3 * 10 ^ 43 := by
  have h1 : Real.exp 1 ≤ 68 / 25 := by linarith [Real.exp_one_lt_d9]
  have h100 : Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h100]
  calc Real.exp 1 ^ 100 ≤ (68 / 25 : ℝ) ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 100
    _ ≤ 3 * 10 ^ 43 := by norm_num

/-- The VK debit constant at the trivial modulus `q = 1` is at most `10^7`. -/
theorem vkDebitConst_one_le :
    vkDebitConst (vkEulerCorr (1 : ℕ) * vkTwistConst (1 : ℕ)) ≤ 10 ^ 7 := by
  have hE : vkEulerCorr (1 : ℕ) = 1 := by simp [vkEulerCorr]
  have hT : vkTwistConst (1 : ℕ) = 10000000 := by simp [vkTwistConst]
  rw [hE, hT, one_mul]
  unfold vkDebitConst
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h7 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000000)
  linarith

/-- The VK middle debit at the trivial modulus `q = 1` is at most `10^43`. -/
theorem vkMidDebit_one_le : vkMidDebit (1 : ℕ) ≤ 10 ^ 43 := by
  have hE := exp_hundred_le
  have hE1 : (1 : ℝ) ≤ Real.exp (Real.exp 100) := Real.one_le_exp (Real.exp_pos 100).le
  have hlog : Real.log (3 * (3 + 2 * Real.exp (Real.exp 100)))
      ≤ Real.log 15 + Real.exp 100 := by
    calc Real.log (3 * (3 + 2 * Real.exp (Real.exp 100)))
        ≤ Real.log (15 * Real.exp (Real.exp 100)) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 15 + Real.exp 100 := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h15 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15)
  have hv : vkMidDebit (1 : ℕ) = 2 * Real.log 4 + (3 / 4) * Real.log 2
      + (1 / 4) * Real.log (3 * (3 + 2 * Real.exp (Real.exp 100))) := by
    simp only [vkMidDebit, Nat.cast_one, one_pow, mul_one, Real.log_one, add_zero]
  rw [hv]
  linarith

/-- A block index `v ∈ ramI H P Q` (`H ≥ 0`) is at most `H·log Q`. -/
theorem le_of_mem_ramI (H : ℝ) (P Q v : ℕ) (hH : 0 ≤ H) (hv : v ∈ ramI H P Q) :
    (v : ℝ) ≤ H * Real.log (Q : ℝ) := by
  unfold ramI at hv
  exact le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hv).2)
    (Nat.floor_le (mul_nonneg hH (Real.log_natCast_nonneg _)))

end Salt.MR

#audit_axioms Salt.MR.not_memS_two_pow Salt.MR.four_cofkRConst_le_gradeCR2
#audit_axioms Salt.MR.mertens_window_arith Salt.MR.exp_hundred_le
#audit_axioms Salt.MR.vkDebitConst_one_le Salt.MR.vkMidDebit_one_le Salt.MR.le_of_mem_ramI
