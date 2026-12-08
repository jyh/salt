/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.DoorRowCarriedW.Point

/-!
# `DoorRowCarried` witness, the door conjuncts at the point (O114)
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The tower wrapper

`w474M = 2^(2^115)` and `w474Xd = 2^(2^(2^150))` are reached only through `w474Door_pow k = 2^k`
at an ABSTRACT `k`: no tactic and no kernel check below ever meets a tower literal. -/

/-- `2 ^ k` behind a name (the door's towers are read only through it). -/
private def w474Door_pow (k : ℕ) : ℕ := 2 ^ k

private lemma w474Door_pow_def (k : ℕ) : w474Door_pow k = 2 ^ k := rfl

private lemma w474Door_M_eq : w474M = w474Door_pow (2 ^ 115) := rfl

private lemma w474Door_Xd_eq1 : w474Xd = w474Door_pow (2 ^ (2 ^ 150)) := rfl

private lemma w474Door_Xd_eq : w474Xd = w474Door_pow (w474Door_pow (2 ^ 150)) :=
  w474Door_Xd_eq1.trans (congrArg w474Door_pow (w474Door_pow_def (2 ^ 150)).symm)

private lemma w474Door_floor_eq (M : ℕ) : s13BlockFloor M = w474Door_pow (s13BlockExp M) := rfl

private lemma w474Door_pow_pos (k : ℕ) : 0 < w474Door_pow k := Nat.two_pow_pos k

private lemma w474Door_pow_mono {a b : ℕ} (h : a ≤ b) : w474Door_pow a ≤ w474Door_pow b :=
  Nat.pow_le_pow_right (by norm_num) h

private lemma w474Door_lt_pow (k : ℕ) : k < w474Door_pow k := Nat.lt_two_pow_self

private lemma w474Door_log2 (k : ℕ) : Nat.log 2 (w474Door_pow k) = k :=
  Nat.log_pow (by norm_num) k

private lemma w474Door_pow_log (k : ℕ) :
    Real.log ((w474Door_pow k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
  rw [w474Door_pow_def]
  push_cast
  rw [Real.log_pow]

private lemma w474Door_pow_cast (k : ℕ) :
    ((w474Door_pow k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
  have h0 : (0 : ℝ) < ((w474Door_pow k : ℕ) : ℝ) := by exact_mod_cast w474Door_pow_pos k
  rw [← w474Door_pow_log, Real.exp_log h0]

attribute [local irreducible] w474M w474Xd w474Door_pow

/-! ## The door's scale, at the point -/

private lemma w474Door_M_pos : 1 ≤ w474M := by
  rw [w474Door_M_eq]; exact w474Door_pow_pos _

private lemma w474Door_M_ge : 2 ^ 200 ≤ w474M := by
  rw [w474Door_M_eq]
  calc 2 ^ 200 = w474Door_pow 200 := (w474Door_pow_def 200).symm
    _ ≤ w474Door_pow (2 ^ 115) := w474Door_pow_mono (by norm_num)

private lemma w474Door_log2M : Nat.log 2 w474M = 2 ^ 115 := by
  rw [w474Door_M_eq, w474Door_log2]

private lemma w474Door_Adoor : Adoor w474M = 2 ^ 36 * (2 ^ 115 + 1) := by
  rw [Adoor, w474Door_log2M]

private lemma w474Door_A_le : Adoor w474M ≤ 2 ^ 152 := by
  rw [w474Door_Adoor]; norm_num

private lemma w474Door_A_one : 1 ≤ Adoor w474M := le_trans (by norm_num) (Adoor_ge w474M)

private lemma w474Door_G_one : 1 ≤ 3072 * w474M := by
  have := w474Door_M_pos; omega

private lemma w474Door_Adoor_real :
    ((Adoor w474M : ℕ) : ℝ) = 2 ^ 36 * (2 ^ 115 + 1) := by
  norm_num [w474Door_Adoor]

private lemma w474Door_logM : Real.log (w474M : ℝ) = (2 : ℝ) ^ 115 * Real.log 2 := by
  rw [w474Door_M_eq, w474Door_pow_log]; norm_num

private lemma w474Door_Xd_ge : 4 ≤ w474Xd := by
  rw [w474Door_Xd_eq]
  have h1 : 2 ≤ w474Door_pow (2 ^ 150) := by
    have h3 := w474Door_lt_pow (2 ^ 150)
    have h2 : (2 : ℕ) ≤ 2 ^ 150 := by norm_num
    exact le_trans h2 h3.le
  calc 4 = 2 ^ 2 := by norm_num
    _ = w474Door_pow 2 := (w474Door_pow_def 2).symm
    _ ≤ w474Door_pow (w474Door_pow (2 ^ 150)) := w474Door_pow_mono h1

private lemma w474Door_wX_ge : (4 : ℝ) ≤ wX := by
  change (4 : ℝ) ≤ ((w474Xd : ℕ) : ℝ)
  exact_mod_cast w474Door_Xd_ge

private lemma w474Door_L_pos : 0 < Real.log wX :=
  Real.log_pos (by linarith [w474Door_wX_ge])

private lemma w474Door_L_ge : Real.log (Real.log wX) + 1 ≤ Real.log wX := by
  have h := Real.add_one_le_exp (Real.log (Real.log wX))
  rwa [Real.exp_log w474Door_L_pos] at h

/-! ## The block-scale floor (rows 27–29) -/

set_option exponentiation.threshold 400 in
private lemma w474Door_poly (a A L : ℕ) (ha : 1 ≤ a) (hA : A ≤ 2 ^ 152) (hL : L ≤ 2 ^ 116) :
    14427 + (64 + 8 * L) + 400 * (A * (3072 * a) * a) ^ 2 ≤ 2 ^ 338 * a ^ 4 := by
  have h1 : (A * (3072 * a) * a) ^ 2 ≤ 2 ^ 328 * a ^ 4 := by
    calc (A * (3072 * a) * a) ^ 2 ≤ (2 ^ 152 * (3072 * a) * a) ^ 2 := by gcongr
      _ = (2 ^ 152 * 3072) ^ 2 * a ^ 4 := by ring
      _ ≤ 2 ^ 328 * a ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
  have h4 : 1 ≤ a ^ 4 := Nat.one_le_pow _ _ ha
  have hL' : L ≤ 2 ^ 116 * a ^ 4 := le_trans hL (Nat.le_mul_of_pos_right _ h4)
  linarith

set_option exponentiation.threshold 400 in
private lemma w474Door_blockExp_gen (k : ℕ) (hA : Adoor (w474Door_pow k) ≤ 2 ^ 152)
    (hL : Nat.log 2 (w474Door_pow k) + 1 ≤ 2 ^ 116) :
    s13BlockExp (w474Door_pow k) ≤ w474Door_pow (338 + 4 * k) := by
  unfold s13BlockExp
  refine (w474Door_poly (w474Door_pow k) _ _ (w474Door_pow_pos k) hA hL).trans (le_of_eq ?_)
  rw [w474Door_pow_def, w474Door_pow_def]
  ring

private lemma w474Door_blockExp_le : s13BlockExp w474M ≤ w474Door_pow (2 ^ 150) := by
  have hA := w474Door_A_le
  have hL : Nat.log 2 w474M + 1 ≤ 2 ^ 116 := by rw [w474Door_log2M]; norm_num
  rw [w474Door_M_eq] at hA hL ⊢
  exact (w474Door_blockExp_gen _ hA hL).trans (w474Door_pow_mono (by norm_num))

private lemma w474Door_blockFloor_le : s13BlockFloor w474M ≤ w474Xd := by
  rw [w474Door_floor_eq, w474Door_Xd_eq]
  exact w474Door_pow_mono w474Door_blockExp_le

private lemma w474Door_gate : SieveBlockGate (Adoor w474M) (3072 * w474M) w474M 2 w474Xd :=
  s13_sieveBlockGate w474Door_M_pos w474Door_blockFloor_le

/-! ## The endpoint (row 92) -/

private lemma w474Door_not_memS (A G M n : ℕ) (hA : 2 ≤ A) (hn : n ≠ 0) :
    ¬ MemS (calP A G) (calQK A G M) 2 (w474Door_pow n) := by
  intro hS
  have h1 := hS 1 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
  have hP : 4 ≤ calP A G 1 := by
    rw [calP, calE_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA
  have hn2 : ¬(calP A G 1 ≤ 2 ∧ 2 ≤ calQK A G M 1) := by omega
  have hempty : BlockPrimeDivs (calP A G 1) (calQK A G M 1) (w474Door_pow n) = ∅ := by
    rw [BlockPrimeDivs, w474Door_pow_def, Nat.primeFactors_prime_pow hn Nat.prime_two,
      Finset.filter_singleton, if_neg hn2]
  rw [blockOmega, hempty, Finset.card_empty] at h1
  omega

/-! ## The VK floors (rows 70, 94) -/

private lemma w474Door_exp100 : Real.exp 100 ≤ 3 * 10 ^ 43 := by
  have h1 : Real.exp 1 ≤ 68 / 25 := by linarith [Real.exp_one_lt_d9]
  have h100 : Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h100]
  calc Real.exp 1 ^ 100 ≤ (68 / 25 : ℝ) ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 100
    _ ≤ 3 * 10 ^ 43 := by norm_num

private lemma w474Door_vkDebit :
    vkDebitConst (vkEulerCorr (1 : ℕ) * vkTwistConst (1 : ℕ)) ≤ 10 ^ 7 := by
  have hE : vkEulerCorr (1 : ℕ) = 1 := by simp [vkEulerCorr]
  have hT : vkTwistConst (1 : ℕ) = 10000000 := by simp [vkTwistConst]
  rw [hE, hT, one_mul]
  unfold vkDebitConst
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h7 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000000)
  linarith

private lemma w474Door_vkMid : vkMidDebit (1 : ℕ) ≤ 10 ^ 43 := by
  have hE := w474Door_exp100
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

private lemma w474Door_logΛ : Real.log (Real.log (Real.log wX)) ≤ 405 := by
  have hlo := w474_Λ_lo
  have hhi := w474_Λ_hi
  have hpos : 0 < Real.log (Real.log wX) := by linarith
  have h10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  calc Real.log (Real.log (Real.log wX)) ≤ Real.log ((10 : ℝ) ^ 45) := Real.log_le_log hpos hhi
    _ = 45 * Real.log 10 := by have h := Real.log_pow (10 : ℝ) 45; exact_mod_cast h
    _ ≤ 405 := by linarith

/-! ## The mask (rows 68–70) -/

private lemma w474Door_P_le_Q (i : ℕ) (hi : 1 ≤ i) :
    calP (Adoor w474M) (3072 * w474M) i ≤ calQK (Adoor w474M) (3072 * w474M) w474M i := by
  have hm : 0 < i ^ 2 * w474M := mul_pos (pow_pos hi 2) w474Door_M_pos
  unfold calP calQK
  exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hm)

private lemma w474Door_mertens_arith {m E l : ℝ} (hm : 1 ≤ m) (hE : 1 ≤ E) (hl : 0.69 ≤ l) :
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

private lemma w474Door_bwp_le (i : ℕ) (hi : i ∈ Finset.Icc 1 2) :
    ∑ p ∈ blockWindowPrimes (calP (Adoor w474M) (3072 * w474M) i)
        (calQK (Adoor w474M) (3072 * w474M) w474M i) wX, (1 : ℝ) / (p : ℝ) ≤ 2 ^ 116 := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  have hP2 : 2 ≤ calP (Adoor w474M) (3072 * w474M) i :=
    two_le_calP w474Door_A_one w474Door_G_one i
  refine (blockWindow_mertens_abstract _ _ wX hP2 (w474Door_P_le_Q i hi1)).trans ?_
  rw [log_calQK, log_calP]
  have hE1n : 1 ≤ calE (Adoor w474M) (3072 * w474M) i := by
    have h := calE_mono (Adoor w474M) w474Door_G_one hi1
    rw [calE_one] at h
    exact le_trans w474Door_A_one h
  have hE1 : (1 : ℝ) ≤ ((calE (Adoor w474M) (3072 * w474M) i : ℕ) : ℝ) := by
    exact_mod_cast hE1n
  have hM1 : (1 : ℝ) ≤ (w474M : ℝ) := by exact_mod_cast w474Door_M_pos
  have hi1r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi2r : (i : ℝ) ≤ 2 := by exact_mod_cast hi2
  have hm1 : (1 : ℝ) ≤ (i : ℝ) ^ 2 * (w474M : ℝ) := by nlinarith
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (w474Door_mertens_arith hm1 hE1 hl).trans ?_
  have hi4 : (i : ℝ) ^ 2 ≤ 4 := by nlinarith
  have h4M : (i : ℝ) ^ 2 * (w474M : ℝ) ≤ 4 * (w474M : ℝ) :=
    mul_le_mul_of_nonneg_right hi4 (by linarith)
  have hlog : Real.log ((i : ℝ) ^ 2 * (w474M : ℝ)) ≤ Real.log 4 + Real.log (w474M : ℝ) := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith : (0 : ℝ) < w474M).ne']
    exact Real.log_le_log (by linarith) h4M
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h2 := Real.log_two_lt_d9
  rw [w474Door_logM] at hlog
  linarith

private lemma w474Door_Dmask_le : wDmask ≤ 2 * 2 ^ 116 := by
  unfold wDmask
  calc _ ≤ ∑ i ∈ Finset.Icc 1 2, (2 : ℝ) ^ 116 :=
        Finset.sum_le_sum fun i hi => w474Door_bwp_le i hi
    _ = 2 * 2 ^ 116 := by norm_num [Finset.sum_const, Nat.card_Icc]

/-! ## The level-1 and row-sum scales (row 96) -/

private lemma w474Door_loglogQ1 :
    Real.log (Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 1 : ℕ) : ℝ))
      ≤ ((2 : ℝ) ^ 115 + 152) * Real.log 2 := by
  rw [log_calQK_door_one]
  have hM0 : (0 : ℝ) < (w474M : ℝ) := by
    have := w474Door_M_pos
    exact_mod_cast this
  have hA0 : (0 : ℝ) < ((Adoor w474M : ℕ) : ℝ) := by
    have := w474Door_A_one
    exact_mod_cast this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (mul_pos hM0 hA0).ne' hl2.ne', Real.log_mul hM0.ne' hA0.ne', w474Door_logM]
  have hlogl2 : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos hl2.le hl21
  have hAle : Real.log ((Adoor w474M : ℕ) : ℝ) ≤ 152 * Real.log 2 := by
    have h : ((Adoor w474M : ℕ) : ℝ) ≤ (2 : ℝ) ^ 152 := by exact_mod_cast w474Door_A_le
    calc _ ≤ Real.log ((2 : ℝ) ^ 152) := Real.log_le_log hA0 h
      _ = 152 * Real.log 2 := by have h := Real.log_pow (2 : ℝ) 152; exact_mod_cast h
  linarith

/-! ## The thin bundle (row 35) -/

private lemma w474Door_card_le (H : ℝ) (P Q : ℕ) (hH : 0 ≤ H) :
    (((ramI H P Q).card : ℕ) : ℝ) ≤ H * Real.log (Q : ℝ) + 1 := by
  unfold ramI
  rw [Nat.card_Icc]
  have hy : 0 ≤ H * Real.log (Q : ℝ) := mul_nonneg hH (Real.log_natCast_nonneg _)
  have h1 := Nat.floor_le hy
  calc (((⌊H * Real.log (Q : ℝ)⌋₊ + 1 - ⌊H * Real.log (P : ℝ)⌋₊ : ℕ)) : ℝ)
      ≤ ((⌊H * Real.log (Q : ℝ)⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    _ = (⌊H * Real.log (Q : ℝ)⌋₊ : ℝ) + 1 := Nat.cast_add_one _
    _ ≤ H * Real.log (Q : ℝ) + 1 := by linarith

private lemma w474Door_v_le (H : ℝ) (P Q v : ℕ) (hH : 0 ≤ H) (hv : v ∈ ramI H P Q) :
    (v : ℝ) ≤ H * Real.log (Q : ℝ) := by
  unfold ramI at hv
  exact le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hv).2)
    (Nat.floor_le (mul_nonneg hH (Real.log_natCast_nonneg _)))

private lemma w474Door_logwQ : Real.log ((wQ : ℕ) : ℝ) ≤ Real.log wX / 100 := by
  have hΛlo := w474_Λ_lo
  have hL0 := w474Door_L_pos
  have hΛ0 : 0 < Real.log (Real.log wX) := by linarith
  have hQ : Real.log ((wQ : ℕ) : ℝ) ≤ Real.log wX / Real.log (Real.log wX) := by
    rcases Nat.eq_zero_or_pos wQ with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact div_nonneg hL0.le hΛ0.le
    · have h2 : wQ ≤ s13BandQ w474Xd := Nat.sub_le _ _
      have h1 : ((wQ : ℕ) : ℝ) ≤ Q83 wX :=
        le_trans (Nat.cast_le.mpr h2) (s13CapGrid_Q_high w474Xd)
      exact log_le_of_le_Q83 hpos h1
  exact hQ.trans (div_le_div_of_nonneg_left hL0.le (by norm_num) (by linarith))

private lemma w474Door_n2_gen (k : ℕ) (hA : Adoor (w474Door_pow k) ≤ 2 ^ 152) :
    (2 ^ 2 * w474Door_pow k) * calE (Adoor (w474Door_pow k)) (3072 * w474Door_pow k) 2
      ≤ w474Door_pow (170 + 2 * k) := by
  rw [calE_two]
  calc (2 ^ 2 * w474Door_pow k) * (4 * (Adoor (w474Door_pow k) * (3072 * w474Door_pow k)))
      ≤ (2 ^ 2 * w474Door_pow k) * (4 * (2 ^ 152 * (3072 * w474Door_pow k))) := by gcongr
    _ = (2 ^ 2 * 4 * 2 ^ 152 * 3072) * (w474Door_pow k * w474Door_pow k) := by ring
    _ ≤ 2 ^ 170 * (w474Door_pow k * w474Door_pow k) := Nat.mul_le_mul_right _ (by norm_num)
    _ = w474Door_pow (170 + 2 * k) := by rw [w474Door_pow_def, w474Door_pow_def]; ring

private lemma w474Door_K2_le :
    100 * Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ) ≤ Real.log wX := by
  have hA := w474Door_A_le
  rw [w474Door_M_eq] at hA
  have hn := w474Door_n2_gen (2 ^ 115) hA
  rw [← w474Door_M_eq] at hn
  have hn' : (((2 ^ 2 * w474M) * calE (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ)
      ≤ Real.exp (((170 + 2 * 2 ^ 115 : ℕ) : ℝ) * Real.log 2) :=
    (Nat.cast_le.mpr hn).trans (le_of_eq (w474Door_pow_cast _))
  clear hn hA
  have hcast : ((2 : ℕ) : ℝ) ^ 2 * (w474M : ℝ)
      * ((calE (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ)
      = (((2 ^ 2 * w474M) * calE (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  rw [log_calQK, hcast]
  have hΛlo := w474_Λ_lo
  have hL : Real.log wX = Real.exp (Real.log (Real.log wX)) := (Real.exp_log w474Door_L_pos).symm
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hn0 : (0 : ℝ) ≤ (((2 ^ 2 * w474M) * calE (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have h100 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)
  have hexp : 100 * Real.exp (((170 + 2 * 2 ^ 115 : ℕ) : ℝ) * Real.log 2)
      ≤ Real.exp (Real.log (Real.log wX)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 100), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  rw [← hL] at hexp
  nlinarith [mul_nonneg hn0 (by linarith : (0 : ℝ) ≤ 1 - Real.log 2)]

private lemma w474Door_H1_le :
    H1door w474M
      ≤ Real.exp (Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ)) := by
  have hM := w474Door_M_pos
  have hP64 := calP_door_one_ge w474M
  have hP0 : (0 : ℝ) < ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ) := by linarith
  have hQ1 := one_le_log_calQK_door_one hM
  have hden : (1 : ℝ) ≤ (Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 1 : ℕ) : ℝ))
      ^ ((1 : ℝ) / 3) := Real.one_le_rpow hQ1 (by norm_num)
  have hPQ : ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)
      ≤ ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ) := by
    exact_mod_cast (calP_door_one_le_two hM).trans (w474Door_P_le_Q 2 (by norm_num))
  have hl := Real.log_le_log hP0 hPQ
  have hl0 : 0 ≤ Real.log ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by linarith)
  have hnum : ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12)
      ≤ Real.exp (Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ)) := by
    rw [Real.rpow_def_of_pos hP0]
    exact Real.exp_le_exp.mpr (by nlinarith)
  unfold H1door
  exact (div_le_self (Real.rpow_nonneg hP0.le _) hden).trans hnum

private lemma w474Door_VJ_sq :
    wVJ ^ 2 ≤ Real.exp (Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ)) := by
  have hK0 : 0 ≤ Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ) :=
    Real.log_natCast_nonneg _
  have hα : mrAlpha (1 / 12) 2 = 7 / 48 := by unfold mrAlpha; norm_num
  unfold wVJ
  rw [← Real.exp_nat_mul, hα]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith

private lemma w474Door_logP2 :
    200 * (10 : ℝ) ^ 45 ≤ Real.log ((calP (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ) := by
  rw [log_calP]
  have hE : 2 ^ 200 ≤ calE (Adoor w474M) (3072 * w474M) 2 := by
    rw [calE_two]
    have hA := w474Door_A_one
    have hM := w474Door_M_ge
    nlinarith
  have hE' : (2 : ℝ) ^ 200 ≤ ((calE (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ) := by
    exact_mod_cast hE
  clear hE
  have hl2 := Real.log_two_gt_d9
  have := mul_le_mul_of_nonneg_right hE' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith

private lemma w474Door_c35_core {card VJ H' K2 L Λ lP v H : ℝ}
    (hcard : card ≤ H' * K2 + 1) (hH' : H' ≤ 4 * Real.exp K2) (hK0 : 0 ≤ K2)
    (hK2 : 100 * K2 ≤ L) (hVJ : VJ ^ 2 ≤ Real.exp K2) (hL : 100000 ≤ L) (hΛ : 0 < Λ)
    (hlP : 200 * Λ ≤ lP) (hvH : v / H ≤ L / 100) :
    card * (840 * VJ ^ 2 * Real.exp (2 * (L / lP) * Λ)) * Real.exp (L * (1 - 2 * (1 / 12)))
      ≤ Real.exp L * Real.exp (-v / H) := by
  have hE1 : 2 * (L / lP) * Λ ≤ L / 100 := by
    have hlP0 : 0 < lP := by linarith
    have h : 2 * (L / lP) * Λ = (2 * L * Λ) / lP := by ring
    rw [h, div_le_iff₀ hlP0]
    nlinarith [mul_le_mul_of_nonneg_left hlP (by linarith : (0 : ℝ) ≤ L)]
  have hge1 : 1 ≤ Real.exp K2 := Real.one_le_exp hK0
  have hKe : K2 ≤ Real.exp K2 := by linarith [Real.add_one_le_exp K2]
  have hHK : H' * K2 ≤ 4 * Real.exp K2 * Real.exp K2 :=
    mul_le_mul hH' hKe hK0 (by positivity)
  have h11 : 1 * 1 ≤ Real.exp K2 * Real.exp K2 := mul_le_mul hge1 hge1 zero_le_one (by linarith)
  have hc : card ≤ 5 * Real.exp (2 * K2) := by
    rw [two_mul, Real.exp_add]; nlinarith
  have hstep : card * (840 * VJ ^ 2 * Real.exp (2 * (L / lP) * Λ))
        * Real.exp (L * (1 - 2 * (1 / 12)))
      ≤ (5 * Real.exp (2 * K2)) * (840 * Real.exp K2 * Real.exp (L / 100))
        * Real.exp (L * (1 - 2 * (1 / 12))) := by
    gcongr
  have hexp : (5 * Real.exp (2 * K2)) * (840 * Real.exp K2 * Real.exp (L / 100))
        * Real.exp (L * (1 - 2 * (1 / 12)))
      = 4200 * Real.exp (2 * K2 + K2 + L / 100 + L * (1 - 2 * (1 / 12))) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have hgap :
      4200 ≤ Real.exp (L + -v / H - (2 * K2 + K2 + L / 100 + L * (1 - 2 * (1 / 12)))) := by
    have h := Real.add_one_le_exp (L + -v / H - (2 * K2 + K2 + L / 100 + L * (1 - 2 * (1 / 12))))
    have hv' : -v / H = -(v / H) := neg_div H v
    rw [hv'] at h ⊢
    linarith
  calc _ ≤ _ := hstep
    _ = 4200 * Real.exp (2 * K2 + K2 + L / 100 + L * (1 - 2 * (1 / 12))) := hexp
    _ ≤ Real.exp (L + -v / H - (2 * K2 + K2 + L / 100 + L * (1 - 2 * (1 / 12))))
          * Real.exp (2 * K2 + K2 + L / 100 + L * (1 - 2 * (1 / 12))) := by gcongr
    _ = Real.exp L * Real.exp (-v / H) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem w474_c26 : ((1 : ℝ) < ((calP (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ)) := by
  have h := two_le_calP w474Door_A_one w474Door_G_one 2
  exact_mod_cast (show 1 < calP (Adoor w474M) (3072 * w474M) 2 by omega)

theorem w474_c27 : (Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ) ≤ Real.sqrt
    (Real.log (w474Xd : ℝ))) := by
  exact w474Door_gate.2.2.1 2 (Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)

theorem w474_c28 : ((100 : ℝ) ≤ Real.sqrt (Real.log (w474Xd : ℝ))) := by
  exact w474Door_gate.2.1

theorem w474_c29 : (∀ i ∈ Finset.Icc 1 2, ((Nat.sqrt w474Xd : ℝ) + 1) * ∏ p ∈ primeBand (calP (Adoor
    w474M) (3072 * w474M) i) (calQK (Adoor w474M) (3072 * w474M) w474M i), (1 + 3 / (p : ℝ)) ≤
    (w474Xd : ℝ) * (Real.log ((calP (Adoor w474M) (3072 * w474M) i : ℕ) : ℝ) / Real.log ((calQK
    (Adoor w474M) (3072 * w474M) w474M i : ℕ) : ℝ))) := by
  exact w474Door_gate.2.2.2

theorem w474_c35 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, thinBundleG wX wVJ (calH (H1door w474M) 2)
    (calP (Adoor w474M) (3072 * w474M) 2) (calQK (Adoor w474M) (3072 * w474M) w474M 2) * wX ^ (1 - 2
    * (1 / 12 : ℝ)) ≤ ramRbot (H83 wX theta293) w474Xd v) := by
  intro v hv
  have hΛlo := w474_Λ_lo
  have hΛhi := w474_Λ_hi
  have hX0 : 0 < wX := by linarith [w474Door_wX_ge]
  have hL0 := w474Door_L_pos
  have hLΛ := w474Door_L_ge
  have hH0 : 0 < H83 wX theta293 := Real.rpow_pos_of_pos hL0 _
  have hvH : (v : ℝ) / H83 wX theta293 ≤ Real.log wX / 100 := by
    rw [div_le_iff₀ hH0]
    have h1 := w474Door_v_le _ _ _ _ hH0.le hv
    nlinarith [mul_le_mul_of_nonneg_left w474Door_logwQ hH0.le]
  have hH'eq : calH (H1door w474M) 2 = 4 * H1door w474M := by rw [calH]; norm_num
  have hH'0 : 0 ≤ calH (H1door w474M) 2 := by
    rw [hH'eq]; linarith [H1door_two w474Door_M_pos]
  have hH' : calH (H1door w474M) 2 ≤ 4 * Real.exp (Real.log
      ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ)) := by
    rw [hH'eq]; linarith [w474Door_H1_le]
  rw [Real.rpow_def_of_pos hX0]
  unfold thinBundleG ramRbot
  rw [show ((w474Xd : ℕ) : ℝ) = Real.exp (Real.log wX) from (Real.exp_log hX0).symm]
  exact w474Door_c35_core (w474Door_card_le _ _ _ hH'0) hH' (Real.log_natCast_nonneg _)
    w474Door_K2_le w474Door_VJ_sq (by linarith) (by linarith)
    (by linarith [w474Door_logP2]) hvH

theorem w474_c45 : (Real.exp (mrAlpha (1 / 12) 2 * Real.log ((calQK (Adoor w474M) (3072 * w474M)
    w474M 2 : ℕ) : ℝ)) ≤ wVJ) := by
  exact le_of_eq rfl

theorem w474_c68 : ((0 : ℝ) ≤ wDmask) := by
  unfold wDmask
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
    div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem w474_c69 : (∀ 𝒥 ∈ (Finset.Icc 1 2).powerset, (∑ i ∈ 𝒥, ∑ p ∈ blockWindowPrimes (calP (Adoor
    w474M) (3072 * w474M) i) (calQK (Adoor w474M) (3072 * w474M) w474M i) wX, (1 : ℝ) / (p : ℝ)) ≤
    wDmask) := by
  intro 𝒥 h𝒥
  unfold wDmask
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp h𝒥)
    fun i _ _ => Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem w474_c70 : (40 * Real.log (Real.log (Real.log wX)) + 32 * ((1 / 8) * Real.log (1 : ℕ) + (1 /
    4) * ((1 : ℕ) : ℝ) + vkDebitConst (vkEulerCorr (1 : ℕ) * vkTwistConst (1 : ℕ)) + vkMidDebit (1 :
    ℕ) + (0 : ℝ) + 25 + wDmask) < Real.log (Real.log wX)) := by
  have hlo := w474_Λ_lo
  have h1 := w474Door_logΛ
  have h2 := w474Door_vkDebit
  have h3 := w474Door_vkMid
  have h6 := w474Door_Dmask_le
  have h4 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
  have h5 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [h4, h5]
  have hs : (1 / 8 : ℝ) * 0 + 1 / 4 * 1
      + vkDebitConst (vkEulerCorr (1 : ℕ) * vkTwistConst (1 : ℕ))
      + vkMidDebit (1 : ℕ) + 0 + 25 + wDmask ≤ 2 * 10 ^ 43 := by linarith
  have hfin : 40 * Real.log (Real.log (Real.log wX)) + 32 * (2 * 10 ^ 43)
      < Real.log (Real.log wX) := by linarith
  linarith

theorem w474_c92 : (doorChiCoeff w474χ w474M w474Xd = 0) := by
  unfold doorChiCoeff
  apply memSCoeff_eq_zero_of_not_memS
  rw [w474Door_Xd_eq]
  exact w474Door_not_memS _ _ _ _ (le_trans (by norm_num) (Adoor_ge w474M))
    (w474Door_pow_pos _).ne'

theorem w474_c93 : ((∫ t in (-(seamT0 wX))..(seamT0 wX), ‖dpolyA (winCutH w474Xd (doorChiCoeff w474χ
    w474M)) (seamS0 (2 * w474Xd) wX) t‖ ^ 2) ≤ t0BandB wX wC₁ wM₀) := by
  change wI ≤ t0BandB wX wC₁ wM₀
  have hX4 := w474Door_wX_ge
  have hL0 : 0 ≤ Real.log wX := w474Door_L_pos.le
  have hT : 0 ≤ seamT0 wX := seamT0_nonneg hL0
  have hI : 0 ≤ wI := by
    unfold wI
    exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _)
  have htail : 0 ≤ bandTail wX (seamT0 wX) := bandTail_nonneg (by linarith) hT
  have hc : 0 ≤ 4 * Real.log wX ^ (-(1 : ℝ) / 2 + 1 / 1000) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hL0 _)
  have hs0 : 0 ≤ Real.sqrt wI := Real.sqrt_nonneg _
  have hs2 : Real.sqrt wI ^ 2 = wI := Real.sq_sqrt hI
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hS : Real.sqrt wI ≤ t0BandS wX wC₁ wM₀ := by
    have hC : wC₁ = Real.sqrt wI := rfl
    have hM : wM₀ = 0 := rfl
    unfold t0BandS bandSupS
    rw [hC, hM, mul_zero, Real.exp_zero, mul_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hs0, mul_nonneg (Real.sqrt_nonneg 2) hc,
      mul_nonneg htail (by linarith : (0 : ℝ) ≤ 1 + seamT0 wX)]
  unfold t0BandB
  nlinarith [pow_le_pow_left₀ hs0 hS 2, sq_nonneg (t0BandS wX wC₁ wM₀)]

theorem w474_c94 : (40 * Real.log (Real.log (Real.log wX)) + 32 * ((1 / 8) * Real.log (1 : ℕ) + (1 /
    4) * ((1 : ℕ) : ℝ) + vkDebitConst (vkEulerCorr (1 : ℕ) * vkTwistConst (1 : ℕ)) + vkMidDebit (1 :
    ℕ) + (0 : ℝ) + 25) < Real.log (Real.log wX)) := by
  have hlo := w474_Λ_lo
  have h1 := w474Door_logΛ
  have h2 := w474Door_vkDebit
  have h3 := w474Door_vkMid
  have h4 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
  have h5 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [h4, h5]
  have hs : (1 / 8 : ℝ) * 0 + 1 / 4 * 1
      + vkDebitConst (vkEulerCorr (1 : ℕ) * vkTwistConst (1 : ℕ))
      + vkMidDebit (1 : ℕ) + 0 + 25 ≤ 2 * 10 ^ 43 := by linarith
  have hfin : 40 * Real.log (Real.log (Real.log wX)) + 32 * (2 * 10 ^ 43)
      < Real.log (Real.log wX) := by linarith
  linarith

theorem w474_c96 : (5760 * (a2RowsSum w474M w474Xd + (0 : ℝ) * (2 / (w474M : ℝ))) ≤ (Real.log wX) ^
    (-(1 : ℝ) / 500)) := by
  have hM1 := w474Door_M_pos
  have hXd1 : 1 ≤ w474Xd := le_trans (by norm_num) w474Door_Xd_ge
  rw [zero_mul, add_zero, a2RowsSum_door_decomp hM1 hXd1, s15_a2Level1_exp hM1]
  have hXw : ((w474Xd : ℕ) : ℝ) = wX := rfl
  rw [hXw]
  clear hXw hXd1 hM1
  have hΛlo := w474_Λ_lo
  have hΛhi := w474_Λ_hi
  have hL0 := w474Door_L_pos
  have hLΛ := w474Door_L_ge
  have hX0 : 0 < wX := by linarith [w474Door_wX_ge]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hT0 : 0 < Real.exp (-(10 : ℝ) ^ 44) := Real.exp_pos _
  -- the level-1 term
  have h1 : Real.exp ((1 / 3) * Real.log (Real.log
      ((calQK (Adoor w474M) (3072 * w474M) w474M 1 : ℕ) : ℝ))
      - (1 / 12) * ((Adoor w474M : ℕ) : ℝ) * Real.log 2) ≤ Real.exp (-(10 : ℝ) ^ 44) := by
    apply Real.exp_le_exp.mpr
    have hLL := w474Door_loglogQ1
    rw [w474Door_Adoor_real]
    linarith
  -- the `1/X_d` term
  have hinv : 1 / wX ≤ Real.exp (-(10 : ℝ) ^ 44) := by
    have hXe : wX = Real.exp (Real.log wX) := (Real.exp_log hX0).symm
    rw [hXe, one_div, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2 : (2 * Real.exp 1 + 2) / wX ≤ 8 * Real.exp (-(10 : ℝ) ^ 44) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (by linarith) hinv (one_div_pos.mpr hX0).le (by norm_num)
  -- the `p²` term
  have hP1 : (0 : ℝ) < ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ) := by
    have := calP_door_one_ge w474M; linarith
  have hP12 : ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)
      ≤ ((calP (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ) := by
    exact_mod_cast calP_door_one_le_two w474Door_M_pos
  have hinv1 : 1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)
      = Real.exp (-(((Adoor w474M : ℕ) : ℝ) * Real.log 2)) := by
    rw [← log_calP_door_one, Real.exp_neg, Real.exp_log hP1, one_div]
  have hinvP : 1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)
      + 1 / ((calP (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ)
      ≤ 2 * Real.exp (-(((Adoor w474M : ℕ) : ℝ) * Real.log 2)) := by
    have := one_div_le_one_div_of_le hP1 hP12
    linarith
  have hlogb : Real.logb 2 (2 * wX) ≤ 3 * Real.log wX := by
    unfold Real.logb
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne', div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hl2.le hL0.le]
  have hw : Real.log wX * Real.exp (-(((Adoor w474M : ℕ) : ℝ) * Real.log 2))
      ≤ Real.exp (-(10 : ℝ) ^ 44) := by
    have hLe : Real.log wX = Real.exp (Real.log (Real.log wX)) := (Real.exp_log hL0).symm
    rw [hLe, ← Real.exp_add, w474Door_Adoor_real]
    apply Real.exp_le_exp.mpr
    linarith
  have hS0 : (0 : ℝ) ≤ 1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)
      + 1 / ((calP (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ) :=
    add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hprod := mul_le_mul hlogb hinvP hS0 (by linarith)
  -- opaque names for every quotient, so that `linarith` reads them as atoms
  set w := Real.exp (-(((Adoor w474M : ℕ) : ℝ) * Real.log 2)) with hwdef
  set lb := Real.logb 2 (2 * wX) with hlbdef
  set S := 1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)
      + 1 / ((calP (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ) with hSdef
  set T := Real.exp (-(10 : ℝ) ^ 44) with hTdef
  have h3 : 16 * lb * S ≤ 96 * T := by linarith
  -- the right side and the assembly
  have hR : Real.exp (-(2 * (10 : ℝ) ^ 42)) ≤ Real.log wX ^ (-(1 : ℝ) / 500) := by
    rw [Real.rpow_def_of_pos hL0]
    apply Real.exp_le_exp.mpr
    linarith
  have hT6 : 10 ^ 6 * Real.exp (-(10 : ℝ) ^ 44) ≤ Real.exp (-(2 * (10 : ℝ) ^ 42)) := by
    have h := Real.add_one_le_exp ((10 : ℝ) ^ 44 - 2 * 10 ^ 42)
    have he2 : Real.exp (-(2 * (10 : ℝ) ^ 42))
        = Real.exp ((10 : ℝ) ^ 44 - 2 * 10 ^ 42) * Real.exp (-(10 : ℝ) ^ 44) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he2]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0.le
  have hee : Real.exp 1 ^ 2 ≤ 7.4 := by
    have := mul_le_mul he.le he.le he0.le (by norm_num)
    nlinarith
  have hlev := mul_le_mul hee h1 (Real.exp_pos _).le (by norm_num)
  set A1 := Real.exp ((1 / 3) * Real.log (Real.log
      ((calQK (Adoor w474M) (3072 * w474M) w474M 1 : ℕ) : ℝ))
      - (1 / 12) * ((Adoor w474M : ℕ) : ℝ) * Real.log 2) with hA1def
  set D := (2 * Real.exp 1 + 2) / wX with hDdef
  set R := Real.log wX ^ (-(1 : ℝ) / 500) with hRdef
  linarith

theorem w474_c98 : (8448 * wC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀) + 1787702400 * a2Level1
    w474M + 188133 * (Real.log wX) ^ (-(1 : ℝ) / 500) + 304128 * ballSupC ^ 2 * ((Real.log wX) ^
    (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2) + 6315000 / wh ≤ wB) := by
  exact le_of_eq rfl

end Salt.MR
