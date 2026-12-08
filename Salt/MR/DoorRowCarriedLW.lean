/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorRowCarriedPoolW
import Salt.MR.M4RowAssemblyLinear
import Salt.MR.S13FramesLinear
import Salt.MR.M4ArithZeroLinear
import Salt.MR.DoorLadderLinear

/-!
# Witnesses for the linear-door registers `DoorRowCarried_L`, `…Pool_L`, `…Join_L` and their
`_gk` twins (O114)

Each `_L` register is its untwinned register with the door read at the linear anchor: `Adoor`
becomes `AdoorL`, `H1door` becomes `H1doorL`, the datum `doorChiCoeff` becomes `doorChiCoeff_L`,
and the row sums and the level-1 grade become their `_L` twins. Nothing else moves.

| register | conjuncts | from the base | new |
|---|---|---|---|
| `DoorRowCarried_L` | 98 | 84 (`w474_c…`) | 14, 26, 27, 29, 35, 45, 68–70, 92, 93, 95, 96, 98 |
| `DoorRowCarriedPool_L` | 99 | 82 (`w474_c…`) | the 11 door rows above, and 94–99 |
| `DoorRowCarriedJoin_L` | 99 | 82 (`w474_c…`) | the 11 door rows above, and 94–99 |
| `…_L_gk` (all three) | 98/99 | at `K = 0` the register IS its untwinned one | — |

The point is the base point (`Salt/MR/DoorRowCarriedW/Point.lean`) with the door moved to
`M = 2^115`, so `AdoorL M = 2^151`, close to the base's `Adoor (2^(2^115)) = 2^36·(2^115 + 1)`.
The block `X_d`, `j = 0`, `q = 1`, the trivial character and every free outer constant are the
base's. The inner values that read the door are new (`wLVJ`, `wLDmask`, the `T₀`-band integral
`wLI` with `C₁' = √wLI`, and the grades `wLB`, `wPoolLB`, `wJoinLB`); every other inner value is
the base's. `π₀` is the max of the left sides it bounds and `B` is the envelope's own left side,
so no witness here says anything about the size of `π₀` or `B`. At `K = 0` the `_gk` witnesses
say nothing the untwinned ones do not.
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The door of the linear point and its inner values -/

/-- The door of the linear witness point. -/
def w474LM : ℕ := 2 ^ 115

/-- `VJ` at the linear door: the gate's own left side. -/
def wLVJ : ℝ := Real.exp (mrAlpha (1 / 12) 2
    * Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ))

/-- The Mertens mask at the linear door: the full sum over both windows. -/
def wLDmask : ℝ := ∑ i ∈ Finset.Icc 1 2,
    ∑ p ∈ blockWindowPrimes (calP (AdoorL w474LM) (3072 * w474LM) i)
      (calQK (AdoorL w474LM) (3072 * w474LM) w474LM i) wX, (1 : ℝ) / (p : ℝ)

/-- The `T₀`-band integral at the linear door's datum. -/
def wLI : ℝ := ∫ t in (-(seamT0 wX))..(seamT0 wX),
    ‖dpolyA (winCutH w474Xd (doorChiCoeff_L w474χ w474LM)) (seamS0 (2 * w474Xd) wX) t‖ ^ 2

/-- `C₁'` at the linear door: the integral's own square root. -/
def wLC₁ : ℝ := Real.sqrt wLI

/-- The grade of the `DoorRowCarried_L` witness: the envelope's own left side. -/
def wLB : ℝ := 8448 * wLC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀)
    + 1787702400 * a2Level1_L w474LM + 188133 * (Real.log wX) ^ (-(1 : ℝ) / 500)
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

/-! ## The scale of the linear door

`w474LM = 2^115` is a 35-digit numeral; `AdoorL w474LM = 2^151`. The block `w474Xd` is read only
through `w474_pow` at an abstract exponent, as in the base files. -/

private lemma w474L_pow_def (k : ℕ) : w474_pow k = 2 ^ k := rfl

private lemma w474L_M_pos : 1 ≤ w474LM := by unfold w474LM; norm_num

private lemma w474L_A_eq : AdoorL w474LM = 2 ^ 151 := by unfold AdoorL w474LM; norm_num

private lemma w474L_A_one : 1 ≤ AdoorL w474LM := by rw [w474L_A_eq]; norm_num

private lemma w474L_A_two : 2 ≤ AdoorL w474LM := by rw [w474L_A_eq]; norm_num

private lemma w474L_G_one : 1 ≤ 3072 * w474LM := by unfold w474LM; norm_num

private lemma w474L_A_real : ((AdoorL w474LM : ℕ) : ℝ) = 2 ^ 151 := by
  rw [w474L_A_eq]; norm_num

private lemma w474L_logM : Real.log (w474LM : ℝ) = 115 * Real.log 2 := by
  unfold w474LM
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  norm_num

/-- `4 ≤ 2^(2^k)`, with the tower's exponent abstract. -/
private lemma w474L_pow_ge (k : ℕ) (hk : 1 ≤ k) : 4 ≤ w474_pow (2 ^ k) := by
  rw [w474L_pow_def]
  have h1 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) h1

private lemma w474L_Xd_ge : 4 ≤ w474Xd := by
  rw [w474_Xd_eq]
  exact w474L_pow_ge (2 ^ 150) (by norm_num)

attribute [local irreducible] w474LM w474Xd w474_pow

private lemma w474L_wX_ge : (4 : ℝ) ≤ wX := by
  change (4 : ℝ) ≤ ((w474Xd : ℕ) : ℝ)
  exact_mod_cast w474L_Xd_ge

private lemma w474L_L_pos : 0 < Real.log wX :=
  Real.log_pos (by linarith [w474L_wX_ge])

private lemma w474L_L_ge : Real.log (Real.log wX) + 1 ≤ Real.log wX := by
  have h := Real.add_one_le_exp (Real.log (Real.log wX))
  rwa [Real.exp_log w474L_L_pos] at h

/-! ## The block floor and the sieve gate at the linear door (rows 14, 27, 29) -/

set_option exponentiation.threshold 500 in
/-- `𝒬K₂ ≤ X_d` with the block's exponent abstract: `16·A_L·G·M = 3·2^395 ≤ 2^397`. -/
private lemma w474L_c14_gen (n : ℕ) (hn : 397 ≤ n) :
    calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 ≤ w474_pow (2 ^ n) := by
  rw [w474L_pow_def]
  unfold calQK
  rw [calE_two]
  apply Nat.pow_le_pow_right (by norm_num)
  calc 2 ^ 2 * w474LM * (4 * (AdoorL w474LM * (3072 * w474LM))) ≤ 2 ^ 397 := by
        rw [w474L_A_eq]; unfold w474LM; norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn

set_option exponentiation.threshold 800 in
/-- The linear block floor below `X_d`, with the exponent abstract:
`s13BlockExp_L M ≤ 2^104·M^6 = 2^794`. -/
private lemma w474L_floor_gen (m : ℕ) (hm : 794 ≤ m) :
    s13BlockFloor_L w474LM ≤ w474_pow (2 ^ m) := by
  rw [w474L_pow_def]
  unfold s13BlockFloor_L
  apply Nat.pow_le_pow_right (by norm_num)
  have h6 : 2 ^ 104 * w474LM ^ 6 = 2 ^ (104 + 115 * 6) := by
    unfold w474LM; rw [← pow_mul, ← pow_add]
  calc s13BlockExp_L w474LM ≤ 2 ^ 104 * w474LM ^ 6 := s13BlockExp_L_le w474L_M_pos
    _ = 2 ^ (104 + 115 * 6) := h6
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma w474L_floor_le : s13BlockFloor_L w474LM ≤ w474Xd := by
  rw [w474_Xd_eq]
  exact w474L_floor_gen (2 ^ 150) (by norm_num)

private lemma w474L_gate :
    SieveBlockGate (AdoorL w474LM) (3072 * w474LM) w474LM 2 w474Xd :=
  s13_sieveBlockGate_L w474L_M_pos w474L_floor_le

/-! ## The endpoint (row 92) -/

private lemma w474L_not_memS (A G M n : ℕ) (hA : 2 ≤ A) (hn : n ≠ 0) :
    ¬ MemS (calP A G) (calQK A G M) 2 (w474_pow n) := by
  intro hS
  have h1 := hS 1 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
  have hP : 4 ≤ calP A G 1 := by
    rw [calP, calE_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA
  have hn2 : ¬(calP A G 1 ≤ 2 ∧ 2 ≤ calQK A G M 1) := by omega
  have hempty : BlockPrimeDivs (calP A G 1) (calQK A G M 1) (w474_pow n) = ∅ := by
    rw [BlockPrimeDivs, w474L_pow_def, Nat.primeFactors_prime_pow hn Nat.prime_two,
      Finset.filter_singleton, if_neg hn2]
  rw [blockOmega, hempty, Finset.card_empty] at h1
  omega

/-! ## The VK floors (row 70) -/

private lemma w474L_exp100 : Real.exp 100 ≤ 3 * 10 ^ 43 := by
  have h1 : Real.exp 1 ≤ 68 / 25 := by linarith [Real.exp_one_lt_d9]
  have h100 : Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h100]
  calc Real.exp 1 ^ 100 ≤ (68 / 25 : ℝ) ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 100
    _ ≤ 3 * 10 ^ 43 := by norm_num

private lemma w474L_vkDebit :
    vkDebitConst (vkEulerCorr (1 : ℕ) * vkTwistConst (1 : ℕ)) ≤ 10 ^ 7 := by
  have hE : vkEulerCorr (1 : ℕ) = 1 := by simp [vkEulerCorr]
  have hT : vkTwistConst (1 : ℕ) = 10000000 := by simp [vkTwistConst]
  rw [hE, hT, one_mul]
  unfold vkDebitConst
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h7 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000000)
  linarith

private lemma w474L_vkMid : vkMidDebit (1 : ℕ) ≤ 10 ^ 43 := by
  have hE := w474L_exp100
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

private lemma w474L_logΛ : Real.log (Real.log (Real.log wX)) ≤ 405 := by
  have hlo := w474_Λ_lo
  have hhi := w474_Λ_hi
  have hpos : 0 < Real.log (Real.log wX) := by linarith
  have h10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  calc Real.log (Real.log (Real.log wX)) ≤ Real.log ((10 : ℝ) ^ 45) := Real.log_le_log hpos hhi
    _ = 45 * Real.log 10 := by have h := Real.log_pow (10 : ℝ) 45; exact_mod_cast h
    _ ≤ 405 := by linarith

/-! ## The mask (rows 68–70) -/

private lemma w474L_P_le_Q (A G M i : ℕ) (hi : 1 ≤ i) (hM : 1 ≤ M) :
    calP A G i ≤ calQK A G M i := by
  have hm : 0 < i ^ 2 * M := mul_pos (pow_pos hi 2) hM
  unfold calP calQK
  exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hm)

private lemma w474L_mertens_arith {m E l : ℝ} (hm : 1 ≤ m) (hE : 1 ≤ E) (hl : 0.69 ≤ l) :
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

private lemma w474L_bwp_le (i : ℕ) (hi : i ∈ Finset.Icc 1 2) :
    ∑ p ∈ blockWindowPrimes (calP (AdoorL w474LM) (3072 * w474LM) i)
        (calQK (AdoorL w474LM) (3072 * w474LM) w474LM i) wX, (1 : ℝ) / (p : ℝ) ≤ 200 := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  have hP2 : 2 ≤ calP (AdoorL w474LM) (3072 * w474LM) i :=
    two_le_calP w474L_A_one w474L_G_one i
  refine (blockWindow_mertens_abstract _ _ wX hP2 (w474L_P_le_Q _ _ _ i hi1 w474L_M_pos)).trans ?_
  rw [log_calQK, log_calP]
  have hE1n : 1 ≤ calE (AdoorL w474LM) (3072 * w474LM) i := by
    have h := calE_mono (AdoorL w474LM) w474L_G_one hi1
    rw [calE_one] at h
    exact le_trans w474L_A_one h
  have hE1 : (1 : ℝ) ≤ ((calE (AdoorL w474LM) (3072 * w474LM) i : ℕ) : ℝ) := by
    exact_mod_cast hE1n
  have hM1 : (1 : ℝ) ≤ (w474LM : ℝ) := by exact_mod_cast w474L_M_pos
  have hi1r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi2r : (i : ℝ) ≤ 2 := by exact_mod_cast hi2
  have hm1 : (1 : ℝ) ≤ (i : ℝ) ^ 2 * (w474LM : ℝ) := by nlinarith
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (w474L_mertens_arith hm1 hE1 hl).trans ?_
  have hi4 : (i : ℝ) ^ 2 ≤ 4 := by nlinarith
  have h4M : (i : ℝ) ^ 2 * (w474LM : ℝ) ≤ 4 * (w474LM : ℝ) :=
    mul_le_mul_of_nonneg_right hi4 (by linarith)
  have hlog : Real.log ((i : ℝ) ^ 2 * (w474LM : ℝ)) ≤ Real.log 4 + Real.log (w474LM : ℝ) := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith : (0 : ℝ) < w474LM).ne']
    exact Real.log_le_log (by linarith) h4M
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h2 := Real.log_two_lt_d9
  rw [w474L_logM] at hlog
  linarith

private lemma w474L_Dmask_le : wLDmask ≤ 400 := by
  unfold wLDmask
  calc _ ≤ ∑ i ∈ Finset.Icc 1 2, (200 : ℝ) :=
        Finset.sum_le_sum fun i hi => w474L_bwp_le i hi
    _ = 400 := by norm_num [Finset.sum_const, Nat.card_Icc]

/-! ## The level-1 scale (row 96) -/

set_option exponentiation.threshold 300 in
private lemma w474L_loglogQ1 :
    Real.log (Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 1 : ℕ) : ℝ))
      ≤ 266 * Real.log 2 := by
  have hQ : Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 1 : ℕ) : ℝ)
      = ((2 ^ 266 : ℕ) : ℝ) * Real.log 2 := by
    rw [log_calQK, calE_one, w474L_A_eq]
    unfold w474LM
    push_cast
    ring
  rw [hQ, w474_loglog_pow 266]
  obtain ⟨-, h⟩ := w474_loglog2
  push_cast
  linarith

/-! ## The thin bundle (row 35) -/

private lemma w474L_card_le (H : ℝ) (P Q : ℕ) (hH : 0 ≤ H) :
    (((ramI H P Q).card : ℕ) : ℝ) ≤ H * Real.log (Q : ℝ) + 1 := by
  unfold ramI
  rw [Nat.card_Icc]
  have hy : 0 ≤ H * Real.log (Q : ℝ) := mul_nonneg hH (Real.log_natCast_nonneg _)
  have h1 := Nat.floor_le hy
  calc (((⌊H * Real.log (Q : ℝ)⌋₊ + 1 - ⌊H * Real.log (P : ℝ)⌋₊ : ℕ)) : ℝ)
      ≤ ((⌊H * Real.log (Q : ℝ)⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    _ = (⌊H * Real.log (Q : ℝ)⌋₊ : ℝ) + 1 := Nat.cast_add_one _
    _ ≤ H * Real.log (Q : ℝ) + 1 := by linarith

private lemma w474L_v_le (H : ℝ) (P Q v : ℕ) (hH : 0 ≤ H) (hv : v ∈ ramI H P Q) :
    (v : ℝ) ≤ H * Real.log (Q : ℝ) := by
  unfold ramI at hv
  exact le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hv).2)
    (Nat.floor_le (mul_nonneg hH (Real.log_natCast_nonneg _)))

private lemma w474L_logwQ : Real.log ((wQ : ℕ) : ℝ) ≤ Real.log wX / 100 := by
  have hΛlo := w474_Λ_lo
  have hL0 := w474L_L_pos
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

private lemma w474L_H1_le :
    H1doorL w474LM
      ≤ Real.exp (Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ)) := by
  have hM := w474L_M_pos
  have hP64 := calP_door_one_ge_L hM
  have hP0 : (0 : ℝ) < ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ) := by linarith
  have hQ1 := one_le_log_calQK_door_one_L hM
  have hden : (1 : ℝ) ≤ (Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 1 : ℕ) : ℝ))
      ^ ((1 : ℝ) / 3) := Real.one_le_rpow hQ1 (by norm_num)
  have hPQ : ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)
      ≤ ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ) := by
    exact_mod_cast (calP_door_one_le_two_L hM).trans (w474L_P_le_Q _ _ _ 2 (by norm_num) hM)
  have hl := Real.log_le_log hP0 hPQ
  have hl0 : 0 ≤ Real.log ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by linarith)
  have hnum : ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12)
      ≤ Real.exp (Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ)) := by
    rw [Real.rpow_def_of_pos hP0]
    exact Real.exp_le_exp.mpr (by nlinarith)
  unfold H1doorL
  exact (div_le_self (Real.rpow_nonneg hP0.le _) hden).trans hnum

private lemma w474L_VJ_sq :
    wLVJ ^ 2
      ≤ Real.exp (Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ)) := by
  have hK0 : 0 ≤ Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ) :=
    Real.log_natCast_nonneg _
  have hα : mrAlpha (1 / 12) 2 = 7 / 48 := by unfold mrAlpha; norm_num
  unfold wLVJ
  rw [← Real.exp_nat_mul, hα]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith

private lemma w474L_logP2 :
    200 * (10 : ℝ) ^ 45 ≤ Real.log ((calP (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ) := by
  rw [log_calP]
  have hE : 2 ^ 200 ≤ calE (AdoorL w474LM) (3072 * w474LM) 2 := by
    rw [calE_two, w474L_A_eq]
    unfold w474LM
    norm_num
  have hE' : (2 : ℝ) ^ 200 ≤ ((calE (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ) := by
    exact_mod_cast hE
  clear hE
  have hl2 := Real.log_two_gt_d9
  have := mul_le_mul_of_nonneg_right hE' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith

private lemma w474L_c35_core {card VJ H' K2 L Λ lP v H : ℝ}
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

/-! ## The door conjuncts at the linear point -/

theorem w474L_c14 : (calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 ≤ w474Xd) := by
  rw [w474_Xd_eq]
  exact w474L_c14_gen (2 ^ 150) (by norm_num)

theorem w474L_c26 : ((1 : ℝ) < ((calP (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ)) := by
  have h := two_le_calP w474L_A_one w474L_G_one 2
  exact_mod_cast (show 1 < calP (AdoorL w474LM) (3072 * w474LM) 2 by omega)

theorem w474L_c27 : (Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ) ≤ Real.sqrt
    (Real.log (w474Xd : ℝ))) := by
  exact w474L_gate.2.2.1 2 (Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)

theorem w474L_c29 : (∀ i ∈ Finset.Icc 1 2, ((Nat.sqrt w474Xd : ℝ) + 1) * ∏ p ∈ primeBand (calP
    (AdoorL w474LM) (3072 * w474LM) i) (calQK (AdoorL w474LM) (3072 * w474LM) w474LM i), (1 + 3 / (p
    : ℝ)) ≤ (w474Xd : ℝ) * (Real.log ((calP (AdoorL w474LM) (3072 * w474LM) i : ℕ) : ℝ) / Real.log
    ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM i : ℕ) : ℝ))) := by
  exact w474L_gate.2.2.2

/-- `100·log 𝒬K₂ ≤ log X_d`, from the gate's own two rows `log 𝒬K₂ ≤ √(log X_d)` and
`100 ≤ √(log X_d)`. -/
private lemma w474L_K2_le :
    100 * Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ)
      ≤ Real.log wX := by
  have h27 := w474L_c27
  have h28 := w474_c28
  have hl0 : 0 ≤ Real.log (w474Xd : ℝ) := Real.log_natCast_nonneg _
  have hs := Real.mul_self_sqrt hl0
  have hs0 := Real.sqrt_nonneg (Real.log (w474Xd : ℝ))
  have hX : Real.log wX = Real.log (w474Xd : ℝ) := rfl
  rw [hX]
  set s := Real.sqrt (Real.log (w474Xd : ℝ)) with hsdef
  set K := Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ) with hKdef
  have h1 : 100 * s ≤ s * s := mul_le_mul_of_nonneg_right h28 hs0
  linarith

theorem w474L_c35 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, thinBundleG wX wLVJ (calH (H1doorL w474LM)
    2) (calP (AdoorL w474LM) (3072 * w474LM) 2) (calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2) *
    wX ^ (1 - 2 * (1 / 12 : ℝ)) ≤ ramRbot (H83 wX theta293) w474Xd v) := by
  intro v hv
  have hΛlo := w474_Λ_lo
  have hΛhi := w474_Λ_hi
  have hX0 : 0 < wX := by linarith [w474L_wX_ge]
  have hL0 := w474L_L_pos
  have hLΛ := w474L_L_ge
  have hH0 : 0 < H83 wX theta293 := Real.rpow_pos_of_pos hL0 _
  have hvH : (v : ℝ) / H83 wX theta293 ≤ Real.log wX / 100 := by
    rw [div_le_iff₀ hH0]
    have h1 := w474L_v_le _ _ _ _ hH0.le hv
    nlinarith [mul_le_mul_of_nonneg_left w474L_logwQ hH0.le]
  have hH'eq : calH (H1doorL w474LM) 2 = 4 * H1doorL w474LM := by rw [calH]; norm_num
  have hH'0 : 0 ≤ calH (H1doorL w474LM) 2 := by
    rw [hH'eq]; linarith [H1door_two_L w474L_M_pos]
  have hH' : calH (H1doorL w474LM) 2 ≤ 4 * Real.exp (Real.log
      ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ)) := by
    rw [hH'eq]; linarith [w474L_H1_le]
  rw [Real.rpow_def_of_pos hX0]
  unfold thinBundleG ramRbot
  rw [show ((w474Xd : ℕ) : ℝ) = Real.exp (Real.log wX) from (Real.exp_log hX0).symm]
  exact w474L_c35_core (w474L_card_le _ _ _ hH'0) hH' (Real.log_natCast_nonneg _)
    w474L_K2_le w474L_VJ_sq (by linarith) (by linarith)
    (by linarith [w474L_logP2]) hvH

theorem w474L_c45 : (Real.exp (mrAlpha (1 / 12) 2 * Real.log ((calQK (AdoorL w474LM) (3072 * w474LM)
    w474LM 2 : ℕ) : ℝ)) ≤ wLVJ) := by
  exact le_of_eq rfl

theorem w474L_c68 : ((0 : ℝ) ≤ wLDmask) := by
  unfold wLDmask
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
    div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem w474L_c69 : (∀ 𝒥 ∈ (Finset.Icc 1 2).powerset, (∑ i ∈ 𝒥, ∑ p ∈ blockWindowPrimes (calP
    (AdoorL w474LM) (3072 * w474LM) i) (calQK (AdoorL w474LM) (3072 * w474LM) w474LM i) wX, (1 : ℝ)
    / (p : ℝ)) ≤ wLDmask) := by
  intro 𝒥 h𝒥
  unfold wLDmask
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp h𝒥)
    fun i _ _ => Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem w474L_c70 : (40 * Real.log (Real.log (Real.log wX)) + 32 * ((1 / 8) * Real.log (1 : ℕ) + (1
    / 4) * ((1 : ℕ) : ℝ) + vkDebitConst (vkEulerCorr (1 : ℕ) * vkTwistConst (1 : ℕ)) + vkMidDebit (1
    : ℕ) + (0 : ℝ) + 25 + wLDmask) < Real.log (Real.log wX)) := by
  have hlo := w474_Λ_lo
  have h1 := w474L_logΛ
  have h2 := w474L_vkDebit
  have h3 := w474L_vkMid
  have h6 := w474L_Dmask_le
  have h4 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
  have h5 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [h4, h5]
  have hs : (1 / 8 : ℝ) * 0 + 1 / 4 * 1
      + vkDebitConst (vkEulerCorr (1 : ℕ) * vkTwistConst (1 : ℕ))
      + vkMidDebit (1 : ℕ) + 0 + 25 + wLDmask ≤ 2 * 10 ^ 43 := by linarith
  have hfin : 40 * Real.log (Real.log (Real.log wX)) + 32 * (2 * 10 ^ 43)
      < Real.log (Real.log wX) := by linarith
  linarith

theorem w474L_c92 : (doorChiCoeff_L w474χ w474LM w474Xd = 0) := by
  unfold doorChiCoeff_L
  apply memSCoeff_eq_zero_of_not_memS
  rw [w474_Xd_eq]
  exact w474L_not_memS _ _ _ _ w474L_A_two (pow_ne_zero _ two_ne_zero)

theorem w474L_c93 : ((∫ t in (-(seamT0 wX))..(seamT0 wX), ‖dpolyA (winCutH w474Xd (doorChiCoeff_L
    w474χ w474LM)) (seamS0 (2 * w474Xd) wX) t‖ ^ 2) ≤ t0BandB wX wLC₁ wM₀) := by
  change wLI ≤ t0BandB wX wLC₁ wM₀
  have hX4 := w474L_wX_ge
  have hL0 : 0 ≤ Real.log wX := w474L_L_pos.le
  have hT : 0 ≤ seamT0 wX := seamT0_nonneg hL0
  have hI : 0 ≤ wLI := by
    unfold wLI
    exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _)
  have htail : 0 ≤ bandTail wX (seamT0 wX) := bandTail_nonneg (by linarith) hT
  have hc : 0 ≤ 4 * Real.log wX ^ (-(1 : ℝ) / 2 + 1 / 1000) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hL0 _)
  have hs0 : 0 ≤ Real.sqrt wLI := Real.sqrt_nonneg _
  have hs2 : Real.sqrt wLI ^ 2 = wLI := Real.sq_sqrt hI
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hS : Real.sqrt wLI ≤ t0BandS wX wLC₁ wM₀ := by
    have hC : wLC₁ = Real.sqrt wLI := rfl
    have hM : wM₀ = 0 := rfl
    unfold t0BandS bandSupS
    rw [hC, hM, mul_zero, Real.exp_zero, mul_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hs0, mul_nonneg (Real.sqrt_nonneg 2) hc,
      mul_nonneg htail (by linarith : (0 : ℝ) ≤ 1 + seamT0 wX)]
  unfold t0BandB
  nlinarith [pow_le_pow_left₀ hs0 hS 2, sq_nonneg (t0BandS wX wLC₁ wM₀)]

theorem w474L_c95 : (374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 :
    ℕ) : ℝ)) ≤ (Real.log wX) ^ (-(1 : ℝ) / 500)) := by
  rw [mul_zero, zero_mul, zero_mul]
  exact Real.rpow_nonneg w474L_L_pos.le _

theorem w474L_c96 : (5760 * (a2RowsSum_L w474LM w474Xd + (0 : ℝ) * (2 / (w474LM : ℝ))) ≤ (Real.log
    wX) ^ (-(1 : ℝ) / 500)) := by
  have hM1 := w474L_M_pos
  have hXd1 : 1 ≤ w474Xd := le_trans (by norm_num) w474L_Xd_ge
  rw [zero_mul, add_zero, a2RowsSum_door_decomp_L hM1 hXd1, s15_a2Level1_L_exp hM1]
  have hXw : ((w474Xd : ℕ) : ℝ) = wX := rfl
  rw [hXw]
  clear hXw hXd1
  have hΛlo := w474_Λ_lo
  have hΛhi := w474_Λ_hi
  have hL0 := w474L_L_pos
  have hLΛ := w474L_L_ge
  have hX0 : 0 < wX := by linarith [w474L_wX_ge]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hT0 : 0 < Real.exp (-(10 : ℝ) ^ 44) := Real.exp_pos _
  -- the level-1 term
  have h1 : Real.exp ((1 / 3) * Real.log (Real.log
      ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 1 : ℕ) : ℝ))
      - (1 / 12) * ((AdoorL w474LM : ℕ) : ℝ) * Real.log 2) ≤ Real.exp (-(10 : ℝ) ^ 44) := by
    apply Real.exp_le_exp.mpr
    have hLL := w474L_loglogQ1
    rw [w474L_A_real]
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
  have hP1 : (0 : ℝ) < ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ) := by
    have := calP_door_one_ge_L hM1; linarith
  have hP12 : ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)
      ≤ ((calP (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ) := by
    exact_mod_cast calP_door_one_le_two_L hM1
  have hinv1 : 1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)
      = Real.exp (-(((AdoorL w474LM : ℕ) : ℝ) * Real.log 2)) := by
    rw [← log_calP_door_one_L, Real.exp_neg, Real.exp_log hP1, one_div]
  have hinvP : 1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)
      + 1 / ((calP (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ)
      ≤ 2 * Real.exp (-(((AdoorL w474LM : ℕ) : ℝ) * Real.log 2)) := by
    have := one_div_le_one_div_of_le hP1 hP12
    linarith
  have hlogb : Real.logb 2 (2 * wX) ≤ 3 * Real.log wX := by
    unfold Real.logb
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne', div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hl2.le hL0.le]
  have hw : Real.log wX * Real.exp (-(((AdoorL w474LM : ℕ) : ℝ) * Real.log 2))
      ≤ Real.exp (-(10 : ℝ) ^ 44) := by
    have hLe : Real.log wX = Real.exp (Real.log (Real.log wX)) := (Real.exp_log hL0).symm
    rw [hLe, ← Real.exp_add, w474L_A_real]
    apply Real.exp_le_exp.mpr
    linarith
  have hS0 : (0 : ℝ) ≤ 1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)
      + 1 / ((calP (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ) :=
    add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hprod := mul_le_mul hlogb hinvP hS0 (by linarith)
  -- opaque names for every quotient, so that `linarith` reads them as atoms
  set w := Real.exp (-(((AdoorL w474LM : ℕ) : ℝ) * Real.log 2)) with hwdef
  set lb := Real.logb 2 (2 * wX) with hlbdef
  set S := 1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)
      + 1 / ((calP (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ) with hSdef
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
      ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 1 : ℕ) : ℝ))
      - (1 / 12) * ((AdoorL w474LM : ℕ) : ℝ) * Real.log 2) with hA1def
  set D := (2 * Real.exp 1 + 2) / wX with hDdef
  set R := Real.log wX ^ (-(1 : ℝ) / 500) with hRdef
  linarith

theorem w474L_c98 : (8448 * wLC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀) + 1787702400 * a2Level1_L
    w474LM + 188133 * (Real.log wX) ^ (-(1 : ℝ) / 500) + 304128 * ballSupC ^ 2 * ((Real.log wX) ^
    (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2) + 6315000 / wh ≤ wLB) := by
  exact le_of_eq rfl

/-! ## `DoorRowCarried_L` at the linear point -/

/-- **`DoorRowCarried_L` holds** at the linear point `M = 2^115`, with `B = wLB`. -/
theorem doorRowCarried_L_witness :
    DoorRowCarried_L 0 wcq 0 0 0 0 0 0 0 0 w474χ w474LM w474Xd 0 wLB :=
  ⟨wP, wQ, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wLVJ, wL, wCb, wkmin, wYmax, wε, wLC₁, wM₀, wcq, wcg,
      wcW, wSW, wRbar0, wLDmask,
   w474_c01, w474_c02, w474_c03, w474_c04, w474_c05, w474_c06, w474_c07, w474_c08, w474_c09,
      w474_c10, w474_c11, w474_c12, w474_c13, w474L_c14, w474_c15, w474_c16, w474_c17, w474_c18,
      w474_c19, w474_c20, w474_c21, w474_c22, w474_c23, w474_c24, w474_c25, w474L_c26, w474L_c27,
      w474_c28, w474L_c29, w474_c30, w474_c31, w474_c32, w474_c33, w474_c34, w474L_c35, w474_c36,
      w474_c37, w474_c38, w474_c39, w474_c40, w474_c41, w474_c42, w474_c43, w474_c44, w474L_c45,
      w474_c46, w474_c47, w474_c48, w474_c49, w474_c50, w474_c51, w474_c52, w474_c53, w474_c54,
      w474_c55, w474_c56, w474_c57, w474_c58, w474_c59, w474_c60, w474_c61, w474_c62, w474_c63,
      w474_c64, w474_c65, w474_c66, w474_c67, w474L_c68, w474L_c69, w474L_c70, w474_c71, w474_c72,
      w474_c73, w474_c74, w474_c75, w474_c76, w474_c77, w474_c78, w474_c79, w474_c80, w474_c81,
      w474_c82, w474_c83, w474_c84, w474_c85, w474_c86, w474_c87, w474_c88, w474_c89, w474_c90,
      w474_c91, w474L_c92, w474L_c93, w474_c94, w474L_c95, w474L_c96, w474_c97, w474L_c98⟩

/-! ## `DoorRowCarriedPool_L` at the linear point -/

/-- `π₀` of the `Pool_L` witness: the max of the four left sides the register bounds by it. -/
def wPoolLπ : ℝ :=
  max (max (max (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)))
    (5760 * (a2RowsSum_L w474LM w474Xd + (0 : ℝ) * (2 / (w474LM : ℝ)))))
    ((Real.log wX) ^ (-theta293 + wε))) (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500))

/-- The grade of the `Pool_L` witness: the envelope's own left side. -/
def wPoolLB : ℝ := 8448 * wLC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀)
    + 1787702400 * a2Level1_L w474LM + 188133 * wPoolLπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wPoolL_c95 : (374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1
    : ℕ) : ℝ)) ≤ wPoolLπ) := by
  unfold wPoolLπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem wPoolL_c94 : ((0 : ℝ) ≤ wPoolLπ) := by
  have h0 : 374784 * (0 : ℝ) * Real.exp 3
      * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)) = 0 := by
    rw [mul_zero, zero_mul, zero_mul]
  exact (le_of_eq h0.symm).trans wPoolL_c95

theorem wPoolL_c96 : (5760 * (a2RowsSum_L w474LM w474Xd + (0 : ℝ) * (2 / (w474LM : ℝ))) ≤ wPoolLπ)
    := by
  unfold wPoolLπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))

theorem wPoolL_c97 : ((Real.log wX) ^ (-theta293 + wε) ≤ wPoolLπ) := by
  unfold wPoolLπ
  exact le_max_of_le_left (le_max_right _ _)

theorem wPoolL_c98 : (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500) ≤ wPoolLπ) := by
  unfold wPoolLπ
  exact le_max_right _ _

theorem wPoolL_c99 : (8448 * wLC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀) + 1787702400 * a2Level1_L
    w474LM + 188133 * wPoolLπ + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 +
    Real.log (Real.log wX)) ^ 2) + 6315000 / wh ≤ wPoolLB) := by
  exact le_of_eq rfl

/-- **`DoorRowCarriedPool_L` holds** at the linear point, with `π₀ = wPoolLπ`, `B = wPoolLB`. -/
theorem doorRowCarriedPool_L_witness :
    DoorRowCarriedPool_L 0 wcq 0 0 0 0 0 0 0 0 w474χ w474LM w474Xd 0 wPoolLB :=
  ⟨wP, wQ, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wLVJ, wL, wCb, wkmin, wYmax, wε, wLC₁, wM₀, wcq, wcg,
      wcW, wSW, wRbar0, wLDmask, wPoolLπ,
   w474_c01, w474_c02, w474_c03, w474_c04, w474_c05, w474_c06, w474_c07, w474_c08, w474_c09,
      w474_c10, w474_c11, w474_c12, w474_c13, w474L_c14, w474_c15, w474_c16, w474_c17, w474_c18,
      w474_c19, w474_c20, w474_c21, w474_c22, w474_c23, w474_c24, w474_c25, w474L_c26, w474L_c27,
      w474_c28, w474L_c29, w474_c30, w474_c31, w474_c32, w474_c33, w474_c34, w474L_c35, w474_c36,
      w474_c37, w474_c38, w474_c39, w474_c40, w474_c41, w474_c42, w474_c43, w474_c44, w474L_c45,
      w474_c46, w474_c47, w474_c48, w474_c49, w474_c50, w474_c51, w474_c52, w474_c53, w474_c54,
      w474_c55, w474_c56, w474_c57, w474_c58, w474_c59, w474_c60, w474_c62, w474_c63, w474_c64,
      w474_c65, w474_c66, w474_c67, w474L_c68, w474L_c69, w474L_c70, w474_c71, w474_c72, w474_c73,
      w474_c74, w474_c75, w474_c76, w474_c77, w474_c78, w474_c79, w474_c80, w474_c81, w474_c82,
      w474_c83, w474_c84, w474_c85, w474_c86, w474_c87, w474_c88, w474_c89, w474_c90, w474_c91,
      w474L_c92, w474L_c93, w474_c94, wPoolL_c94, wPoolL_c95, wPoolL_c96, wPoolL_c97, wPoolL_c98,
      wPoolL_c99⟩

/-! ## `DoorRowCarriedJoin_L` at the linear point -/

/-- `π₀` of the `Join_L` witness: the max of the four left sides the register bounds by it. -/
def wJoinLπ : ℝ :=
  max (max (max (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)))
    (5760 * (a2RowsSum'_L w474LM w474Xd + (0 : ℝ) * (2 / (w474LM : ℝ)))))
    ((Real.log wX) ^ (-theta293 + wε))) (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500))

/-- The grade of the `Join_L` witness: the envelope's own left side. -/
def wJoinLB : ℝ := 8448 * wLC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀)
    + 1787702400 * a2Level1_L w474LM + 188133 * wJoinLπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wJoinL_c95 : (374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1
    : ℕ) : ℝ)) ≤ wJoinLπ) := by
  unfold wJoinLπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem wJoinL_c94 : ((0 : ℝ) ≤ wJoinLπ) := by
  have h0 : 374784 * (0 : ℝ) * Real.exp 3
      * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)) = 0 := by
    rw [mul_zero, zero_mul, zero_mul]
  exact (le_of_eq h0.symm).trans wJoinL_c95

theorem wJoinL_c96 : (5760 * (a2RowsSum'_L w474LM w474Xd + (0 : ℝ) * (2 / (w474LM : ℝ))) ≤ wJoinLπ)
    := by
  unfold wJoinLπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))

theorem wJoinL_c97 : ((Real.log wX) ^ (-theta293 + wε) ≤ wJoinLπ) := by
  unfold wJoinLπ
  exact le_max_of_le_left (le_max_right _ _)

theorem wJoinL_c98 : (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500) ≤ wJoinLπ) := by
  unfold wJoinLπ
  exact le_max_right _ _

theorem wJoinL_c99 : (8448 * wLC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀) + 1787702400 * a2Level1_L
    w474LM + 188133 * wJoinLπ + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 +
    Real.log (Real.log wX)) ^ 2) + 6315000 / wh ≤ wJoinLB) := by
  exact le_of_eq rfl

/-- **`DoorRowCarriedJoin_L` holds** at the linear point, with `π₀ = wJoinLπ`, `B = wJoinLB`. -/
theorem doorRowCarriedJoin_L_witness :
    DoorRowCarriedJoin_L 0 wcq 0 0 0 0 0 0 0 0 w474χ w474LM w474Xd 0 wJoinLB :=
  ⟨wP, wQ, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wLVJ, wL, wCb, wkmin, wYmax, wε, wLC₁, wM₀, wcq, wcg,
      wcW, wSW, wRbar0, wLDmask, wJoinLπ,
   w474_c01, w474_c02, w474_c03, w474_c04, w474_c05, w474_c06, w474_c07, w474_c08, w474_c09,
      w474_c10, w474_c11, w474_c12, w474_c13, w474L_c14, w474_c15, w474_c16, w474_c17, w474_c18,
      w474_c19, w474_c20, w474_c21, w474_c22, w474_c23, w474_c24, w474_c25, w474L_c26, w474L_c27,
      w474_c28, w474L_c29, w474_c30, w474_c31, w474_c32, w474_c33, w474_c34, w474L_c35, w474_c36,
      w474_c37, w474_c38, w474_c39, w474_c40, w474_c41, w474_c42, w474_c43, w474_c44, w474L_c45,
      w474_c46, w474_c47, w474_c48, w474_c49, w474_c50, w474_c51, w474_c52, w474_c53, w474_c54,
      w474_c55, w474_c56, w474_c57, w474_c58, w474_c59, w474_c60, w474_c62, w474_c63, w474_c64,
      w474_c65, w474_c66, w474_c67, w474L_c68, w474L_c69, w474L_c70, w474_c71, w474_c72, w474_c73,
      w474_c74, w474_c75, w474_c76, w474_c77, w474_c78, w474_c79, w474_c80, w474_c81, w474_c82,
      w474_c83, w474_c84, w474_c85, w474_c86, w474_c87, w474_c88, w474_c89, w474_c90, w474_c91,
      w474L_c92, w474L_c93, w474_c94, wJoinL_c94, wJoinL_c95, wJoinL_c96, wJoinL_c97, wJoinL_c98,
      wJoinL_c99⟩

/-! ## The `_L_gk` twins at `K = 0` -/

/-- At the lever `K = 0` the linear door's levered datum is the unlevered one. -/
theorem doorChiCoeff_L_gk_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) :
    doorChiCoeff_L_gk 0 χ M = doorChiCoeff_L χ M := by
  unfold doorChiCoeff_L_gk doorChiCoeff_L
  rw [s13GK_zero]

/-- At the lever `K = 0` the linear door's levered row sum is the unlevered one. -/
theorem a2RowsSum_L_gk_zero (M Xd : ℕ) : a2RowsSum_L_gk 0 M Xd = a2RowsSum_L M Xd := by
  unfold a2RowsSum_L_gk a2RowsSum_L
  rw [s13GK_zero]

/-- At the lever `K = 0` the linear door's levered `X_d`-free row sum is the unlevered one. -/
theorem a2RowsSum'_L_gk_zero (M Xd : ℕ) : a2RowsSum'_L_gk 0 M Xd = a2RowsSum'_L M Xd := by
  unfold a2RowsSum'_L_gk a2RowsSum'_L
  rw [s13GK_zero]

/-- At the lever `K = 0` the levered register IS `DoorRowCarried_L`, at every argument. -/
theorem doorRowCarried_L_gk_zero_iff (Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarried_L_gk 0 Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarried_L Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarried_L_gk DoorRowCarried_L
  rw [doorChiCoeff_L_gk_zero, s13GK_zero]

/-- **`DoorRowCarried_L_gk` holds** at `K = 0` and the linear point. -/
theorem doorRowCarried_L_gk_witness :
    DoorRowCarried_L_gk 0 0 wcq 0 0 0 0 0 0 0 0 w474χ w474LM w474Xd 0 wLB :=
  (doorRowCarried_L_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr doorRowCarried_L_witness

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedPool_L`, at every argument. -/
theorem doorRowCarriedPool_L_gk_zero_iff (Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedPool_L_gk 0 Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedPool_L Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedPool_L_gk DoorRowCarriedPool_L
  rw [doorChiCoeff_L_gk_zero, s13GK_zero, a2RowsSum_L_gk_zero]

/-- **`DoorRowCarriedPool_L_gk` holds** at `K = 0` and the linear point. -/
theorem doorRowCarriedPool_L_gk_witness :
    DoorRowCarriedPool_L_gk 0 0 wcq 0 0 0 0 0 0 0 0 w474χ w474LM w474Xd 0 wPoolLB :=
  (doorRowCarriedPool_L_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    doorRowCarriedPool_L_witness

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedJoin_L`, at every argument. -/
theorem doorRowCarriedJoin_L_gk_zero_iff (Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedJoin_L_gk 0 Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedJoin_L Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedJoin_L_gk DoorRowCarriedJoin_L
  rw [doorChiCoeff_L_gk_zero, s13GK_zero, a2RowsSum'_L_gk_zero]

/-- **`DoorRowCarriedJoin_L_gk` holds** at `K = 0` and the linear point. -/
theorem doorRowCarriedJoin_L_gk_witness :
    DoorRowCarriedJoin_L_gk 0 0 wcq 0 0 0 0 0 0 0 0 w474χ w474LM w474Xd 0 wJoinLB :=
  (doorRowCarriedJoin_L_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    doorRowCarriedJoin_L_witness

end Salt.MR

#audit_axioms Salt.MR.doorRowCarried_L_witness Salt.MR.doorRowCarriedPool_L_witness
#audit_axioms Salt.MR.doorRowCarriedJoin_L_witness
#audit_axioms Salt.MR.doorChiCoeff_L_gk_zero Salt.MR.a2RowsSum_L_gk_zero
#audit_axioms Salt.MR.a2RowsSum'_L_gk_zero Salt.MR.doorRowCarried_L_gk_zero_iff
#audit_axioms Salt.MR.doorRowCarriedPool_L_gk_zero_iff Salt.MR.doorRowCarriedJoin_L_gk_zero_iff
#audit_axioms Salt.MR.doorRowCarried_L_gk_witness Salt.MR.doorRowCarriedPool_L_gk_witness
#audit_axioms Salt.MR.doorRowCarriedJoin_L_gk_witness
