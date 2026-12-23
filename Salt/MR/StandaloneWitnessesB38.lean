/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.VacuityWitnesses
import Salt.Entropy.Chowla.TowerExport
import Salt.Entropy.Chowla.HloExport
import Salt.MR.V7Rated
import Salt.MR.V7RatedH
import Salt.MR.S13FramesA
import Salt.MR.S13FramesLinear
import Salt.MR.DoorRowCarriedW.Point
import Salt.MR.S15SelLinear
import Salt.MR.S15SelLinearWide
import Salt.MR.M4ClosureRepair
import Salt.MR.KLever
import Salt.MR.S16Budget
import Salt.MR.S16FlatTerminalLinearH
import Salt.MR.S11Arc36
import Salt.MR.ArcRegimeWeaken
import Salt.MR.PortClose

/-!
# O114 inhabitants, batch 38: fourteen hypothesis bundles at their producers' points

PURELY ADDITIVE: no landed declaration is touched.

This is an O114 INHABITANT file. Each theorem below is a closed witness of one hypothesis bundle
at a stated point, obtained by instantiating a landed producer there (or, for the two sieved-door
bundles, by the trivial bound on a `1`-bounded datum under a probability measure). Its theorems
are witnesses, not producers: none is consumed outside this file (its last section uses two at a
point, for the vacuity gate), and none bears on the open content of the bundle it inhabits.

Where a landed theorem gives the point only inside an `∃` (a regime from a builder, an opaque
constant of a supply, a lever level chosen after the regime), the witness keeps the `∃`. The
helpers marked `_b38` are generic in an exponent or a threshold, so that no tactic ever meets a
tower numeral (`w474M = 2 ^ 2 ^ 115`, `2 ^ 8192`): the witnesses instantiate them by unification.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The co-factor supplies at the rated socket -/

/-- A regime at `ε = 1/500` whose base clears `λ₋ ≥ 518`, `loglogFloor50` and any given threshold
`T` on `log H₋` (hence on `log H₊`): `chowlaRegime_exists_param_tower_45` at the floor
`⌈exp (max (e^518) T)⌉`. -/
theorem regime_cofactor_b38 (T : ℝ) :
    ∃ R : ChowlaRegime, R.eps = 1 / 500 ∧ (518 : ℝ) ≤ Real.log (Real.log (R.Hlo : ℝ)) ∧
      loglogFloor50 ≤ R.Hlo ∧ T ≤ Real.log (R.Hlo : ℝ) ∧ T ≤ Real.log (R.Hhi : ℝ) := by
  obtain ⟨R, hReps, hHlo, -⟩ := chowlaRegime_exists_param_tower_45 (1 / 500) (by norm_num)
    (by norm_num) ⌈Real.exp (max (Real.exp 518) T)⌉₊
  have hE : Real.exp (max (Real.exp 518) T) ≤ (R.Hlo : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hHlo)
  have hpos : (0 : ℝ) < (R.Hlo : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hE
  have hlog : max (Real.exp 518) T ≤ Real.log (R.Hlo : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hE
    rwa [Real.log_exp] at h
  have h518 : Real.exp 518 ≤ Real.log (R.Hlo : ℝ) := le_trans (le_max_left _ _) hlog
  have hll : (518 : ℝ) ≤ Real.log (Real.log (R.Hlo : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 518) h518
    rwa [Real.log_exp] at h
  have hfl : loglogFloor50 ≤ R.Hlo := by
    unfold loglogFloor50
    refine le_trans (Nat.ceil_mono (Real.exp_le_exp.mpr ?_)) hHlo
    exact le_trans (Real.exp_le_exp.mpr (by norm_num)) (le_max_left _ _)
  have hHhi : Real.log (R.Hlo : ℝ) ≤ Real.log (R.Hhi : ℝ) :=
    Real.log_le_log hpos (by exact_mod_cast R.hHlohi)
  exact ⟨R, hReps, hll, hfl, le_trans (le_max_right _ _) hlog,
    le_trans (le_trans (le_max_right _ _) hlog) hHhi⟩

/-- `S16CofactorSupply_L_gk` holds at `K = 0`, `C_q = 1`, `M = 1`, at a regime of
`regime_cofactor_b38` past the supply's opaque thresholds: `cofkR_cofactorSupply_L_gk_rated`. -/
theorem s16CofactorSupply_L_gk_witness :
    ∃ R : ChowlaRegime, R.eps = 1 / 500 ∧ S16CofactorSupply_L_gk 0 1 R 1 := by
  obtain ⟨Xsk, Y0, Kvt, Cb, -, -, -, -, hsup⟩ := cofkR_cofactorSupply_L_gk_rated
  obtain ⟨R, hReps, h518, hfl, hT1, hT2⟩ := regime_cofactor_b38
    (max (cofkRThr 1 Cb Xsk Y0) (4 * (32 * Kvt + 32 * (2 * 0 + Real.log 4 + 50))))
  refine ⟨R, hReps, hsup 0 1 R 1 le_rfl one_pos ?_ h518 hfl
    (le_trans (le_max_left _ _) hT1) ?_⟩
  · rw [hReps]
    norm_num
  · have h := le_trans (le_max_right _ _) hT2
    rw [Nat.cast_one, Real.log_one]
    linarith

/-- `S16CofactorSupply_LH_gk` holds at `h = 1`, `K = 0`, `C_q = 1`, `M = 1`, at a regime of
`regime_cofactor_b38`: `cofkR_cofactorSupply_L_gk_rated_h_b9` (`log 1 ≤ 9`). -/
theorem s16CofactorSupply_LH_gk_witness :
    ∃ R : ChowlaRegime, R.eps = 1 / 500 ∧ S16CofactorSupply_LH_gk 1 0 1 R 1 := by
  obtain ⟨Xsk, Y0, Kvt, Cb, -, -, -, -, hsup⟩ :=
    cofkR_cofactorSupply_L_gk_rated_h_b9 1 one_pos (by rw [Nat.cast_one, Real.log_one]; norm_num)
  obtain ⟨R, hReps, h518, hfl, hT1, hT2⟩ := regime_cofactor_b38
    (max (cofkRThr 1 Cb Xsk Y0) (4 * (32 * Kvt + 32 * (2 * 0 + Real.log 4 + 50))))
  refine ⟨R, hReps, hsup 0 1 R 1 le_rfl one_pos ?_ h518 hfl
    (le_trans (le_max_left _ _) hT1) ?_⟩
  · rw [hReps]
    norm_num
  · have h := le_trans (le_max_right _ _) hT2
    rw [Nat.cast_one, Real.log_one]
    linarith

/-- `S16CofactorSupply_gk` holds at `K = 0`, `C_q = 1`, `M = 1`, at the regime of
`s16CofactorSupply_L_gk_witness`. At `M = 1` the landed door is the linear door:
`Adoor 1 = 2 ^ 36 = AdoorL 1` (`Nat.log 2 1 = 0`), so `doorRowFloor 1 = doorRowFloorL 1`, every
`SocketBase R 1` is a `SocketBaseL R 1`, and the two co-factor blocks read the same pieces. -/
theorem s16CofactorSupply_gk_witness :
    ∃ R : ChowlaRegime, R.eps = 1 / 500 ∧ S16CofactorSupply_gk 0 1 R 1 := by
  obtain ⟨R, hReps, hsup⟩ := s16CofactorSupply_L_gk_witness
  refine ⟨R, hReps, ?_⟩
  have hA : Adoor 1 = AdoorL 1 := by simp [Adoor, AdoorL]
  have hF : doorRowFloor 1 = doorRowFloorL 1 := by rw [doorRowFloor, doorRowFloorL, hA]
  intro H L q j A s hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
  rw [hA]
  exact hsup H L q j A s ⟨h1, h2, h3, h4, h5, h6, hF.symm.trans_le h7, h8⟩

/-! ## The `M`-selection systems at a door `M = 2 ^ k` -/

/-- `log 2 · n ≤ log N` from `2 ^ n ≤ N`. -/
theorem log_two_mul_le_log_b38 {n N : ℕ} (h : 2 ^ n ≤ N) :
    Real.log 2 * (n : ℝ) ≤ Real.log (N : ℝ) := by
  have h' : (2 : ℝ) ^ n ≤ (N : ℝ) := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hl
  linarith

/-- `log (2 ^ n) = n · log 2`, with the power in `ℕ`. -/
theorem log_two_pow_cast_b38 (n : ℕ) : Real.log (((2 ^ n : ℕ)) : ℝ) = (n : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- `-1 ≤ log log 2`, from `log 2 ≥ 1/2`. -/
theorem neg_one_le_loglog_two_b38 : -1 ≤ Real.log (Real.log 2) := by
  have hl2 := Real.log_two_gt_d9
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 : ℝ) / 2 ≤ Real.log 2)
  have h2 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hl2' := Real.log_two_lt_d9
  linarith

/-- The absorption line `log 8640 ≤ (θ₂₉₃ − 1/500)·log(log 2 · n)` once `2 ^ k ≤ n` with
`k ≥ 10000`: `log 8640 ≤ 14·log 2` against `1413·10⁻⁶·6900` (`theta293_sub_lower`). -/
theorem absorb_of_two_pow_b38 {k n : ℕ} (hk : 10000 ≤ k) (hn : 2 ^ k ≤ n) :
    Real.log 8640 ≤ (theta293 - 1 / 500) * Real.log (Real.log 2 * (n : ℝ)) := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl2pos : (0 : ℝ) < Real.log 2 := by linarith
  have h8640 : Real.log 8640 ≤ 14 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8640) (by norm_num : (8640 : ℝ) ≤ 2 ^ 14)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hnR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < Real.log 2 * (2 : ℝ) ^ k := by positivity
  have hmono : Real.log (Real.log 2 * (2 : ℝ) ^ k) ≤ Real.log (Real.log 2 * (n : ℝ)) :=
    Real.log_le_log hpos (mul_le_mul_of_nonneg_left hnR hl2pos.le)
  have heq : Real.log (Real.log 2 * (2 : ℝ) ^ k)
      = Real.log (Real.log 2) + (k : ℝ) * Real.log 2 := by
    rw [Real.log_mul hl2pos.ne' (by positivity), Real.log_pow]
  have hll2 := neg_one_le_loglog_two_b38
  have hkR : (10000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkl : (10000 : ℝ) * 0.6931471803 ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul hkR hl2.le (by norm_num) (by linarith)
  have hL : 6900 ≤ Real.log (Real.log 2 * (n : ℝ)) := by linarith
  have hθ := theta293_sub_lower
  have hprod : 1413 / 1000000 * Real.log (Real.log 2 * (n : ℝ))
      ≤ (theta293 - 1 / 500) * Real.log (Real.log 2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hθ (by linarith)
  linarith

/-- The headroom slot of the selection builders at `ε = 1/2`: `4·B ≤ H₊` gives
`B ≤ 4·⌊ε²·H₊⌋ + 1`. -/
theorem hhead_half_b38 {R : ChowlaRegime} (hR : R.eps = 1 / 2) {B : ℕ} (hB : 4 * B ≤ R.Hhi) :
    B ≤ 4 * ⌊R.eps ^ 2 * (R.Hhi : ℚ)⌋₊ + 1 := by
  have hBq : ((4 * B : ℕ) : ℚ) ≤ (R.Hhi : ℚ) := by exact_mod_cast hB
  push_cast at hBq
  have hfl : B ≤ ⌊R.eps ^ 2 * (R.Hhi : ℚ)⌋₊ := by
    apply Nat.le_floor
    rw [hR, show ((1 : ℚ) / 2) ^ 2 = 1 / 4 by norm_num]
    linarith
  omega

/-- `MSelect 1 1 1` holds at the door `M = 2 ^ k` (`k ≥ 10000`), at the regime of
`chowlaRegime_exists_param_tower_45` (`ε = 1/2`) with `H₋ ≥ 2 ^ doorRowFloor M`:
`s13_MSelect_of_headroom`. -/
theorem mSelect_of_pow_b38 {M k : ℕ} (hM : M = 2 ^ k) (hk : 10000 ≤ k) :
    ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧ MSelect 1 1 1 R M := by
  subst hM
  obtain ⟨R, hReps, hHlo, -⟩ := chowlaRegime_exists_param_tower_45 (1 / 2) (by norm_num)
    (by norm_num) (2 ^ doorRowFloor (2 ^ k))
  have hA : 2 ^ 36 ≤ Adoor (2 ^ k) := Adoor_ge (2 ^ k)
  have hn : 2 ^ k * 2 ^ 36 ≤ doorRowFloor (2 ^ k) := by
    rw [doorRowFloor]
    exact Nat.mul_le_mul_left _ hA
  have ht : k < 2 ^ k := Nat.lt_two_pow_self
  have h36 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  rw [h36] at hn
  have hkn : 2 ^ k ≤ doorRowFloor (2 ^ k) := by omega
  have h3 : 106 + 6 * k ≤ doorRowFloor (2 ^ k) := by omega
  have h24 : (24 : ℕ) ≤ 2 ^ k :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ k))
  have h242 : (242 : ℕ) ≤ Adoor (2 ^ k) := le_trans (by norm_num) hA
  have hB : 4 * s13BlockExp (2 ^ k) ≤ R.Hhi := by
    have hB1 := s13BlockExp_le_L (M := 2 ^ k) Nat.one_le_two_pow
    have hB2 := s13BlockExp_L_le (M := 2 ^ k) Nat.one_le_two_pow
    have hpow : 4 * (2 ^ 104 * (2 ^ k) ^ 6) = 2 ^ (106 + 6 * k) := by ring
    calc 4 * s13BlockExp (2 ^ k) ≤ 4 * (2 ^ 104 * (2 ^ k) ^ 6) :=
          Nat.mul_le_mul_left 4 (le_trans hB1 hB2)
      _ = 2 ^ (106 + 6 * k) := hpow
      _ ≤ 2 ^ doorRowFloor (2 ^ k) := Nat.pow_le_pow_right (by norm_num) h3
      _ ≤ R.Hlo := hHlo
      _ ≤ R.Hhi := R.hHlohi
  refine ⟨R, hReps, s13_MSelect_of_headroom ?_ (log_two_mul_le_log_b38 hHlo) ?_
    (absorb_of_two_pow_b38 hk hkn) (hhead_half_b38 hReps hB)⟩
  · rw [mul_one, div_one]
    exact_mod_cast h24
  · rw [mul_one]
    exact_mod_cast h242

/-- `MSelect` holds at `C_g = δ₀ = 1`, `Λ = 1`, the door `M = w474M = 2 ^ 2 ^ 115`, at the regime
of `chowlaRegime_exists_param_tower_45` (`ε = 1/2`, `H₋ ≥ 2 ^ doorRowFloor M`):
`mSelect_of_pow_b38` (from `s13_MSelect_of_headroom`). `Λ` is a free field of the bundle; `Λ = 1`
is not the design reading `Λ ≥ λ₊`. -/
theorem mSelect_witness : ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧ MSelect 1 1 1 R w474M :=
  mSelect_of_pow_b38 (k := 2 ^ 115) rfl (by norm_num)

/-- `MSelect_gk` holds at `K = 0`, at the point of `mSelect_witness`: `MSelect.to_gk0`. -/
theorem mSelect_gk_witness : ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧ MSelect_gk 0 1 1 1 R w474M := by
  obtain ⟨R, hR, h⟩ := mSelect_witness
  exact ⟨R, hR, h.to_gk0⟩

/-- `MSelect_L 1 1 λ₊` holds at the door `M = 2 ^ m` (`5000 ≤ m ≤ 8192`), at the regime of
`chowlaRegime_exists_param_tower_45_hloCap` (`ε = 1/2`, `H₋ = 2 ^ doorRowFloorL M`):
`s13_MSelect_L_of_headroom`; `λ₊ ≤ λ₋ ^ (9/2)` keeps `gRows` far below `AdoorL M = 2^36·M`. -/
theorem mSelect_L_of_pow_b38 {m : ℕ} (hm1 : 5000 ≤ m) (hm2 : m ≤ 8192) :
    ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧
      MSelect_L 1 1 (Real.log (Real.log ((R.Hhi : ℕ) : ℝ))) R (2 ^ m) := by
  have hn : doorRowFloorL (2 ^ m) = 2 ^ (2 * m + 36) := by
    rw [doorRowFloorL, AdoorL]
    ring
  have ht : 2 * m < 2 ^ (2 * m) := Nat.lt_two_pow_self
  have h22 : 4000000 ≤ 2 ^ doorRowFloorL (2 ^ m) := by
    rw [hn]
    have h1 : 2 * m + 36 < 2 ^ (2 * m + 36) := Nat.lt_two_pow_self
    exact le_trans (by norm_num : 4000000 ≤ 2 ^ 22)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨R, hReps, hHlo, htow, hcap⟩ := chowlaRegime_exists_param_tower_45_hloCap (1 / 2)
    (by norm_num) (by norm_num) (2 ^ doorRowFloorL (2 ^ m))
  have hHloEq : R.Hlo = 2 ^ doorRowFloorL (2 ^ m) := hcap.trans (hloCap_half_eq h22)
  -- ⟦the base scale⟧
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl2pos : (0 : ℝ) < Real.log 2 := by linarith
  have e2 : Real.log ((R.Hlo : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m + 36) * Real.log 2 := by
    rw [hHloEq, log_two_pow_cast_b38, hn, Nat.cast_pow, Nat.cast_ofNat]
  have e3 : Real.log (Real.log ((R.Hlo : ℕ) : ℝ))
      = (((2 * m + 36 : ℕ)) : ℝ) * Real.log 2 + Real.log (Real.log 2) := by
    rw [e2, Real.log_mul (by positivity) hl2pos.ne', Real.log_pow]
  have hc : (((2 * m + 36 : ℕ)) : ℝ) = 2 * (m : ℝ) + 36 := by norm_num
  rw [hc] at e3
  have hmR1 : (5000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmR2 : (m : ℝ) ≤ 8192 := by exact_mod_cast hm2
  have hll2 : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos hl2pos.le (by linarith)
  have hll2' := neg_one_le_loglog_two_b38
  have hp1 : (2 * (m : ℝ) + 36) * 0.6931471803 ≤ (2 * (m : ℝ) + 36) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (by linarith)
  have hp2 : (2 * (m : ℝ) + 36) * Real.log 2 ≤ (2 * (m : ℝ) + 36) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2'.le (by linarith)
  have hlo50 : (50 : ℝ) ≤ Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) := by
    rw [e3]
    linarith
  have hhi : Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ≤ 16384 := by
    rw [e3]
    linarith
  -- ⟦the window's top, through the tower⟧
  have hx9 := htow hlo50
  have hx5 : Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ^ ((9 : ℝ) / 2)
      ≤ Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ^ (5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hx5' : Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ^ (5 : ℝ)
      = Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ^ (5 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log (Real.log ((R.Hlo : ℕ) : ℝ))) 5
  have hx16 : Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ^ (5 : ℕ) ≤ (16384 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by linarith) hhi 5
  have hchain : Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ (16384 : ℝ) ^ 5 := by
    calc Real.log (Real.log ((R.Hhi : ℕ) : ℝ))
        ≤ Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ^ ((9 : ℝ) / 2) := hx9
      _ ≤ Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ^ (5 : ℝ) := hx5
      _ = Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ^ (5 : ℕ) := hx5'
      _ ≤ (16384 : ℝ) ^ 5 := hx16
  have hgr : 242 * Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ ((AdoorL (2 ^ m) : ℕ) : ℝ) := by
    have hA : ((AdoorL (2 ^ m) : ℕ) : ℝ) = 2 ^ 36 * (2 : ℝ) ^ m := by
      rw [AdoorL]
      norm_num
    have h50 : (2 : ℝ) ^ 50 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    have h36 : (2 : ℝ) ^ 36 * 2 ^ 50 ≤ 2 ^ 36 * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left h50 (by positivity)
    have hnum : (242 : ℝ) * 16384 ^ 5 ≤ 2 ^ 36 * 2 ^ 50 := by norm_num
    rw [hA]
    calc 242 * Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ 242 * (16384 : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_left hchain (by norm_num)
      _ ≤ 2 ^ 36 * 2 ^ 50 := hnum
      _ ≤ 2 ^ 36 * (2 : ℝ) ^ m := h36
  -- ⟦the block ceiling⟧
  have hB : 4 * s13BlockExp_L (2 ^ m) ≤ R.Hhi := by
    have hB2 := s13BlockExp_L_le (M := 2 ^ m) Nat.one_le_two_pow
    have hpow : 4 * (2 ^ 104 * (2 ^ m) ^ 6) = 2 ^ (106 + 6 * m) := by ring
    have h3 : 106 + 6 * m ≤ doorRowFloorL (2 ^ m) := by
      rw [hn, pow_add]
      have h36 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
      rw [h36]
      omega
    calc 4 * s13BlockExp_L (2 ^ m) ≤ 4 * (2 ^ 104 * (2 ^ m) ^ 6) := Nat.mul_le_mul_left 4 hB2
      _ = 2 ^ (106 + 6 * m) := hpow
      _ ≤ 2 ^ doorRowFloorL (2 ^ m) := Nat.pow_le_pow_right (by norm_num) h3
      _ ≤ R.Hlo := hHlo
      _ ≤ R.Hhi := R.hHlohi
  have h24 : (24 : ℕ) ≤ 2 ^ m :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ m))
  refine ⟨R, hReps, s13_MSelect_L_of_headroom Nat.one_le_two_pow ?_
    (log_two_mul_le_log_b38 hHlo) hgr (absorb_of_two_pow_b38 (by omega) hn.ge)
    (hhead_half_b38 hReps hB)⟩
  rw [mul_one, div_one]
  exact_mod_cast h24

/-- `MSelect_L` holds at `C_g = δ₀ = 1`, `Λ = λ₊ = log log H₊`, the door `M = 2 ^ 8192`, at the
regime of `chowlaRegime_exists_param_tower_45_hloCap` (`ε = 1/2`, `H₋ = 2 ^ doorRowFloorL M`):
`mSelect_L_of_pow_b38` (from `s13_MSelect_L_of_headroom`). -/
theorem mSelect_L_witness :
    ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧
      MSelect_L 1 1 (Real.log (Real.log ((R.Hhi : ℕ) : ℝ))) R (2 ^ 8192) :=
  mSelect_L_of_pow_b38 (m := 8192) (by norm_num) (by norm_num)

/-- `MSelect_L_gk` holds at `K = 0`, at the point of `mSelect_L_witness`: `MSelect_L.to_gk0`. -/
theorem mSelect_L_gk_witness :
    ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧
      MSelect_L_gk 0 1 1 (Real.log (Real.log ((R.Hhi : ℕ) : ℝ))) R (2 ^ 8192) := by
  obtain ⟨R, hR, h⟩ := mSelect_L_witness
  exact ⟨R, hR, h.to_gk0⟩

/-! ## The base-scale cap at the landed socket

The socket conjuncts `s16_baseScaleCapEnd_L_of_xceil` reads are shared by `SocketBase` and
`SocketBaseL`; only the row floor differs, and `doorRowFloorL 0 = 0`. So the endpoint cap at
`M = 0` covers every landed socket, and the lever level `K = H₊` lifts `log 𝒫₂ / 24` past it. -/

/-- `S16BaseScaleCap_gk` holds at `K = H₊`, `M = 1`, at any regime with `ε = 1/500` and the
outer-scale ceiling `log x ≤ (31/ε)·H₊`: `s16_baseScaleCapEnd_L_of_xceil` at `M = 0`. -/
theorem s16BaseScaleCap_gk_of_xceil_b38 {R : ChowlaRegime} (hR : R.eps = 1 / 500)
    (hx : Real.log ((R.x : ℕ) : ℝ) ≤ 31 / (R.eps : ℝ) * ((R.Hhi : ℕ) : ℝ)) :
    S16BaseScaleCap_gk R.Hhi R 1 := by
  have hend := s16_baseScaleCapEnd_L_of_xceil (M := 0) hx
  intro H L q j A s hb
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := hb
  have h7 : doorRowFloorL 0 ≤ j := by
    rw [doorRowFloorL, zero_mul]
    exact Nat.zero_le j
  refine le_trans (hend H L q j A s ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩) ?_
  have heps : (R.eps : ℝ) = 1 / 500 := by
    rw [hR]
    norm_num
  have hA : 1 ≤ Adoor 1 := le_trans (by norm_num) (Adoor_ge 1)
  have ht : R.Hhi < 2 ^ R.Hhi := Nat.lt_two_pow_self
  have hN : 12288 * R.Hhi ≤ 4 * (Adoor 1 * s13GK R.Hhi 1) := by
    rw [s13GK]
    calc 12288 * R.Hhi ≤ 4 * (1 * (3072 * 2 ^ R.Hhi * 1)) := by omega
      _ ≤ 4 * (Adoor 1 * (3072 * 2 ^ R.Hhi * 1)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hA)
  have hNR : (12288 : ℝ) * ((R.Hhi : ℕ) : ℝ) ≤ ((4 * (Adoor 1 * s13GK R.Hhi 1) : ℕ) : ℝ) := by
    exact_mod_cast hN
  have hHhi : (4000000 : ℝ) ≤ ((R.Hhi : ℕ) : ℝ) := by
    exact_mod_cast le_trans R.hHlo_floor R.hHlohi
  have hlogH : Real.log ((R.Hhi : ℕ) : ℝ) ≤ ((R.Hhi : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have h500 : Real.log (1 / (1 / 500 : ℝ)) ≤ 499 := by
    rw [show (1 : ℝ) / (1 / 500) = 500 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 500)]
  have hl2 := Real.log_two_gt_d9
  have hprod : (12288 : ℝ) * ((R.Hhi : ℕ) : ℝ) * 0.6931471803
      ≤ ((4 * (Adoor 1 * s13GK R.Hhi 1) : ℕ) : ℝ) * Real.log 2 :=
    mul_le_mul hNR hl2.le (by norm_num) (Nat.cast_nonneg _)
  rw [s16_logP2, heps, le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
  linarith

/-- `S16BaseScaleCap_gk` holds at `M = 1`, `K = H₊`, at the flat regime of
`chowlaRegimeFlat_exists_param_head_gceil` (`A = 26`, `ε = 1/500`, `Hlo₀ = 0`, `g ≡ 1`):
`s16BaseScaleCap_gk_of_xceil_b38`. -/
theorem s16BaseScaleCap_gk_witness :
    ∃ (R : ChowlaRegime) (K : ℕ), R.eps = 1 / 500 ∧ S16BaseScaleCap_gk K R 1 := by
  obtain ⟨R, hReps, -, -, -, -, -, hx⟩ :=
    chowlaRegimeFlat_exists_param_head_gceil 26 le_rfl (1 / 500) (by norm_num) (by norm_num) 0
      (fun _ _ => 1) (by
        intro Hhi _
        simp only [Nat.cast_one, Real.log_one]
        positivity)
  refine ⟨R.toChowlaRegime, R.toChowlaRegime.Hhi, hReps,
    s16BaseScaleCap_gk_of_xceil_b38 hReps ?_⟩
  rw [hReps]
  exact hx

/-- `S16BaseScaleCap96_gk` holds at the point of `s16BaseScaleCap_gk_witness`:
`s16_baseScaleCap96_of_baseScaleCap`. -/
theorem s16BaseScaleCap96_gk_witness :
    ∃ (R : ChowlaRegime) (K : ℕ), R.eps = 1 / 500 ∧ S16BaseScaleCap96_gk K R 1 := by
  obtain ⟨R, K, hR, h⟩ := s16BaseScaleCap_gk_witness
  exact ⟨R, K, hR, s16_baseScaleCap96_of_baseScaleCap K le_rfl h⟩

/-! ## The door's χ-summed block chain at the inflated cap `h = 1` -/

/-- `0 ≤ arcDen 12 H`. -/
theorem arcDen_nonneg_b38 (H : ℕ) : (0 : ℝ) ≤ arcDen 12 H :=
  Real.rpow_nonneg (Real.log_natCast_nonneg H) _

/-- `arcDen 12` is monotone on a regime's window range. -/
theorem arcDen_le_hi_b38 {R : ChowlaRegime} {H : ℕ} (hlo : R.Hlo ≤ H) (hhi : H ≤ R.Hhi) :
    arcDen 12 H ≤ arcDen 12 R.Hhi := by
  have hH0 : 0 < H := lt_of_lt_of_le (by have := R.hHlo_floor; omega) hlo
  have hH : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH0
  unfold arcDen
  exact Real.rpow_le_rpow (Real.log_natCast_nonneg H)
    (Real.log_le_log hH (by exact_mod_cast hhi)) (by norm_num)

/-- A regime at `ε = 1/2` with `H₋ ≥ arcFloor36`, and a rung `j₀` with
`(4/3)^{j₀} ≥ 260·arcDen 12 H₊`: `chowlaRegime_exists_param_tower_45`, `pow_unbounded_of_one_lt`. -/
theorem regime_arc_b38 :
    ∃ (R : ChowlaRegime) (j₀ : ℕ), R.eps = 1 / 2 ∧ arcFloor36 ≤ R.Hlo ∧
      260 * arcDen 12 R.Hhi ≤ (4 / 3 : ℝ) ^ j₀ := by
  obtain ⟨R, hReps, hHlo, -⟩ := chowlaRegime_exists_param_tower_45 (1 / 2) (by norm_num)
    (by norm_num) arcFloor36
  obtain ⟨j₀, hj⟩ := pow_unbounded_of_one_lt (260 * arcDen 12 R.Hhi) (by norm_num : (1 : ℝ) < 4 / 3)
  exact ⟨R, j₀, hReps, hHlo, hj.le⟩

/-- `M4ChiSummedBlockMeanSqNH_L_gk` holds at `h = 1`, `K = 0`, every `M`, at a regime with
`H₋ ≥ arcFloor36` and a rung `j₀` past `260·arcDen 12 H₊`, with `Fan = 8·arcDen`,
`Ftr = 2·arcDen⁷`: `m4_chiSummedBlockN_of_shiftBlockH_L_gk` on the trivial free row. -/
theorem chiSummedNH_b38 {R : ChowlaRegime} (hfl : arcFloor36 ≤ R.Hlo) {j₀ : ℕ}
    (hj : 260 * arcDen 12 R.Hhi ≤ (4 / 3 : ℝ) ^ j₀) (M : ℕ) :
    M4ChiSummedBlockMeanSqNH_L_gk 1 0 R M
      (m4BclGraded j₀ (fun H => 2 * (4 * (((1 : ℕ) : ℝ) * arcDen 12 H)))
        (fun H => 2 * (((1 : ℕ) : ℝ) * arcDen 12 H) ^ 7)) := by
  have harc8 := arcDen_cube_le_of_arc3 (arc36_of_regime hfl)
  refine m4_chiSummedBlockN_of_shiftBlockH_L_gk 1 0 j₀ ?_ ?_ (fun _ _ _ => le_rfl)
    (fun _ _ _ => le_rfl) ?_ ?_
    (m4_chiSummedShiftBlock_of_freeRowH_L_gk 1 0 (m4_chiSummedFreeRow_trivialH_L_gk 1 0 R M))
  · intro H
    have h0 := arcDen_nonneg_b38 H
    simp only [Nat.cast_one, one_mul]
    linarith
  · intro H
    have h0 := pow_nonneg (arcDen_nonneg_b38 H) 7
    simp only [Nat.cast_one, one_mul]
    linarith
  · intro H hlo hhi
    have h0 := arcDen_nonneg_b38 H
    have hm := arcDen_le_hi_b38 hlo hhi
    simp only [Nat.cast_one, one_mul]
    linarith
  · intro H hlo hhi
    have h := harc8 H hlo hhi
    simp only [Nat.cast_one, one_mul]
    exact h

/-- `M4ChiSummedBlockMeanSqNH_L_gk` holds at `h = 1`, `K = 0`, `M = 1`, at the regime and rung of
`regime_arc_b38`, with `Bcl = m4BclGraded j₀ (8·arcDen) (2·arcDen⁷)`: `chiSummedNH_b38`. -/
theorem m4ChiSummedBlockMeanSqNH_L_gk_trivial_witness :
    ∃ (R : ChowlaRegime) (j₀ : ℕ), M4ChiSummedBlockMeanSqNH_L_gk 1 0 R 1
      (m4BclGraded j₀ (fun H => 2 * (4 * (((1 : ℕ) : ℝ) * arcDen 12 H)))
        (fun H => 2 * (((1 : ℕ) : ℝ) * arcDen 12 H) ^ 7)) := by
  obtain ⟨R, j₀, -, hfl, hj⟩ := regime_arc_b38
  exact ⟨R, j₀, chiSummedNH_b38 hfl hj 1⟩

/-- `M4BlockMeanSqBlk2H_L_gk` holds at `h = 1`, `K = 0`, `M = H₊`, `k = 1`, `ℓ = blockLenH 1`, at
the regime and rung of `regime_arc_b38`: `m4_blockMeanSqBlk2_of_chiSummedH_L_gk` on
`chiSummedNH_b38`. The door gate `arcDen 12 H < 𝒫₁ = 2 ^ (2^36·M)` is paid by `M = H₊`. -/
theorem m4BlockMeanSqBlk2H_L_gk_trivial_witness :
    ∃ (R : ChowlaRegime) (j₀ : ℕ), M4BlockMeanSqBlk2H_L_gk 1 0 R R.Hhi 1 (blockLenH 1)
      (fun H => 8 * strataResidualH 1 H ^ 2 *
        m4BclGraded j₀ (fun H => 2 * (4 * (((1 : ℕ) : ℝ) * arcDen 12 H)))
          (fun H => 2 * (((1 : ℕ) : ℝ) * arcDen 12 H) ^ 7) H) := by
  obtain ⟨R, j₀, -, hfl, hj⟩ := regime_arc_b38
  have harc3 := arc36_of_regime hfl
  have hM : 1 ≤ R.Hhi := le_trans (by norm_num) (le_trans R.hHlo_floor R.hHlohi)
  refine ⟨R, j₀, m4_blockMeanSqBlk2_of_chiSummedH_L_gk 1 0 hM ?_ ?_ ?_ ?_
    (chiSummedNH_b38 hfl hj R.Hhi)⟩
  · intro H
    have h0 := arcDen_nonneg_b38 H
    refine m4BclGraded_nonneg ?_ ?_
    · simp only [Nat.cast_one, one_mul]
      linarith
    · have h7 := pow_nonneg h0 7
      simp only [Nat.cast_one, one_mul]
      linarith
  · intro H hlo hhi
    have hm := arcDen_le_hi_b38 hlo hhi
    have hcalP : calP (AdoorL R.Hhi) (s13GK 0 R.Hhi) 1 = 2 ^ AdoorL R.Hhi := by
      simp only [calP, calE, Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, one_pow]
    have hH0 : (0 : ℝ) < ((R.Hhi : ℕ) : ℝ) := by exact_mod_cast hM
    have harcHi : arcDen 12 R.Hhi ≤ ((R.Hhi : ℕ) : ℝ) ^ 12 := by
      have hlog : Real.log ((R.Hhi : ℕ) : ℝ) ≤ ((R.Hhi : ℕ) : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos hH0) (by linarith)
      unfold arcDen
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 12
    have hnat : R.Hhi ^ 12 < 2 ^ AdoorL R.Hhi := by
      have h1 : R.Hhi ^ 12 < (2 ^ R.Hhi) ^ 12 :=
        Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
      rw [← pow_mul] at h1
      have h3 : R.Hhi * 12 ≤ AdoorL R.Hhi := by
        rw [AdoorL, show (2 : ℕ) ^ 36 = 68719476736 by norm_num]
        omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h3)
    have hreal : ((R.Hhi : ℕ) : ℝ) ^ 12 < ((2 ^ AdoorL R.Hhi : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hcalP, Nat.cast_one, one_mul]
    linarith
  · intro H hlo hhi
    have h := arcDen_sq_le_of_arc3 harc3 H hlo hhi
    simp only [Nat.cast_one, one_mul]
    exact h
  · have hω : (0 : ℝ) ≤ Real.log (R.ω : ℝ) := Real.log_natCast_nonneg _
    have hdiv : (0 : ℝ) ≤ Real.log (R.ω : ℝ) / Real.log 2 :=
      div_nonneg hω (Real.log_nonneg (by norm_num))
    rw [Nat.cast_one]
    linarith

/-! ## The sieved door at the trivial grade

The door's datum `1_𝒮·λ` is `1`-bounded (`norm_memSCoeff_le_one`, `liouvilleC_norm_le_one`), so
each blocked sup is at most `numBlocks·ℓ²` and each window sum at most `H` in modulus; the log
measure is a probability measure. These are the bundles at grade `1`, the trivial end. -/

/-- `M4SievedDoorSqBlk2H_L_gk` holds at `h = 1`, `K = 0`, `M = 1`, `ℓ = blockLenH 1`,
`Bblk ≡ 1`, at every regime: `blockSupSq_le_of_norm_le_one` under `logMeasure`. -/
theorem m4SievedDoorSqBlk2H_L_gk_trivial_witness (R : ChowlaRegime) :
    M4SievedDoorSqBlk2H_L_gk 1 0 R 1 (blockLenH 1) (fun _ => 1) := by
  intro _ H _ _ _ b q _ _ _ _ _
  haveI := isProbabilityMeasure_logMeasure R.hx R.hω
  have ha : ∀ m, ‖doorSievedCoeff_L_gk 0 1 m‖ ≤ 1 := fun m =>
    norm_memSCoeff_le_one liouvilleC_norm_le_one (calP (AdoorL 1) (s13GK 0 1))
      (calQK (AdoorL 1) (s13GK 0 1) 1) 2 m
  have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := logMeasure R.x R.ω)
    (f := fun n => blockSupSq (doorSievedCoeff_L_gk 0 1) H (blockLenH 1 H q) n
      ((b : ℝ) / (q : ℝ)))
    (C := (numBlocks H (blockLenH 1 H q) : ℝ) * (blockLenH 1 H q : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun n => by
      have h1 := blockSupSq_le_of_norm_le_one ha H (blockLenH 1 H q) n ((b : ℝ) / (q : ℝ))
      have h0 := blockSupSq_nonneg (doorSievedCoeff_L_gk 0 1) H (blockLenH 1 H q) n
        ((b : ℝ) / (q : ℝ))
      simpa only [Real.norm_of_nonneg h0] using h1)
  rw [MeasureTheory.probReal_univ, mul_one] at h
  have hfin := le_trans (Real.le_norm_self _) h
  simpa only [one_mul] using hfin

/-- `M4SievedDoorSqH_L_gk` holds at `h = 1`, `K = 0`, `M = 1`, `Braw ≡ 1`, at every regime:
`norm_absWindowSum_le` under `logMeasure`. -/
theorem m4SievedDoorSqH_L_gk_trivial_witness (R : ChowlaRegime) :
    M4SievedDoorSqH_L_gk 1 0 R 1 (fun _ => 1) := by
  intro _ H _ _ _ α _
  haveI := isProbabilityMeasure_logMeasure R.hx R.hω
  have ha : ∀ m, ‖memSCoeff (calP (AdoorL 1) (s13GK 0 1)) (calQK (AdoorL 1) (s13GK 0 1) 1) 2
      liouvilleC m‖ ≤ 1 := fun m =>
    norm_memSCoeff_le_one liouvilleC_norm_le_one (calP (AdoorL 1) (s13GK 0 1))
      (calQK (AdoorL 1) (s13GK 0 1) 1) 2 m
  have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := logMeasure R.x R.ω)
    (f := fun n => ‖absWindowSum (memSCoeff (calP (AdoorL 1) (s13GK 0 1))
      (calQK (AdoorL 1) (s13GK 0 1) 1) 2 liouvilleC) H n α‖ ^ 2)
    (C := (H : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun n => by
      have h1 := norm_absWindowSum_le ha H n α
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      simpa only [norm_pow, norm_norm] using h2)
  rw [MeasureTheory.probReal_univ, mul_one] at h
  have hfin := le_trans (Real.le_norm_self _) h
  simpa only [one_mul] using hfin

/-! ## The pair socket at modulus one -/

/-- `HalaszPrimesChi` holds at modulus `q = 1`, at the constants `(C, c)` of
`halaszPrimesChi_pointwise_of_gates` and a height `T` past its `T₀` and its four gates (each gate
at `q = 1` asks `log log (5T + 1)` to clear a constant): `halaszPrimesChi_pointwise_of_gates`. -/
theorem halaszPrimesChi_witness : ∃ C c T : ℝ, 0 < C ∧ 0 < c ∧ HalaszPrimesChi C c 1 T := by
  obtain ⟨C, c, T₀, Kq, Ks, hC, hc, -, -, hKs, hrow⟩ := halaszPrimesChi_pointwise_of_gates
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max (max (8 * Real.log (40000 * vkStripConst 1))
      (8 + Real.log (20000 * (vkStripConst 1 + 8104)) / 100))
      (max (max (Kq * Real.log (Real.exp (Real.exp 100) + 3)) (1 / Ks)) 1) :=
    ⟨_, rfl⟩
  have hB1 : 8 * Real.log (40000 * vkStripConst 1) ≤ B := by
    rw [hB]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : 8 + Real.log (20000 * (vkStripConst 1 + 8104)) / 100 ≤ B := by
    rw [hB]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hB3 : Kq * Real.log (Real.exp (Real.exp 100) + 3) ≤ B := by
    rw [hB]
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hB4 : 1 / Ks ≤ B := by
    rw [hB]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hB5 : 1 ≤ B := by
    rw [hB]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max T₀ (Real.exp (Real.exp B)) := ⟨_, rfl⟩
  have hT0 : T₀ ≤ T := by
    rw [hT]
    exact le_max_left _ _
  have hTe : Real.exp (Real.exp B) ≤ T := by
    rw [hT]
    exact le_max_right _ _
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : Real.exp B ≤ Real.log (5 * T + 1) := by
    have h := Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (Real.exp B) ≤ 5 * T + 1)
    rwa [Real.log_exp] at h
  have hu : B ≤ Real.log (Real.log (5 * T + 1)) := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at h
  have hL1 : 1 ≤ Real.log (5 * T + 1) := by
    have := Real.add_one_le_exp B
    linarith
  have hu1 : 1 ≤ Real.log (Real.log (5 * T + 1)) := le_trans hB5 hu
  have hX : Real.log (Real.log (5 * T + 1))
      ≤ Real.log (5 * T + 1) ^ ((3 : ℝ) / 4) * Real.log (Real.log (5 * T + 1)) ^ (4 : ℕ) := by
    have h1 : 1 ≤ Real.log (5 * T + 1) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hL1 (by norm_num)
    have h2 : Real.log (Real.log (5 * T + 1)) ≤ Real.log (Real.log (5 * T + 1)) ^ (4 : ℕ) :=
      le_self_pow₀ hu1 (by norm_num)
    have h3 : (0 : ℝ) ≤ Real.log (Real.log (5 * T + 1)) ^ (4 : ℕ) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h1 h3
    linarith
  refine ⟨C, c, T, hC, hc, hrow 1 T hT0 ?_ ?_ ?_ ?_⟩
  · linarith
  · linarith
  · rw [Nat.cast_one, one_mul]
    linarith
  · rw [Nat.cast_one, Real.one_rpow]
    have h := (div_le_iff₀ hKs).mp (le_trans hB4 (le_trans hu hX))
    linarith

/-! ## The two sieved-door witnesses used (the vacuity gate's Tier B) -/

/-- The count binder `H ≤ (h·arcDen 12 H)² · ℓ` at `ℓ = blockLenH h H q`, once the inflated cap is
at least `4`, with no size gate on `H`: `H ≤ 2·cap·(ℓ + 1)` (the floor division, as in
`blockLenH_narrow`) and `ℓ ≥ 1`. -/
theorem blockLenH_narrow_of_four_b38 {h H q : ℕ} (harc4 : (4 : ℝ) ≤ (h : ℝ) * arcDen 12 H) :
    (H : ℝ) ≤ ((h : ℝ) * arcDen 12 H) ^ 2 * ((blockLenH h H q : ℕ) : ℝ) := by
  have hD2 := floor_succ_le_two_mul_h (h := h) (H := H) (by linarith)
  have hmod : H ≤ (⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1) * (H / (⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1))
      + (⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1) := by
    have h1 := Nat.div_add_mod H (⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1)
    have h2 : H % (⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1) < ⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1 :=
      Nat.mod_lt _ (Nat.succ_pos _)
    omega
  have hle : H / (⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1) ≤ blockLenH h H q := le_max_right _ _
  have hmulR : (H : ℝ) ≤ ((⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1 : ℕ) : ℝ) * ((blockLenH h H q : ℕ) : ℝ)
      + ((⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1 : ℕ) : ℝ) := by
    have hstep : H ≤ (⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1) * (blockLenH h H q) + (⌊((h : ℝ)
        * arcDen 12 H)⌋₊ + 1) := by
      have := Nat.mul_le_mul_left (⌊((h : ℝ) * arcDen 12 H)⌋₊ + 1) hle
      omega
    exact_mod_cast hstep
  have hchain : (H : ℝ) ≤ 2 * ((h : ℝ) * arcDen 12 H) * ((blockLenH h H q : ℕ) : ℝ) + 2 * ((h : ℝ)
      * arcDen 12 H) := by
    nlinarith only [hD2, hmulR, (Nat.cast_nonneg _ : 0 ≤ ↑(blockLenH h H q))]
  have hL1 : (1 : ℝ) ≤ ((blockLenH h H q : ℕ) : ℝ) := by
    exact_mod_cast one_le_blockLenH h H q
  have hprod : 0 ≤ ((h : ℝ) * arcDen 12 H - 4) * (((blockLenH h H q : ℕ) : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hk : 0 ≤ ((h : ℝ) * arcDen 12 H) * ((blockLenH h H q : ℕ) : ℝ)
      - 2 * ((blockLenH h H q : ℕ) : ℝ) - 2 := by
    nlinarith only [hprod, harc4, hL1]
  have hk2 := mul_nonneg (by linarith : (0 : ℝ) ≤ (h : ℝ) * arcDen 12 H) hk
  nlinarith only [hchain, hk2]

/-- `m4SievedDoorSqBlk2H_L_gk_trivial_witness` USED at every regime, at `H = H₋`, `b = 0`, `q = 1`:
its hypotheses hold there (the band transport by `m4_bandTransport`, the cap and the count binders
from the regime's floor `H₋ ≥ 4·10⁶`). The use shows that they are jointly satisfiable, and nothing
more. -/
theorem m4SievedDoorSqBlk2H_L_gk_trivial_witness_at (R : ChowlaRegime) :
    (∫ n, blockSupSq (doorSievedCoeff_L_gk 0 1) R.Hlo (blockLenH 1 R.Hlo 1) n
        (((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) ∂(logMeasure R.x R.ω))
      ≤ 1 * (numBlocks R.Hlo (blockLenH 1 R.Hlo 1) : ℝ) * (blockLenH 1 R.Hlo 1 : ℝ) ^ 2 := by
  have hlo1 : 1 ≤ R.Hlo := by have := R.hHlo_floor; omega
  haveI : NeZero R.Hlo := ⟨by omega⟩
  have hcap : ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) * arcDen 12 R.Hlo := by
    have := one_le_hArcDen_of_regime (h := 1) le_rfl (le_refl R.Hlo)
    simpa using this
  exact m4SievedDoorSqBlk2H_L_gk_trivial_witness R m4_bandTransport R.Hlo le_rfl R.hHlohi 0 1
    one_pos hcap (one_le_blockLenH 1 R.Hlo 1) (blockLenH_le 1 R.Hlo 1 hlo1)
    (blockLenH_narrow_of_four_b38 (four_le_hArcDen_of_regime (h := 1) le_rfl (le_refl R.Hlo)))

/-- `m4SievedDoorSqH_L_gk_trivial_witness` USED at every regime, at `H = H₋`, `α = 0`: its
hypotheses hold there (the band transport by `m4_bandTransport`, `α = 0` tight-major at a cap `≥
1`). The use shows that they are jointly satisfiable, and nothing more. -/
theorem m4SievedDoorSqH_L_gk_trivial_witness_at (R : ChowlaRegime) :
    (∫ n, ‖absWindowSum (memSCoeff (calP (AdoorL 1) (s13GK 0 1))
          (calQK (AdoorL 1) (s13GK 0 1) 1) 2 liouvilleC) R.Hlo n 0‖ ^ 2
        ∂(logMeasure R.x R.ω))
      ≤ 1 * (R.Hlo : ℝ) ^ 2 := by
  have hlo1 : 1 ≤ R.Hlo := by have := R.hHlo_floor; omega
  haveI : NeZero R.Hlo := ⟨by omega⟩
  exact m4SievedDoorSqH_L_gk_trivial_witness R m4_bandTransport R.Hlo le_rfl R.hHlohi 0
    (nearRatTight_zero (one_le_hArcDen_of_regime (h := 1) le_rfl (le_refl R.Hlo)))

end Salt.MR

#audit_axioms Salt.MR.regime_cofactor_b38 Salt.MR.s16CofactorSupply_L_gk_witness
  Salt.MR.s16CofactorSupply_LH_gk_witness Salt.MR.s16CofactorSupply_gk_witness
  Salt.MR.log_two_mul_le_log_b38
  Salt.MR.log_two_pow_cast_b38
  Salt.MR.neg_one_le_loglog_two_b38 Salt.MR.absorb_of_two_pow_b38 Salt.MR.hhead_half_b38
  Salt.MR.mSelect_of_pow_b38 Salt.MR.mSelect_witness Salt.MR.mSelect_gk_witness
  Salt.MR.mSelect_L_of_pow_b38 Salt.MR.mSelect_L_witness Salt.MR.mSelect_L_gk_witness
  Salt.MR.s16BaseScaleCap_gk_of_xceil_b38 Salt.MR.s16BaseScaleCap_gk_witness
  Salt.MR.s16BaseScaleCap96_gk_witness Salt.MR.arcDen_nonneg_b38 Salt.MR.arcDen_le_hi_b38
  Salt.MR.regime_arc_b38 Salt.MR.chiSummedNH_b38
  Salt.MR.m4ChiSummedBlockMeanSqNH_L_gk_trivial_witness
  Salt.MR.m4BlockMeanSqBlk2H_L_gk_trivial_witness Salt.MR.m4SievedDoorSqBlk2H_L_gk_trivial_witness
  Salt.MR.m4SievedDoorSqH_L_gk_trivial_witness Salt.MR.halaszPrimesChi_witness
  Salt.MR.blockLenH_narrow_of_four_b38 Salt.MR.m4SievedDoorSqBlk2H_L_gk_trivial_witness_at
  Salt.MR.m4SievedDoorSqH_L_gk_trivial_witness_at
