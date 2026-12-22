/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.DoorRowCarriedW.Point

/-!
# `DoorRowCarried` witness, the floors conjuncts at the point (O114)
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## Helpers (read only the Point.lean interface `w474_Λ_lo`) -/

/-- `10^6 ≤ Λ` (a plain-literal floor). -/
private theorem w474Floors_Λ_big : (1000000 : ℝ) ≤ Real.log (Real.log wX) := by
  have h := w474_Λ_lo
  have h6 : (1000000 : ℝ) ≤ 9 * 10 ^ 44 := by norm_num
  linarith

/-- `0 < ℓ`: `X ≥ 1` gives `ℓ ≥ 0`, and `ℓ = 0` would make `Λ = log 0 = 0`. -/
private theorem w474Floors_ℓpos : 0 < Real.log wX := by
  have hX1 : (1 : ℝ) ≤ wX := by
    rw [wX, w474_Xd_eq]
    exact Nat.one_le_cast.mpr (w474_pow_pos _)
  rcases (Real.log_nonneg hX1).eq_or_lt with h | h
  · have hΛ := w474Floors_Λ_big
    rw [← h, Real.log_zero] at hΛ
    linarith
  · exact h

private theorem w474Floors_Xpos : 0 < wX := by
  rw [wX, w474_Xd_eq]
  exact Nat.cast_pos.mpr (w474_pow_pos _)

private theorem w474Floors_X_exp : Real.exp (Real.log wX) = wX :=
  Real.exp_log w474Floors_Xpos

private theorem w474Floors_ℓ_exp : Real.exp (Real.log (Real.log wX)) = Real.log wX :=
  Real.exp_log w474Floors_ℓpos

/-- `Λ + 1 ≤ ℓ`. -/
private theorem w474Floors_ℓ_ge_Λ : Real.log (Real.log wX) + 1 ≤ Real.log wX := by
  have h := Real.add_one_le_exp (Real.log (Real.log wX))
  rwa [w474Floors_ℓ_exp] at h

/-- `10^6 ≤ ℓ`. -/
private theorem w474Floors_ℓ_ge : (1000000 : ℝ) ≤ Real.log wX := by
  linarith [w474Floors_ℓ_ge_Λ, w474Floors_Λ_big]

/-- `a·b·0`-shaped left sides (`b`, `c` arbitrary). -/
private theorem w474Floors_zero2 (a b : ℝ) {d : ℝ} (hd : 0 ≤ d) : a * 0 * b ≤ d := by
  rw [mul_zero, zero_mul]; exact hd

private theorem w474Floors_zero3 (a b c : ℝ) {d : ℝ} (hd : 0 ≤ d) : a * 0 * b * c ≤ d := by
  rw [mul_zero, zero_mul, zero_mul]; exact hd

/-- `ℓ^a = exp(Λ·a)`. -/
private theorem w474Floors_rpow (a : ℝ) :
    (Real.log wX) ^ a = Real.exp (Real.log (Real.log wX) * a) :=
  Real.rpow_def_of_pos w474Floors_ℓpos a

/-- `c ≤ ℓ^a` once `c ≤ 9·10^44·a + 1` (`a ≥ 0`). -/
private theorem w474Floors_rpow_ge {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 9 * 10 ^ 44 * a + 1) :
    c ≤ (Real.log wX) ^ a := by
  rw [w474Floors_rpow]
  have h1 := Real.add_one_le_exp (Real.log (Real.log wX) * a)
  have h2 : 9 * 10 ^ 44 * a ≤ Real.log (Real.log wX) * a :=
    mul_le_mul_of_nonneg_right w474_Λ_lo ha
  linarith

/-- `exp b ≤ ℓ^a` once `b ≤ 9·10^44·a` (`a ≥ 0`). -/
private theorem w474Floors_exp_le_rpow {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 9 * 10 ^ 44 * a) :
    Real.exp b ≤ (Real.log wX) ^ a := by
  rw [w474Floors_rpow]
  apply Real.exp_le_exp.mpr
  have h2 : 9 * 10 ^ 44 * a ≤ Real.log (Real.log wX) * a :=
    mul_le_mul_of_nonneg_right w474_Λ_lo ha
  linarith

/-- `exp b ≤ X` once `b ≤ ℓ`. -/
private theorem w474Floors_exp_le_X {b : ℝ} (hb : b ≤ Real.log wX) : Real.exp b ≤ wX :=
  (Real.exp_le_exp.mpr hb).trans_eq w474Floors_X_exp

/-- `exp b ≤ ℓ` once `b ≤ Λ`. -/
private theorem w474Floors_exp_le_ℓ {b : ℝ} (hb : b ≤ Real.log (Real.log wX)) :
    Real.exp b ≤ Real.log wX :=
  (Real.exp_le_exp.mpr hb).trans_eq w474Floors_ℓ_exp

private theorem w474Floors_e_le_ℓ : Real.exp 1 ≤ Real.log wX :=
  w474Floors_exp_le_ℓ (by linarith [w474Floors_Λ_big])

private theorem w474Floors_ℓ_le_L : Real.log wX ≤ wL := by
  unfold wL; exact le_rfl

/-- `Q ≤ X` (through `Q ≤ s13BandQ ≤ Q83 X = exp(ℓ/Λ) ≤ exp ℓ`). -/
private theorem w474Floors_Q_le : (wQ : ℝ) ≤ wX := by
  have hQ : (wQ : ℝ) ≤ ((s13BandQ w474Xd : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ 1)
  have hQ83 := s13CapGrid_Q_high w474Xd
  have hΛ1 : (1 : ℝ) ≤ Real.log (Real.log wX) := by linarith [w474Floors_Λ_big]
  have hle : Real.log wX / Real.log (Real.log wX) ≤ Real.log wX :=
    div_le_self w474Floors_ℓpos.le hΛ1
  have h83 : Q83 wX ≤ wX := by
    unfold Q83; exact w474Floors_exp_le_X hle
  exact hQ.trans (hQ83.trans h83)

/-- `3/1000 ≤ θ₂₉₃` (`32(3e+1) < 293`). -/
private theorem w474Floors_theta_ge : (3 : ℝ) / 1000 ≤ theta293 := by
  have he := Real.exp_one_lt_d9
  have hval : theta293 = 1 / (32 * (3 * Real.exp 1 + 1)) := rfl
  have hden : (0 : ℝ) < 32 * (3 * Real.exp 1 + 1) := by positivity
  rw [hval, le_div_iff₀ hden]
  linarith

/-! ## The conjuncts -/

theorem w474_c01 : ((w474Xd : ℝ) = wX) := by
  rfl

theorem w474_c02 : (((2 ^ (0 : ℕ) : ℕ) : ℝ) = wh) := by
  rw [wh]; norm_num

theorem w474_c03 : (Real.exp (Real.exp 1) ≤ wX) :=
  w474Floors_exp_le_X w474Floors_e_le_ℓ

theorem w474_c04 : (Real.exp 2 ≤ Real.log wX) :=
  w474Floors_exp_le_ℓ (by linarith [w474Floors_Λ_big])

theorem w474_c05 : (wh ≤ wX * (Real.log wX) ^ (-(1 / 5 : ℝ))) := by
  have hΛ := w474Floors_Λ_big
  have hℓ := w474Floors_ℓ_ge_Λ
  have h : Real.exp (Real.log wX + Real.log (Real.log wX) * (-(1 / 5 : ℝ)))
      = wX * (Real.log wX) ^ (-(1 / 5 : ℝ)) := by
    rw [Real.exp_add, w474Floors_X_exp, w474Floors_rpow]
  rw [wh, ← h]
  exact Real.one_le_exp (by linarith)

theorem w474_c06 : (Real.log wh + 30 * (Real.log wX / Real.log (Real.log wX)) ≤ Real.log wX) := by
  have hΛ : (30 : ℝ) ≤ Real.log (Real.log wX) := by linarith [w474Floors_Λ_big]
  have hℓ := w474Floors_ℓpos
  rw [wh, Real.log_one, zero_add, mul_div_assoc', div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hΛ hℓ.le
  linarith

theorem w474_c07 : TannGate wX (2 * (wX / wh)) := by
  unfold TannGate
  rw [wh, div_one]
  have hℓ := w474Floors_ℓpos
  have hy : (Real.log wX) ^ ((1 : ℝ) / 2) * (Real.log wX) ^ ((1 : ℝ) / 2) = Real.log wX := by
    rw [← Real.rpow_add hℓ]; norm_num
  have hy30 : (30 : ℝ) ≤ (Real.log wX) ^ ((1 : ℝ) / 2) :=
    w474Floors_rpow_ge (by norm_num) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hy30 (Real.rpow_nonneg hℓ.le ((1 : ℝ) / 2))
  have h1 : 30 * (Real.log wX) ^ ((1 : ℝ) / 2) ≤ Real.log wX := by linarith
  have h2 := w474Floors_exp_le_X h1
  linarith [w474Floors_Xpos]

theorem w474_c08 : (5 ≤ Real.log (Real.log (2 * (wX / wh)))) := by
  rw [wh, div_one, Real.log_mul (by norm_num) w474Floors_Xpos.ne']
  have hℓ := w474Floors_ℓpos
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmono : Real.log (Real.log wX) ≤ Real.log (Real.log 2 + Real.log wX) :=
    Real.log_le_log hℓ (by linarith)
  linarith [w474Floors_Λ_big]

theorem w474_c09 : ((0 : ℝ) ≤ 2 * (wX / wh)) := by
  rw [wh, div_one]; linarith [w474Floors_Xpos]

theorem w474_c10 : (Real.exp 1 ≤ 2 * (wX / wh)) := by
  rw [wh, div_one]
  have h := w474Floors_exp_le_X (by linarith [w474Floors_ℓ_ge] : (1 : ℝ) ≤ Real.log wX)
  linarith [w474Floors_Xpos]

theorem w474_c11 : (Real.log wX ≤ wL) :=
  w474Floors_ℓ_le_L

theorem w474_c12 : (Real.exp 1 ≤ wL) :=
  w474Floors_e_le_ℓ.trans w474Floors_ℓ_le_L

theorem w474_c13 : ((256 : ℝ) ≤ Real.log wX) := by
  linarith [w474Floors_ℓ_ge]

theorem w474_c17 : ((wQ : ℝ) ≤ 2 * (wX / wh)) := by
  rw [wh, div_one]; linarith [w474Floors_Q_le, w474Floors_Xpos]

theorem w474_c19 : (Real.log (wQ : ℝ) ≤ wL) := by
  refine le_trans ?_ w474Floors_ℓ_le_L
  rcases (Nat.cast_nonneg wQ : (0 : ℝ) ≤ wQ).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]; exact w474Floors_ℓpos.le
  · exact Real.log_le_log hpos w474Floors_Q_le

theorem w474_c24 : (H83 wX theta293 ≤ (w474Xd : ℝ)) := by
  change H83 wX theta293 ≤ wX
  unfold H83
  have hℓ1 : (1 : ℝ) ≤ Real.log wX := by linarith [w474Floors_ℓ_ge]
  have hθ1 : theta293 ≤ 1 := by linarith [frames_theta293_le]
  have h1 : (Real.log wX) ^ theta293 ≤ Real.log wX :=
    (Real.rpow_le_rpow_of_exponent_le hℓ1 hθ1).trans_eq (Real.rpow_one _)
  have h2 : Real.log wX ≤ wX - 1 := Real.log_le_sub_one_of_pos w474Floors_Xpos
  linarith

theorem w474_c39 : ((0 : ℝ) < seamRad wX) := by
  unfold seamRad; exact Real.rpow_pos_of_pos w474Floors_ℓpos _

theorem w474_c40 : ((1 : ℝ) ≤ wV) :=
  (calibration_at_witness w474Floors_e_le_ℓ w474Floors_ℓ_le_L).1

theorem w474_c41 : (wV⁻¹ ≤ wδ) :=
  (calibration_at_witness w474Floors_e_le_ℓ w474Floors_ℓ_le_L).2.1

theorem w474_c42 : (Real.log wV ≤ 100 * Real.log wL) :=
  (calibration_at_witness w474Floors_e_le_ℓ w474Floors_ℓ_le_L).2.2.1

theorem w474_c43 : (wδ ^ 2 ≤ (Real.log wX) ^ (-(6 : ℝ))) :=
  (calibration_at_witness w474Floors_e_le_ℓ w474Floors_ℓ_le_L).2.2.2

theorem w474_c44 : (656384 * (1 + Real.log (2 * wX)) ≤ (Real.log wX) ^ (4 - 3 * theta293)) := by
  rw [Real.log_mul (by norm_num) w474Floors_Xpos.ne']
  have hℓ0 := w474Floors_ℓpos
  have hbig : (1000000 : ℝ) ≤ Real.log wX := by linarith [w474Floors_ℓ_ge]
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hθ := frames_theta293_le
  have hℓ1 : (1 : ℝ) ≤ Real.log wX := by linarith
  have h2 : (Real.log wX) ^ (2 : ℝ) ≤ (Real.log wX) ^ (4 - 3 * theta293) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
  rw [Real.rpow_two, pow_two] at h2
  have hsq := mul_le_mul_of_nonneg_right hbig hℓ0.le
  linarith

theorem w474_c49 : ((0 : ℝ) ≤ wkmin) := by
  unfold wkmin; exact (Real.exp_pos _).le

theorem w474_c51 : ((2 : ℝ) ≤ wkmin) := by
  unfold wkmin
  have hΛ : (2 : ℝ) ≤ Real.log (Real.log wX) := by linarith [w474Floors_Λ_big]
  have hu : 1 / Real.log (Real.log wX) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hΛ
  have hℓ : (2 : ℝ) ≤ Real.log wX := by linarith [w474Floors_ℓ_ge]
  have ht : 1 ≤ (1 - 1 / Real.log (Real.log wX)) * Real.log wX := by nlinarith
  linarith [Real.add_one_le_exp ((1 - 1 / Real.log (Real.log wX)) * Real.log wX)]

theorem w474_c52 : (wkmin ≤ wX) := by
  unfold wkmin
  apply w474Floors_exp_le_X
  have hΛ : 0 < Real.log (Real.log wX) := by linarith [w474Floors_Λ_big]
  have hu : 0 ≤ 1 / Real.log (Real.log wX) := (one_div_pos.mpr hΛ).le
  have hℓ := w474Floors_ℓpos
  nlinarith [mul_nonneg hu hℓ.le]

theorem w474_c53 : ((1 - 1 / Real.log (Real.log wX)) * Real.log wX ≤ Real.log wkmin) := by
  unfold wkmin; exact (Real.log_exp _).ge

theorem w474_c54 : (pin2Gate ≤ wYmax) := by
  unfold pin2Gate wYmax; exact w474Floors_exp_le_X (by linarith [w474Floors_ℓ_ge])

theorem w474_c55 : (Real.log wYmax ≤ 2 * Real.log wkmin) := by
  unfold wYmax wkmin
  rw [Real.log_exp]
  have hΛ : (2 : ℝ) ≤ Real.log (Real.log wX) := by linarith [w474Floors_Λ_big]
  have hu : 1 / Real.log (Real.log wX) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hΛ
  have hℓ := w474Floors_ℓpos
  nlinarith [mul_le_mul_of_nonneg_right hu hℓ.le]

theorem w474_c56 : (Real.log wX ≤ Real.log wYmax) := by
  unfold wYmax; exact le_rfl

theorem w474_c57 : (32 * ballSupC34 ≤ (Real.log wYmax) ^ ((3 : ℝ) / 20 - rho293)) := by
  unfold wYmax
  have hM := mertensM_le_two_thirds
  have hC : ballSupC34 ≤ Real.exp 21 := by
    rw [ballSupC34]
    calc renormaliseConst * Real.exp (Salt.Mertens.mertensM / 4 + 3)
        ≤ Real.exp 17 * Real.exp 4 :=
          mul_le_mul renormaliseConst_le_exp17 (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp 21 := by rw [← Real.exp_add]; norm_num
  have h32 : (32 : ℝ) ≤ Real.exp 31 := by linarith [Real.add_one_le_exp 31]
  have hθ := frames_theta293_le
  have hρ : rho293 = 3 * theta293 := rfl
  have ha : (1 : ℝ) / 10 ≤ 3 / 20 - rho293 := by linarith
  have hm := mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 9 * 10 ^ 44)
  have hk : (52 : ℝ) ≤ 9 * 10 ^ 44 * (1 / 10) := by norm_num
  have hle : Real.exp 52 ≤ (Real.log wX) ^ ((3 : ℝ) / 20 - rho293) :=
    w474Floors_exp_le_rpow (by linarith) (by linarith)
  calc 32 * ballSupC34 ≤ Real.exp 31 * Real.exp 21 :=
        mul_le_mul h32 hC ballSupC34_pos.le (Real.exp_pos _).le
    _ = Real.exp 52 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := hle

theorem w474_c58 : (420 * wL * wL ^ ((3 : ℝ) / 4) * (Real.log wL) ^ 5 ≤ wcq * (Real.log (wP : ℝ)) ^
    2) := by
  have hP : (2 : ℝ) ≤ Real.log (wP : ℝ) :=
    s13CapGrid_logP_two (Nd := w474Xd)
      (le_trans (by norm_num) w474Floors_ℓ_ge)
      (le_trans (by norm_num) w474_Λ_lo)
  have hP0 : (Real.log (wP : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by linarith : (0 : ℝ) < Real.log (wP : ℝ)).ne'
  unfold wcq
  rw [div_mul_cancel₀ _ hP0]

theorem w474_c59 : (1728 * (0 : ℝ) * (gradeCR2 wCb) ^ 2 ≤ (Real.log wX) ^ (2 * theta293)) :=
  w474Floors_zero2 _ _ (Real.rpow_nonneg w474Floors_ℓpos.le _)

theorem w474_c60 : ((0 : ℝ) ≤ wε) := by
  unfold wε; linarith [c0_le_theta293]

theorem w474_c61 : (wε ≤ theta293 - 1 / 500) := by
  unfold wε; exact le_rfl

theorem w474_c62 : ((8640 : ℝ) ≤ (Real.log wX) ^ wε) := by
  have hθ := w474Floors_theta_ge
  have hε : (1 : ℝ) / 1000 ≤ wε := by unfold wε; linarith
  have hm := mul_le_mul_of_nonneg_left hε (by norm_num : (0 : ℝ) ≤ 9 * 10 ^ 44)
  have hk : (8640 : ℝ) ≤ 9 * 10 ^ 44 * (1 / 1000) + 1 := by norm_num
  exact w474Floors_rpow_ge (by linarith) (by linarith)

theorem w474_c65 : (10752 * Real.logb 2 (2 * wX) ≤ (Real.log wX) ^ (2 : ℝ)) := by
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2p : (0 : ℝ) < Real.log 2 := by linarith
  have hℓ0 := w474Floors_ℓpos
  have hlb : Real.logb 2 (2 * wX) ≤ 1 + 2 * Real.log wX := by
    rw [Real.logb, div_le_iff₀ hl2p, Real.log_mul (by norm_num) w474Floors_Xpos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hl2.le hℓ0.le]
  rw [Real.rpow_two, pow_two]
  have hbig : (100000 : ℝ) ≤ Real.log wX := by linarith [w474Floors_ℓ_ge]
  have hsq := mul_le_mul_of_nonneg_right hbig hℓ0.le
  linarith

theorem w474_c67 : (2688 * (0 : ℝ) * Real.log (Real.log wX) ≤ (Real.log wX) ^ wε) :=
  w474Floors_zero2 _ _ (Real.rpow_nonneg w474Floors_ℓpos.le _)

theorem w474_c71 : ((0 : ℝ) < wcW) := by
  unfold wcW; positivity

theorem w474_c72 : (wcW ≤ 1 / Real.exp 1) := by
  unfold wcW; exact le_rfl

theorem w474_c73 : (2 * wcW < 1) := by
  unfold wcW
  rw [mul_one_div, div_lt_one (Real.exp_pos 1)]
  linarith [Real.exp_one_gt_d9]

theorem w474_c95 : (374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ)
    : ℝ)) ≤ (Real.log wX) ^ (-(1 : ℝ) / 500)) :=
  w474Floors_zero3 _ _ _ (Real.rpow_nonneg w474Floors_ℓpos.le _)

theorem w474_c97 : ((4096 : ℝ) ≤ (Real.log wX) ^ (1 - (1 : ℝ) / 250)) :=
  w474Floors_rpow_ge (by norm_num) (by norm_num)

end Salt.MR
