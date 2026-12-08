/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.DoorRowCarriedW.Floors
import Salt.MR.DoorRowCarriedW.Band

/-!
# `DoorRowCarried` witness, the window conjuncts at the point (O114)
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The window ladder at the point (helpers)

`B_v = ramRbot (H83 X θ) X_d v`, `k₀ = witKk`, `M = witMt`, `D = ⌈log X⌉₊`; every fact is read
off the scale page (`w474_Λ_lo`) and the band conjuncts (`w474_c21`, `w474_c23`, …). -/

/-- The point's scale as the window reads it: `X > 0`, `log X ≥ e^{1000}`, `Λ ≥ 1000`. -/
private lemma w474Window_scale :
    (0 : ℝ) < wX ∧ Real.exp 1000 ≤ Real.log wX ∧ (1000 : ℝ) ≤ Real.log (Real.log wX) := by
  have hX0 : (0 : ℝ) < wX := lt_of_lt_of_le (Real.exp_pos _) w474_c03
  have hL0 : (0 : ℝ) < Real.log wX := by linarith [w474_c13]
  have hΛ : (1000 : ℝ) ≤ Real.log (Real.log wX) :=
    le_trans (by norm_num) w474_Λ_lo
  have h := Real.exp_le_exp.mpr hΛ
  rw [Real.exp_log hL0] at h
  exact ⟨hX0, h, hΛ⟩

/-- Two numerals under `log X`: `10^6` and the ball-quarter gate `2e^{165} + 2`. -/
private lemma w474Window_L :
    (1000000 : ℝ) ≤ Real.log wX ∧ 2 * Real.exp 165 + 2 ≤ Real.log wX := by
  obtain ⟨-, hL, -⟩ := w474Window_scale
  have h14 : (1000000 : ℝ) ≤ Real.exp 14 := by
    exact_mod_cast Salt.Tactic.le_exp_nat_of_le_pow 14 (by norm_num)
  have h14' : Real.exp 14 ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
  have h166 : Real.exp 166 ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
  have hexp165 : (3 : ℝ) ≤ Real.exp 165 := by linarith [Real.add_one_le_exp (165 : ℝ)]
  have hexp166 : Real.exp 166 = Real.exp 1 * Real.exp 165 := by
    rw [← Real.exp_add]; norm_num
  have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine ⟨by linarith, ?_⟩
  nlinarith [hexp165, he27, hexp166, h166, hL]

/-- `1 ≤ H` and `0 < H` at `H = H83 X θ` (`w474_c25`: `2 ≤ H`). -/
private lemma w474Window_H : (1 : ℝ) ≤ H83 wX theta293 ∧ (0 : ℝ) < H83 wX theta293 := by
  have h := w474_c25
  exact ⟨by linarith, by linarith⟩

/-- `1 ≤ Q` at `Q = wQ` (`w474_c23`). -/
private lemma w474Window_Q1 : 1 ≤ wQ := by
  have h := w474_c23
  omega

/-- `ballQuarterThreshold + 1 ≤ B_v` at every block (`cofk_ballQuarter_at_band`). -/
private lemma w474Window_ball {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    ballQuarterThreshold + 1 ≤ ramRbot (H83 wX theta293) w474Xd v :=
  cofk_ballQuarter_at_band (Xd := w474Xd) w474Window_H.2 w474Window_Q1 w474_c21
    w474Window_L.2 hv

/-- `5 ≤ B_v` (`cofkL_five_le_ramRbot`). -/
private lemma w474Window_B5 {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    (5 : ℝ) ≤ ramRbot (H83 wX theta293) w474Xd v :=
  cofkL_five_le_ramRbot (w474Window_ball hv)

/-- `2·B_v ≤ X` (`cofkL_two_ramRbot_le`). -/
private lemma w474Window_BX {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    2 * ramRbot (H83 wX theta293) w474Xd v ≤ wX :=
  cofkL_two_ramRbot_le w474Window_H.1 w474_c16 hv

/-- `e^{3 log X/4} ≤ B_v` (`cofkR_band_log_lower` at `Λ ≥ 4`). -/
private lemma w474Window_B34 {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    Real.exp (3 * Real.log wX / 4) ≤ ramRbot (H83 wX theta293) w474Xd v := by
  obtain ⟨hX0, -, hΛ⟩ := w474Window_scale
  have hL6 := w474Window_L.1
  have hlow : (1 - 1 / Real.log (Real.log wX)) * Real.log wX
      ≤ Real.log (ramRbot (H83 wX theta293) w474Xd v) :=
    cofkR_band_log_lower (Xd := w474Xd) w474Window_H.2 w474Window_Q1 w474_c21 w474_c04 hv
  have hinv : 1 / Real.log (Real.log wX) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hstep : 3 * Real.log wX / 4 ≤ Real.log (ramRbot (H83 wX theta293) w474Xd v) := by
    nlinarith only [hL6, hinv, hlow]
  have hB0 : (0 : ℝ) < ramRbot (H83 wX theta293) w474Xd v := by
    rw [ramRbot]; exact mul_pos hX0 (Real.exp_pos _)
  have h := Real.exp_le_exp.mpr hstep
  rwa [Real.exp_log hB0] at h

/-- `log X + 2 ≤ B_v`: `(1 + 3L/8)² ≤ e^{3L/4}`. -/
private lemma w474Window_LB {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    Real.log wX + 2 ≤ ramRbot (H83 wX theta293) w474Xd v := by
  have hL6 := w474Window_L.1
  have hB := w474Window_B34 hv
  have h1 : 1 + 3 * Real.log wX / 8 ≤ Real.exp (3 * Real.log wX / 8) := by
    linarith [Real.add_one_le_exp (3 * Real.log wX / 8)]
  have h2 : Real.exp (3 * Real.log wX / 8) * Real.exp (3 * Real.log wX / 8)
      = Real.exp (3 * Real.log wX / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : (1 + 3 * Real.log wX / 8) * (1 + 3 * Real.log wX / 8)
      ≤ Real.exp (3 * Real.log wX / 8) * Real.exp (3 * Real.log wX / 8) :=
    mul_le_mul h1 h1 (by linarith) (by linarith)
  have h4 : Real.log wX * 1000000 ≤ Real.log wX * Real.log wX :=
    mul_le_mul_of_nonneg_left hL6 (by linarith)
  nlinarith [h2, h3, h4, hB]

/-- The divided window `W = ⌊k₀/D⌋` at `D = ⌈log X⌉₊`: `e^{L/2} ≤ W`, `W ≤ X`, and the
family gate below it (`cofkR_window_lower`). -/
private lemma w474Window_W {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    Real.exp (Real.log wX / 2) ≤ ((wKk v / wDd v : ℕ) : ℝ)
      ∧ ((wKk v / wDd v : ℕ) : ℝ) ≤ wX
      ∧ 1 / 2 * Real.log wX ≤ Real.log ((wKk v / wDd v : ℕ) : ℝ)
      ∧ pin2Gate ≤ ((wKk v / wDd v : ℕ) : ℝ) := by
  have hL6 := w474Window_L.1
  have hL0 : (0 : ℝ) ≤ Real.log wX := by linarith
  have hDle : ((⌈Real.log wX⌉₊ : ℕ) : ℝ) ≤ Real.log wX + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hL0)
  have hD1 : 1 ≤ ⌈Real.log wX⌉₊ := by
    have h := Nat.ceil_pos.mpr (show (0 : ℝ) < Real.log wX by linarith)
    omega
  have hW : Real.exp (Real.log wX / 2) ≤ ((wKk v / wDd v : ℕ) : ℝ) :=
    cofkR_window_lower (Xd := w474Xd) (by linarith) hD1 hDle (w474Window_B34 hv)
  have hB5 := w474Window_B5 hv
  have hBX := w474Window_BX hv
  have hWk : ((wKk v / wDd v : ℕ) : ℝ) ≤ ((wKk v : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_self _ _
  have hkB : ((wKk v : ℕ) : ℝ) < ramRbot (H83 wX theta293) w474Xd v :=
    (witKk_cut (H := H83 wX theta293) (Xd := w474Xd) (j := v) (by linarith)).1
  refine ⟨hW, by linarith, ?_, ?_⟩
  · have h := Real.log_le_log (Real.exp_pos _) hW
    rw [Real.log_exp] at h
    linarith
  · have hpin : pin2Gate ≤ Real.exp (Real.log wX / 2) := by
      rw [pin2Gate]; exact Real.exp_le_exp.mpr (by linarith)
    linarith

/-- `pin2Gate ≤ M(v) ≤ X`: `M ≥ B − 1 ≥ ballQuarterThreshold ≥ pin2Gate`, `M ≤ 2B ≤ X`. -/
private lemma w474Window_Mt {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    pin2Gate ≤ ((wMt v : ℕ) : ℝ) ∧ ((wMt v : ℕ) : ℝ) ≤ wX := by
  have hB5 := w474Window_B5 hv
  have hkth := w474Window_ball hv
  have hBX := w474Window_BX hv
  have h1 : ramRbot (H83 wX theta293) w474Xd v - 1 ≤ ((wMt v : ℕ) : ℝ) :=
    (witMt_window (H := H83 wX theta293) (Xd := w474Xd) (j := v) (by linarith)).1
  have h2 : ((wMt v : ℕ) : ℝ) ≤ 2 * ramRbot (H83 wX theta293) w474Xd v :=
    cofkL_Mt_le_two_ramRbot hB5
  exact ⟨by linarith [pin2Gate_le_ballQuarterThreshold], by linarith⟩

/-! ## The conjuncts -/

theorem w474_c30 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, (5 : ℝ) ≤ ramRbot (H83 wX theta293) w474Xd
    v) := by
  intro v hv
  exact w474Window_B5 hv

theorem w474_c31 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, ballQuarterThreshold + 1 ≤ ramRbot (H83 wX
    theta293) w474Xd v) := by
  intro v hv
  exact w474Window_ball hv

theorem w474_c32 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, 2 * ramRbot (H83 wX theta293) w474Xd v ≤ wX)
    := by
  intro v hv
  exact w474Window_BX hv

theorem w474_c33 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, 18 + Real.log (Real.log wX) - Real.log
    (Real.log (ramRbot (H83 wX theta293) w474Xd v - 1)) ≤ 32 * theta293 * Real.log (Real.log wX)) :=
    by
  intro v hv
  obtain ⟨-, -, hΛ⟩ := w474Window_scale
  have h194 : (194 : ℝ) ≤ Real.log (Real.log wX) := by linarith
  have h16 : (16 : ℝ) ≤ Real.log wX := by linarith [w474Window_L.1]
  exact cofk_descent_at_band (Xd := w474Xd) w474Window_H.2 w474Window_Q1 w474_c21 h194 h16 hv

theorem w474_c34 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, seamRad wX ≤ Real.sqrt 2 * ramRbot (H83 wX
    theta293) w474Xd v) := by
  intro v hv
  have h16 : (16 : ℝ) ≤ Real.log wX := by linarith [w474Window_L.1]
  exact cofk_seamRad_at_band (Xd := w474Xd) w474Window_H.2 w474Window_Q1 w474_c21 h16 hv

theorem w474_c36 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, pin2Gate ≤ ((witMt (H83 wX theta293) w474Xd
    v : ℕ) : ℝ)) := by
  intro v hv
  exact (w474Window_Mt hv).1

/-- **THE DELICATE ROW** (37): `k_min ≤ k₀(v)`.  `k_min·Q₈₃ = X`, `X ≤ Q·B_v` (the block sits
under `H·log Q`), `Q₈₃² ≤ X`, and `Q + 1 ≤ Q₈₃` (the `−1` in `wQ`) give `k_min + 1 ≤ B_v`. -/
theorem w474_c37 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, wkmin ≤ ((witKk (H83 wX theta293) w474Xd v :
    ℕ) : ℝ)) := by
  intro v hv
  obtain ⟨hX0, hL, hΛ⟩ := w474Window_scale
  have hL0 : (0 : ℝ) < Real.log wX := lt_of_lt_of_le (Real.exp_pos _) hL
  have hH0 := w474Window_H.2
  have hB5 := w474Window_B5 hv
  have hB0 : (0 : ℝ) < ramRbot (H83 wX theta293) w474Xd v := by linarith
  -- `k_min · Q₈₃ = X`
  have hkQ : wkmin * Q83 wX = wX := by
    rw [wkmin, Q83, ← Real.exp_add]
    rw [show (1 - 1 / Real.log (Real.log wX)) * Real.log wX
        + Real.log wX / Real.log (Real.log wX) = Real.log wX by ring, Real.exp_log hX0]
  -- `Q₈₃² ≤ X`
  have hQ8sq : Q83 wX * Q83 wX ≤ wX := by
    have hd : Real.log wX / Real.log (Real.log wX) ≤ Real.log wX / 2 :=
      div_le_div_of_nonneg_left hL0.le (by norm_num) (by linarith)
    have h := Real.exp_le_exp.mpr (show Real.log wX / Real.log (Real.log wX)
      + Real.log wX / Real.log (Real.log wX) ≤ Real.log wX by linarith)
    rw [Real.exp_add, Real.exp_log hX0] at h
    rw [Q83]
    exact h
  -- `Q + 1 ≤ Q₈₃`
  have hQ2 : 2 ≤ s13BandQ w474Xd := by
    have h := w474_c23
    rw [wQ] at h
    omega
  have hcast : ((wQ : ℕ) : ℝ) = ((s13BandQ w474Xd : ℕ) : ℝ) - 1 := by
    rw [wQ, Nat.cast_sub (show 1 ≤ s13BandQ w474Xd by omega), Nat.cast_one]
  have hQhigh : ((s13BandQ w474Xd : ℕ) : ℝ) ≤ Q83 wX := s13CapGrid_Q_high w474Xd
  have hq : ((wQ : ℕ) : ℝ) + 1 ≤ Q83 wX := by linarith
  have hq1 : (1 : ℝ) ≤ ((wQ : ℕ) : ℝ) := by exact_mod_cast w474Window_Q1
  -- `X ≤ B_v · Q`
  have hv' := hv
  rw [ramI, Finset.mem_Icc] at hv'
  have hvR : (v : ℝ) ≤ H83 wX theta293 * Real.log ((wQ : ℕ) : ℝ) := by
    have h1 : ((v : ℕ) : ℝ)
        ≤ ((⌊H83 wX theta293 * Real.log ((wQ : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hv'.2
    exact le_trans h1 (Nat.floor_le (mul_nonneg hH0.le (Real.log_nonneg hq1)))
  have hdiv : (v : ℝ) / H83 wX theta293 ≤ Real.log ((wQ : ℕ) : ℝ) := by
    rw [div_le_iff₀ hH0]; nlinarith
  have hexpq : Real.exp ((v : ℝ) / H83 wX theta293) ≤ ((wQ : ℕ) : ℝ) := by
    have h := Real.exp_le_exp.mpr hdiv
    rwa [Real.exp_log (show (0 : ℝ) < ((wQ : ℕ) : ℝ) by linarith)] at h
  have hBexp : ramRbot (H83 wX theta293) w474Xd v * Real.exp ((v : ℝ) / H83 wX theta293)
      = wX := by
    rw [ramRbot, mul_assoc, ← Real.exp_add,
      show -(v : ℝ) / H83 wX theta293 + (v : ℝ) / H83 wX theta293 = 0 by ring,
      Real.exp_zero, mul_one, wX]
  have hBq : wX ≤ ramRbot (H83 wX theta293) w474Xd v * ((wQ : ℕ) : ℝ) := by
    calc wX = ramRbot (H83 wX theta293) w474Xd v
          * Real.exp ((v : ℝ) / H83 wX theta293) := hBexp.symm
      _ ≤ ramRbot (H83 wX theta293) w474Xd v * ((wQ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hexpq hB0.le
  -- `Q₈₃ ≤ B_v`, then `k_min + 1 ≤ B_v`
  have hQ8pos : (0 : ℝ) < Q83 wX := by rw [Q83]; exact Real.exp_pos _
  have hq0 : (0 : ℝ) < ((wQ : ℕ) : ℝ) := by linarith
  have hQB : Q83 wX ≤ ramRbot (H83 wX theta293) w474Xd v := by
    have h2 : ((wQ : ℕ) : ℝ) * Q83 wX ≤ Q83 wX * Q83 wX :=
      mul_le_mul_of_nonneg_right (by linarith) hQ8pos.le
    have h1 : ((wQ : ℕ) : ℝ) * Q83 wX
        ≤ ((wQ : ℕ) : ℝ) * ramRbot (H83 wX theta293) w474Xd v := by linarith
    exact le_of_mul_le_mul_left h1 hq0
  have hkk := cofkL_ramRbot_le_kk hB5
  have h2 : ramRbot (H83 wX theta293) w474Xd v * (((wQ : ℕ) : ℝ) + 1)
      ≤ ramRbot (H83 wX theta293) w474Xd v * Q83 wX :=
    mul_le_mul_of_nonneg_left hq hB0.le
  have hfin : (wkmin + 1) * Q83 wX ≤ ramRbot (H83 wX theta293) w474Xd v * Q83 wX := by
    linarith
  have hK : wkmin + 1 ≤ ramRbot (H83 wX theta293) w474Xd v :=
    le_of_mul_le_mul_right hfin hQ8pos
  linarith

theorem w474_c38 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, ((witMt (H83 wX theta293) w474Xd v : ℕ) : ℝ)
    ≤ wYmax) := by
  intro v hv
  rw [wYmax]
  exact (w474Window_Mt hv).2

theorem w474_c46 : ((0 : ℝ) ≤ wCb) := by
  exact (Classical.choose_spec exists_shortIntervalDatum).1

theorem w474_c47 : ShortIntervalDatum wCb := by
  exact (Classical.choose_spec exists_shortIntervalDatum).2

theorem w474_c48 : (2 * (Real.log wX) ^ ((3 : ℝ) / 5) ≤ Real.log wX) := by
  have hL6 := w474Window_L.1
  exact cofkR_two_rpow_three_fifths (by linarith)

theorem w474_c50 : ((0 : ℝ) ≤ cofactorMfl wX theta293 wkmin) := by
  obtain ⟨-, hL, hΛ⟩ := w474Window_scale
  have hL0 : (0 : ℝ) < Real.log wX := lt_of_lt_of_le (Real.exp_pos _) hL
  have h53 := w474_c53
  have hinv : 1 / Real.log (Real.log wX) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hhalf : 1 / 2 * Real.log wX ≤ Real.log wkmin := by nlinarith
  exact cofkR_mfl_nonneg w474_c51 w474_c52 w474_c04 hhalf hΛ

theorem w474_c74 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, TLBlockGates34 wcq (H83 wX theta293) wP (2 *
    w474Xd) w474Xd wMt wKk wX wL wcg wCb wX theta293 (seamRad wX) v) := by
  intro v hv
  obtain ⟨hX0, hL, hΛ⟩ := w474Window_scale
  have hL6 := w474Window_L.1
  have hL0 : (0 : ℝ) < Real.log wX := by linarith
  have hH := w474Window_H
  have hQ1 := w474Window_Q1
  have hB5 := w474Window_B5 hv
  -- `0 ≤ cq`
  have hcq0 : (0 : ℝ) ≤ wcq := by
    have hwL : (1 : ℝ) ≤ wL := by rw [wL]; linarith
    have hl0 : (0 : ℝ) ≤ Real.log wL := Real.log_nonneg hwL
    rw [wcq]
    refine div_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
      (pow_nonneg hl0 5)
  -- `Q ≤ X`
  have hQ83X : Q83 wX ≤ wX := by
    have hd : Real.log wX / Real.log (Real.log wX) ≤ Real.log wX := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hΛ hL0.le]
    calc Q83 wX = Real.exp (Real.log wX / Real.log (Real.log wX)) := rfl
      _ ≤ Real.exp (Real.log wX) := Real.exp_le_exp.mpr hd
      _ = wX := Real.exp_log hX0
  have hQT : ((wQ : ℕ) : ℝ) ≤ wX := le_trans w474_c21 hQ83X
  -- C4: `30 ≤ log X / log(base)`
  have hbaseQ : ramQbase (H83 wX theta293) wP v ≤ wQ := ramQbase_le_top hH.2 hQ1 w474_c22 hv
  have hbase3 : 3 ≤ ramQbase (H83 wX theta293) wP v := le_trans w474_c15 (ramQbase_ge_bot _ _ _)
  have hb3R : (3 : ℝ) ≤ ((ramQbase (H83 wX theta293) wP v : ℕ) : ℝ) := by exact_mod_cast hbase3
  have hblog0 : (0 : ℝ) < Real.log ((ramQbase (H83 wX theta293) wP v : ℕ) : ℝ) :=
    Real.log_pos (by linarith)
  have hbQ : Real.log ((ramQbase (H83 wX theta293) wP v : ℕ) : ℝ) ≤ Real.log ((wQ : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hbaseQ)
  have h18 := w474_c18
  have hd30 : Real.log wX / Real.log (Real.log wX) ≤ Real.log wX / 30 :=
    div_le_div_of_nonneg_left hL0.le (by norm_num) (by linarith)
  have h30 : (30 : ℝ) ≤ Real.log wX / Real.log ((ramQbase (H83 wX theta293) wP v : ℕ) : ℝ) := by
    rw [le_div_iff₀ hblog0]
    linarith
  -- C7–C17
  have h16 : (16 : ℝ) ≤ Real.log wX := by linarith
  have h194 : (194 : ℝ) ≤ Real.log (Real.log wX) := by linarith
  have hC16 : 18 + Real.log (Real.log wX)
        - Real.log (Real.log (ramRbot (H83 wX theta293) w474Xd v - 1))
      ≤ 32 * theta293 * Real.log (Real.log wX) :=
    cofk_descent_at_band (Xd := w474Xd) hH.2 hQ1 w474_c21 h194 h16 hv
  have hRradW : seamRad wX ≤ Real.sqrt 2 * ramRbot (H83 wX theta293) w474Xd v :=
    cofk_seamRad_at_band (Xd := w474Xd) hH.2 hQ1 w474_c21 h16 hv
  exact tlBlockGates34_at_witness hH.1 w474_c15 w474_c16 hQ1 w474_c22 hcq0 hv hQT h30 w474_c19
    w474_c58 (by linarith) (w474Window_ball hv) le_rfl (w474Window_BX hv) hC16 w474_c39 hRradW

theorem w474_c75 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, ∀ t : ℝ, |t| ≤ wX → |t| + Tstar2 ((wMt v :
    ℕ) : ℝ) (Real.log ((wMt v : ℕ) : ℝ)) ≤ 3 * wX) := by
  intro v hv t ht
  exact cofkR_box_of_le (w474Window_Mt hv).1 (w474Window_Mt hv).2 ht

theorem w474_c76 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, 1 ≤ wDd v) := by
  intro v _
  have hL6 := w474Window_L.1
  have h := Nat.ceil_pos.mpr (show (0 : ℝ) < Real.log wX by linarith)
  change 1 ≤ ⌈Real.log wX⌉₊
  omega

theorem w474_c77 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, wDd v ≤ wKk v) := by
  intro v hv
  have hL6 := w474Window_L.1
  have hDle : ((⌈Real.log wX⌉₊ : ℕ) : ℝ) ≤ Real.log wX + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith))
  have hLB := w474Window_LB hv
  have hkk := cofkL_ramRbot_le_kk (w474Window_B5 hv)
  have hR : ((⌈Real.log wX⌉₊ : ℕ) : ℝ)
      ≤ ((witKk (H83 wX theta293) w474Xd v : ℕ) : ℝ) := by linarith
  change ⌈Real.log wX⌉₊ ≤ witKk (H83 wX theta293) w474Xd v
  exact_mod_cast hR

theorem w474_c78 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, (0 : ℝ) ≤ Real.sqrt (wXa v)) := by
  intro v _
  exact Real.sqrt_nonneg _

theorem w474_c79 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, Real.sqrt (wXa v) ≤ ((wKk v / wDd v : ℕ) :
    ℝ)) := by
  intro v hv
  obtain ⟨hX0, -, -⟩ := w474Window_scale
  have hBX := w474Window_BX hv
  have hB5 := w474Window_B5 hv
  have hW := (w474Window_W hv).1
  have hBle : ramRbot (H83 wX theta293) w474Xd v ≤ Real.exp (Real.log wX) := by
    rw [Real.exp_log hX0]; linarith
  have hmono := Real.sqrt_le_sqrt hBle
  have hsplit2 : Real.exp (Real.log wX)
      = Real.exp (Real.log wX / 2) * Real.exp (Real.log wX / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit2, Real.sqrt_mul_self (Real.exp_pos _).le] at hmono
  change Real.sqrt (ramRbot (H83 wX theta293) w474Xd v) ≤ ((wKk v / wDd v : ℕ) : ℝ)
  linarith

theorem w474_c80 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, pin2Gate ≤ ((wKk v / wDd v : ℕ) : ℝ)) := by
  intro v hv
  exact (w474Window_W hv).2.2.2

theorem w474_c81 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, Real.exp 1 ≤ wXa v) := by
  intro v hv
  have hB5 := w474Window_B5 hv
  change Real.exp 1 ≤ ramRbot (H83 wX theta293) w474Xd v
  linarith [Real.exp_one_lt_d9]

theorem w474_c82 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, ((wMt v : ℕ) : ℝ) ≤ 2 * wXa v) := by
  intro v hv
  exact cofkL_Mt_le_two_ramRbot (w474Window_B5 hv)

theorem w474_c83 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, 2 * wXa v ≤ wX) := by
  intro v hv
  exact w474Window_BX hv

theorem w474_c84 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, (0 : ℝ) ≤ cofactorMfl wX theta293 ((wKk v /
    wDd v : ℕ) : ℝ)) := by
  intro v hv
  obtain ⟨-, -, hΛ⟩ := w474Window_scale
  obtain ⟨hW, hWX, hlogW, hpin⟩ := w474Window_W hv
  have h2 : (2 : ℝ) ≤ ((wKk v / wDd v : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ≤ pin2Gate := by
      rw [pin2Gate]; linarith [Real.add_one_le_exp (32768 : ℝ)]
    linarith
  exact cofkR_mfl_nonneg h2 hWX w474_c04 hlogW hΛ

theorem w474_c85 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, ∀ t : ℝ, |t| ≤ wX → ∀ i : ℕ, ((wKk v / wDd v
    : ℕ) : ℝ) ≤ (i : ℝ) → (i : ℝ) ≤ 2 * wXa v → |t| + Tstar2 (i : ℝ) (Real.log (i : ℝ)) ≤ 3 * wX) :=
    by
  intro v hv t ht i hi1 hi2
  have hpin := (w474Window_W hv).2.2.2
  have hBX : 2 * wXa v ≤ wX := w474Window_BX hv
  exact cofkR_box_of_le (le_trans hpin hi1) (le_trans hi2 hBX) ht

end Salt.MR
