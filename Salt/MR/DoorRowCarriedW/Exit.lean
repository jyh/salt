/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.DoorRowCarriedW.Window

/-!
# `DoorRowCarried` witness, the exit conjuncts at the point (O114)
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The exit chain at the point (helpers)

The window facts the exit reads that are not themselves conjuncts (`e^{3L/4} ≤ B_v`, the divided
window's bottom `e^{L/2} ≤ W`), re-derived here from the band conjuncts; and the one NEW constant
lemma, `4·cofkRConst Cb ≤ gradeCR2 Cb` (row 91). -/

/-- The point's scale: `X > 0`, `log X ≥ e^{1000}`, `Λ ≥ 1000`, `log X ≥ 10^6`. -/
private lemma w474Exit_scale :
    (0 : ℝ) < wX ∧ Real.exp 1000 ≤ Real.log wX ∧ (1000 : ℝ) ≤ Real.log (Real.log wX)
      ∧ (1000000 : ℝ) ≤ Real.log wX := by
  have hX0 : (0 : ℝ) < wX := lt_of_lt_of_le (Real.exp_pos _) w474_c03
  have hL0 : (0 : ℝ) < Real.log wX := by linarith [w474_c13]
  have hΛ : (1000 : ℝ) ≤ Real.log (Real.log wX) :=
    le_trans (by norm_num) w474_Λ_lo
  have h := Real.exp_le_exp.mpr hΛ
  rw [Real.exp_log hL0] at h
  have h14 : (1000000 : ℝ) ≤ Real.exp 14 := by
    exact_mod_cast Salt.Tactic.le_exp_nat_of_le_pow 14 (by norm_num)
  have h14' : Real.exp 14 ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
  exact ⟨hX0, h, hΛ, by linarith⟩

/-- `e^{3 log X/4} ≤ B_v` (`cofkR_band_log_lower` at `Λ ≥ 4`). -/
private lemma w474Exit_B34 {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    Real.exp (3 * Real.log wX / 4) ≤ ramRbot (H83 wX theta293) w474Xd v := by
  obtain ⟨hX0, -, hΛ, hL6⟩ := w474Exit_scale
  have hH0 : (0 : ℝ) < H83 wX theta293 := by linarith [w474_c25]
  have hQ1 : 1 ≤ wQ := by have := w474_c23; omega
  have hlow : (1 - 1 / Real.log (Real.log wX)) * Real.log wX
      ≤ Real.log (ramRbot (H83 wX theta293) w474Xd v) :=
    cofkR_band_log_lower (Xd := w474Xd) hH0 hQ1 w474_c21 w474_c04 hv
  have hinv : 1 / Real.log (Real.log wX) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hstep : 3 * Real.log wX / 4 ≤ Real.log (ramRbot (H83 wX theta293) w474Xd v) := by
    nlinarith only [hL6, hinv, hlow]
  have hB0 : (0 : ℝ) < ramRbot (H83 wX theta293) w474Xd v := by
    rw [ramRbot]; exact mul_pos hX0 (Real.exp_pos _)
  have h := Real.exp_le_exp.mpr hstep
  rwa [Real.exp_log hB0] at h

/-- The block facts the exit reads: `B_v > 0`, `log X + 2 ≤ B_v`, `½ log X ≤ log B_v`, and
`e^{L/2} + 1 ≤ e^{3L/4}`. -/
private lemma w474Exit_B {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    (0 : ℝ) < ramRbot (H83 wX theta293) w474Xd v
      ∧ Real.log wX + 2 ≤ ramRbot (H83 wX theta293) w474Xd v
      ∧ 1 / 2 * Real.log wX ≤ Real.log (ramRbot (H83 wX theta293) w474Xd v)
      ∧ Real.exp (Real.log wX / 2) + 1 ≤ ramRbot (H83 wX theta293) w474Xd v := by
  obtain ⟨-, -, -, hL6⟩ := w474Exit_scale
  have hB := w474Exit_B34 hv
  have hB0 : (0 : ℝ) < ramRbot (H83 wX theta293) w474Xd v :=
    lt_of_lt_of_le (Real.exp_pos _) hB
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
  have hlogB : 3 * Real.log wX / 4 ≤ Real.log (ramRbot (H83 wX theta293) w474Xd v) := by
    have h := Real.log_le_log (Real.exp_pos _) hB
    rwa [Real.log_exp] at h
  have hq1 : (1 : ℝ) ≤ Real.exp (Real.log wX / 2) := Real.one_le_exp (by linarith)
  have hq2 : (2 : ℝ) ≤ Real.exp (Real.log wX / 4) := by
    linarith [Real.add_one_le_exp (Real.log wX / 4)]
  have hsplit : Real.exp (Real.log wX / 4) * Real.exp (Real.log wX / 2)
      = Real.exp (3 * Real.log wX / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hgap : Real.exp (Real.log wX / 2) + 1 ≤ Real.exp (3 * Real.log wX / 4) := by
    nlinarith [mul_le_mul_of_nonneg_right hq2 (by linarith : (0 : ℝ)
      ≤ Real.exp (Real.log wX / 2))]
  exact ⟨hB0, by nlinarith [h2, h3, h4, hB], by linarith, by linarith⟩

/-- The divided window `W = ⌊k₀/D⌋` at `D = ⌈log X⌉₊`: `2 ≤ W ≤ X`, `½ log X ≤ log W`
(`cofkR_window_lower`). -/
private lemma w474Exit_W {v : ℕ} (hv : v ∈ ramI (H83 wX theta293) wP wQ) :
    (2 : ℝ) ≤ ((wKk v / wDd v : ℕ) : ℝ) ∧ ((wKk v / wDd v : ℕ) : ℝ) ≤ wX
      ∧ 1 / 2 * Real.log wX ≤ Real.log ((wKk v / wDd v : ℕ) : ℝ) := by
  obtain ⟨-, -, -, hL6⟩ := w474Exit_scale
  have hL0 : (0 : ℝ) ≤ Real.log wX := by linarith
  have hDle : ((⌈Real.log wX⌉₊ : ℕ) : ℝ) ≤ Real.log wX + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hL0)
  have hD1 : 1 ≤ ⌈Real.log wX⌉₊ := by
    have h := Nat.ceil_pos.mpr (show (0 : ℝ) < Real.log wX by linarith)
    omega
  have hW : Real.exp (Real.log wX / 2) ≤ ((wKk v / wDd v : ℕ) : ℝ) :=
    cofkR_window_lower (Xd := w474Xd) (by linarith) hD1 hDle (w474Exit_B34 hv)
  have hB5 := w474_c30 v hv
  have hBX := w474_c32 v hv
  have hWk : ((wKk v / wDd v : ℕ) : ℝ) ≤ ((wKk v : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_self _ _
  have hkB : ((wKk v : ℕ) : ℝ) < ramRbot (H83 wX theta293) w474Xd v :=
    (witKk_cut (H := H83 wX theta293) (Xd := w474Xd) (j := v) (by linarith)).1
  have he2 : (2 : ℝ) ≤ Real.exp (Real.log wX / 2) := by
    linarith [Real.add_one_le_exp (Real.log wX / 2)]
  refine ⟨by linarith, by linarith, ?_⟩
  have h := Real.log_le_log (Real.exp_pos _) hW
  rw [Real.log_exp] at h
  linarith

/-- `32·ballSupC34 ≤ (log Y)^{3/20 − ρ}` once `log Y ≥ e^{250}`: `ballSupC34 ≤ e^{17}·e^{4}`
(`renormaliseConst_le_exp17`, `mertensM_le_three`), `32 ≤ e^4`, and `3/20 − ρ ≥ 1/10`. -/
private lemma w474Exit_gate {Y : ℝ} (hY : Real.exp 250 ≤ Real.log Y) :
    32 * ballSupC34 ≤ (Real.log Y) ^ ((3 : ℝ) / 20 - rho293) := by
  have hC : ballSupC34 ≤ Real.exp 21 := by
    rw [ballSupC34]
    have h1 := renormaliseConst_le_exp17
    have h2 : Real.exp (Salt.Mertens.mertensM / 4 + 3) ≤ Real.exp 4 :=
      Real.exp_le_exp.mpr (by linarith [mertensM_le_three])
    have h3 : renormaliseConst * Real.exp (Salt.Mertens.mertensM / 4 + 3)
        ≤ Real.exp 17 * Real.exp 4 :=
      mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    rwa [← Real.exp_add, show (17 : ℝ) + 4 = 21 by norm_num] at h3
  have h32 : (32 : ℝ) ≤ Real.exp 4 := by
    exact_mod_cast Salt.Tactic.le_exp_nat_of_le_pow 4 (by norm_num)
  have hlhs : 32 * ballSupC34 ≤ Real.exp 25 := by
    have h := mul_le_mul h32 hC ballSupC34_pos.le (Real.exp_pos _).le
    rwa [← Real.exp_add, show (4 : ℝ) + 21 = 25 by norm_num] at h
  have hLY0 : (0 : ℝ) < Real.log Y := lt_of_lt_of_le (Real.exp_pos _) hY
  have hll : (250 : ℝ) ≤ Real.log (Real.log Y) := by
    have h := Real.log_le_log (Real.exp_pos 250) hY
    rwa [Real.log_exp] at h
  have hε : (1 : ℝ) / 10 ≤ 3 / 20 - rho293 := by linarith [rho293_le_seam]
  have h25 : (25 : ℝ) ≤ Real.log (Real.log Y) * (3 / 20 - rho293) := by nlinarith
  rw [Real.rpow_def_of_pos hLY0]
  linarith [Real.exp_le_exp.mpr h25]

/-- **THE NEW CONSTANT LEMMA** (row 91): `4·cofkRConst Cb ≤ gradeCR2 Cb` at every `Cb ≥ 0`.
With `C₁ = gradeAbsConstC (1/e) Cb`, the left side is `1492992·C₁ + 995328·C_far*₂ + 4479036`
and the right `6e^{13}·C₁ + 12·C_far* + 12·C_far*₂ + 60`; it closes off `e^{13} ≥ 4·10^5`,
`C₁ ≥ 50·C_far*₂` (`e^{48/e} ≥ e^{24/e}`, `(log 4 + 4)² ≤ 36`) and `C₁ ≥ 395136`
(`rhsCSF ≥ 1`, `π ≤ 4`). -/
private lemma w474Exit_const {Cb : ℝ} (hCb0 : 0 ≤ Cb) : 4 * cofkRConst Cb ≤ gradeCR2 Cb := by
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

/-! ## The conjuncts -/

theorem w474_c86 : ((0 : ℝ) ≤ wSW) := by
  obtain ⟨-, hL, -, -⟩ := w474Exit_scale
  have hL0 : (0 : ℝ) ≤ Real.log wX := le_trans (Real.exp_pos _).le hL
  rw [wSW]
  exact mul_nonneg (cofkRSconst_pos w474_c46).le (Real.rpow_nonneg hL0 _)

theorem w474_c87 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, cSq * caseASwide wcW wCb (cofactorMfl wX
    theta293 ((wKk v / wDd v : ℕ) : ℝ)) ((wKk v / wDd v : ℕ) : ℝ) (wXa v) + cSq * ((wDd v : ℕ) : ℝ)
    ^ (-(1 / 4 : ℝ)) ≤ wSW) := by
  intro v hv
  obtain ⟨-, -, hΛ, hL6⟩ := w474Exit_scale
  have hL0 : (0 : ℝ) < Real.log wX := by linarith
  obtain ⟨hW2, hWX, hlogW⟩ := w474Exit_W hv
  have hlogB : 1 / 2 * Real.log wX ≤ Real.log (wXa v) := (w474Exit_B hv).2.2.1
  have hcase : caseASwide wcW wCb (cofactorMfl wX theta293 ((wKk v / wDd v : ℕ) : ℝ))
        ((wKk v / wDd v : ℕ) : ℝ) (wXa v)
      ≤ (3 * gradeAbsConstC (1 / Real.exp 1) wCb + 2 * farCStar2 + 8)
        * (Real.log wX) ^ (-rho293) :=
    cofkR_caseASwide_priced w474_c46 hW2 hWX w474_c04 hΛ hlogW hlogB
  have hDge : Real.log wX ≤ ((wDd v : ℕ) : ℝ) := Nat.le_ceil _
  have hD4 : ((wDd v : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (Real.log wX) ^ (-rho293) := by
    have h1 : ((wDd v : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (Real.log wX) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hL0 hDge (by norm_num)
    have h2 : (Real.log wX) ^ (-(1 / 4 : ℝ)) ≤ (Real.log wX) ^ (-rho293) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [rho293_le_seam])
    linarith
  have hcSq0 := cofk_cSq_pos
  have h1 := mul_le_mul_of_nonneg_left hcase hcSq0.le
  have h2 := mul_le_mul_of_nonneg_left hD4 hcSq0.le
  have hid : cSq * ((3 * gradeAbsConstC (1 / Real.exp 1) wCb + 2 * farCStar2 + 8)
        * (Real.log wX) ^ (-rho293)) + cSq * (Real.log wX) ^ (-rho293) = wSW := by
    rw [wSW, cofkRSconst]; ring
  linarith

theorem w474_c88 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, 2 / ramRbot (H83 wX theta293) w474Xd v ≤
    cofactorRbdGen wSW ((wKk v : ℕ) : ℝ) ((wMt v : ℕ) : ℝ) (Tstar2 ((wMt v : ℕ) : ℝ) (Real.log ((wMt
    v : ℕ) : ℝ))) (seamRad wX) / 3) := by
  intro v hv
  obtain ⟨-, -, -, hL6⟩ := w474Exit_scale
  have hL0 : (0 : ℝ) < Real.log wX := by linarith
  have hB5 := w474_c30 v hv
  obtain ⟨hB0, hLB, -, -⟩ := w474Exit_B hv
  have hpinMt : pin2Gate ≤ ((wMt v : ℕ) : ℝ) := w474_c36 v hv
  have hpin1 : (1 : ℝ) ≤ pin2Gate := by rw [pin2Gate]; exact Real.one_le_exp (by norm_num)
  have hkk : ramRbot (H83 wX theta293) w474Xd v - 1 ≤ ((wKk v : ℕ) : ℝ) :=
    cofkL_ramRbot_le_kk hB5
  have hRrad0 := w474_c39
  have hsr : seamRad wX ≤ Real.log wX := by
    rw [seamRad]
    have h1 : (Real.log wX) ^ ((1 : ℝ) / 46) ≤ (Real.log wX) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rwa [Real.rpow_one] at h1
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    rwa [Real.sqrt_one] at h
  have hMt0 : (0 : ℝ) < ((wMt v : ℕ) : ℝ) := by linarith
  have hfar0 : (0 : ℝ) ≤ farErr34 ((wKk v : ℕ) : ℝ) ((wMt v : ℕ) : ℝ)
      (Tstar2 ((wMt v : ℕ) : ℝ) (Real.log ((wMt v : ℕ) : ℝ))) :=
    farErr34_nonneg (Real.log_pos (by linarith)) (Real.log_nonneg (by linarith))
      (Tstar2_pos hMt0).le
  have hchain : 2 / ramRbot (H83 wX theta293) w474Xd v
      ≤ farSupS34 ((wKk v : ℕ) : ℝ) ((wMt v : ℕ) : ℝ)
        (Tstar2 ((wMt v : ℕ) : ℝ) (Real.log ((wMt v : ℕ) : ℝ))) (seamRad wX) := by
    rw [farSupS34]
    have h1 : (2 : ℝ) / ramRbot (H83 wX theta293) w474Xd v ≤ 2 / Real.log wX :=
      div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith)
    have h2 : (2 : ℝ) / Real.log wX ≤ 2 / seamRad wX :=
      div_le_div_of_nonneg_left (by norm_num) hRrad0 hsr
    have hinv : (0 : ℝ) < (seamRad wX)⁻¹ := inv_pos.mpr hRrad0
    have h3 : (2 : ℝ) / seamRad wX ≤ 2 * Real.sqrt 2 / seamRad wX := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      nlinarith only [hs2, hinv]
    linarith
  rw [cofactorRbdGen]
  have hfin := le_trans hchain (le_max_right (2 * wSW)
    (farSupS34 ((wKk v : ℕ) : ℝ) ((wMt v : ℕ) : ℝ)
      (Tstar2 ((wMt v : ℕ) : ℝ) (Real.log ((wMt v : ℕ) : ℝ))) (seamRad wX)))
  linarith

theorem w474_c89 : (∀ v ∈ ramI (H83 wX theta293) wP wQ, cofactorRbdGen wSW ((wKk v : ℕ) : ℝ) ((wMt v
    : ℕ) : ℝ) (Tstar2 ((wMt v : ℕ) : ℝ) (Real.log ((wMt v : ℕ) : ℝ))) (seamRad wX) ≤ wRbar0) := by
  intro v hv
  obtain ⟨-, hL, -, hL6⟩ := w474Exit_scale
  have hL0 : (0 : ℝ) < Real.log wX := by linarith
  have hB5 := w474_c30 v hv
  obtain ⟨hB0, -, hlogB, hgapB⟩ := w474Exit_B hv
  have hpinMt : pin2Gate ≤ ((wMt v : ℕ) : ℝ) := w474_c36 v hv
  have hkk : ramRbot (H83 wX theta293) w474Xd v - 1 ≤ ((wKk v : ℕ) : ℝ) :=
    cofkL_ramRbot_le_kk hB5
  have hMtlo : ramRbot (H83 wX theta293) w474Xd v - 1 ≤ ((wMt v : ℕ) : ℝ) :=
    (witMt_window (H := H83 wX theta293) (Xd := w474Xd) (j := v) (by linarith)).1
  have hMthi : ((wMt v : ℕ) : ℝ) ≤ 2 * ramRbot (H83 wX theta293) w474Xd v :=
    cofkL_Mt_le_two_ramRbot hB5
  -- `½ log X ≤ log M` and `log M ≥ e^{250}`
  have hMtw : Real.exp (Real.log wX / 2) ≤ ((wMt v : ℕ) : ℝ) := by linarith
  have hlogMt : 1 / 2 * Real.log wX ≤ Real.log ((wMt v : ℕ) : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hMtw
    rw [Real.log_exp] at h
    linarith
  have h250 : Real.exp 250 ≤ Real.log ((wMt v : ℕ) : ℝ) := by
    have h1 : Real.exp 250 * Real.exp 750 = Real.exp 1000 := by
      rw [← Real.exp_add]; norm_num
    have h2 : (2 : ℝ) ≤ Real.exp 750 := by linarith [Real.add_one_le_exp (750 : ℝ)]
    nlinarith [Real.exp_pos 250]
  -- `log M ≤ 2 log k₀`
  have hMt0 : (0 : ℝ) < ((wMt v : ℕ) : ℝ) := lt_of_lt_of_le pin2Gate_pos hpinMt
  have hlogMtle := Real.log_le_log hMt0 hMthi
  have hkkhalf : ramRbot (H83 wX theta293) w474Xd v / 2 ≤ ((wKk v : ℕ) : ℝ) := by linarith
  have hlogkk := Real.log_le_log (by linarith) hkkhalf
  rw [Real.log_mul (by norm_num) (ne_of_gt hB0)] at hlogMtle
  rw [Real.log_div (ne_of_gt hB0) (by norm_num)] at hlogkk
  have hlogBbig : 3 * Real.log 2 ≤ Real.log (ramRbot (H83 wX theta293) w474Xd v) := by
    linarith [Real.log_two_lt_d9]
  have hWY : Real.log ((wMt v : ℕ) : ℝ) ≤ 2 * Real.log ((wKk v : ℕ) : ℝ) := by linarith
  -- the far arm
  have hclose := farErr34_local_closes_of_gate hpinMt hWY (w474Exit_gate h250)
  have hfar := cofkR_farSup_priced (X := wX) (by linarith) hclose hlogMt
  have hpow0 : (0 : ℝ) ≤ (Real.log wX) ^ (-rho293) := Real.rpow_nonneg hL0.le _
  have hS0 : (0 : ℝ) ≤ cofkRSconst wCb * (Real.log wX) ^ (-rho293) :=
    mul_nonneg (cofkRSconst_pos w474_c46).le hpow0
  rw [cofactorRbdGen, wRbar0, cofkRConst, wSW]
  have hmax : max (2 * (cofkRSconst wCb * (Real.log wX) ^ (-rho293)))
      (farSupS34 ((wKk v : ℕ) : ℝ) ((wMt v : ℕ) : ℝ)
        (Tstar2 ((wMt v : ℕ) : ℝ) (Real.log ((wMt v : ℕ) : ℝ))) (seamRad wX))
      ≤ (2 * cofkRSconst wCb + 5) * (Real.log wX) ^ (-rho293) :=
    max_le (by linarith) (by linarith)
  linarith

theorem w474_c90 : ((0 : ℝ) ≤ wRbar0) := by
  obtain ⟨-, hL, -, -⟩ := w474Exit_scale
  have hL0 : (0 : ℝ) ≤ Real.log wX := le_trans (Real.exp_pos _).le hL
  rw [wRbar0]
  exact mul_nonneg (cofkRConst_pos w474_c46).le (Real.rpow_nonneg hL0 _)

theorem w474_c91 : (4 * wRbar0 ≤ gradeCR2 wCb * (Real.log wX) ^ (-rho293)) := by
  obtain ⟨-, hL, -, -⟩ := w474Exit_scale
  have hL0 : (0 : ℝ) ≤ Real.log wX := le_trans (Real.exp_pos _).le hL
  have hk := w474Exit_const w474_c46
  have h := mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hL0 (-rho293))
  rw [wRbar0]
  linarith

end Salt.MR
