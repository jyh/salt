/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.DoorRowCarriedW.Point

/-!
# `DoorRowCarried` witness, the band conjuncts at the point (O114)
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## Helpers: the two scale gates of the `s13CapGrid_*` producers, at the point -/

/-- `2000 ≤ log X_d` at the point (`log X_d = 2^(2^150)·log 2`, `2^(2^150) ≥ 2^12`). -/
theorem w474Band_mu : (2000 : ℝ) ≤ Real.log ((w474Xd : ℕ) : ℝ) := by
  have h : Real.log ((w474Xd : ℕ) : ℝ) = ((2 ^ (2 ^ 150) : ℕ) : ℝ) * Real.log 2 := w474_logX
  have hN : ((2 ^ 12 : ℕ) : ℝ) ≤ ((2 ^ (2 ^ 150) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have h12 : ((2 ^ 12 : ℕ) : ℝ) = 4096 := by norm_num
  rw [h12] at hN
  rw [h]
  generalize ((2 ^ (2 ^ 150) : ℕ) : ℝ) = N at hN ⊢
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  nlinarith

/-- `10^21 ≤ log log X_d` at the point (from `w474_Λ_lo`). -/
theorem w474Band_Lam : (10 : ℝ) ^ (21 : ℕ) ≤ Real.log (Real.log ((w474Xd : ℕ) : ℝ)) := by
  have h : (9 : ℝ) * 10 ^ 44 ≤ Real.log (Real.log ((w474Xd : ℕ) : ℝ)) := w474_Λ_lo
  have h2 : (10 : ℝ) ^ (21 : ℕ) ≤ 9 * 10 ^ 44 := by norm_num
  linarith

/-- `4·log μ ≤ μ` at `μ ≥ 2000` (`log μ ≤ √μ`, `√μ ≥ 40`). -/
theorem w474Band_four {μ : ℝ} (hμ : (2000 : ℝ) ≤ μ) : 4 * Real.log μ ≤ μ := by
  have hμ0 : (0 : ℝ) < μ := by linarith
  have hΛsq : Real.log μ ≤ Real.sqrt μ := capgrid_log_le_sqrt (by linarith)
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ0.le
  have hs0 : (0 : ℝ) < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
  have hs40 : (40 : ℝ) ≤ Real.sqrt μ := by nlinarith [hs2, hs0]
  nlinarith [hΛsq, hs2, hs40, hs0]

/-- **The STRICT pin separation** `s13BandP < s13BandQ` (the landed `s13CapGrid_P_le_Q` gives
`≤`): `P₈₃ + 2 ≤ 3·P₈₃ ≤ Q₈₃`, since `log 3 + μ^{1−θ₂₉₃} ≤ μ/Λ`. -/
theorem w474Band_P_lt_Q {Nd : ℕ} (hμ : (2000 : ℝ) ≤ Real.log ((Nd : ℕ) : ℝ))
    (hΛ : (10 : ℝ) ^ (21 : ℕ) ≤ Real.log (Real.log ((Nd : ℕ) : ℝ))) :
    s13BandP Nd < s13BandQ Nd := by
  set μ : ℝ := Real.log ((Nd : ℕ) : ℝ) with hμdef
  set Λ : ℝ := Real.log μ with hΛdef
  have hμ0 : (0 : ℝ) < μ := by linarith
  have hΛ0 : (0 : ℝ) < Λ := by
    have : (0 : ℝ) < (10 : ℝ) ^ (21 : ℕ) := by positivity
    linarith
  have hexpμ : Real.exp Λ = μ := Real.exp_log hμ0
  have hsplit : μ ^ (1 - theta293) = μ * Real.exp (-(theta293 * Λ)) := by
    rw [Real.rpow_def_of_pos hμ0, ← hΛdef,
      show Λ * (1 - theta293) = Λ + -(theta293 * Λ) by ring, Real.exp_add, hexpμ]
  have hgap := capgrid_exp_theta_gap hΛ
  have hepos : (0 : ℝ) < Real.exp (theta293 * Λ) := Real.exp_pos _
  have hinv : Real.exp (-(theta293 * Λ)) ≤ 1 / (2 * Λ) := by
    rw [Real.exp_neg, inv_le_comm₀ hepos (by positivity)]
    rw [one_div, inv_inv] at *
    linarith [hgap]
  have hμΛ : 4 * Λ ≤ μ := w474Band_four hμ
  have hkey : Real.log 3 + μ ^ (1 - theta293) ≤ μ / Λ := by
    have h1 : μ * Real.exp (-(theta293 * Λ)) ≤ μ * (1 / (2 * Λ)) :=
      mul_le_mul_of_nonneg_left hinv hμ0.le
    have h2 : μ * (1 / (2 * Λ)) = (μ / Λ) / 2 := by field_simp
    have hl3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h3 : (2 : ℝ) ≤ (μ / Λ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hΛ0]; linarith
    rw [hsplit]
    linarith [h1, h2.le, h2.ge, h3]
  have hP1 : (1 : ℝ) ≤ P83 ((Nd : ℕ) : ℝ) theta293 := by
    rw [P83, show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_le_exp.mpr (Real.rpow_nonneg hμ0.le _)
  have hPQ : P83 ((Nd : ℕ) : ℝ) theta293 + 2 ≤ Q83 ((Nd : ℕ) : ℝ) := by
    have h3P : P83 ((Nd : ℕ) : ℝ) theta293 + 2 ≤ 3 * P83 ((Nd : ℕ) : ℝ) theta293 := by
      linarith
    have hstep : 3 * P83 ((Nd : ℕ) : ℝ) theta293 ≤ Q83 ((Nd : ℕ) : ℝ) := by
      rw [P83, Q83, ← hμdef, ← Real.exp_log (show (0 : ℝ) < 3 by norm_num), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by rw [← hΛdef]; linarith [hkey])
    linarith
  have hc : ((s13BandP Nd : ℕ) : ℝ) < P83 ((Nd : ℕ) : ℝ) theta293 + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hf : Q83 ((Nd : ℕ) : ℝ) - 1 < ((s13BandQ Nd : ℕ) : ℝ) := Nat.sub_one_lt_floor _
  have hlt : ((s13BandP Nd : ℕ) : ℝ) < ((s13BandQ Nd : ℕ) : ℝ) := by linarith
  exact_mod_cast hlt

/-- The rounded band grade with the top pin anywhere above `Q₈₃/e`
(`M4RowSupply.m4_tail_grade_rounded`, whose top is `⌊Q₈₃⌋₊`, re-read at a general `Q`). -/
theorem w474Band_grade {X : ℝ} {Q : ℕ} (hL0 : 0 < Real.log X)
    (hLL0 : 0 < Real.log (Real.log X))
    (hP4 : 4 ≤ Real.log (P83 X theta293)) (hQ4 : 4 ≤ Real.log (Q83 X))
    (hQ : Q83 X / Real.exp 1 ≤ (Q : ℝ)) :
    Real.log ((⌈P83 X theta293⌉₊ : ℕ) : ℝ) / Real.log (Q : ℝ)
      ≤ 2 * (Real.log (Real.log X) * (Real.log X) ^ (-theta293)) := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  set a := Real.log (P83 X theta293) with ha
  set b := Real.log (Q83 X) with hb
  have hP0 : (0 : ℝ) < P83 X theta293 := by rw [P83]; exact Real.exp_pos _
  have hQ0 : (0 : ℝ) < Q83 X := by rw [Q83]; exact Real.exp_pos _
  have hP5 : (5 : ℝ) ≤ P83 X theta293 := by
    have h := Real.add_one_le_exp a
    rw [ha, Real.exp_log hP0] at h
    linarith
  have hcU : ((⌈P83 X theta293⌉₊ : ℕ) : ℝ) ≤ P83 X theta293 * Real.exp 1 := by
    have h1 : ((⌈P83 X theta293⌉₊ : ℕ) : ℝ) < P83 X theta293 + 1 :=
      Nat.ceil_lt_add_one hP0.le
    nlinarith only [he, hP0, he3, h1, hP5]
  have hnum : Real.log ((⌈P83 X theta293⌉₊ : ℕ) : ℝ) ≤ a + 1 := by
    have h2 : Real.log (P83 X theta293 * Real.exp 1) = a + 1 := by
      rw [Real.log_mul hP0.ne' (Real.exp_ne_zero 1), Real.log_exp]
    have hc1 : (1 : ℝ) ≤ ((⌈P83 X theta293⌉₊ : ℕ) : ℝ) :=
      le_trans (by linarith) (Nat.le_ceil (P83 X theta293))
    calc Real.log ((⌈P83 X theta293⌉₊ : ℕ) : ℝ)
        ≤ Real.log (P83 X theta293 * Real.exp 1) := Real.log_le_log (by linarith) hcU
      _ = a + 1 := h2
  have hden : b - 1 ≤ Real.log (Q : ℝ) := by
    have hq0 : (0 : ℝ) < Q83 X / Real.exp 1 := div_pos hQ0 (Real.exp_pos 1)
    have h3 : Real.log (Q83 X / Real.exp 1) ≤ Real.log (Q : ℝ) := Real.log_le_log hq0 hQ
    rwa [Real.log_div hQ0.ne' (Real.exp_ne_zero 1), Real.log_exp] at h3
  have hb0 : (0 : ℝ) < b := by linarith
  have hfl0 : (0 : ℝ) < Real.log (Q : ℝ) := by linarith
  rw [← m4_tail_grade_at_pins (θ := theta293) hL0 hLL0, ← ha, ← hb, div_le_iff₀ hfl0]
  have hab : (a + 1) * b ≤ 2 * a * (b - 1) := by nlinarith only [hP4, hQ4, he3, he]
  have hstep : a + 1 ≤ 2 * (a / b) * (b - 1) := by
    have hid : 2 * (a / b) * (b - 1) = 2 * a * (b - 1) / b := by field_simp
    rw [hid, le_div_iff₀ hb0]
    linarith
  have hpos : (0 : ℝ) ≤ 2 * (a / b) := by
    have : (0 : ℝ) ≤ a := by linarith
    exact mul_nonneg (by norm_num) (div_nonneg this hb0.le)
  calc Real.log ((⌈P83 X theta293⌉₊ : ℕ) : ℝ) ≤ a + 1 := hnum
    _ ≤ 2 * (a / b) * (b - 1) := hstep
    _ ≤ 2 * (a / b) * Real.log (Q : ℝ) := mul_le_mul_of_nonneg_left hden hpos

/-- `2 ^ k` behind a regular def of the towers' own height. Stated through it, the bridges
`w474M = w474Band_pow (2^115)` and `w474Xd = w474Band_pow (2^(2^150))` are `rfl` without the
kernel ever reducing a tower (a bare `w474M = 2 ^ 2 ^ 115` sends it into `Nat.pow`). -/
abbrev w474Band_pow (k : ℕ) : ℕ := w474_pow k

theorem w474Band_M_eq : w474M = w474Band_pow (2 ^ 115) := rfl

theorem w474Band_Xd_eq : w474Xd = w474Band_pow (2 ^ (2 ^ 150)) := rfl

/-- The block exponent comparison behind `𝒬K₂ ≤ X_d`, with both towers' exponents abstract:
`16·A·G·M ≤ 2^(52+3k)` at `M = 2^k` (`Adoor (2^k) = 2^36(k+1) ≤ 2^(36+k)`). -/
theorem w474Band_c14_gen (k n : ℕ) (hkn : 52 + 3 * k ≤ n) :
    calQK (Adoor (w474Band_pow k)) (3072 * w474Band_pow k) (w474Band_pow k) 2
      ≤ w474Band_pow (2 ^ n) := by
  unfold w474Band_pow w474_pow
  rw [s13_calQK_door_two]
  apply Nat.pow_le_pow_right (by norm_num)
  have hA : Adoor (2 ^ k) ≤ 2 ^ (36 + k) := by
    rw [Adoor, Nat.log_pow (by norm_num), pow_add]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  calc 16 * (Adoor (2 ^ k) * (3072 * 2 ^ k) * 2 ^ k)
      ≤ 16 * (2 ^ (36 + k) * (4096 * 2 ^ k) * 2 ^ k) :=
        Nat.mul_le_mul_left 16
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul hA (Nat.mul_le_mul_right _ (by norm_num))))
    _ = 2 ^ (52 + 3 * k) := by ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hkn

/-- The band product at a lower top `Q ≤ Q'`: the product falls, the ratio rises. -/
theorem w474Band_transfer {Nd P Q Q' : ℕ} (hQQ' : Q ≤ Q') (hQ1 : 1 < Q)
    (hP : 0 ≤ Real.log (P : ℝ))
    (h : ((Nat.sqrt Nd : ℝ) + 1) * ∏ p ∈ primeBand P Q', (1 + 3 / (p : ℝ))
      ≤ (Nd : ℝ) * (Real.log (P : ℝ) / Real.log (Q' : ℝ))) :
    ((Nat.sqrt Nd : ℝ) + 1) * ∏ p ∈ primeBand P Q, (1 + 3 / (p : ℝ))
      ≤ (Nd : ℝ) * (Real.log (P : ℝ) / Real.log (Q : ℝ)) := by
  have hsub : primeBand P Q ⊆ primeBand P Q' := by
    intro p hp
    simp only [primeBand, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 hQQ'⟩, hp.2⟩
  have hprod : ∏ p ∈ primeBand P Q, (1 + 3 / (p : ℝ))
      ≤ ∏ p ∈ primeBand P Q', (1 + 3 / (p : ℝ)) := by
    refine Finset.prod_le_prod_of_subset_of_one_le hsub (fun i _ => ?_) (fun i _ _ => ?_)
    · have : (0 : ℝ) ≤ 3 / (i : ℝ) := by positivity
      linarith
    · have : (0 : ℝ) ≤ 3 / (i : ℝ) := by positivity
      linarith
  have hsq : (0 : ℝ) ≤ (Nat.sqrt Nd : ℝ) + 1 := by positivity
  have hQR : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hlogQ0 : 0 < Real.log (Q : ℝ) := Real.log_pos hQR
  have hlogle : Real.log (Q : ℝ) ≤ Real.log (Q' : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hQQ')
  have hratio : Real.log (P : ℝ) / Real.log (Q' : ℝ) ≤ Real.log (P : ℝ) / Real.log (Q : ℝ) :=
    div_le_div_of_nonneg_left hP hlogQ0 hlogle
  have hXd : (0 : ℝ) ≤ (Nd : ℝ) := Nat.cast_nonneg _
  calc ((Nat.sqrt Nd : ℝ) + 1) * ∏ p ∈ primeBand P Q, (1 + 3 / (p : ℝ))
      ≤ ((Nat.sqrt Nd : ℝ) + 1) * ∏ p ∈ primeBand P Q', (1 + 3 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod hsq
    _ ≤ (Nd : ℝ) * (Real.log (P : ℝ) / Real.log (Q' : ℝ)) := h
    _ ≤ (Nd : ℝ) * (Real.log (P : ℝ) / Real.log (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio hXd

/-! ## The band conjuncts -/

theorem w474_c14 : (calQK (Adoor w474M) (3072 * w474M) w474M 2 ≤ w474Xd) := by
  rw [w474Band_M_eq, w474Band_Xd_eq]
  exact w474Band_c14_gen (2 ^ 115) (2 ^ 150) (by norm_num)

theorem w474_c15 : (3 ≤ wP) := by
  exact s13CapGrid_P_three (Nd := w474Xd) w474Band_mu w474Band_Lam

theorem w474_c16 : ((2 : ℝ) ≤ Real.log (wP : ℝ)) := by
  exact s13CapGrid_logP_two (Nd := w474Xd) w474Band_mu w474Band_Lam

theorem w474_c22 : (wP ≤ wQ) := by
  have h : s13BandP w474Xd < s13BandQ w474Xd := w474Band_P_lt_Q w474Band_mu w474Band_Lam
  exact (Nat.le_sub_one_of_lt h : s13BandP w474Xd ≤ s13BandQ w474Xd - 1)

theorem w474_c23 : (0 < wQ) := by
  exact lt_of_lt_of_le (by norm_num) (le_trans w474_c15 w474_c22)

theorem w474_c21 : ((wQ : ℝ) ≤ Q83 wX) := by
  have h1 : ((wQ : ℕ) : ℝ) ≤ ((s13BandQ w474Xd : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le (s13BandQ w474Xd) 1)
  exact le_trans h1 (s13CapGrid_Q_high w474Xd)

theorem w474_c18 : (Real.log (wQ : ℝ) ≤ Real.log wX / Real.log (Real.log wX)) := by
  exact log_le_of_le_Q83 (Nat.succ_le_of_lt w474_c23) w474_c21

theorem w474_c20 : (P83 wX theta293 ≤ (wP : ℝ)) := by
  exact s13CapGrid_P_low w474Xd

theorem w474_c25 : ((2 : ℝ) ≤ H83 wX theta293) := by
  exact s13CapGrid_H83_two (Nd := w474Xd) w474Band_mu w474Band_Lam

theorem w474_c63 : (100 * Real.log (wQ : ℝ) ≤ Real.log (w474Xd : ℝ)) := by
  have h := s13CapGrid_Q_hundred (Nd := w474Xd) w474Band_mu w474Band_Lam
  have hQ0 : (0 : ℝ) < (wQ : ℝ) := Nat.cast_pos.mpr w474_c23
  have h1 : ((wQ : ℕ) : ℝ) ≤ ((s13BandQ w474Xd : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le (s13BandQ w474Xd) 1)
  have h2 := Real.log_le_log hQ0 h1
  linarith

theorem w474_c64 : (((Nat.sqrt w474Xd : ℝ) + 1) * ∏ p ∈ primeBand wP wQ, (1 + 3 / (p : ℝ)) ≤ (w474Xd
    : ℝ) * (Real.log (wP : ℝ) / Real.log (wQ : ℝ))) := by
  have hQ3 : 3 ≤ wQ := le_trans w474_c15 w474_c22
  exact w474Band_transfer (Nd := w474Xd) (P := wP) (Q := wQ) (Q' := s13BandQ w474Xd)
    (Nat.sub_le (s13BandQ w474Xd) 1) (lt_of_lt_of_le (by norm_num) hQ3)
    (le_trans (by norm_num) w474_c16) (s13CapGrid_band_product w474Band_mu w474Band_Lam)

theorem w474_c66 : (Real.log (wP : ℝ) / Real.log (wQ : ℝ) ≤ 2 * (Real.log (Real.log wX) * (Real.log
    wX) ^ (-theta293))) := by
  have hμ : (2000 : ℝ) ≤ Real.log wX := w474Band_mu
  have hΛ : (10 : ℝ) ^ (21 : ℕ) ≤ Real.log (Real.log wX) := w474Band_Lam
  have hμ0 : (0 : ℝ) < Real.log wX := by linarith
  have hΛ0 : (0 : ℝ) < Real.log (Real.log wX) := by
    have : (0 : ℝ) < (10 : ℝ) ^ (21 : ℕ) := by positivity
    linarith
  have hP4 : 4 ≤ Real.log (P83 wX theta293) := by
    rw [P83, Real.log_exp, Real.rpow_def_of_pos hμ0]
    have hθ : theta293 ≤ 1 / 100 := frames_theta293_le
    have hone : (3 : ℝ) ≤ Real.log (Real.log wX) * (1 - theta293) := by nlinarith
    have := Real.add_one_le_exp (Real.log (Real.log wX) * (1 - theta293))
    linarith
  have hQ4 : 4 ≤ Real.log (Q83 wX) := by
    rw [Q83, Real.log_exp, le_div_iff₀ hΛ0]
    linarith [w474Band_four hμ]
  have hQ : Q83 wX / Real.exp 1 ≤ ((wQ : ℕ) : ℝ) := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hQ0 : (0 : ℝ) < Q83 wX := by rw [Q83]; exact Real.exp_pos _
    have hQ5 : (5 : ℝ) ≤ Q83 wX := by
      have h := Real.add_one_le_exp (Real.log (Q83 wX))
      rw [Real.exp_log hQ0] at h
      linarith
    have hfl : Q83 wX - 1 < ((s13BandQ w474Xd : ℕ) : ℝ) := Nat.sub_one_lt_floor _
    have h23 : 0 < s13BandQ w474Xd - 1 := w474_c23
    have hQ1 : 1 ≤ s13BandQ w474Xd := by omega
    have hcast : ((wQ : ℕ) : ℝ) = ((s13BandQ w474Xd : ℕ) : ℝ) - 1 := by
      have e : ((s13BandQ w474Xd - 1 : ℕ) : ℝ) = ((s13BandQ w474Xd : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hQ1, Nat.cast_one]
      exact e
    rw [hcast, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [he, hQ5, hfl]
  exact w474Band_grade (X := wX) (Q := wQ) hμ0 hΛ0 hP4 hQ4 hQ

end Salt.MR
