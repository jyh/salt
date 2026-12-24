/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorRowCarriedLW
import Salt.MR.MWindowExtend

/-!
# Witnesses for the twelve `T₀`-discharged registers of the `DoorRowCarried` family (O114)

Each `…T0…` register is its non-`T0` sibling with two conjuncts moved (`M4T0Discharge` §4): the
`T₀`-band integral becomes the gate list `DoorRowT0Gates Kbox X₀w q Ddis X Xw Dmask`, and the
envelope is read at the pinned pair `(cfbC₁ X (t0dC1 Cb), t0dM0 X)` (`t0dC1_L` in the `_L`
forms) in place of the slots `C₁'`, `M₀`, which are gone; the slots `Ddis`, `Xw` are new.

| register | point | conjuncts | the sibling witness's | new here |
|---|---|---|---|---|
| `DoorRowCarriedT0` | base | 98 | 95 | 93 (gates), 96 (row sum at `Ccc`), 98 |
| `DoorRowCarriedT0Pool`, `…T0Join` | base | 99 | 92 | 92 (gates), 94–99 (`π₀`) |
| `DoorRowCarriedT0_L` | linear | 98 | 95 | 93, 96, 98 |
| `DoorRowCarriedT0Pool_L`, `…T0Join_L` | linear | 99 | 92 | 92, 94–99 |
| the six `_gk` twins | as untwinned | 98/99 | at `K = 0` each IS its untwinned one | — |

The base point is `Salt/MR/DoorRowCarriedW/Point.lean`'s (`M = 2^(2^115)`), the linear point is
`DoorRowCarriedLW`'s (`M = 2^115`); every inner value is the sibling witness's, plus
`Ddis = ⌈log X⌉₊` and `Xw = √X`. The outer constants are the sibling's, plus `Kbox = 0`,
`X₀w = 1` and `Ccc = M·(log X)^(−1/500)/23040` (`wT0Ccc`, `wT0LCcc`), so the row sum's `Ccc`
term is half of its bound. The gate list is one lemma, `doorRowT0Gates_of_scale`, generic in
`X`; only `Dmask` differs between the points. `π₀` is the max of the left sides it bounds and `B`
is the envelope's own left side, so nothing here bounds the size of either.

`DoorRowCarriedT0` and its `_gk`, `_L`, `_L_gk` twins are empty at `Kbox ≥ 0` and `Ccc ≥ 10⁻⁸`
(`T0RegisterEmpty`, `T0RegisterTwinsEmpty`). The `Ccc` of both points is far below that: by hand,
`M·(log X)^(−1/500) < e^(−10^42)` at both (`Λ/500 ≥ 1.8·10^42`, `log M ≤ 2^115·log 2`).
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The row sums of the two points, at half their bound

The scale lemmas of the two points (`w474Door_*` of `DoorRowCarriedW/Door.lean`, `w474L_*` of
`DoorRowCarriedLW.lean`) and the masks `wDmask ≤ 2·2^116`, `wLDmask ≤ 400` are read from those
files. The towers stay irreducible here. -/

section Scale

attribute [local irreducible] w474M w474Xd w474_pow w474LM

/-- The base point's rows meet half the row-sum bound. -/
private lemma t0w_rows :
    5760 * a2RowsSum w474M w474Xd ≤ Real.log wX ^ (-(1 : ℝ) / 500) / 2 := by
  have hM1 := w474Door_M_pos
  have hXd1 : 1 ≤ w474Xd := le_trans (by norm_num) w474Door_Xd_ge
  rw [a2RowsSum_door_decomp hM1 hXd1, s15_a2Level1_exp hM1]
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
  have hT6 : 10 ^ 7 * Real.exp (-(10 : ℝ) ^ 44) ≤ Real.exp (-(2 * (10 : ℝ) ^ 42)) := by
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

/-- The linear point's rows meet half the row-sum bound. -/
private lemma t0w_L_rows :
    5760 * a2RowsSum_L w474LM w474Xd ≤ Real.log wX ^ (-(1 : ℝ) / 500) / 2 := by
  have hM1 := w474L_M_pos
  have hXd1 : 1 ≤ w474Xd := le_trans (by norm_num) w474Door_Xd_ge
  rw [a2RowsSum_door_decomp_L hM1 hXd1, s15_a2Level1_L_exp hM1]
  have hXw : ((w474Xd : ℕ) : ℝ) = wX := rfl
  rw [hXw]
  clear hXw hXd1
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
    exact_mod_cast s15_calP_L_one_le_two hM1
  have hinv1 : 1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)
      = Real.exp (-(((AdoorL w474LM : ℕ) : ℝ) * Real.log 2)) := by
    rw [← s11_log_calP_doorL_one, Real.exp_neg, Real.exp_log hP1, one_div]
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
  have hT6 : 10 ^ 7 * Real.exp (-(10 : ℝ) ^ 44) ≤ Real.exp (-(2 * (10 : ℝ) ^ 42)) := by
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

end Scale

/-! ## The gate list, generic in `X` -/

/-- **The gate list at `Kbox = 0`, `X₀w = 1`, `q = 1`** (`doorRowT0Gates_of_scale`), with
`Xw = √X` and `Ddis = ⌈log X⌉₊`: from `log X ≥ 8192`, `log log X ≥ 10^40`,
`log log log X ≤ 405` and a ceiling `10^36` on the mask. -/
theorem doorRowT0Gates_of_scale {X D : ℝ} (hX : 0 < X) (hL : 8192 ≤ Real.log X)
    (hΛ : (10 : ℝ) ^ 40 ≤ Real.log (Real.log X))
    (hl3 : Real.log (Real.log (Real.log X)) ≤ 405) (hD : D ≤ 10 ^ 36) :
    DoorRowT0Gates 0 1 1 ⌈Real.log X⌉₊ X (Real.sqrt X) D := by
  unfold DoorRowT0Gates
  have hL0 : 0 < Real.log X := by linarith
  have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hss : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX.le
  have hlogs : Real.log (Real.sqrt X) = Real.log X / 2 := Real.log_sqrt hX.le
  have hsexp : Real.exp (Real.log X / 2) = Real.sqrt X := by rw [← hlogs, Real.exp_log hs0]
  have hq := Real.quadratic_le_exp_of_nonneg (x := Real.log X / 2) (by linarith)
  rw [hsexp] at hq
  have hLL : 8192 * Real.log X ≤ Real.log X * Real.log X :=
    mul_le_mul_of_nonneg_right hL hL0.le
  have hs1 : Real.log X + 2 ≤ Real.sqrt X := by nlinarith
  have hDle : ((⌈Real.log X⌉₊ : ℕ) : ℝ) ≤ Real.log X + 1 :=
    le_of_lt (Nat.ceil_lt_add_one hL0.le)
  have hDge : Real.log X ≤ ((⌈Real.log X⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  refine ⟨by linarith, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Real.sqrt X ≤ Real.sqrt X ^ 2 := by
      nlinarith [mul_nonneg hs0.le (show (0 : ℝ) ≤ Real.sqrt X - 1 by linarith)]
    linarith
  · have h := Nat.ceil_pos.mpr hL0
    omega
  · have h1 : ((⌈Real.log X⌉₊ : ℕ) : ℝ) * (Real.sqrt X + 1)
        ≤ (Real.sqrt X - 1) * (Real.sqrt X + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : (Real.sqrt X - 1) * (Real.sqrt X + 1) = X - 1 := by linear_combination hss
    linarith
  · have h4 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
    have h5 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [h4, h5]
    linarith
  · have hT := Tstar_two_mul_le_quarter ((Real.exp_le_exp.mpr hL).trans_eq (Real.exp_log hX))
    have hseam : seamT0 X ≤ Real.log X := by
      unfold seamT0
      calc Real.log X ^ (1 / 45 : ℝ) ≤ Real.log X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Real.log X := Real.rpow_one _
    have hLX : Real.log X ≤ X - 1 := Real.log_le_sub_one_of_pos hX
    linarith
  · calc ((⌈Real.log X⌉₊ : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Real.log X ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hL0 hDge (by norm_num)
      _ ≤ Real.log X ^ (-(1009 : ℝ) / 90000) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

/-- The row sum with `Ccc = M·R/23040` (`rowSum_ccc_half`): its `Ccc` term is `R/2`, so the sum
meets `R` once the rows alone meet `R/2`. -/
theorem rowSum_ccc_half {a M R : ℝ} (hM : 0 < M) (ha : 5760 * a ≤ R / 2) :
    5760 * (a + M * R / 23040 * (2 / M)) ≤ R := by
  have h : M * R / 23040 * (2 / M) = R / 11520 := by
    field_simp
    ring
  rw [h]
  linarith

/-! ## The new inner and outer values -/

/-- `Xw` of every witness below: `√X`. -/
def wT0Xw : ℝ := Real.sqrt wX

/-- `Ddis` of every witness below: `⌈log X⌉₊`. -/
def wT0Ddis : ℕ := ⌈Real.log wX⌉₊

/-- `Ccc` at the base point: `M·(log X)^(−1/500)/23040`. -/
def wT0Ccc : ℝ := (w474M : ℝ) * Real.log wX ^ (-(1 : ℝ) / 500) / 23040

/-- `Ccc` at the linear point: `M·(log X)^(−1/500)/23040`. -/
def wT0LCcc : ℝ := (w474LM : ℝ) * Real.log wX ^ (-(1 : ℝ) / 500) / 23040

/-- `Ccc` at the base point is positive, so it lies inside the `0 < Ccc` that the consumers of
`DoorRowCarriedT0` export. -/
theorem wT0Ccc_pos : 0 < wT0Ccc := by
  have hM : 0 < w474M := by unfold w474M; exact pow_pos (by norm_num) _
  unfold wT0Ccc
  exact div_pos (mul_pos (Nat.cast_pos.mpr hM) (Real.rpow_pos_of_pos w474Door_L_pos _))
    (by norm_num)

/-- `Ccc` at the linear point is positive. -/
theorem wT0LCcc_pos : 0 < wT0LCcc := by
  have hM : 0 < w474LM := by unfold w474LM; exact pow_pos (by norm_num) _
  unfold wT0LCcc
  exact div_pos (mul_pos (Nat.cast_pos.mpr hM) (Real.rpow_pos_of_pos w474Door_L_pos _))
    (by norm_num)

private lemma t0w_gates_at {D : ℝ} (hD : D ≤ 10 ^ 36) :
    DoorRowT0Gates 0 1 1 wT0Ddis wX wT0Xw D := by
  have hlo := w474_Λ_lo
  have hLge := w474Door_L_ge
  exact doorRowT0Gates_of_scale (by linarith [w474Door_wX_ge]) (by linarith) (by linarith)
    w474Door_logΛ hD

/-! ## The new conjuncts at the base point -/

/-- The gate list at the base point (`wDmask ≤ 2·2^116`). -/
theorem wT0_c93 : DoorRowT0Gates 0 1 1 wT0Ddis wX wT0Xw wDmask :=
  t0w_gates_at (le_trans w474Door_Dmask_le (by norm_num))

theorem wT0_c96 : (5760 * (a2RowsSum w474M w474Xd + wT0Ccc * (2 / (w474M : ℝ)))
    ≤ (Real.log wX) ^ (-(1 : ℝ) / 500)) := by
  unfold wT0Ccc
  exact rowSum_ccc_half (Nat.cast_pos.mpr w474Door_M_pos) t0w_rows

/-- The grade of the `DoorRowCarriedT0` witness: the envelope's own left side. -/
def wT0B : ℝ := 8448 * (cfbC₁ wX (t0dC1 wCb)) ^ 2 * Real.exp (-(1 / Real.exp 1) * t0dM0 wX)
    + 1787702400 * a2Level1 w474M + 188133 * (Real.log wX) ^ (-(1 : ℝ) / 500)
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wT0_c98 : (8448 * (cfbC₁ wX (t0dC1 wCb)) ^ 2 * Real.exp (-(1 / Real.exp 1) * t0dM0 wX)
    + 1787702400 * a2Level1 w474M + 188133 * (Real.log wX) ^ (-(1 : ℝ) / 500)
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh ≤ wT0B) :=
  le_of_eq rfl

/-- `π₀` of the `DoorRowCarriedT0Pool` witness: the max of the four left sides the register bounds
by it. -/
def wT0Poolπ : ℝ :=
  max (max (max (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)))
    (5760 * (a2RowsSum w474M w474Xd + wT0Ccc * (2 / (w474M : ℝ)))))
    ((Real.log wX) ^ (-theta293 + wε))) (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500))

/-- The grade of the `DoorRowCarriedT0Pool` witness: the envelope's own left side. -/
def wT0PoolB : ℝ := 8448 * (cfbC₁ wX (t0dC1 wCb)) ^ 2 * Real.exp (-(1 / Real.exp 1) * t0dM0 wX)
    + 1787702400 * a2Level1 w474M + 188133 * wT0Poolπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wT0Pool_c95 : (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)) ≤ wT0Poolπ) := by
  unfold wT0Poolπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem wT0Pool_c94 : ((0 : ℝ) ≤ wT0Poolπ) := by
  have h0 : 374784 * (0 : ℝ) * Real.exp 3
      * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)) = 0 := by
    rw [mul_zero, zero_mul, zero_mul]
  exact (le_of_eq h0.symm).trans wT0Pool_c95

theorem wT0Pool_c96 : (5760 * (a2RowsSum w474M w474Xd + wT0Ccc * (2 / (w474M : ℝ)))
    ≤ wT0Poolπ) := by
  unfold wT0Poolπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))

theorem wT0Pool_c97 : ((Real.log wX) ^ (-theta293 + wε) ≤ wT0Poolπ) := by
  unfold wT0Poolπ
  exact le_max_of_le_left (le_max_right _ _)

theorem wT0Pool_c98 : (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500) ≤ wT0Poolπ) := by
  unfold wT0Poolπ
  exact le_max_right _ _

theorem wT0Pool_c99 : (8448 * (cfbC₁ wX (t0dC1 wCb)) ^ 2
    * Real.exp (-(1 / Real.exp 1) * t0dM0 wX) + 1787702400 * a2Level1 w474M + 188133 * wT0Poolπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh ≤ wT0PoolB) :=
  le_of_eq rfl

/-- `π₀` of the `DoorRowCarriedT0Join` witness: the max of the four left sides the register bounds
by it. -/
def wT0Joinπ : ℝ :=
  max (max (max (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)))
    (5760 * (a2RowsSum' w474M w474Xd + wT0Ccc * (2 / (w474M : ℝ)))))
    ((Real.log wX) ^ (-theta293 + wε))) (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500))

/-- The grade of the `DoorRowCarriedT0Join` witness: the envelope's own left side. -/
def wT0JoinB : ℝ := 8448 * (cfbC₁ wX (t0dC1 wCb)) ^ 2 * Real.exp (-(1 / Real.exp 1) * t0dM0 wX)
    + 1787702400 * a2Level1 w474M + 188133 * wT0Joinπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wT0Join_c95 : (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)) ≤ wT0Joinπ) := by
  unfold wT0Joinπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem wT0Join_c94 : ((0 : ℝ) ≤ wT0Joinπ) := by
  have h0 : 374784 * (0 : ℝ) * Real.exp 3
      * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ) : ℝ)) = 0 := by
    rw [mul_zero, zero_mul, zero_mul]
  exact (le_of_eq h0.symm).trans wT0Join_c95

theorem wT0Join_c96 : (5760 * (a2RowsSum' w474M w474Xd + wT0Ccc * (2 / (w474M : ℝ)))
    ≤ wT0Joinπ) := by
  unfold wT0Joinπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))

theorem wT0Join_c97 : ((Real.log wX) ^ (-theta293 + wε) ≤ wT0Joinπ) := by
  unfold wT0Joinπ
  exact le_max_of_le_left (le_max_right _ _)

theorem wT0Join_c98 : (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500) ≤ wT0Joinπ) := by
  unfold wT0Joinπ
  exact le_max_right _ _

theorem wT0Join_c99 : (8448 * (cfbC₁ wX (t0dC1 wCb)) ^ 2
    * Real.exp (-(1 / Real.exp 1) * t0dM0 wX) + 1787702400 * a2Level1 w474M + 188133 * wT0Joinπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh ≤ wT0JoinB) :=
  le_of_eq rfl

/-! ## The new conjuncts at the linear point -/

/-- The gate list at the linear point (`wLDmask ≤ 400`). -/
theorem wT0L_c93 : DoorRowT0Gates 0 1 1 wT0Ddis wX wT0Xw wLDmask :=
  t0w_gates_at (le_trans w474L_Dmask_le (by norm_num))

theorem wT0L_c96 : (5760 * (a2RowsSum_L w474LM w474Xd + wT0LCcc * (2 / (w474LM : ℝ)))
    ≤ (Real.log wX) ^ (-(1 : ℝ) / 500)) := by
  unfold wT0LCcc
  exact rowSum_ccc_half (Nat.cast_pos.mpr w474L_M_pos) t0w_L_rows

/-- The grade of the `DoorRowCarriedT0_L` witness: the envelope's own left side. -/
def wT0LB : ℝ := 8448 * (cfbC₁ wX (t0dC1_L wCb)) ^ 2 * Real.exp (-(1 / Real.exp 1) * t0dM0 wX)
    + 1787702400 * a2Level1_L w474LM + 188133 * (Real.log wX) ^ (-(1 : ℝ) / 500)
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wT0L_c98 : (8448 * (cfbC₁ wX (t0dC1_L wCb)) ^ 2 * Real.exp (-(1 / Real.exp 1) * t0dM0 wX)
    + 1787702400 * a2Level1_L w474LM + 188133 * (Real.log wX) ^ (-(1 : ℝ) / 500)
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh ≤ wT0LB) :=
  le_of_eq rfl

/-- `π₀` of the `DoorRowCarriedT0Pool_L` witness: the max of the four left sides the register bounds
by it. -/
def wT0PoolLπ : ℝ :=
  max (max (max (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)))
    (5760 * (a2RowsSum_L w474LM w474Xd + wT0LCcc * (2 / (w474LM : ℝ)))))
    ((Real.log wX) ^ (-theta293 + wε))) (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500))

/-- The grade of the `DoorRowCarriedT0Pool_L` witness: the envelope's own left side. -/
def wT0PoolLB : ℝ := 8448 * (cfbC₁ wX (t0dC1_L wCb)) ^ 2 * Real.exp (-(1 / Real.exp 1) * t0dM0 wX)
    + 1787702400 * a2Level1_L w474LM + 188133 * wT0PoolLπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wT0PoolL_c95 : (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)) ≤ wT0PoolLπ) := by
  unfold wT0PoolLπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem wT0PoolL_c94 : ((0 : ℝ) ≤ wT0PoolLπ) := by
  have h0 : 374784 * (0 : ℝ) * Real.exp 3
      * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)) = 0 := by
    rw [mul_zero, zero_mul, zero_mul]
  exact (le_of_eq h0.symm).trans wT0PoolL_c95

theorem wT0PoolL_c96 : (5760 * (a2RowsSum_L w474LM w474Xd + wT0LCcc * (2 / (w474LM : ℝ)))
    ≤ wT0PoolLπ) := by
  unfold wT0PoolLπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))

theorem wT0PoolL_c97 : ((Real.log wX) ^ (-theta293 + wε) ≤ wT0PoolLπ) := by
  unfold wT0PoolLπ
  exact le_max_of_le_left (le_max_right _ _)

theorem wT0PoolL_c98 : (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500) ≤ wT0PoolLπ) := by
  unfold wT0PoolLπ
  exact le_max_right _ _

theorem wT0PoolL_c99 : (8448 * (cfbC₁ wX (t0dC1_L wCb)) ^ 2
    * Real.exp (-(1 / Real.exp 1) * t0dM0 wX) + 1787702400 * a2Level1_L w474LM + 188133 * wT0PoolLπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh ≤ wT0PoolLB) :=
  le_of_eq rfl

/-- `π₀` of the `DoorRowCarriedT0Join_L` witness: the max of the four left sides the register bounds
by it. -/
def wT0JoinLπ : ℝ :=
  max (max (max (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)))
    (5760 * (a2RowsSum'_L w474LM w474Xd + wT0LCcc * (2 / (w474LM : ℝ)))))
    ((Real.log wX) ^ (-theta293 + wε))) (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500))

/-- The grade of the `DoorRowCarriedT0Join_L` witness: the envelope's own left side. -/
def wT0JoinLB : ℝ := 8448 * (cfbC₁ wX (t0dC1_L wCb)) ^ 2 * Real.exp (-(1 / Real.exp 1) * t0dM0 wX)
    + 1787702400 * a2Level1_L w474LM + 188133 * wT0JoinLπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wT0JoinL_c95 : (374784 * (0 : ℝ) * Real.exp 3
    * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)) ≤ wT0JoinLπ) := by
  unfold wT0JoinLπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem wT0JoinL_c94 : ((0 : ℝ) ≤ wT0JoinLπ) := by
  have h0 : 374784 * (0 : ℝ) * Real.exp 3
      * (1 / ((calP (AdoorL w474LM) (3072 * w474LM) 1 : ℕ) : ℝ)) = 0 := by
    rw [mul_zero, zero_mul, zero_mul]
  exact (le_of_eq h0.symm).trans wT0JoinL_c95

theorem wT0JoinL_c96 : (5760 * (a2RowsSum'_L w474LM w474Xd + wT0LCcc * (2 / (w474LM : ℝ)))
    ≤ wT0JoinLπ) := by
  unfold wT0JoinLπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))

theorem wT0JoinL_c97 : ((Real.log wX) ^ (-theta293 + wε) ≤ wT0JoinLπ) := by
  unfold wT0JoinLπ
  exact le_max_of_le_left (le_max_right _ _)

theorem wT0JoinL_c98 : (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500) ≤ wT0JoinLπ) := by
  unfold wT0JoinLπ
  exact le_max_right _ _

theorem wT0JoinL_c99 : (8448 * (cfbC₁ wX (t0dC1_L wCb)) ^ 2
    * Real.exp (-(1 / Real.exp 1) * t0dM0 wX) + 1787702400 * a2Level1_L w474LM + 188133 * wT0JoinLπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh ≤ wT0JoinLB) :=
  le_of_eq rfl

/-! ## The six registers at their points -/

/-- **`DoorRowCarriedT0` holds** at the base point, with `B = wT0B`. -/
theorem doorRowCarriedT0_witness :
    DoorRowCarriedT0 0 1 0 wcq 0 0 0 wT0Ccc 0 0 0 0 w474χ w474M w474Xd 0 wT0B :=
  ⟨wP, wQ, wT0Ddis, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wVJ, wL, wCb, wkmin, wYmax, wε, wT0Xw, wcq,
      wcg, wcW, wSW, wRbar0, wDmask,
   w474_c01, w474_c02, w474_c03, w474_c04, w474_c05, w474_c06, w474_c07, w474_c08, w474_c09,
      w474_c10, w474_c11, w474_c12, w474_c13, w474_c14, w474_c15, w474_c16, w474_c17, w474_c18,
      w474_c19, w474_c20, w474_c21, w474_c22, w474_c23, w474_c24, w474_c25, w474_c26, w474_c27,
      w474_c28, w474_c29, w474_c30, w474_c31, w474_c32, w474_c33, w474_c34, w474_c35, w474_c36,
      w474_c37, w474_c38, w474_c39, w474_c40, w474_c41, w474_c42, w474_c43, w474_c44, w474_c45,
      w474_c46, w474_c47, w474_c48, w474_c49, w474_c50, w474_c51, w474_c52, w474_c53, w474_c54,
      w474_c55, w474_c56, w474_c57, w474_c58, w474_c59, w474_c60, w474_c61, w474_c62, w474_c63,
      w474_c64, w474_c65, w474_c66, w474_c67, w474_c68, w474_c69, w474_c70, w474_c71, w474_c72,
      w474_c73, w474_c74, w474_c75, w474_c76, w474_c77, w474_c78, w474_c79, w474_c80, w474_c81,
      w474_c82, w474_c83, w474_c84, w474_c85, w474_c86, w474_c87, w474_c88, w474_c89, w474_c90,
      w474_c91, w474_c92, wT0_c93, w474_c94, w474_c95, wT0_c96, w474_c97, wT0_c98⟩

/-- **`DoorRowCarriedT0Pool` holds** at the base point, with `π₀ = wT0Poolπ`, `B = wT0PoolB`. -/
theorem doorRowCarriedT0Pool_witness :
    DoorRowCarriedT0Pool 0 1 0 wcq 0 0 0 wT0Ccc 0 0 0 0 w474χ w474M w474Xd 0 wT0PoolB :=
  ⟨wP, wQ, wT0Ddis, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wVJ, wL, wCb, wkmin, wYmax, wε, wT0Xw, wcq,
      wcg, wcW, wSW, wRbar0, wDmask, wT0Poolπ,
   w474_c01, w474_c02, w474_c03, w474_c04, w474_c05, w474_c06, w474_c07, w474_c08, w474_c09,
      w474_c10, w474_c11, w474_c12, w474_c13, w474_c14, w474_c15, w474_c16, w474_c17, w474_c18,
      w474_c19, w474_c20, w474_c21, w474_c22, w474_c23, w474_c24, w474_c25, w474_c26, w474_c27,
      w474_c28, w474_c29, w474_c30, w474_c31, w474_c32, w474_c33, w474_c34, w474_c35, w474_c36,
      w474_c37, w474_c38, w474_c39, w474_c40, w474_c41, w474_c42, w474_c43, w474_c44, w474_c45,
      w474_c46, w474_c47, w474_c48, w474_c49, w474_c50, w474_c51, w474_c52, w474_c53, w474_c54,
      w474_c55, w474_c56, w474_c57, w474_c58, w474_c59, w474_c60, w474_c62, w474_c63, w474_c64,
      w474_c65, w474_c66, w474_c67, w474_c68, w474_c69, w474_c70, w474_c71, w474_c72, w474_c73,
      w474_c74, w474_c75, w474_c76, w474_c77, w474_c78, w474_c79, w474_c80, w474_c81, w474_c82,
      w474_c83, w474_c84, w474_c85, w474_c86, w474_c87, w474_c88, w474_c89, w474_c90, w474_c91,
      w474_c92, wT0_c93, w474_c94, wT0Pool_c94, wT0Pool_c95, wT0Pool_c96, wT0Pool_c97, wT0Pool_c98,
      wT0Pool_c99⟩

/-- **`DoorRowCarriedT0Join` holds** at the base point, with `π₀ = wT0Joinπ`, `B = wT0JoinB`. -/
theorem doorRowCarriedT0Join_witness :
    DoorRowCarriedT0Join 0 1 0 wcq 0 0 0 wT0Ccc 0 0 0 0 w474χ w474M w474Xd 0 wT0JoinB :=
  ⟨wP, wQ, wT0Ddis, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wVJ, wL, wCb, wkmin, wYmax, wε, wT0Xw, wcq,
      wcg, wcW, wSW, wRbar0, wDmask, wT0Joinπ,
   w474_c01, w474_c02, w474_c03, w474_c04, w474_c05, w474_c06, w474_c07, w474_c08, w474_c09,
      w474_c10, w474_c11, w474_c12, w474_c13, w474_c14, w474_c15, w474_c16, w474_c17, w474_c18,
      w474_c19, w474_c20, w474_c21, w474_c22, w474_c23, w474_c24, w474_c25, w474_c26, w474_c27,
      w474_c28, w474_c29, w474_c30, w474_c31, w474_c32, w474_c33, w474_c34, w474_c35, w474_c36,
      w474_c37, w474_c38, w474_c39, w474_c40, w474_c41, w474_c42, w474_c43, w474_c44, w474_c45,
      w474_c46, w474_c47, w474_c48, w474_c49, w474_c50, w474_c51, w474_c52, w474_c53, w474_c54,
      w474_c55, w474_c56, w474_c57, w474_c58, w474_c59, w474_c60, w474_c62, w474_c63, w474_c64,
      w474_c65, w474_c66, w474_c67, w474_c68, w474_c69, w474_c70, w474_c71, w474_c72, w474_c73,
      w474_c74, w474_c75, w474_c76, w474_c77, w474_c78, w474_c79, w474_c80, w474_c81, w474_c82,
      w474_c83, w474_c84, w474_c85, w474_c86, w474_c87, w474_c88, w474_c89, w474_c90, w474_c91,
      w474_c92, wT0_c93, w474_c94, wT0Join_c94, wT0Join_c95, wT0Join_c96, wT0Join_c97, wT0Join_c98,
      wT0Join_c99⟩

/-- **`DoorRowCarriedT0_L` holds** at the linear point, with `B = wT0LB`. -/
theorem doorRowCarriedT0_L_witness :
    DoorRowCarriedT0_L 0 1 0 wcq 0 0 0 wT0LCcc 0 0 0 0 w474χ w474LM w474Xd 0 wT0LB :=
  ⟨wP, wQ, wT0Ddis, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wLVJ, wL, wCb, wkmin, wYmax, wε, wT0Xw, wcq,
      wcg, wcW, wSW, wRbar0, wLDmask,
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
      w474_c91, w474L_c92, wT0L_c93, w474_c94, w474L_c95, wT0L_c96, w474_c97, wT0L_c98⟩

/-- **`DoorRowCarriedT0Pool_L` holds** at the linear point, with `π₀ = wT0PoolLπ`,
`B = wT0PoolLB`. -/
theorem doorRowCarriedT0Pool_L_witness :
    DoorRowCarriedT0Pool_L 0 1 0 wcq 0 0 0 wT0LCcc 0 0 0 0 w474χ w474LM w474Xd 0 wT0PoolLB :=
  ⟨wP, wQ, wT0Ddis, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wLVJ, wL, wCb, wkmin, wYmax, wε, wT0Xw, wcq,
      wcg, wcW, wSW, wRbar0, wLDmask, wT0PoolLπ,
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
      w474L_c92, wT0L_c93, w474_c94, wT0PoolL_c94, wT0PoolL_c95, wT0PoolL_c96, wT0PoolL_c97,
      wT0PoolL_c98, wT0PoolL_c99⟩

/-- **`DoorRowCarriedT0Join_L` holds** at the linear point, with `π₀ = wT0JoinLπ`,
`B = wT0JoinLB`. -/
theorem doorRowCarriedT0Join_L_witness :
    DoorRowCarriedT0Join_L 0 1 0 wcq 0 0 0 wT0LCcc 0 0 0 0 w474χ w474LM w474Xd 0 wT0JoinLB :=
  ⟨wP, wQ, wT0Ddis, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wLVJ, wL, wCb, wkmin, wYmax, wε, wT0Xw, wcq,
      wcg, wcW, wSW, wRbar0, wLDmask, wT0JoinLπ,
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
      w474L_c92, wT0L_c93, w474_c94, wT0JoinL_c94, wT0JoinL_c95, wT0JoinL_c96, wT0JoinL_c97,
      wT0JoinL_c98, wT0JoinL_c99⟩

/-! ## The six `_gk` twins at `K = 0` -/

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedT0`, at every argument. -/
theorem doorRowCarriedT0_gk_zero_iff (Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedT0_gk 0 Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedT0 Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedT0_gk DoorRowCarriedT0
  rw [doorChiCoeff_gk_zero, s13GK_zero]

/-- **`DoorRowCarriedT0_gk` holds** at `K = 0`, at the point of
`doorRowCarriedT0_witness`. -/
theorem doorRowCarriedT0_gk_witness :
    DoorRowCarriedT0_gk 0 0 1 0 wcq 0 0 0 wT0Ccc 0 0 0 0 w474χ w474M w474Xd 0 wT0B :=
  (doorRowCarriedT0_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    doorRowCarriedT0_witness

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedT0Pool`, at every argument. -/
theorem doorRowCarriedT0Pool_gk_zero_iff (Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedT0Pool_gk 0 Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedT0Pool Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedT0Pool_gk DoorRowCarriedT0Pool
  rw [doorChiCoeff_gk_zero, s13GK_zero, a2RowsSum_gk_zero]

/-- **`DoorRowCarriedT0Pool_gk` holds** at `K = 0`, at the point of
`doorRowCarriedT0Pool_witness`. -/
theorem doorRowCarriedT0Pool_gk_witness :
    DoorRowCarriedT0Pool_gk 0 0 1 0 wcq 0 0 0 wT0Ccc 0 0 0 0 w474χ w474M w474Xd 0 wT0PoolB :=
  (doorRowCarriedT0Pool_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    doorRowCarriedT0Pool_witness

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedT0Join`, at every argument. -/
theorem doorRowCarriedT0Join_gk_zero_iff (Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedT0Join_gk 0 Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedT0Join Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedT0Join_gk DoorRowCarriedT0Join
  rw [doorChiCoeff_gk_zero, s13GK_zero, a2RowsSum'_gk_zero]

/-- **`DoorRowCarriedT0Join_gk` holds** at `K = 0`, at the point of
`doorRowCarriedT0Join_witness`. -/
theorem doorRowCarriedT0Join_gk_witness :
    DoorRowCarriedT0Join_gk 0 0 1 0 wcq 0 0 0 wT0Ccc 0 0 0 0 w474χ w474M w474Xd 0 wT0JoinB :=
  (doorRowCarriedT0Join_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    doorRowCarriedT0Join_witness

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedT0_L`, at every argument. -/
theorem doorRowCarriedT0_L_gk_zero_iff (Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedT0_L_gk 0 Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedT0_L Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedT0_L_gk DoorRowCarriedT0_L
  rw [doorChiCoeff_L_gk_zero, s13GK_zero]

/-- **`DoorRowCarriedT0_L_gk` holds** at `K = 0`, at the point of
`doorRowCarriedT0_L_witness`. -/
theorem doorRowCarriedT0_L_gk_witness :
    DoorRowCarriedT0_L_gk 0 0 1 0 wcq 0 0 0 wT0LCcc 0 0 0 0 w474χ w474LM w474Xd 0 wT0LB :=
  (doorRowCarriedT0_L_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    doorRowCarriedT0_L_witness

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedT0Pool_L`, at every argument. -/
theorem doorRowCarriedT0Pool_L_gk_zero_iff (Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedT0Pool_L_gk 0 Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedT0Pool_L Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedT0Pool_L_gk DoorRowCarriedT0Pool_L
  rw [doorChiCoeff_L_gk_zero, s13GK_zero, a2RowsSum_L_gk_zero]

/-- **`DoorRowCarriedT0Pool_L_gk` holds** at `K = 0`, at the point of
`doorRowCarriedT0Pool_L_witness`. -/
theorem doorRowCarriedT0Pool_L_gk_witness :
    DoorRowCarriedT0Pool_L_gk 0 0 1 0 wcq 0 0 0 wT0LCcc 0 0 0 0 w474χ w474LM w474Xd 0 wT0PoolLB :=
  (doorRowCarriedT0Pool_L_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    doorRowCarriedT0Pool_L_witness

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedT0Join_L`, at every argument. -/
theorem doorRowCarriedT0Join_L_gk_zero_iff (Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedT0Join_L_gk 0 Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedT0Join_L Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedT0Join_L_gk DoorRowCarriedT0Join_L
  rw [doorChiCoeff_L_gk_zero, s13GK_zero, a2RowsSum'_L_gk_zero]

/-- **`DoorRowCarriedT0Join_L_gk` holds** at `K = 0`, at the point of
`doorRowCarriedT0Join_L_witness`. -/
theorem doorRowCarriedT0Join_L_gk_witness :
    DoorRowCarriedT0Join_L_gk 0 0 1 0 wcq 0 0 0 wT0LCcc 0 0 0 0 w474χ w474LM w474Xd 0 wT0JoinLB :=
  (doorRowCarriedT0Join_L_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    doorRowCarriedT0Join_L_witness

end Salt.MR

#audit_axioms Salt.MR.doorRowT0Gates_of_scale Salt.MR.rowSum_ccc_half
#audit_axioms Salt.MR.wT0Ccc_pos Salt.MR.wT0LCcc_pos
#audit_axioms Salt.MR.wT0_c93 Salt.MR.wT0_c96 Salt.MR.wT0L_c93 Salt.MR.wT0L_c96
#audit_axioms Salt.MR.doorRowCarriedT0_witness Salt.MR.doorRowCarriedT0Pool_witness
#audit_axioms Salt.MR.doorRowCarriedT0Join_witness Salt.MR.doorRowCarriedT0_L_witness
#audit_axioms Salt.MR.doorRowCarriedT0Pool_L_witness Salt.MR.doorRowCarriedT0Join_L_witness
#audit_axioms Salt.MR.doorRowCarriedT0_gk_zero_iff Salt.MR.doorRowCarriedT0Pool_gk_zero_iff
#audit_axioms Salt.MR.doorRowCarriedT0Join_gk_zero_iff Salt.MR.doorRowCarriedT0_L_gk_zero_iff
#audit_axioms Salt.MR.doorRowCarriedT0Pool_L_gk_zero_iff Salt.MR.doorRowCarriedT0Join_L_gk_zero_iff
#audit_axioms Salt.MR.doorRowCarriedT0_gk_witness Salt.MR.doorRowCarriedT0Pool_gk_witness
#audit_axioms Salt.MR.doorRowCarriedT0Join_gk_witness Salt.MR.doorRowCarriedT0_L_gk_witness
#audit_axioms Salt.MR.doorRowCarriedT0Pool_L_gk_witness Salt.MR.doorRowCarriedT0Join_L_gk_witness
