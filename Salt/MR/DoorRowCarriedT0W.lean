/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorRowCarriedLW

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

salt #957's lemma (on main) shows `DoorRowCarriedT0` empty at `Kbox ≥ 0` and `Ccc ≥ 10⁻⁸`. The
`Ccc` of both points here is far below that line: by hand arithmetic
`M·(log X)^(−1/500) < e^(−10^42)` at both (`Λ/500 ≥ 1.8·10^42`, `log M ≤ 2^115·log 2`).
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The scale of the two points

Copies, under new names, of private scale lemmas of `DoorRowCarriedW/Door.lean` and
`DoorRowCarriedLW.lean`. The towers are read only through `w474_pow` at an abstract exponent. -/

section Scale

private lemma t0w_M_eq : w474M = w474_pow (2 ^ 115) := rfl

private lemma t0w_log2 (k : ℕ) : Nat.log 2 (w474_pow k) = k :=
  Nat.log_pow (by norm_num) k

private lemma t0w_pow_ge (k : ℕ) (hk : 1 ≤ k) : 4 ≤ w474_pow (2 ^ k) := by
  rw [show w474_pow (2 ^ k) = 2 ^ (2 ^ k) from rfl]
  have h1 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) h1

private lemma t0w_Xd_ge : 4 ≤ w474Xd := by
  rw [w474_Xd_eq]
  exact t0w_pow_ge (2 ^ 150) (by norm_num)

private lemma t0w_L_M_pos : 1 ≤ w474LM := by unfold w474LM; norm_num

private lemma t0w_L_A_eq : AdoorL w474LM = 2 ^ 151 := by unfold AdoorL w474LM; norm_num

private lemma t0w_L_A_one : 1 ≤ AdoorL w474LM := by rw [t0w_L_A_eq]; norm_num

private lemma t0w_L_G_one : 1 ≤ 3072 * w474LM := by unfold w474LM; norm_num

private lemma t0w_L_A_real : ((AdoorL w474LM : ℕ) : ℝ) = 2 ^ 151 := by
  rw [t0w_L_A_eq]; norm_num

private lemma t0w_L_logM : Real.log (w474LM : ℝ) = 115 * Real.log 2 := by
  unfold w474LM
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  norm_num

attribute [local irreducible] w474M w474Xd w474_pow w474LM

private lemma t0w_M_pos : 1 ≤ w474M := by
  rw [t0w_M_eq]; exact w474_pow_pos _

private lemma t0w_log2M : Nat.log 2 w474M = 2 ^ 115 := by
  rw [t0w_M_eq, t0w_log2]

private lemma t0w_Adoor : Adoor w474M = 2 ^ 36 * (2 ^ 115 + 1) := by
  rw [Adoor, t0w_log2M]

private lemma t0w_A_le : Adoor w474M ≤ 2 ^ 152 := by
  rw [t0w_Adoor]; norm_num

private lemma t0w_A_one : 1 ≤ Adoor w474M := le_trans (by norm_num) (Adoor_ge w474M)

private lemma t0w_G_one : 1 ≤ 3072 * w474M := by
  have := t0w_M_pos; omega

private lemma t0w_Adoor_real :
    ((Adoor w474M : ℕ) : ℝ) = 2 ^ 36 * (2 ^ 115 + 1) := by
  norm_num [t0w_Adoor]

private lemma t0w_logM : Real.log (w474M : ℝ) = (2 : ℝ) ^ 115 * Real.log 2 := by
  rw [t0w_M_eq, w474_log_pow]; norm_num

private lemma t0w_wX_ge : (4 : ℝ) ≤ wX := by
  change (4 : ℝ) ≤ ((w474Xd : ℕ) : ℝ)
  exact_mod_cast t0w_Xd_ge

private lemma t0w_L_pos : 0 < Real.log wX :=
  Real.log_pos (by linarith [t0w_wX_ge])

private lemma t0w_L_ge : Real.log (Real.log wX) + 1 ≤ Real.log wX := by
  have h := Real.add_one_le_exp (Real.log (Real.log wX))
  rwa [Real.exp_log t0w_L_pos] at h

private lemma t0w_logΛ : Real.log (Real.log (Real.log wX)) ≤ 405 := by
  have hlo := w474_Λ_lo
  have hhi := w474_Λ_hi
  have hpos : 0 < Real.log (Real.log wX) := by linarith
  have h10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  calc Real.log (Real.log (Real.log wX)) ≤ Real.log ((10 : ℝ) ^ 45) := Real.log_le_log hpos hhi
    _ = 45 * Real.log 10 := by have h := Real.log_pow (10 : ℝ) 45; exact_mod_cast h
    _ ≤ 405 := by linarith

/-! ### The masks: `wDmask ≤ 2·2^116`, `wLDmask ≤ 400` -/

private lemma t0w_mertens_arith {m E l : ℝ} (hm : 1 ≤ m) (hE : 1 ≤ E) (hl : 0.69 ≤ l) :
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

private lemma t0w_P_le_Q (A G M i : ℕ) (hi : 1 ≤ i) (hM : 1 ≤ M) :
    calP A G i ≤ calQK A G M i := by
  have hm : 0 < i ^ 2 * M := mul_pos (pow_pos hi 2) hM
  unfold calP calQK
  exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hm)

private lemma t0w_bwp_le (i : ℕ) (hi : i ∈ Finset.Icc 1 2) :
    ∑ p ∈ blockWindowPrimes (calP (Adoor w474M) (3072 * w474M) i)
        (calQK (Adoor w474M) (3072 * w474M) w474M i) wX, (1 : ℝ) / (p : ℝ) ≤ 2 ^ 116 := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  have hP2 : 2 ≤ calP (Adoor w474M) (3072 * w474M) i :=
    two_le_calP t0w_A_one t0w_G_one i
  refine (blockWindow_mertens_abstract _ _ wX hP2 (t0w_P_le_Q _ _ _ i hi1 t0w_M_pos)).trans ?_
  rw [log_calQK, log_calP]
  have hE1n : 1 ≤ calE (Adoor w474M) (3072 * w474M) i := by
    have h := calE_mono (Adoor w474M) t0w_G_one hi1
    rw [calE_one] at h
    exact le_trans t0w_A_one h
  have hE1 : (1 : ℝ) ≤ ((calE (Adoor w474M) (3072 * w474M) i : ℕ) : ℝ) := by
    exact_mod_cast hE1n
  have hM1 : (1 : ℝ) ≤ (w474M : ℝ) := by exact_mod_cast t0w_M_pos
  have hi1r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi2r : (i : ℝ) ≤ 2 := by exact_mod_cast hi2
  have hm1 : (1 : ℝ) ≤ (i : ℝ) ^ 2 * (w474M : ℝ) := by nlinarith
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (t0w_mertens_arith hm1 hE1 hl).trans ?_
  have hi4 : (i : ℝ) ^ 2 ≤ 4 := by nlinarith
  have h4M : (i : ℝ) ^ 2 * (w474M : ℝ) ≤ 4 * (w474M : ℝ) :=
    mul_le_mul_of_nonneg_right hi4 (by linarith)
  have hlog : Real.log ((i : ℝ) ^ 2 * (w474M : ℝ)) ≤ Real.log 4 + Real.log (w474M : ℝ) := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith : (0 : ℝ) < w474M).ne']
    exact Real.log_le_log (by linarith) h4M
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h2 := Real.log_two_lt_d9
  rw [t0w_logM] at hlog
  linarith

private lemma t0w_Dmask_le : wDmask ≤ 2 * 2 ^ 116 := by
  unfold wDmask
  calc _ ≤ ∑ i ∈ Finset.Icc 1 2, (2 : ℝ) ^ 116 :=
        Finset.sum_le_sum fun i hi => t0w_bwp_le i hi
    _ = 2 * 2 ^ 116 := by norm_num [Finset.sum_const, Nat.card_Icc]

private lemma t0w_L_bwp_le (i : ℕ) (hi : i ∈ Finset.Icc 1 2) :
    ∑ p ∈ blockWindowPrimes (calP (AdoorL w474LM) (3072 * w474LM) i)
        (calQK (AdoorL w474LM) (3072 * w474LM) w474LM i) wX, (1 : ℝ) / (p : ℝ) ≤ 200 := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  have hP2 : 2 ≤ calP (AdoorL w474LM) (3072 * w474LM) i :=
    two_le_calP t0w_L_A_one t0w_L_G_one i
  refine (blockWindow_mertens_abstract _ _ wX hP2 (t0w_P_le_Q _ _ _ i hi1 t0w_L_M_pos)).trans ?_
  rw [log_calQK, log_calP]
  have hE1n : 1 ≤ calE (AdoorL w474LM) (3072 * w474LM) i := by
    have h := calE_mono (AdoorL w474LM) t0w_L_G_one hi1
    rw [calE_one] at h
    exact le_trans t0w_L_A_one h
  have hE1 : (1 : ℝ) ≤ ((calE (AdoorL w474LM) (3072 * w474LM) i : ℕ) : ℝ) := by
    exact_mod_cast hE1n
  have hM1 : (1 : ℝ) ≤ (w474LM : ℝ) := by exact_mod_cast t0w_L_M_pos
  have hi1r : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hi2r : (i : ℝ) ≤ 2 := by exact_mod_cast hi2
  have hm1 : (1 : ℝ) ≤ (i : ℝ) ^ 2 * (w474LM : ℝ) := by nlinarith
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (t0w_mertens_arith hm1 hE1 hl).trans ?_
  have hi4 : (i : ℝ) ^ 2 ≤ 4 := by nlinarith
  have h4M : (i : ℝ) ^ 2 * (w474LM : ℝ) ≤ 4 * (w474LM : ℝ) :=
    mul_le_mul_of_nonneg_right hi4 (by linarith)
  have hlog : Real.log ((i : ℝ) ^ 2 * (w474LM : ℝ)) ≤ Real.log 4 + Real.log (w474LM : ℝ) := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith : (0 : ℝ) < w474LM).ne']
    exact Real.log_le_log (by linarith) h4M
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have h2 := Real.log_two_lt_d9
  rw [t0w_L_logM] at hlog
  linarith

private lemma t0w_L_Dmask_le : wLDmask ≤ 400 := by
  unfold wLDmask
  calc _ ≤ ∑ i ∈ Finset.Icc 1 2, (200 : ℝ) :=
        Finset.sum_le_sum fun i hi => t0w_L_bwp_le i hi
    _ = 400 := by norm_num [Finset.sum_const, Nat.card_Icc]

/-! ### The row sums, at half their bound -/

private lemma t0w_loglogQ1 :
    Real.log (Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 1 : ℕ) : ℝ))
      ≤ ((2 : ℝ) ^ 115 + 152) * Real.log 2 := by
  rw [log_calQK_door_one]
  have hM0 : (0 : ℝ) < (w474M : ℝ) := by
    have := t0w_M_pos
    exact_mod_cast this
  have hA0 : (0 : ℝ) < ((Adoor w474M : ℕ) : ℝ) := by
    have := t0w_A_one
    exact_mod_cast this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (mul_pos hM0 hA0).ne' hl2.ne', Real.log_mul hM0.ne' hA0.ne', t0w_logM]
  have hlogl2 : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos hl2.le hl21
  have hAle : Real.log ((Adoor w474M : ℕ) : ℝ) ≤ 152 * Real.log 2 := by
    have h : ((Adoor w474M : ℕ) : ℝ) ≤ (2 : ℝ) ^ 152 := by exact_mod_cast t0w_A_le
    calc _ ≤ Real.log ((2 : ℝ) ^ 152) := Real.log_le_log hA0 h
      _ = 152 * Real.log 2 := by have h := Real.log_pow (2 : ℝ) 152; exact_mod_cast h
  linarith

set_option exponentiation.threshold 300 in
private lemma t0w_L_loglogQ1 :
    Real.log (Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 1 : ℕ) : ℝ))
      ≤ 266 * Real.log 2 := by
  have hQ : Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 1 : ℕ) : ℝ)
      = ((2 ^ 266 : ℕ) : ℝ) * Real.log 2 := by
    rw [log_calQK, calE_one, t0w_L_A_eq]
    unfold w474LM
    push_cast
    ring
  rw [hQ, w474_loglog_pow 266]
  obtain ⟨-, h⟩ := w474_loglog2
  push_cast
  linarith

/-- The base point's rows meet half the row-sum bound. -/
private lemma t0w_rows :
    5760 * a2RowsSum w474M w474Xd ≤ Real.log wX ^ (-(1 : ℝ) / 500) / 2 := by
  have hM1 := t0w_M_pos
  have hXd1 : 1 ≤ w474Xd := le_trans (by norm_num) t0w_Xd_ge
  rw [a2RowsSum_door_decomp hM1 hXd1, s15_a2Level1_exp hM1]
  have hXw : ((w474Xd : ℕ) : ℝ) = wX := rfl
  rw [hXw]
  clear hXw hXd1 hM1
  have hΛlo := w474_Λ_lo
  have hΛhi := w474_Λ_hi
  have hL0 := t0w_L_pos
  have hLΛ := t0w_L_ge
  have hX0 : 0 < wX := by linarith [t0w_wX_ge]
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
    have hLL := t0w_loglogQ1
    rw [t0w_Adoor_real]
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
    exact_mod_cast calP_door_one_le_two t0w_M_pos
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
    rw [hLe, ← Real.exp_add, t0w_Adoor_real]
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
  have hM1 := t0w_L_M_pos
  have hXd1 : 1 ≤ w474Xd := le_trans (by norm_num) t0w_Xd_ge
  rw [a2RowsSum_door_decomp_L hM1 hXd1, s15_a2Level1_L_exp hM1]
  have hXw : ((w474Xd : ℕ) : ℝ) = wX := rfl
  rw [hXw]
  clear hXw hXd1
  have hΛlo := w474_Λ_lo
  have hΛhi := w474_Λ_hi
  have hL0 := t0w_L_pos
  have hLΛ := t0w_L_ge
  have hX0 : 0 < wX := by linarith [t0w_wX_ge]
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
    have hLL := t0w_L_loglogQ1
    rw [t0w_L_A_real]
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
    rw [hLe, ← Real.exp_add, t0w_L_A_real]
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

/-- `T*(2X, log 2X) ≤ X/4` once `log X ≥ 8192`: `Tstar_two_mul_le_quarter`, read at `log X`. -/
private lemma t0w_Tstar {X : ℝ} (hXpos : 0 < X) (hlogX : (8192 : ℝ) ≤ Real.log X) :
    Tstar (2 * X) (Real.log (2 * X)) ≤ X / 4 := by
  have h2Xpos : (0 : ℝ) < 2 * X := by linarith
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hu : Real.log (2 * X) = Real.log 2 + Real.log X :=
    Real.log_mul (by norm_num) (by linarith)
  set u : ℝ := Real.log (2 * X) with hudef
  have hu8192 : (8192 : ℝ) ≤ u := by rw [hu]; linarith
  have hupos : (0 : ℝ) < u := by linarith
  set m : ℝ := Real.log u with hmdef
  -- `m ≥ 8`, from `e⁸ < 8192`
  have hexp8 : Real.exp 8 < 8192 := by
    exact_mod_cast Salt.Tactic.exp_nat_lt_of_pow_lt 8 (by norm_num)
  have hm8 : (8 : ℝ) ≤ m := by
    rw [hmdef, ← Real.log_exp 8]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hmpos : (0 : ℝ) < m := by linarith
  -- `m ≤ 2(√u − 1)` and `√u ≥ 90`
  have hs0 : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos.mpr hupos
  have hssq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hupos.le
  have hs90 : (90 : ℝ) ≤ Real.sqrt u := by
    have h1 : Real.sqrt 8100 ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt 8100 = 90 := by
      rw [show (8100 : ℝ) = 90 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 90)]
    linarith
  have hmsq : m ≤ 2 * (Real.sqrt u - 1) := by
    have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hs0
    have h2 : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt hupos.le
    rw [hmdef]; linarith [h1, h2]
  -- the arithmetic core
  have hdiv : u / (4 * m) ≤ u / 32 :=
    div_le_div_of_nonneg_left hupos.le (by norm_num) (by linarith)
  have hcore : 4 * m + u / (4 * m) ≤ u - 3 * Real.log 2 := by
    have hquad : 8 * Real.sqrt u + 3 * 0.6931471808 ≤ (31 / 32) * u := by
      linarith only [hssq, hu, hlog2lt, hlog2pos, hlogX, sq_nonneg (√u - 90)]
    linarith
  -- the exponential form of `T*`
  have hu4 : u ^ 4 = Real.exp (4 * m) := by
    have hlogu4 : Real.log (u ^ 4) = 4 * m := by
      rw [Real.log_pow, hmdef]; push_cast; ring
    rw [← hlogu4, Real.exp_log (by positivity)]
  have hrp : (2 * X) ^ (1 / (4 * m)) = Real.exp (u * (1 / (4 * m))) := by
    rw [Real.rpow_def_of_pos h2Xpos, ← hudef]
  have hTs : Tstar (2 * X) u = Real.exp (4 * m + u / (4 * m)) := by
    unfold Tstar
    rw [← hmdef, hu4, hrp, ← Real.exp_add, mul_one_div]
  rw [hTs]
  have hXq : X / 4 = Real.exp (u - 3 * Real.log 2) := by
    have hlog4 : Real.log (X / 4) = u - 3 * Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num), hu,
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    rw [← hlog4, Real.exp_log (by linarith)]
  rw [hXq]
  exact Real.exp_le_exp.mpr hcore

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
  · have hT := t0w_Tstar hX hL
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
  exact div_pos (mul_pos (Nat.cast_pos.mpr hM) (Real.rpow_pos_of_pos t0w_L_pos _)) (by norm_num)

/-- `Ccc` at the linear point is positive. -/
theorem wT0LCcc_pos : 0 < wT0LCcc := by
  have hM : 0 < w474LM := by unfold w474LM; exact pow_pos (by norm_num) _
  unfold wT0LCcc
  exact div_pos (mul_pos (Nat.cast_pos.mpr hM) (Real.rpow_pos_of_pos t0w_L_pos _)) (by norm_num)

private lemma t0w_gates_at {D : ℝ} (hD : D ≤ 10 ^ 36) :
    DoorRowT0Gates 0 1 1 wT0Ddis wX wT0Xw D := by
  have hlo := w474_Λ_lo
  have hLge := t0w_L_ge
  exact doorRowT0Gates_of_scale (by linarith [t0w_wX_ge]) (by linarith) (by linarith) t0w_logΛ hD

/-! ## The new conjuncts at the base point -/

/-- The gate list at the base point (`wDmask ≤ 2·2^116`). -/
theorem wT0_c93 : DoorRowT0Gates 0 1 1 wT0Ddis wX wT0Xw wDmask :=
  t0w_gates_at (le_trans t0w_Dmask_le (by norm_num))

theorem wT0_c96 : (5760 * (a2RowsSum w474M w474Xd + wT0Ccc * (2 / (w474M : ℝ)))
    ≤ (Real.log wX) ^ (-(1 : ℝ) / 500)) := by
  unfold wT0Ccc
  exact rowSum_ccc_half (Nat.cast_pos.mpr t0w_M_pos) t0w_rows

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
  t0w_gates_at (le_trans t0w_L_Dmask_le (by norm_num))

theorem wT0L_c96 : (5760 * (a2RowsSum_L w474LM w474Xd + wT0LCcc * (2 / (w474LM : ℝ)))
    ≤ (Real.log wX) ^ (-(1 : ℝ) / 500)) := by
  unfold wT0LCcc
  exact rowSum_ccc_half (Nat.cast_pos.mpr t0w_L_M_pos) t0w_L_rows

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
