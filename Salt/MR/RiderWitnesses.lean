/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.V6SiegelFree

/-!
# Terminals whose riders bound constants the statement itself chooses (O114)

A statement of the shape `∃ …, Ks, …, 0 < Ks ∧ … ∧ (e^(-100) ≤ Ks → P)` exports only the sign of
`Ks`. A witness with `Ks < e^(-100)` makes the rider `e^(-100) ≤ Ks` false, so the statement holds
whatever `P` says. Its proof may build the `Ks` it wants; the statement does not export it.

The two-point Chowla terminals `logChowla2_ineffective`, `_v2`, …, `_v7`, the `_v6_csarm`,
`_v6_T0arm` and `_v7_g0` variants, the two `logChowla2_witnessed_scale_flat_L_v2` forms, and the
Siegel-free twins of seven of them have this shape. Each theorem `<name>_isFree` below has EXACTLY
the landed statement's type (`type_of% @<name>`) and a proof that never names the landed theorem:
it chooses `Ks = e^(-101)` and small numerals, and uses no regime, no Liouville sum and no
L-function. `cofkR_cofactorSupply_L_gk_isFree` is the same for a supply whose cushion is an upper
bound on its own `Kvt`.

Twenty-three of the witnesses take `ε = 1` (no regime has `eps = 1`, `no_regime_at_one_free`),
and the two `cqhoist` witnesses take `ε = 1/2`: as stated, none asserts anything about a regime.

What this does not say: no proof of a landed terminal is wrong. `logChowla2_v7_rated` carries the
same bound at one regime in its CONCLUSION, with no rider on a constant of its own; it is the form
to cite.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The rider that the witness makes false -/

/-- The rider `e^(-100) ≤ Ks` at the witness `Ks = e^(-101)`. -/
theorem not_exp_neg_hundred_le_free : ¬ Real.exp (-100) ≤ Real.exp (-101) := by
  rw [Real.exp_le_exp]
  norm_num

/-- `1 ≤ flatDoorM A` for `A ≥ 162`. -/
theorem one_le_flatDoorM_free {A : ℝ} (hA : 162 ≤ A) : 1 ≤ flatDoorM A := by
  unfold flatDoorM
  rw [Nat.one_le_floor_iff, one_le_div (by norm_num)]
  have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h14 : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (310301 : ℝ) ≤ Real.exp 14 := by
    rw [h14]
    calc (310301 : ℝ) ≤ 2.7 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h1.le 14
  exact h2.trans (Real.exp_le_exp.mpr (by linarith))

/-- No regime has `eps = 1`, the `ε` of 23 of 26 witnesses below (2 take `1/2`; 1 has no `ε`). -/
theorem no_regime_at_one_free (R : ChowlaRegime) : R.eps ≠ 1 := fun h => by
  have := R.heps1
  rw [h] at this
  norm_num at this

/-! ## The terminals, oldest first -/

set_option exponentiation.threshold 400 in
/-- `logChowla2_ineffective` (S16Uniform.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_isFree : type_of% @logChowla2_ineffective := fun _ A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Nat.one_le_two_pow, by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ _ _ _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_ineffective_v2` (S16Uniform.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v2_isFree : type_of% @logChowla2_ineffective_v2 := fun A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ _ _ _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_ineffective_v3` (S16Compose.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v3_isFree : type_of% @logChowla2_ineffective_v3 := fun A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_ineffective_v4` (S16ComposeV4.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v4_isFree : type_of% @logChowla2_ineffective_v4 := fun A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_ineffective_v5` (XThread.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v5_isFree : type_of% @logChowla2_ineffective_v5 := fun A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_ineffective_v6` (RegisterCompose.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v6_isFree : type_of% @logChowla2_ineffective_v6 := fun A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1, fun _ _ => 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ => le_rfl, fun _ _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_ineffective_v6_T0arm` (V7C.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v6_T0arm_isFree :
    type_of% @logChowla2_ineffective_v6_T0arm := fun A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1, fun _ _ => 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ => le_rfl, fun _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_ineffective_v6_csarm` (V7B.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v6_csarm_isFree :
    type_of% @logChowla2_ineffective_v6_csarm := fun A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1, fun _ _ => 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, Real.exp_le_one_iff.mpr (by norm_num), by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ => le_rfl, fun _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_ineffective_v7` (V7E.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v7_isFree : type_of% @logChowla2_ineffective_v7 := fun A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1, fun _ _ => 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, Real.exp_le_one_iff.mpr (by norm_num), by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ => le_rfl, fun h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_ineffective_v7_g0` (V7E.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v7_g0_isFree :
    type_of% @logChowla2_ineffective_v7_g0 := fun A₀ =>
  ⟨1, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1, fun _ _ => 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, Real.exp_le_one_iff.mpr (by norm_num), by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ => le_rfl, fun h => absurd h not_exp_neg_hundred_le_free⟩

set_option exponentiation.threshold 400 in
/-- `logChowla2_witnessed_scale_flat_L_v2` (S16FlatFinal.lean) is satisfied by `Ks = e^(-101)`.
Its band-lane hypothesis is not used. -/
theorem logChowla2_witnessed_scale_flat_L_v2_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2 := fun _ A₀ hA₀ =>
  ⟨1, 1, 1, 1, 1, max A₀ (budgetAFlat ((1 : ℚ) : ℝ) 1), 1, 0,
    flatDesignBase (max A₀ (budgetAFlat ((1 : ℚ) : ℝ) 1)) + 1, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Real.exp_pos _,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Nat.one_le_two_pow, by norm_num,
    hA₀.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _,
    fun h => absurd h (by omega),
    fun _ _ _ _ _ _ _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist` (RegisterCompose.lean) is
satisfied by `Ks = e^(-101)`, at `ε = 1/2`. Its one part that the rider does not guard is the
corpus's floor census `flat_witFloor_eq_designBase`: it speaks of floors, not of a Chowla sum. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist := fun _ _ =>
  ⟨1 / 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ hA _ => one_le_flatDoorM_free hA, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, Real.exp_pos _, by norm_num, by norm_num,
    fun _ => ⟨1, one_pos, fun _ hA _ hb _ =>
      ⟨fun h => flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) hb h,
        fun _ _ _ _ h => absurd h not_exp_neg_hundred_le_free⟩⟩⟩

/-! ## A supply whose cushion bounds its own constant from above -/

/-- `cofkR_cofactorSupply_L_gk` (RegisterRepair.lean) is satisfied by `Kvt K Qm = Qm`: the cushion
`32·Kvt K ⌈(log H₊)^12⌉ + … ≤ (log H₊)/4` is then false at every regime in range. -/
theorem cofkR_cofactorSupply_L_gk_isFree : type_of% @cofkR_cofactorSupply_L_gk := by
  refine ⟨1, pin2Gate, fun _ Qm => (Qm : ℝ), 0, one_pos, le_rfl, fun _ _ => Nat.cast_nonneg _,
    le_rfl, ?_⟩
  intro K Cq R M hM _ _ hlo _ _ hcush
  exfalso
  have hLlo : (1 : ℝ) < Real.log (R.Hlo : ℝ) := by
    by_contra h
    have hx : Real.log (Real.log (R.Hlo : ℝ)) ≤ 0 :=
      Real.log_nonpos (Real.log_natCast_nonneg _) (not_lt.mp h)
    linarith
  have hHlo0 : (0 : ℝ) < (R.Hlo : ℝ) := by
    have := R.hHlo_floor
    exact_mod_cast (by omega : 0 < R.Hlo)
  have hL : (1 : ℝ) < Real.log (R.Hhi : ℝ) :=
    hLlo.trans_le (Real.log_le_log hHlo0 (by exact_mod_cast R.hHlohi))
  have h12 : Real.log (R.Hhi : ℝ) ≤ arcDen 12 R.Hhi := by
    unfold arcDen
    calc Real.log (R.Hhi : ℝ) = Real.log (R.Hhi : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (R.Hhi : ℝ) ^ (12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hc : arcDen 12 R.Hhi ≤ ((⌈arcDen 12 R.Hhi⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hM0 : 0 ≤ Real.log (M : ℝ) := Real.log_natCast_nonneg _
  have h4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  simp only at hcush
  linarith

/-! ## The Siegel-free twins

Their conclusions are the statements above, so their hypotheses (a standoff constant, or the 7/8
statement) are not used either. -/

/-- `logChowla2_ineffective_v6_of_standoff` without its hypotheses. -/
theorem logChowla2_ineffective_v6_of_standoff_isFree :
    type_of% @logChowla2_ineffective_v6_of_standoff := fun _ _ => logChowla2_ineffective_v6_isFree

/-- `logChowla2_ineffective_v6_of_sevenEighths` without its hypothesis. -/
theorem logChowla2_ineffective_v6_of_sevenEighths_isFree :
    type_of% @logChowla2_ineffective_v6_of_sevenEighths := fun _ =>
  logChowla2_ineffective_v6_isFree

/-- `logChowla2_ineffective_v6_T0arm_of_standoff` without its hypotheses. -/
theorem logChowla2_ineffective_v6_T0arm_of_standoff_isFree :
    type_of% @logChowla2_ineffective_v6_T0arm_of_standoff := fun _ _ =>
  logChowla2_ineffective_v6_T0arm_isFree

/-- `logChowla2_ineffective_v6_T0arm_of_sevenEighths` without its hypothesis. -/
theorem logChowla2_ineffective_v6_T0arm_of_sevenEighths_isFree :
    type_of% @logChowla2_ineffective_v6_T0arm_of_sevenEighths := fun _ =>
  logChowla2_ineffective_v6_T0arm_isFree

/-- `logChowla2_ineffective_v6_csarm_of_standoff` without its hypotheses. -/
theorem logChowla2_ineffective_v6_csarm_of_standoff_isFree :
    type_of% @logChowla2_ineffective_v6_csarm_of_standoff := fun _ _ =>
  logChowla2_ineffective_v6_csarm_isFree

/-- `logChowla2_ineffective_v6_csarm_of_sevenEighths` without its hypothesis. -/
theorem logChowla2_ineffective_v6_csarm_of_sevenEighths_isFree :
    type_of% @logChowla2_ineffective_v6_csarm_of_sevenEighths := fun _ =>
  logChowla2_ineffective_v6_csarm_isFree

/-- `logChowla2_ineffective_v7_of_standoff` without its hypotheses. -/
theorem logChowla2_ineffective_v7_of_standoff_isFree :
    type_of% @logChowla2_ineffective_v7_of_standoff := fun _ _ => logChowla2_ineffective_v7_isFree

/-- `logChowla2_ineffective_v7_of_sevenEighths` without its hypothesis. -/
theorem logChowla2_ineffective_v7_of_sevenEighths_isFree :
    type_of% @logChowla2_ineffective_v7_of_sevenEighths := fun _ =>
  logChowla2_ineffective_v7_isFree

/-- `logChowla2_ineffective_v7_g0_of_standoff` without its hypotheses. -/
theorem logChowla2_ineffective_v7_g0_of_standoff_isFree :
    type_of% @logChowla2_ineffective_v7_g0_of_standoff := fun _ _ =>
  logChowla2_ineffective_v7_g0_isFree

/-- `logChowla2_ineffective_v7_g0_of_sevenEighths` without its hypothesis. -/
theorem logChowla2_ineffective_v7_g0_of_sevenEighths_isFree :
    type_of% @logChowla2_ineffective_v7_g0_of_sevenEighths := fun _ =>
  logChowla2_ineffective_v7_g0_isFree

/-- `logChowla2_witnessed_scale_flat_L_v2_of_standoff` without its hypotheses. -/
theorem logChowla2_witnessed_scale_flat_L_v2_of_standoff_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_of_standoff := fun _ _ =>
  logChowla2_witnessed_scale_flat_L_v2_isFree

/-- `logChowla2_witnessed_scale_flat_L_v2_of_sevenEighths` without its hypothesis. -/
theorem logChowla2_witnessed_scale_flat_L_v2_of_sevenEighths_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_of_sevenEighths := fun _ =>
  logChowla2_witnessed_scale_flat_L_v2_isFree

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_of_standoff` without its
hypotheses. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_of_standoff_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_of_standoff :=
  fun _ _ => logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_isFree

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.not_exp_neg_hundred_le_free
  Salt.MR.one_le_flatDoorM_free
  Salt.MR.no_regime_at_one_free
  Salt.MR.logChowla2_ineffective_isFree
  Salt.MR.logChowla2_ineffective_v2_isFree
  Salt.MR.logChowla2_ineffective_v3_isFree
  Salt.MR.logChowla2_ineffective_v4_isFree
  Salt.MR.logChowla2_ineffective_v5_isFree
  Salt.MR.logChowla2_ineffective_v6_isFree
  Salt.MR.logChowla2_ineffective_v6_T0arm_isFree
  Salt.MR.logChowla2_ineffective_v6_csarm_isFree
  Salt.MR.logChowla2_ineffective_v7_isFree
  Salt.MR.logChowla2_ineffective_v7_g0_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_isFree
  Salt.MR.cofkR_cofactorSupply_L_gk_isFree
  Salt.MR.logChowla2_ineffective_v6_of_standoff_isFree
  Salt.MR.logChowla2_ineffective_v6_of_sevenEighths_isFree
  Salt.MR.logChowla2_ineffective_v6_T0arm_of_standoff_isFree
  Salt.MR.logChowla2_ineffective_v6_T0arm_of_sevenEighths_isFree
  Salt.MR.logChowla2_ineffective_v6_csarm_of_standoff_isFree
  Salt.MR.logChowla2_ineffective_v6_csarm_of_sevenEighths_isFree
  Salt.MR.logChowla2_ineffective_v7_of_standoff_isFree
  Salt.MR.logChowla2_ineffective_v7_of_sevenEighths_isFree
  Salt.MR.logChowla2_ineffective_v7_g0_of_standoff_isFree
  Salt.MR.logChowla2_ineffective_v7_g0_of_sevenEighths_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_of_standoff_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_of_sevenEighths_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_of_standoff_isFree
