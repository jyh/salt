/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.JointWitnessesSide
import Salt.MR.RiderWitnesses
import Salt.MR.S16ComposeLH
import Salt.MR.V7SiegelFree
import Salt.MR.CofactorBulk
import Salt.MR.S16FlatTerminalLinearLH
import Salt.Entropy.Chowla.SpineFlat
import Salt.Entropy.Chowla.TowerDischarge

/-!
# The steps below the rider terminals: the same constant satisfies them (O114)

`RiderWitnesses.lean` shows that the two-point Chowla terminals hold by the choice `Ks = e^(-101)`,
which makes their rider `e^(-100) ≤ Ks` false. The statements those terminals are assembled from
carry the same rider on a `Ks` of their own: the crossing suppliers `s15_crossing_supplied_…` and
the witnessed-scale forms `logChowla2_witnessed_scale_…`. Each theorem `<name>_isFree` below has
EXACTLY the landed statement's type (`type_of% @<name>`) and a proof that never names the landed
theorem: small numerals, `Ks = e^(-101)`, no regime and no Liouville sum.

Four more constants of the same kind (`Kc`, `Ct`, `Kvt`, `H₀`), in three groups:

* `logChowla2_conditional_sharp…_nonvacuous…` and the flat `_L`, `_LH` forms ask `Kc ≤ 2^20` or
  `Ct ≤ 2^23` of constants they export as positive only: `Kc = 2^21`, `Ct = 2^24`. The names say
  `nonvacuous`; as stated they do not give a regime.
* the two `cofkL_cofactorSupply_L_gk_…` supplies: `Kvt K Q = Q`, as in `RiderWitnesses.lean`.
* `log_chowla_two_conditional` and its `_regime` form choose `H₀ = H₊ + 1` above the range;
  `log_chowla_two_of_door` and `log_chowla_two_of_doorFlat` choose `H = H₋`, `H₀ = H₋ + 1` above
  `H`, as their docstrings say.

The corpus does not stop at these riders: `V7Ks.lean`'s `…_kswin` forms replace `e^(-100) ≤ Ks` by
`log (1/Ks) ≤ 3 log H₋ / 16`, a demand on the SCALE, which a caller meets by choosing the scale
after `Ks`. What a step here does not do is state a crossing bound or a Chowla bound on its own.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-- Close the conjuncts of a witness tuple: the signs and numerals, and an implication whose
antecedents include the false rider `e^(-100) ≤ e^(-101)`. -/
local macro "ks_free" : tactic => `(tactic|
  (repeat' apply And.intro
   all_goals first
    | exact Real.exp_pos _
    | exact Real.one_le_exp (by norm_num)
    | exact Real.exp_le_one_iff.mpr (by norm_num)
    | exact fun _ hA _ => one_le_flatDoorM_free hA
    | (intros; exact absurd ‹Real.exp (-100) ≤ Real.exp (-101)› not_exp_neg_hundred_le_free)
    | (norm_num; done)))

/-! ## The crossing suppliers -/

/-- `s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist` (RegisterCompose.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_isFree :
    type_of% @s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist := by
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_LH_gk_ceiling` (S13CapGateLinearLH.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_LH_gk_ceiling_isFree :
    type_of% @s15_crossing_supplied_LH_gk_ceiling := by
  intro _ _ _ _
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_bounded_gk` (S16Budget.lean) is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_bounded_gk_isFree : type_of% @s15_crossing_supplied_bounded_gk := by
  intro _
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_gk` (S16Budget.lean) is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_gk_isFree : type_of% @s15_crossing_supplied_gk := by
  intro _
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_wide_gk` (S16Budget.lean) is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_wide_gk_isFree : type_of% @s15_crossing_supplied_wide_gk := by
  intro _
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_L_gk_ceiling` (S16Compose.lean) is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_L_gk_ceiling_isFree :
    type_of% @s15_crossing_supplied_L_gk_ceiling := by
  intro _
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_LH_gk_ceiling_sharpT0` (S16ComposeLH.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_LH_gk_ceiling_sharpT0_isFree :
    type_of% @s15_crossing_supplied_LH_gk_ceiling_sharpT0 := by
  intro _ _ _ _
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_L_gk_ceiling_sharpT0` (S16ComposeV4.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_L_gk_ceiling_sharpT0_isFree :
    type_of% @s15_crossing_supplied_L_gk_ceiling_sharpT0 := by
  intro _
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_L_gk` (S16FlatFinal.lean) is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_L_gk_isFree : type_of% @s15_crossing_supplied_L_gk := by
  intro _
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_csfree` (V7B.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_csfree_isFree :
    type_of% @s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_csfree := by
  refine ⟨1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

/-- `s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_of_standoff` (V6SiegelFree.lean)
without its hypotheses. -/
theorem s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_of_standoff_isFree :
    type_of% @s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_of_standoff := 
  fun _ _ => s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_isFree

/-- `s15_crossing_supplied_L_gk_of_standoff` (V6SiegelFree.lean) without its hypotheses. -/
theorem s15_crossing_supplied_L_gk_of_standoff_isFree :
    type_of% @s15_crossing_supplied_L_gk_of_standoff := 
  fun _ _ => s15_crossing_supplied_L_gk_isFree

/-- `s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_csfree_of_standoff` (V7SiegelFree.lean)
without its hypotheses. -/
theorem s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_csfree_of_standoff_isFree :
    type_of% @s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_csfree_of_standoff := 
  fun _ _ => s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_csfree_isFree

/-! ## The witnessed-scale forms -/

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_final` (S16Budget.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_final_isFree : type_of% @logChowla2_witnessed_scale_final := by
  refine ⟨1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_final'` (S16Budget.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_final'_isFree : type_of% @logChowla2_witnessed_scale_final' := by
  refine ⟨1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_final'_Cproven` (S16Budget.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_final'_Cproven_isFree :
    type_of% @logChowla2_witnessed_scale_final'_Cproven := by
  refine ⟨1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_final'_v2` (S16Budget.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_final'_v2_isFree :
    type_of% @logChowla2_witnessed_scale_final'_v2 := by
  intro _
  refine ⟨1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_final'_v3` (S16Budget.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_final'_v3_isFree :
    type_of% @logChowla2_witnessed_scale_final'_v3 := by
  intro _
  refine ⟨1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1, ?_⟩
  ks_free

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_flat_L_v2_uniform` (S16Uniform.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform := by
  intro _
  refine ⟨1 / 2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Real.exp_pos _, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ hA hb => ⟨fun h => ?_, ?_⟩⟩
  · exact flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb h
  · ks_free

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win` (S16Uniform.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform_win := by
  intro _ _
  refine ⟨1 / 2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Real.exp_pos _, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ hA _ => one_le_flatDoorM_free hA, by norm_num, fun _ hA _ hb => ⟨fun h => ?_, ?_⟩⟩
  · exact flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb h
  · ks_free

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling` (S16Compose.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling := by
  intro _ _
  refine ⟨1 / 2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Real.exp_pos _, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ hA _ => one_le_flatDoorM_free hA, by norm_num, fun _ hA _ hb => ⟨fun h => ?_, ?_⟩⟩
  · exact flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb h
  · ks_free

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_khoist` (S16ComposeV4.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_khoist_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_khoist := by
  intro _ _
  refine ⟨1 / 2, 1, 1, 1, 1, 0, 0, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ hA _ => one_le_flatDoorM_free hA, by norm_num,
    fun _ => ⟨1, 1, 1, 3, 1, Real.exp (-101), 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, Real.exp_pos _, by norm_num, by norm_num,
      fun _ hA _ hb _ => ⟨fun h => ?_, ?_⟩⟩⟩
  · exact flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb h
  · ks_free

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist` (XThread.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist := by
  intro _ _
  refine ⟨1 / 2, 1, 1, 1, 1, 0, 0, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ hA _ => one_le_flatDoorM_free hA, by norm_num,
    fun _ => ⟨1, 1, 1, 3, 1, Real.exp (-101), 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, Real.exp_pos _, by norm_num, by norm_num,
      fun _ hA _ hb _ => ⟨fun h => ?_, ?_⟩⟩⟩
  · exact flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb h
  · ks_free

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree` (V7B.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree := by
  intro _ _
  refine ⟨1 / 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    fun _ hA _ => one_le_flatDoorM_free hA, by norm_num, by norm_num, by norm_num,
    Real.exp_le_one_iff.mpr (by norm_num), by norm_num, by norm_num, Real.exp_pos _, by norm_num,
    by norm_num, fun _ => ⟨1, one_pos, fun _ hA _ hb _ => ⟨fun h => ?_, ?_⟩⟩⟩
  · exact flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb h
  · ks_free

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree_of_standoff`
(V7SiegelFree.lean) without its hypotheses. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree_of_standoff_isFree :
    type_of%
      @logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree_of_standoff :=
  fun _ _ => logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree_isFree

/-- `logChowla2_ineffective_v7_of_ksarm` (V7Ks.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v7_of_ksarm_isFree :
    type_of% @logChowla2_ineffective_v7_of_ksarm :=
  logChowla2_ineffective_v7_isFree

/-! ## The shifted forms -/

/-- `1/(500 h) ≤ 1/2` for `h ≥ 1`. -/
theorem one_div_500_mul_le_free {h : ℕ} (hh : 0 < h) : 1 / (500 * (h : ℚ)) ≤ 1 / 2 := by
  have h1 : (1 : ℚ) ≤ (h : ℚ) := by exact_mod_cast hh
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- `1/(838400 h²) ≤ 1` for `h ≥ 1`. -/
theorem one_div_838400_mul_le_free {h : ℕ} (hh : 0 < h) :
    1 / (838400 * (h : ℝ) ^ 2) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have h2 : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ h1
  exact (div_le_one (by positivity)).2 (by linarith)

/-- `logChowla2_ineffective_v3_h` (S16ComposeLH.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_ineffective_v3_h_isFree : type_of% @logChowla2_ineffective_v3_h := by
  intro h hh _ A₀
  exact ⟨1 / 2, 1, 1, 1, 1, max 162 A₀, 1, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Real.exp_pos _, by norm_num,
    by norm_num, by norm_num, one_div_500_mul_le_free hh, one_div_838400_mul_le_free hh,
    one_le_flatDoorM_free (le_max_left _ _), by norm_num, le_max_left _ _, le_max_right _ _,
    fun _ _ h => absurd h not_exp_neg_hundred_le_free⟩

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_h` (S16ComposeLH.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_h_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_h := by
  intro h hh _ _ _
  refine ⟨1 / 2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 3, 1, Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Real.exp_pos _, by norm_num,
    by norm_num, by norm_num, one_div_500_mul_le_free hh, one_div_838400_mul_le_free hh,
    fun _ hA _ => one_le_flatDoorM_free hA, by norm_num, fun _ hA _ hb => ⟨fun h => ?_, ?_⟩⟩
  · exact flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb h
  · ks_free

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h` (S16ComposeLH.lean)
is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h := by
  intro h hh _ _ _
  refine ⟨1 / 2, 1, 1, 1, 1, 0, 0, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    one_div_500_mul_le_free hh, one_div_838400_mul_le_free hh,
    fun _ hA _ => one_le_flatDoorM_free hA, by norm_num,
    fun _ => ⟨1, 1, 1, 3, 1, Real.exp (-101), 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, Real.exp_pos _, by norm_num, by norm_num,
      fun _ hA _ hb _ => ⟨fun h => ?_, ?_⟩⟩⟩
  · exact flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hb h
  · ks_free

/-! ## One more `Ks` form, and constants asked to lie under a numeral -/

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_flat` (S16FlatTerminal.lean) is satisfied by `Ks = e^(-101)`. -/
theorem logChowla2_witnessed_scale_flat_isFree : type_of% @logChowla2_witnessed_scale_flat := by
  intro _ A₀ hA₀
  exact ⟨1, 1, 1, 1, 1, max A₀ (budgetAFlat ((1 : ℚ) : ℝ) 1), 1, 0, 0, 1, 1, 1, 3, 1,
    Real.exp (-101), 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Real.exp_pos _, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Nat.one_le_two_pow, by norm_num,
    hA₀.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _,
    fun _ _ _ h => absurd h not_exp_neg_hundred_le_free⟩

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_flat_L` (S16FlatTerminalLinear.lean) is satisfied by
`Ct = 2^24`. -/
theorem logChowla2_witnessed_scale_flat_L_isFree :
    type_of% @logChowla2_witnessed_scale_flat_L := by
  intro _ A₀ hA₀
  have hA : 162 ≤ max A₀ (budgetAFlat (((1 / 2 : ℚ)) : ℝ) 1) := hA₀.trans (le_max_left _ _)
  exact ⟨1 / 2, 1, 1, 1, 2 ^ 24, max A₀ (budgetAFlat (((1 / 2 : ℚ)) : ℝ) 1), 1, 0, 0, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, Nat.one_le_two_pow, by norm_num,
    hA, le_max_left _ _, le_max_right _ _,
    fun h => flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (le_max_right _ _) h,
    fun _ h => absurd h (by norm_num)⟩

set_option exponentiation.threshold 600 in
/-- `logChowla2_witnessed_scale_flat_LH` (S16FlatTerminalLinearLH.lean) is satisfied by
`Ct = 2^24`. -/
theorem logChowla2_witnessed_scale_flat_LH_isFree :
    type_of% @logChowla2_witnessed_scale_flat_LH := by
  intro h hh _ _ A₀ hA₀
  have hA : 162 ≤ max A₀ (budgetAFlat (((1 / 2 : ℚ)) : ℝ) 1) := hA₀.trans (le_max_left _ _)
  exact ⟨1 / 2, 1, 1, 1, 2 ^ 24, max A₀ (budgetAFlat (((1 / 2 : ℚ)) : ℝ) 1), 1, 0, 0, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, one_div_500_mul_le_free hh, one_div_838400_mul_le_free hh,
    Nat.one_le_two_pow, one_le_pow₀ (by norm_num), by norm_num,
    hA, le_max_left _ _, le_max_right _ _,
    fun h => flat_witFloor_eq_designBase hA one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (le_max_right _ _) h,
    fun h => absurd h (by norm_num)⟩

/-- `logChowla2_conditional_sharp_nonvacuous` (S15Witness.lean) is satisfied by `K = 2^21`. -/
theorem logChowla2_conditional_sharp_nonvacuous_isFree :
    type_of% @logChowla2_conditional_sharp_nonvacuous :=
  ⟨1, 1, 2 ^ 21, 1, 1, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ _ _ h => absurd h (by norm_num)⟩

/-- `logChowla2_conditional_sharp_nonvacuous_gk` (S15Witness.lean) is satisfied by
`Kc = 2^21`. -/
theorem logChowla2_conditional_sharp_nonvacuous_gk_isFree :
    type_of% @logChowla2_conditional_sharp_nonvacuous_gk :=
  ⟨0, 1, 1, 2 ^ 21, 1, 1, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ _ _ h => absurd h (by norm_num)⟩

/-- `logChowla2_conditional_sharp2_nonvacuous` (S15Witness.lean) is satisfied by `K = 2^21`. -/
theorem logChowla2_conditional_sharp2_nonvacuous_isFree :
    type_of% @logChowla2_conditional_sharp2_nonvacuous :=
  ⟨1, 1, 2 ^ 21, 1, 1, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ _ _ h => absurd h (by norm_num)⟩

/-- `logChowla2_conditional_sharp2_nonvacuous_gk` (S15Witness.lean) is satisfied by
`Kc = 2^21`. -/
theorem logChowla2_conditional_sharp2_nonvacuous_gk_isFree :
    type_of% @logChowla2_conditional_sharp2_nonvacuous_gk :=
  ⟨0, 1, 1, 2 ^ 21, 1, 1, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ _ _ h => absurd h (by norm_num)⟩

/-- `logChowla2_conditional_sharp2_nonvacuous_gk'` (S15Witness.lean) is satisfied by
`Kc = 2^21`. -/
theorem logChowla2_conditional_sharp2_nonvacuous_gk'_isFree :
    type_of% @logChowla2_conditional_sharp2_nonvacuous_gk' := fun _ _ =>
  ⟨1, 1, 2 ^ 21, 1, 1, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun h => absurd h (by norm_num)⟩

set_option exponentiation.threshold 600 in
/-- `logChowla2_conditional_sharp2_nonvacuous_gk'_Mfl` (S16Budget.lean) is satisfied by
`Kc = 2^21`. -/
theorem logChowla2_conditional_sharp2_nonvacuous_gk'_Mfl_isFree :
    type_of% @logChowla2_conditional_sharp2_nonvacuous_gk'_Mfl := fun _ _ _ =>
  ⟨1, 1, 2 ^ 21, 1, 1, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Nat.one_le_two_pow,
    fun h => absurd h (by norm_num)⟩

set_option exponentiation.threshold 600 in
/-- `logChowla2_conditional_sharp2_nonvacuous_gk'_Mfl_wide` (S16Budget.lean) is satisfied by
`Ct = 2^24`. -/
theorem logChowla2_conditional_sharp2_nonvacuous_gk'_Mfl_wide_isFree :
    type_of% @logChowla2_conditional_sharp2_nonvacuous_gk'_Mfl_wide := fun _ _ _ =>
  ⟨1, 1, 1, 1, 2 ^ 24, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, Nat.one_le_two_pow,
    fun _ h => absurd h (by norm_num)⟩

/-! ## The bulk supplies -/

/-- At a regime with `log log H₋ > 0` the cushion fails for `Kvt K Q = Q`. -/
theorem not_cushion_free (R : ChowlaRegime) (hlo : 0 < Real.log (Real.log (R.Hlo : ℝ))) (M : ℕ) :
    ¬ 32 * ((⌈arcDen 12 R.Hhi⌉₊ : ℕ) : ℝ) + 32 * (2 * Real.log (M : ℝ) + Real.log 4 + 50)
      ≤ Real.log (R.Hhi : ℝ) / 4 := by
  intro hcush
  have hLlo : (1 : ℝ) < Real.log (R.Hlo : ℝ) := by
    by_contra h
    exact absurd (Real.log_nonpos (Real.log_natCast_nonneg _) (not_lt.mp h)) (not_le.mpr hlo)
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
  linarith

/-- `cofkL_cofactorSupply_L_gk_of_bulk` (CofactorBulk.lean) is satisfied by `Kvt K Q = Q`. -/
theorem cofkL_cofactorSupply_L_gk_of_bulk_isFree :
    type_of% @cofkL_cofactorSupply_L_gk_of_bulk :=
  ⟨1, fun _ Qm => (Qm : ℝ), 0, one_pos, fun _ _ => Nat.cast_nonneg _, le_rfl,
    fun _ _ R M _ _ hlo hcush => absurd hcush (not_cushion_free R (by linarith) M)⟩

/-- `cofkL_cofactorSupply_L_gk_flat` (CofactorBulk.lean) is satisfied by `Kvt K Q = Q`. -/
theorem cofkL_cofactorSupply_L_gk_flat_isFree :
    type_of% @cofkL_cofactorSupply_L_gk_flat :=
  ⟨1, fun _ Qm => (Qm : ℝ), 0, one_pos, fun _ _ => Nat.cast_nonneg _, le_rfl,
    fun _ A R hA _ _ hlo hcush => absurd hcush (not_cushion_free R (by linarith) (flatDoorM A))⟩

/-! ## A floor chosen after the regime -/

/-- `log_chowla_two_conditional` (SpineClose.lean) is satisfied by `H₀ = H₊ + 1`. -/
theorem log_chowla_two_conditional_isFree : type_of% @log_chowla_two_conditional :=
  fun R _ _ => ⟨1, 1, 1, 1, R.Hhi + 1, one_pos, one_pos, one_pos, one_pos,
    fun _ _ _ hhi h0 => absurd h0 (by omega)⟩

/-- `log_chowla_two_conditional_regime` (SpineClose.lean) is satisfied by `H₀ = H₊ + 1`. -/
theorem log_chowla_two_conditional_regime_isFree :
    type_of% @log_chowla_two_conditional_regime :=
  fun R _ _ => ⟨1, 1, 1, 1, R.Hhi + 1, one_pos, one_pos, one_pos, one_pos,
    fun _ _ _ hhi h0 => absurd h0 (by omega)⟩

/-- `log_chowla_two_of_door` (TowerDischarge.lean) is satisfied by `H = H₋`, `H₀ = H₋ + 1` and
`κ` the mutual information itself. -/
theorem log_chowla_two_of_door_isFree : type_of% @log_chowla_two_of_door :=
  fun R _ _ => ⟨1, 1, 1, 1, _, 1, R.Hlo + 1, R.Hlo, one_pos, one_pos, one_pos, one_pos, one_pos,
    le_rfl, R.hHlohi, le_rfl, fun _ _ _ _ _ h0 => absurd h0 (by omega)⟩

/-- `log_chowla_two_of_doorFlat` (SpineFlat.lean) is satisfied by the same choice. -/
theorem log_chowla_two_of_doorFlat_isFree : type_of% @log_chowla_two_of_doorFlat :=
  fun R _ _ => ⟨1, 1, 1, 1, _, 1, R.Hlo + 1, R.Hlo, one_pos, one_pos, one_pos, one_pos, one_pos,
    le_rfl, R.hHlohi, le_rfl, fun _ _ _ _ _ h0 => absurd h0 (by omega)⟩

/-! ## Two shifted forms used at `h = 1` (the vacuity gate's Tier B) -/

/-- `logChowla2_ineffective_v3_h_isFree` USED at `h = 1`, `A₀ = 0`. -/
theorem logChowla2_ineffective_v3_h_isFree_at :
    type_of% (logChowla2_ineffective_v3_h_isFree 1 one_pos (by norm_num) 0) :=
  logChowla2_ineffective_v3_h_isFree 1 one_pos (by norm_num) 0

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_isFree` USED at `h = 1`, at
the band window `winUAwin`. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_isFree_at :
    type_of% (logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_isFree 1 one_pos
      log_one_nat_le_seven winUAwin winUAwin_spec.2) :=
  logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_isFree 1 one_pos
    log_one_nat_le_seven winUAwin winUAwin_spec.2

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_isFree
  Salt.MR.s15_crossing_supplied_LH_gk_ceiling_isFree
  Salt.MR.s15_crossing_supplied_bounded_gk_isFree
  Salt.MR.s15_crossing_supplied_gk_isFree
  Salt.MR.s15_crossing_supplied_wide_gk_isFree
  Salt.MR.s15_crossing_supplied_L_gk_ceiling_isFree
  Salt.MR.s15_crossing_supplied_LH_gk_ceiling_sharpT0_isFree
  Salt.MR.s15_crossing_supplied_L_gk_ceiling_sharpT0_isFree
  Salt.MR.s15_crossing_supplied_L_gk_isFree
  Salt.MR.s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_csfree_isFree
  Salt.MR.s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_of_standoff_isFree
  Salt.MR.s15_crossing_supplied_L_gk_of_standoff_isFree
  Salt.MR.s15_crossing_supplied_L_gk_ceiling_sharpT0_khoist_csfree_of_standoff_isFree
  Salt.MR.logChowla2_witnessed_scale_final_isFree
  Salt.MR.logChowla2_witnessed_scale_final'_isFree
  Salt.MR.logChowla2_witnessed_scale_final'_Cproven_isFree
  Salt.MR.logChowla2_witnessed_scale_final'_v2_isFree
  Salt.MR.logChowla2_witnessed_scale_final'_v3_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_khoist_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree_of_standoff_isFree
  Salt.MR.logChowla2_ineffective_v7_of_ksarm_isFree
  Salt.MR.one_div_500_mul_le_free
  Salt.MR.one_div_838400_mul_le_free
  Salt.MR.logChowla2_ineffective_v3_h_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_ceiling_h_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_L_isFree
  Salt.MR.logChowla2_witnessed_scale_flat_LH_isFree
  Salt.MR.logChowla2_conditional_sharp_nonvacuous_isFree
  Salt.MR.logChowla2_conditional_sharp_nonvacuous_gk_isFree
  Salt.MR.logChowla2_conditional_sharp2_nonvacuous_isFree
  Salt.MR.logChowla2_conditional_sharp2_nonvacuous_gk_isFree
  Salt.MR.logChowla2_conditional_sharp2_nonvacuous_gk'_isFree
  Salt.MR.logChowla2_conditional_sharp2_nonvacuous_gk'_Mfl_isFree
  Salt.MR.logChowla2_conditional_sharp2_nonvacuous_gk'_Mfl_wide_isFree
  Salt.MR.not_cushion_free
  Salt.MR.cofkL_cofactorSupply_L_gk_of_bulk_isFree
  Salt.MR.cofkL_cofactorSupply_L_gk_flat_isFree
  Salt.MR.log_chowla_two_conditional_isFree
  Salt.MR.log_chowla_two_conditional_regime_isFree
  Salt.MR.log_chowla_two_of_door_isFree
  Salt.MR.log_chowla_two_of_doorFlat_isFree
  Salt.MR.logChowla2_ineffective_v3_h_isFree_at
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_isFree_at
