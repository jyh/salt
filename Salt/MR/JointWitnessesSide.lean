/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.JointWitnesses
import Salt.MR.USetPins
import Salt.HB.SignRate
import Salt.HB.SignLiouville
import Salt.MR.S13FramesLinear
import Salt.MR.S13BandCapLinear
import Salt.Entropy.Chowla.AffineFork
import Salt.MR.AffineSupplyH
import Salt.MR.M4ArithPool
import Salt.MaynardK.SquareM
import Salt.MaynardK.BridgeM
import Salt.MR.S16ComposeLH
import Salt.MR.S16UniformLH
import Salt.MR.M4AssemblyFrames

/-!
# Joint points for eleven theorems with side hypotheses (O114)

Each theorem below takes one hypothesis bundle that the corpus already inhabits, plus one to
three side hypotheses. Each `…_at` USES the theorem at a point where the bundle and the side
hypotheses hold together, in the sense of `Salt/MR/JointWitnesses.lean`: the use shows that
the hypotheses are jointly satisfiable, and nothing more.

| theorem used | the point |
|---|---|
| `TannGate_mono` | `tannGate_witness`, `Tann' = Tann` |
| `HB.neutrality_rate` | `f = λ`, `z = 1`, `x = 0` (the window `(0, 0]` is empty), `C_main = 0` |
| `s13_g2_jfloor_of_MSelect'_L`, `s13_gate8_…` | `mSelect'_L_witness`, `Λ = log log H₊` |
| `s14_p2_in_logs_L` | `M = 2`, `X_d = 2^{4j}`, `j = doorRowFloorL 16384`, `C_p = 0` |
| `Entropy.Chowla.zRough_oddOmega_infinite_of_affSupply_primorial` | `z = 1`, `r = 0` |
| `a2DoorGrade_pool_priced_gk` | `doorArithFrame_witness`, `K = 1`, `π₀ = 0` |
| `MaynardK.eval_FpolyM_abs_le` | `M = k = 1`, `cs = []`, `t = 0` |
| `HB.lamTildeGen_sub_support_classification` | `f = 1`, `n = 4` |
| the two `…_khoist_h` rows | `h = 1`, the window of `s16_bandLaneWinLH_holdsU` |

Two of the points are degenerate on purpose. At `x = 0` the window of `neutrality_rate` is
empty, so its budget reads `0 ≤ 0`. At `z = 1` the primorial is `1`, so the coprimality side
hypothesis of `zRough_oddOmega_infinite_of_affSupply_primorial` holds for every `r`. Each shows
only that the hypothesis set is not empty.

At `f = 1` the sign function is the constant one, so `Λ̃_f(4) = log 4 + log 2 = 3·log 2`
(the divisor `4` is not squarefree), while `Λ(4) = log 2`.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## `TannGate_mono` -/

/-- `TannGate_mono` USED at `tannGate_witness`, with `Tann' = Tann`. -/
theorem TannGate_mono_at : TannGate (Real.exp 1024) (Real.exp 1024 / 1024) :=
  TannGate_mono tannGate_witness le_rfl

/-! ## The neutrality rate at `x = 0` -/

/-- At `x = 0` the honest window `(0, 0]` is empty and `EngineBound 0 = 0`, so the budget holds. -/
theorem neutrality_budget_zero :
    ∑ n ∈ Salt.HB.l2cWindowGen Salt.HB.lamR 1 0, Salt.HB.overshootExactGen Salt.HB.lamR n
      ≤ Salt.HB.EngineBound 0 1 0 (Salt.HB.PretenseSumGen Salt.HB.lamR (2 * 0 + 2)) := by
  have hw : Salt.HB.l2cWindowGen Salt.HB.lamR 1 0 = ∅ := by
    simp [Salt.HB.l2cWindowGen]
  rw [hw, Finset.sum_empty]
  simp [Salt.HB.EngineBound]

/-- `HB.neutrality_rate` USED at the Liouville weight, `z = 1`, `x = 0`, `C_main = 0`. -/
theorem neutrality_rate_at :
    type_of% (Salt.HB.neutrality_rate Salt.HB.lamR Salt.HB.isSignFunction_lamR 1 0 0
      neutrality_budget_zero) :=
  Salt.HB.neutrality_rate Salt.HB.lamR Salt.HB.isSignFunction_lamR 1 0 0 neutrality_budget_zero

/-! ## The `M`-selection register at `Λ = log log H₊` -/

/-- `log log H₊ ≥ 1` in the second selection regime: `log H₊ ≥ log H₋ ≥ 2^400 ≥ e`. -/
theorem selRegime2_one_le_loglog_Hhi :
    (1 : ℝ) ≤ Real.log (Real.log ((selRegime2.Hhi : ℕ) : ℝ)) := by
  have hlo := selRegime2_log_Hlo
  have hpos : (0 : ℝ) < ((selRegime2.Hlo : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) selRegime2.hHlo_floor)
  have hmono : Real.log ((selRegime2.Hlo : ℕ) : ℝ) ≤ Real.log ((selRegime2.Hhi : ℕ) : ℝ) :=
    Real.log_le_log hpos (by exact_mod_cast selRegime2.hHlohi)
  have h4 : (4 : ℝ) ≤ 2 ^ 400 :=
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hlo4 : (4 : ℝ) ≤ Real.log ((selRegime2.Hlo : ℕ) : ℝ) := le_trans h4 hlo
  clear h4 hlo
  have he : Real.exp 1 ≤ Real.log ((selRegime2.Hhi : ℕ) : ℝ) := by
    have h3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log ((selRegime2.Hhi : ℕ) : ℝ)) := Real.log_le_log (Real.exp_pos 1) he

/-- `s13_g2_jfloor_of_MSelect'_L` USED at `mSelect'_L_witness`. -/
theorem s13_g2_jfloor_of_MSelect'_L_at :
    type_of% (s13_g2_jfloor_of_MSelect'_L selRegime2_one_le_loglog_Hhi mSelect'_L_witness) :=
  s13_g2_jfloor_of_MSelect'_L selRegime2_one_le_loglog_Hhi mSelect'_L_witness

/-- `s13_gate8_of_MSelect'_L` USED at `mSelect'_L_witness`. -/
theorem s13_gate8_of_MSelect'_L_at :
    type_of% (s13_gate8_of_MSelect'_L (lt_of_lt_of_le one_pos selRegime2_one_le_loglog_Hhi)
      mSelect'_L_witness) :=
  s13_gate8_of_MSelect'_L (lt_of_lt_of_le one_pos selRegime2_one_le_loglog_Hhi)
    mSelect'_L_witness

/-! ## The four-slot linear gate at the decaying pool -/

/-- `log X_d > 1` at `X_d = 2^{4j}`, `j = doorRowFloorL 16384`. -/
theorem log_decayX_gt_one :
    (1 : ℝ) < Real.log (((2 ^ (4 * doorRowFloorL 16384) : ℕ)) : ℝ) := by
  have hj : 1099511627776 ≤ doorRowFloorL 16384 := by norm_num [doorRowFloorL, AdoorL]
  have hj64 : doorRowFloorL 16384 ≤ 2 ^ 64 := by norm_num [doorRowFloorL, AdoorL]
  obtain ⟨hΛ, hlo, -⟩ := log_two_pow_four_mul hj hj64
  rw [hΛ]
  linarith

/-- `GRowsZeroGate'''_L` at `M = 2`, `X_d = 2^{4j}`, `j = doorRowFloorL 16384`, `C_cc = 0`, on the
decaying pool: the level-1 and `p²` slots of `gRowsZeroGate'''_L_witness` do not read `X_d`, and
the constant pool there is at most `1/2 ≤ decayPool X_d`; the endpoint slot is
`endpt_at_decayPool`; the density slot is `0` at `C_cc = 0`. -/
theorem gRowsZeroGate'''_L_decay :
    GRowsZeroGate'''_L 2 (2 ^ (4 * doorRowFloorL 16384)) 0
      (decayPool (2 ^ (4 * doorRowFloorL 16384))) := by
  have hj : 1099511627776 ≤ doorRowFloorL 16384 := by norm_num [doorRowFloorL, AdoorL]
  have hj64 : doorRowFloorL 16384 ≤ 2 ^ 64 := by norm_num [doorRowFloorL, AdoorL]
  have hpool := decayPool_two_pow_ge_half hj hj64
  have hc := constPool_frame_le_half
  have hw := gRowsZeroGate'''_L_witness
  have h0 := decayPool_nonneg (2 ^ (4 * doorRowFloorL 16384))
  obtain ⟨hΛ, hlo, -⟩ := log_two_pow_four_mul hj hj64
  refine ⟨by linarith [hw.level1],
    endpt_at_decayPool (Nat.two_pow_pos _) (by rw [hΛ]; exact hlo), by linarith [hw.p2], ?_⟩
  simp only [mul_zero, zero_mul]
  linarith

/-- `s14_p2_in_logs_L` USED at the decaying pool, `M = 2`, `C_p = 0`. -/
theorem s14_p2_in_logs_L_at :
    type_of% (s14_p2_in_logs_L log_decayX_gt_one gRowsZeroGate'''_L_decay) :=
  s14_p2_in_logs_L log_decayX_gt_one gRowsZeroGate'''_L_decay

/-! ## The affine supply at `z = 1` -/

/-- `log 2 ≤ 7`. -/
theorem log_two_le_seven : Real.log ((2 : ℕ) : ℝ) ≤ 7 := by
  have h := Real.log_two_lt_d9
  push_cast
  linarith

/-- `zRough_oddOmega_infinite_of_affSupply_primorial` USED at `z = 1`, `r = 0`: the primorial
is `1`, and `logChowlaAffSupply_one_zero` at `h = 2` is the supply. -/
theorem zRough_oddOmega_infinite_of_affSupply_primorial_at :
    type_of% (zRough_oddOmega_infinite_of_affSupply_primorial (z := 1) (r := 0)
      (by rw [primorial_one]; exact Nat.coprime_one_right _)
      (by rw [primorial_one]; exact logChowlaAffSupply_one_zero 2 two_pos log_two_le_seven)) :=
  zRough_oddOmega_infinite_of_affSupply_primorial (z := 1) (r := 0)
    (by rw [primorial_one]; exact Nat.coprime_one_right _)
    (by rw [primorial_one]; exact logChowlaAffSupply_one_zero 2 two_pos log_two_le_seven)

/-! ## The priced pool at `π₀ = 0` -/

/-- `a2DoorGrade_pool_priced_gk` USED at `doorArithFrame_witness`, `K = 1`, `π₀ = 0`. -/
theorem a2DoorGrade_pool_priced_gk_at :
    type_of% (a2DoorGrade_pool_priced_gk 1 (π₀ := 0) doorArithFrame_witness le_rfl
      (by rw [mul_zero, zero_mul]; positivity)) :=
  a2DoorGrade_pool_priced_gk 1 (π₀ := 0) doorArithFrame_witness le_rfl
    (by rw [mul_zero, zero_mul]; positivity)

/-! ## The polynomial bound at `t = 0` -/

/-- `MaynardK.eval_FpolyM_abs_le` USED at `M = k = 1`, `cs = []`, `t = 0`. -/
theorem eval_FpolyM_abs_le_at :
    type_of% (Salt.MaynardK.eval_FpolyM_abs_le (Salt.MaynardK.basisEvalM_holds 1 1) []
      (fun _ => (0 : ℝ)) (fun _ => le_rfl) (by simp)) :=
  Salt.MaynardK.eval_FpolyM_abs_le (Salt.MaynardK.basisEvalM_holds 1 1) []
    (fun _ => (0 : ℝ)) (fun _ => le_rfl) (by simp)

/-! ## `Λ̃_f − Λ` at the constant sign function, `n = 4` -/

/-- The constant `1` is a sign function. -/
theorem isSignFunction_const_one : Salt.HB.IsSignFunction (fun _ : ℕ => (1 : ℝ)) where
  map_one := rfl
  map_mul _ _ := (mul_one 1).symm
  abs_le_one _ := by simp
  prime_pm _ _ := Or.inl rfl

/-- `Λ̃_1(4) = 3·log 2`: the divisors of `4` are `1, 2, 4`, and `4` is not squarefree. -/
theorem lamTildeGen_one_four :
    Salt.HB.LamTildeGen (fun _ : ℕ => (1 : ℝ)) 4 = 3 * Real.log 2 := by
  have hd : Nat.divisors 4 = {1, 2, 4} := by decide
  have hμ2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hμ4 : ArithmeticFunction.moebius 4 = 0 := by
    have h := ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (k := 2) two_ne_zero
    norm_num at h
    exact h
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [Salt.HB.LamTildeGen, hd, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, hμ2, hμ4]
  norm_num [hl4]
  ring

/-- `Λ(4) = log 2`. -/
theorem vonMangoldt_four : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num

/-- `Λ̃_1(4) − Λ(4) = 2·log 2 ≠ 0`. -/
theorem lamTildeGen_one_four_sub_ne :
    Salt.HB.LamTildeGen (fun _ : ℕ => (1 : ℝ)) 4 - ArithmeticFunction.vonMangoldt 4 ≠ 0 := by
  rw [lamTildeGen_one_four, vonMangoldt_four]
  have h := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

/-- `HB.lamTildeGen_sub_support_classification` USED at `f = 1`, `n = 4`. -/
theorem lamTildeGen_sub_support_classification_at :
    type_of% (Salt.HB.lamTildeGen_sub_support_classification isSignFunction_const_one
      (by norm_num : (4 : ℕ) ≠ 0) lamTildeGen_one_four_sub_ne) :=
  Salt.HB.lamTildeGen_sub_support_classification isSignFunction_const_one
    (by norm_num : (4 : ℕ) ≠ 0) lamTildeGen_one_four_sub_ne

/-! ## The two uniform windowed rows at `h = 1` -/

/-- The uniform band window at `h = 1`, from `s16_bandLaneWinLH_holdsU`. -/
noncomputable def winUAwin : ℝ := Classical.choose (s16_bandLaneWinLH_holdsU 1 one_pos)

theorem winUAwin_spec : 162 ≤ winUAwin ∧ S16BandLaneCBoundedLH_winU 1 winUAwin :=
  Classical.choose_spec (s16_bandLaneWinLH_holdsU 1 one_pos)

/-- `log 1 ≤ 7`. -/
theorem log_one_nat_le_seven : Real.log ((1 : ℕ) : ℝ) ≤ 7 := by norm_num

/-- `flat_conditional_uniform_win_ceiling_kwide_khoist_h` USED at `h = 1`, the window of
`s16_bandLaneWinLH_holdsU`. -/
theorem flat_conditional_uniform_win_ceiling_kwide_khoist_h_at :
    type_of% (flat_conditional_uniform_win_ceiling_kwide_khoist_h 1 one_pos log_one_nat_le_seven
      winUAwin winUAwin_spec.2) :=
  flat_conditional_uniform_win_ceiling_kwide_khoist_h 1 one_pos log_one_nat_le_seven
    winUAwin winUAwin_spec.2

/-- `logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h` USED at the same point. -/
theorem logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_at :
    type_of% (logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h 1 one_pos
      log_one_nat_le_seven winUAwin winUAwin_spec.2) :=
  logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h 1 one_pos
    log_one_nat_le_seven winUAwin winUAwin_spec.2

end Salt.MR

#audit_axioms Salt.MR.TannGate_mono_at Salt.MR.neutrality_rate_at
  Salt.MR.s13_g2_jfloor_of_MSelect'_L_at Salt.MR.s13_gate8_of_MSelect'_L_at
  Salt.MR.s14_p2_in_logs_L_at Salt.MR.zRough_oddOmega_infinite_of_affSupply_primorial_at
  Salt.MR.a2DoorGrade_pool_priced_gk_at Salt.MR.eval_FpolyM_abs_le_at
  Salt.MR.lamTildeGen_sub_support_classification_at
  Salt.MR.flat_conditional_uniform_win_ceiling_kwide_khoist_h_at
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_at
