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
import Salt.MR.S13MSelect2
import Salt.MR.DoorRoadCompose
import Salt.MR.M4BridgeDilate
import Salt.MR.LandauL1
import Salt.MR.EvenChiDescent
import Salt.MR.MRTSummandSupply
import Salt.MR.MRTPropA3Vacuity
import Salt.MR.V7A
import Salt.MR.StrideDoorAllGrades
import Salt.MR.DoorFloor1500
import Salt.MR.FlatConsumers
import Salt.MR.USetGradedBalance
import Salt.MR.M4BaseNarrow
import Salt.MR.M4RowAssemblyLinear
import Salt.MR.MomentsA2
import Salt.MR.S12Compose
import Salt.MR.USetResiduals
import Salt.MR.BallSup
import Salt.HB.PretenseSumProof
import Salt.HB.Transfer
import Salt.HB.TransferFull

/-!
# Joint points for forty-two theorems with side hypotheses (O114)

Each theorem below takes one hypothesis bundle that the corpus already inhabits, plus one to
four side hypotheses. Each `…_at` USES the theorem at a point where the bundle and the side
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
| `flat_capstone_uniform_win_ceiling_h` | `h = K = 1`, the window of `s16_bandLaneWinLH_holds` |
| `s13_smallGradeFits_of_MSelect'_L` | `mSelect'_L_witness`, its own `ρ` |
| `s13_abs8640_at_exponent` | the frame socket, `B = A`, `ε_r = 2·log 8640 / log H₊` |
| `capfloor_floor4_of_sharp` | the frame socket, `N_d = A`, `T_ann = N_d/2^j`, `K_s = 1` |
| `door_absWindowSum_sq_le_dyadic` | `M = H = 1`, `B₅ = 0`, `α = 0`, `n = 0` |
| `nearRatTight_dilate_door` | `H = 3`, `n = 0`, `d = 1`, `α = 0` |
| `chi_floor_real_uniform` | `l1LowerEffective_goldenGate`: `c = log((3+√5)/2) ≤ 1`, `A = 5/2` |
| `mrtA3_first_summand_le_of_bands_ambient`, `_of_floor` | `mrtBands_witness` (`η = 1/12`) |
| `strideDoor_zero_level_g12b` | `strideDoorAllGradesW_holds`, `a = h = 1`, `b = 0`, `A₀ = 0` |
| `chi_floor_real_door`, `_12` | `l1LowerEffective_goldenGate`, `ε = 1` |
| `capfloor_floor4_of_design` | the frame socket, `N_d = A`, `K_s = 1`, `A_d = 0` |
| `eps_pool_const_pos_at_socket_flat` | the frame socket, `ρ = 1`, `ε = θ₂₉₃ − 1/500` |
| `hUG_balance_beats_door` | `tannGate_witness`, the empty polynomial `N = 0`, `ε = 0` |
| `m4_freeShiftBlock_at` ×4 | the constant row datum `4`, `M = H = q = 1`, `L = A = 4`, `B = 0` |
| `eps_pool_const_pos_at_socket` | the socket of `selRegime2` (tower cap `λ₋^{9/2}`), `ρ = 1` |
| `capfloor_QTann_L`, `capfloor_kappa30Q_L` | the socket of `selRegime2`, `N_d = A = 2x` |
| `s13CapGrid_all` | the socket of `selRegime2`, `c_s = 1`, `T = (A + s)/2^j` |
| `s13CapFloor_all`, `_L` | the socket of `selRegime2`, `N_d = 2x`, `T₀ = K_q = 0`, `K_s = 1` |
| `s15_gRows_const_at_socket_flat_doorL` | the frame's linear socket, `ρ = 1` |
| `Rbd_grade_refuted`, `Rbd_and_Cq_gates_collide` | `tannGate_witness`, `k_min = 2`, `C_q = 0` |
| `HB.hb_lemma2_at_hb_rate` | the trivial character mod `1`, `A = ∅`, `N = 1` |
| `chiFreeRowSq_le_of_chiSummed`, `_gk` | `m4_chiSummedFreeRow_trivial`, the frame regime, `M = 1` |

The first eleven rows are O114 row 536, the next ten row 537, the next sixteen row 538, the
last five row 539.

Each `…_at` discharges the premises of the theorem it uses, the binders before its colon. Where
row 534 counted binders inside a conclusion (`∀ H, R.Hlo ≤ H → …`) as side hypotheses, a use
leaves them to the consumer; it does not show that the conclusion's own binders can be met. Some
points are degenerate on purpose. At `N = 0` the polynomial of `hUG_balance_beats_door` is the
empty sum. At `x = 0` the window of `neutrality_rate` is empty, so its budget reads `0 ≤ 0`. At
`z = 1` the primorial is `1`, so the coprimality side hypothesis of
`zRough_oddOmega_infinite_of_affSupply_primorial` holds for every `r`. At `B₅ = 0` the arc
denominator `(log H)^{B₅}` is `1`. Each shows only that the hypothesis set is not empty.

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

/-! ## Row 537: the windowed capstone at `h = K = 1` -/

/-- The band window at `h = K = 1`, from `s16_bandLaneWinLH_holds`. -/
noncomputable def winLHAwin : ℝ := Classical.choose (s16_bandLaneWinLH_holds 1 one_pos 1)

theorem winLHAwin_spec : 162 ≤ winLHAwin ∧ S16BandLaneCBoundedLH_win 1 winLHAwin 1 :=
  Classical.choose_spec (s16_bandLaneWinLH_holds 1 one_pos 1)

/-- `flat_capstone_uniform_win_ceiling_h` USED at `h = K = 1`, the window of
`s16_bandLaneWinLH_holds`. -/
theorem flat_capstone_uniform_win_ceiling_h_at :
    type_of% (flat_capstone_uniform_win_ceiling_h 1 one_pos log_one_nat_le_seven 1
      (by norm_num) winLHAwin winLHAwin_spec.2) :=
  flat_capstone_uniform_win_ceiling_h 1 one_pos log_one_nat_le_seven 1
    (by norm_num) winLHAwin winLHAwin_spec.2

/-! ## Row 537: the `M`-selection register's small-grade fit -/

/-- `s13_smallGradeFits_of_MSelect'_L` USED at `mSelect'_L_witness`. -/
theorem s13_smallGradeFits_of_MSelect'_L_at :
    type_of% (s13_smallGradeFits_of_MSelect'_L
      (doorRhoOfDelta_pos (s12DeltaSock_pos one_pos one_pos).ne') (doorRhoOfDelta_le_one _)
      mSelect'_L_witness) :=
  s13_smallGradeFits_of_MSelect'_L
    (doorRhoOfDelta_pos (s12DeltaSock_pos one_pos one_pos).ne') (doorRhoOfDelta_le_one _)
    mSelect'_L_witness

/-! ## Row 537: two socket rows at the frame socket -/

/-- `log H₊ ≠ 0` in the frame regime: `log log H₊ ≥ 50`, while `log 0 = 0`. -/
theorem frame_log_Hhi_ne_zero : Real.log (frameRegime.Hhi : ℝ) ≠ 0 := by
  intro h0
  have h50 := frame_hHreg.2
  rw [h0, Real.log_zero] at h50
  linarith

/-- `s13_abs8640_at_exponent` USED at the frame socket, `B = A`, `ε_r = 2·log 8640 / log H₊`. -/
theorem s13_abs8640_at_exponent_at :
    type_of% (s13_abs8640_at_exponent (εr := 2 * Real.log 8640 / Real.log (frameRegime.Hhi : ℝ))
      frame_loglogFloor50 frame_socket le_rfl
      (le_of_eq (div_mul_cancel₀ _ frame_log_Hhi_ne_zero).symm)) :=
  s13_abs8640_at_exponent (εr := 2 * Real.log 8640 / Real.log (frameRegime.Hhi : ℝ))
    frame_loglogFloor50 frame_socket le_rfl
    (le_of_eq (div_mul_cancel₀ _ frame_log_Hhi_ne_zero).symm)

/-- `e^{−100} ≤ 1`. -/
theorem exp_neg_hundred_le_one : Real.exp (-100) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by norm_num)

/-- `capfloor_floor4_of_sharp` USED at the frame socket, `N_d = A`, `T_ann = N_d/2^j`,
`K_s = 1`. -/
theorem capfloor_floor4_of_sharp_at :
    type_of% (capfloor_floor4_of_sharp (Ks := 1) frame_loglogFloor50 frame_socket le_rfl le_rfl
      exp_neg_hundred_le_one) :=
  capfloor_floor4_of_sharp (Ks := 1) frame_loglogFloor50 frame_socket le_rfl le_rfl
    exp_neg_hundred_le_one

/-! ## Row 537: the near-rational arc rows -/

/-- At `B₅ = 0` the arc denominator is `1`. -/
theorem arcDen_zero_exp (H : ℕ) : arcDen 0 H = 1 := by
  rw [arcDen, Real.rpow_zero]

/-- `1 < P₁` at the log door, `M = 1`: `P₁ = 2^{A(1)}` and `A(1) > 0`. -/
theorem one_lt_calP_door_one :
    (1 : ℝ) < ((calP (Adoor 1) (3072 * 1) 1 : ℕ) : ℝ) := by
  rw [calP_door_one]
  have hA : Adoor 1 ≠ 0 := by unfold Adoor; positivity
  exact Nat.one_lt_cast.mpr (Nat.one_lt_two_pow hA)

/-- `door_absWindowSum_sq_le_dyadic` USED at `M = H = 1`, `B₅ = 0`, `α = 0`, `n = 0`. -/
theorem door_absWindowSum_sq_le_dyadic_at :
    type_of% (door_absWindowSum_sq_le_dyadic (M := 1) (n := 0) (H := 1) (B₅ := 0) (α := 0)
      le_rfl one_pos (by rw [arcDen_zero_exp]; exact one_lt_calP_door_one)
      (nearRatTight_zero (le_of_eq (arcDen_zero_exp 1).symm))) :=
  door_absWindowSum_sq_le_dyadic (M := 1) (n := 0) (H := 1) (B₅ := 0) (α := 0)
    le_rfl one_pos (by rw [arcDen_zero_exp]; exact one_lt_calP_door_one)
    (nearRatTight_zero (le_of_eq (arcDen_zero_exp 1).symm))

/-- `1 ≤ (log 3)^{12}`: `log 3 ≥ 1` since `e < 3`. -/
theorem one_le_arcDen_twelve_three : (1 : ℝ) ≤ arcDen 12 3 := by
  have he : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h3 : (1 : ℝ) ≤ Real.log 3 :=
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) he
  rw [arcDen]
  push_cast
  exact Real.one_le_rpow h3 (by norm_num)

/-- `nearRatTight_dilate_door` USED at `H = 3`, `n = 0`, `d = 1`, `α = 0`. -/
theorem nearRatTight_dilate_door_at :
    type_of% (nearRatTight_dilate_door (H := 3) (n := 0) (d := 1) (α := 0) one_pos
      (by norm_num) (by decide) (nearRatTight_zero one_le_arcDen_twelve_three)) :=
  nearRatTight_dilate_door (H := 3) (n := 0) (d := 1) (α := 0) one_pos
    (by norm_num) (by decide) (nearRatTight_zero one_le_arcDen_twelve_three)

/-! ## Row 537: the real-character floor at the golden gate -/

/-- `0 < log((3+√5)/2)`. -/
theorem golden_log_pos : 0 < Real.log ((3 + Real.sqrt 5) / 2) :=
  Real.log_pos (by have := Real.sqrt_nonneg 5; linarith)

/-- `log((3+√5)/2) ≤ 1`: `√5 < 2.24`, so `(3+√5)/2 < 2.62 < e`. -/
theorem golden_log_le_one : Real.log ((3 + Real.sqrt 5) / 2) ≤ 1 := by
  have hs : Real.sqrt 5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have he : (3 + Real.sqrt 5) / 2 ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hpos : 0 < (3 + Real.sqrt 5) / 2 := by
    have := Real.sqrt_nonneg 5
    linarith
  calc Real.log ((3 + Real.sqrt 5) / 2) ≤ Real.log (Real.exp 1) := Real.log_le_log hpos he
    _ = 1 := Real.log_exp 1

/-- `chi_floor_real_uniform` USED at `l1LowerEffective_goldenGate`. -/
theorem chi_floor_real_uniform_at :
    type_of% (chi_floor_real_uniform golden_log_pos golden_log_le_one (by norm_num)
      l1LowerEffective_goldenGate) :=
  chi_floor_real_uniform golden_log_pos golden_log_le_one (by norm_num)
    l1LowerEffective_goldenGate

/-! ## Row 537: the MRT first summand at `mrtBands_witness` -/

/-- The witness's first band start is `P₁ = 2^576`. -/
theorem a3vP_one_eq : a3vP 576 4 1 = 2 ^ 576 := by
  unfold a3vP
  exact if_pos rfl

/-- `P₁ = 2^576 ≥ 2`, in term mode (a `rw` would try `rfl` on `2 ≤ 2^576` and evaluate it). -/
theorem a3vP_one_ge_two : 2 ≤ a3vP 576 4 1 :=
  le_of_le_of_eq (Nat.le_self_pow (by norm_num) 2) a3vP_one_eq.symm

theorem a3vP_one_rpow_pos :
    (0 : ℝ) < ((a3vP 576 4 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - 1 / 12) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le two_pos a3vP_one_ge_two)) _

/-- `mrtA3_first_summand_le_of_bands_ambient` USED at `mrtBands_witness`. -/
theorem mrtA3_first_summand_le_of_bands_ambient_at :
    type_of% (mrtA3_first_summand_le_of_bands_ambient (by norm_num) (by norm_num)
      a3vP_one_ge_two mrtBands_witness) :=
  mrtA3_first_summand_le_of_bands_ambient (by norm_num) (by norm_num)
    a3vP_one_ge_two mrtBands_witness

/-- `mrtA3_first_summand_le_of_floor` USED at `mrtBands_witness`, with `δ` the ratio itself. -/
theorem mrtA3_first_summand_le_of_floor_at :
    type_of% (mrtA3_first_summand_le_of_floor
      (δ := Real.log (((2 ^ 4 : ℕ)) : ℝ) ^ ((1 : ℝ) / 6)
        / ((a3vP 576 4 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - 1 / 12))
      (by norm_num) mrtBands_witness a3vP_one_rpow_pos
      (le_of_eq (div_mul_cancel₀ _ a3vP_one_rpow_pos.ne').symm)) :=
  mrtA3_first_summand_le_of_floor
    (δ := Real.log (((2 ^ 4 : ℕ)) : ℝ) ^ ((1 : ℝ) / 6)
      / ((a3vP 576 4 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - 1 / 12))
    (by norm_num) mrtBands_witness a3vP_one_rpow_pos
    (le_of_eq (div_mul_cancel₀ _ a3vP_one_rpow_pos.ne').symm)

/-! ## Row 537: the stride door at grade zero -/

/-- `strideDoor_zero_level_g12b` USED at `strideDoorAllGradesW_holds`, `a = h = 1`, `b = 0`,
`A₀ = 0`. -/
theorem strideDoor_zero_level_g12b_at :
    type_of% (strideDoor_zero_level_g12b strideDoorAllGradesW_holds 1 0 1 one_pos one_pos one_pos
      (by norm_num) 0) :=
  strideDoor_zero_level_g12b strideDoorAllGradesW_holds 1 0 1 one_pos one_pos one_pos
    (by norm_num) 0

/-! ## Row 538: the real-character floor at the door, `ε = 1` -/

/-- `chi_floor_real_door` USED at `l1LowerEffective_goldenGate`, `ε = 1`. -/
theorem chi_floor_real_door_at :
    type_of% (chi_floor_real_door (ε := 1) golden_log_pos golden_log_le_one (by norm_num) one_pos
      l1LowerEffective_goldenGate) :=
  chi_floor_real_door (ε := 1) golden_log_pos golden_log_le_one (by norm_num) one_pos
    l1LowerEffective_goldenGate

/-- `chi_floor_real_door_12` USED at `l1LowerEffective_goldenGate`, `ε = 1`. -/
theorem chi_floor_real_door_12_at :
    type_of% (chi_floor_real_door_12 (ε := 1) golden_log_pos golden_log_le_one (by norm_num)
      one_pos l1LowerEffective_goldenGate) :=
  chi_floor_real_door_12 (ε := 1) golden_log_pos golden_log_le_one (by norm_num)
    one_pos l1LowerEffective_goldenGate

/-! ## Row 538: two more socket rows at the frame socket -/

/-- `log log H₋ ≥ 50` in the frame regime. -/
theorem frame_loglog_Hlo_ge : 50 ≤ Real.log (Real.log ((frameRegime.Hlo : ℕ) : ℝ)) :=
  (regime_Hfloor_of_loglogFloor50 frame_loglogFloor50).2

/-- `capfloor_floor4_of_design` USED at the frame socket, `N_d = A`, `T_ann = N_d/2^j`,
`K_s = 1`, `A_d = 0`. -/
theorem capfloor_floor4_of_design_at :
    type_of% (capfloor_floor4_of_design (Ks := 1) (Ad := 0) frame_loglogFloor50 frame_socket
      le_rfl le_rfl one_pos (by linarith [frame_loglog_Hlo_ge]) (by norm_num)) :=
  capfloor_floor4_of_design (Ks := 1) (Ad := 0) frame_loglogFloor50 frame_socket
    le_rfl le_rfl one_pos (by linarith [frame_loglog_Hlo_ge]) (by norm_num)

/-- `eps_pool_const_pos_at_socket_flat` USED at the frame socket, `ρ = 1`,
`ε = θ₂₉₃ − 1/500`. -/
theorem eps_pool_const_pos_at_socket_flat_at :
    type_of% (eps_pool_const_pos_at_socket_flat (ρ := 1) (ε := theta293 - 1 / 500)
      frame_loglogFloor50 frame_socket one_pos frame_loglog_Hlo_ge frame_htow
      (by norm_num) le_rfl) :=
  eps_pool_const_pos_at_socket_flat (ρ := 1) (ε := theta293 - 1 / 500)
    frame_loglogFloor50 frame_socket one_pos frame_loglog_Hlo_ge frame_htow
    (by norm_num) le_rfl

/-- The socket's top fits in the second selection regime: `2^{doorRowFloor 2} = 2^{2^38}` and
`log H₋ ≥ 2^400 ≥ 2^38 · log 2`. -/
theorem selRegime2_doorRow_le : 2 ^ doorRowFloor 2 ≤ selRegime2.Hhi := by
  have hd : doorRowFloor 2 = 2 ^ 38 := by
    unfold doorRowFloor
    rw [adoor_two]
    norm_num
  have hpos : (0 : ℝ) < ((selRegime2.Hlo : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) selRegime2.hHlo_floor)
  have h38 : (2 : ℝ) ^ 38 ≤ Real.log ((selRegime2.Hlo : ℕ) : ℝ) :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) selRegime2_log_Hlo
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hreal : ((2 ^ doorRowFloor 2 : ℕ) : ℝ) ≤ ((selRegime2.Hlo : ℕ) : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hpos, Nat.cast_pow, Real.log_pow, hd]
    push_cast
    nlinarith
  exact le_trans (Nat.cast_le.mp hreal) selRegime2.hHlohi

/-- The socket in the second selection regime, at the door `M = 2`. -/
theorem selRegime2_socket :
    SocketBase selRegime2 2 selRegime2.Hhi selRegime2.Hhi 1 (doorRowFloor 2)
      (2 * selRegime2.x) 0 :=
  s14_socketBase_witness selRegime2_doorRow_le

/-- `eps_pool_const_pos_at_socket` USED at the socket of `selRegime2`, whose tower cap is
`(log log H₋)^{9/2}`, `ρ = 1`, `ε = θ₂₉₃ − 1/500`. -/
theorem eps_pool_const_pos_at_socket_at :
    type_of% (eps_pool_const_pos_at_socket (ρ := 1) (ε := theta293 - 1 / 500)
      selRegime2_loglogFloor50 selRegime2_socket one_pos
      (regime_Hfloor_of_loglogFloor50 selRegime2_loglogFloor50).2
      (selRegime2_spec.2.2 (regime_Hfloor_of_loglogFloor50 selRegime2_loglogFloor50).2)
      (by norm_num) le_rfl) :=
  eps_pool_const_pos_at_socket (ρ := 1) (ε := theta293 - 1 / 500)
    selRegime2_loglogFloor50 selRegime2_socket one_pos
    (regime_Hfloor_of_loglogFloor50 selRegime2_loglogFloor50).2
    (selRegime2_spec.2.2 (regime_Hfloor_of_loglogFloor50 selRegime2_loglogFloor50).2)
    (by norm_num) le_rfl

/-- `H₋ ≤ 2x` in the second selection regime: `H₋ ≤ H₊ ≤ x/ω ≤ x`. -/
theorem selRegime2_Hlo_le_two_x : selRegime2.Hlo ≤ 2 * selRegime2.x :=
  le_trans selRegime2.hHlohi (le_trans selRegime2.hheadroom
    (le_trans (Nat.div_le_self _ _) (Nat.le_mul_of_pos_left _ two_pos)))

/-- The second `Q`-level of the linear door at `M = 2` against `N_d = 2x` in `selRegime2`:
`log Q₂ = 8·(2^37·24576)·log 2`, whose square is below `2^120 ≤ log H₋ ≤ log 2x`. -/
theorem selRegime2_hQ2reg :
    Real.log ((calQK (AdoorL 2) (3072 * 2) 2 2 : ℕ) : ℝ)
      ≤ Real.sqrt (Real.log (((2 * selRegime2.x : ℕ)) : ℝ)) := by
  have hE : calE (AdoorL 2) (3072 * 2) 2 = 2 ^ 37 * 24576 := by
    rw [calE, adoorL_two]
    norm_num
  have hpos : (0 : ℝ) < ((selRegime2.Hlo : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) selRegime2.hHlo_floor)
  have hlog : Real.log ((selRegime2.Hlo : ℕ) : ℝ) ≤ Real.log (((2 * selRegime2.x : ℕ)) : ℝ) :=
    Real.log_le_log hpos (by exact_mod_cast selRegime2_Hlo_le_two_x)
  have h120 : (2 : ℝ) ^ 120 ≤ Real.log ((selRegime2.Hlo : ℕ) : ℝ) :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) selRegime2_log_Hlo
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ^ 2 ≤ 1 := by nlinarith
  rw [log_calQK, hE]
  push_cast at hlog ⊢
  apply Real.le_sqrt_of_sq_le
  nlinarith

/-- `capfloor_QTann_L` USED at the socket of `selRegime2`, `N_d = A = 2x`, `T_ann = N_d/2^j`. -/
theorem capfloor_QTann_L_at :
    type_of% (capfloor_QTann_L selRegime2_loglogFloor50 selRegime2_socket le_rfl (by norm_num)
      le_rfl selRegime2_hQ2reg) :=
  capfloor_QTann_L selRegime2_loglogFloor50 selRegime2_socket le_rfl (by norm_num)
    le_rfl selRegime2_hQ2reg

/-- `capfloor_kappa30Q_L` USED at the same point. -/
theorem capfloor_kappa30Q_L_at :
    type_of% (capfloor_kappa30Q_L selRegime2_loglogFloor50 selRegime2_socket le_rfl (by norm_num)
      le_rfl selRegime2_hQ2reg) :=
  capfloor_kappa30Q_L selRegime2_loglogFloor50 selRegime2_socket le_rfl (by norm_num)
    le_rfl selRegime2_hQ2reg

/-- The block floor fits in the second selection regime: `s13BlockExp 2 ≤ 2^110`, so
`log s13BlockFloor 2 ≤ 2^110 ≤ log H₋`, and `H₋ ≤ 2x`. -/
theorem selRegime2_block_le : s13BlockFloor 2 ≤ 2 * selRegime2.x + 0 := by
  have hexp : s13BlockExp 2 ≤ 2 ^ 110 :=
    le_trans (s13BlockExp_le_L (by norm_num))
      (le_trans (s13BlockExp_L_le (by norm_num)) (by norm_num))
  have hexpR : ((s13BlockExp 2 : ℕ) : ℝ) ≤ 2 ^ 110 := by exact_mod_cast hexp
  have hpos : (0 : ℝ) < ((selRegime2.Hlo : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) selRegime2.hHlo_floor)
  have h110 : (2 : ℝ) ^ 110 ≤ Real.log ((selRegime2.Hlo : ℕ) : ℝ) :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) selRegime2_log_Hlo
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hE := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α := ℝ) (s13BlockExp 2))
  -- not `positivity`: it would evaluate `2 ^ s13BlockExp 2`
  have hbpos : (0 : ℝ) < ((s13BlockFloor 2 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by unfold s13BlockFloor; exact Nat.two_pow_pos _)
  have hreal : ((s13BlockFloor 2 : ℕ) : ℝ) ≤ ((selRegime2.Hlo : ℕ) : ℝ) := by
    rw [← Real.log_le_log_iff hbpos hpos, s13BlockFloor, Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  exact le_trans (Nat.cast_le.mp hreal) selRegime2_Hlo_le_two_x

/-- `2 · (N / 2^j) ≤ N` for `j ≥ 1`. -/
theorem two_mul_div_two_pow_le (N j : ℕ) (hj : 1 ≤ j) :
    2 * ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) ≤ (N : ℝ) := by
  have h2 : (2 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) 2
  have hpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  rw [mul_div_assoc', div_le_iff₀ hpos]
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- `1 ≤ doorRowFloor 2 = 2^38`. -/
theorem one_le_doorRowFloor_two : 1 ≤ doorRowFloor 2 := by
  unfold doorRowFloor
  rw [adoor_two]
  norm_num

/-- `s13CapGrid_all` USED at the socket of `selRegime2`, `c_s = 1`, `T = (A + s)/2^j`. -/
theorem s13CapGrid_all_at :
    type_of% (s13CapGrid_all (cs := 1) (by norm_num) le_rfl selRegime2_loglogFloor50
      selRegime2_socket selRegime2_block_le le_rfl
      (two_mul_div_two_pow_le _ _ one_le_doorRowFloor_two)) :=
  s13CapGrid_all (cs := 1) (by norm_num) le_rfl selRegime2_loglogFloor50
    selRegime2_socket selRegime2_block_le le_rfl
    (two_mul_div_two_pow_le _ _ one_le_doorRowFloor_two)

/-- The log door's `Q₂` against `N_d = 2x` in `selRegime2`: `Adoor 2 = AdoorL 2 = 2^37`. -/
theorem selRegime2_hQ2reg_door :
    Real.log ((calQK (Adoor 2) (3072 * 2) 2 2 : ℕ) : ℝ)
      ≤ Real.sqrt (Real.log (((2 * selRegime2.x : ℕ)) : ℝ)) := by
  rw [adoor_two, ← adoorL_two]
  exact selRegime2_hQ2reg

/-- `s13CapFloor_all` USED at the socket of `selRegime2`, `N_d = A = 2x`, `T_ann = N_d/2^j`,
`T₀ = K_q = 0`, `K_s = 1`. -/
theorem s13CapFloor_all_at :
    type_of% (s13CapFloor_all (T₀ := 0) (Kq := 0) (Ks := 1) selRegime2_loglogFloor50
      selRegime2_socket (by norm_num) le_rfl le_rfl selRegime2_hQ2reg_door (by positivity)
      (by positivity) exp_neg_hundred_le_one) :=
  s13CapFloor_all (T₀ := 0) (Kq := 0) (Ks := 1) selRegime2_loglogFloor50
    selRegime2_socket (by norm_num) le_rfl le_rfl selRegime2_hQ2reg_door (by positivity)
    (by positivity) exp_neg_hundred_le_one

/-- `s13CapFloor_all_L` USED at the same point, at the linear door. -/
theorem s13CapFloor_all_L_at :
    type_of% (s13CapFloor_all_L (T₀ := 0) (Kq := 0) (Ks := 1) selRegime2_loglogFloor50
      selRegime2_socket (by norm_num) le_rfl le_rfl selRegime2_hQ2reg (by positivity)
      (by positivity) exp_neg_hundred_le_one) :=
  s13CapFloor_all_L (T₀ := 0) (Kq := 0) (Ks := 1) selRegime2_loglogFloor50
    selRegime2_socket (by norm_num) le_rfl le_rfl selRegime2_hQ2reg (by positivity)
    (by positivity) exp_neg_hundred_le_one

/-- `s15_gRows_const_at_socket_flat_doorL` USED at the frame's linear socket, `ρ = 1`, with the
frame's own budget lines. -/
theorem s15_gRows_const_at_socket_flat_doorL_at :
    type_of% (s15_gRows_const_at_socket_flat_doorL (ρ := 1) frame_loglogFloor50 frame_socketL
      (by norm_num) one_pos le_rfl frame_htow (by norm_num)
      (by have h := frame_hlvl_L; rw [Real.log_one] at h ⊢; linarith) frame_hp2_L) :=
  s15_gRows_const_at_socket_flat_doorL (ρ := 1) frame_loglogFloor50 frame_socketL
    (by norm_num) one_pos le_rfl frame_htow (by norm_num)
    (by have h := frame_hlvl_L; rw [Real.log_one] at h ⊢; linarith) frame_hp2_L

/-! ## Row 539: the cofactor-ball residual rows at `tannGate_witness` -/

/-- `log X = 1024` at `X = e^{1024}`, and `2 ≤ X`. -/
theorem two_le_exp1024 : (2 : ℝ) ≤ Real.exp 1024 := by
  have := Real.add_one_le_exp 1024
  linarith

/-- `(log e^{1024})^{−ρ₂₉₃} ≠ 0`. -/
theorem logX1024_rpow_ne : Real.log (Real.exp 1024) ^ (-rho293) ≠ 0 := by
  rw [Real.log_exp]
  exact (Real.rpow_pos_of_pos (by norm_num) _).ne'

/-- `Rbd_grade_refuted` USED at `tannGate_witness`, `D_max = T_ann`, `Y_max = 1`, `k_min = 2`,
`R = 1`, `C_R = 0`, `c_g = C_b = 0`. -/
theorem Rbd_grade_refuted_at :
    type_of% (Rbd_grade_refuted (cg := 0) (Cb := 0) (Ymax := 1) (kmin := 2) (Rrad := 1)
      (CR := 0) tannGate_witness le_rfl le_rfl (by norm_num) two_le_exp1024 one_pos
      (by rw [Real.log_exp]; have := ballSupC_pos; positivity)) :=
  Rbd_grade_refuted (cg := 0) (Cb := 0) (Ymax := 1) (kmin := 2) (Rrad := 1)
    (CR := 0) tannGate_witness le_rfl le_rfl (by norm_num) two_le_exp1024 one_pos
    (by rw [Real.log_exp]; have := ballSupC_pos; positivity)

/-- `Rbd_and_Cq_gates_collide` USED at the same point, `C_q = 0`, and `C_R` the ratio that
makes the residual bound an equality. -/
theorem Rbd_and_Cq_gates_collide_at :
    type_of% (Rbd_and_Cq_gates_collide (cg := 0) (Cb := 0) (Ymax := 1) (kmin := 2) (Rrad := 1)
      (Cq := 0)
      (CR := cofactorRbd 0 0 (Real.exp 1024) theta293 2 1 (Real.exp 1024 / 1024 + 1) 1
        / Real.log (Real.exp 1024) ^ (-rho293))
      tannGate_witness le_rfl le_rfl (by norm_num) two_le_exp1024 one_pos le_rfl
      (le_of_eq (div_mul_cancel₀ _ logX1024_rpow_ne).symm)
      (by rw [Real.log_exp]; simp only [mul_zero, zero_mul]; positivity)) :=
  Rbd_and_Cq_gates_collide (cg := 0) (Cb := 0) (Ymax := 1) (kmin := 2) (Rrad := 1)
    (Cq := 0)
    (CR := cofactorRbd 0 0 (Real.exp 1024) theta293 2 1 (Real.exp 1024 / 1024 + 1) 1
      / Real.log (Real.exp 1024) ^ (-rho293))
    tannGate_witness le_rfl le_rfl (by norm_num) two_le_exp1024 one_pos le_rfl
    (le_of_eq (div_mul_cancel₀ _ logX1024_rpow_ne).symm)
    (by rw [Real.log_exp]; simp only [mul_zero, zero_mul]; positivity)

/-! ## Row 539: HB's Lemma 2 at the trivial character -/

/-- The empty set has coprime support. -/
theorem coprimeSupport_empty (q : ℕ) : Salt.HB.CoprimeSupport q ∅ := by
  intro n hn
  simp at hn

/-- `HB.hb_lemma2_at_hb_rate` USED at the trivial character mod `1`, `A = ∅`, `N = 1`,
`ℓ = L = 1`, `C_main = x = z₀ = A_exp = 0`; `junk` and `K` are the exact slacks. -/
theorem hb_lemma2_at_hb_rate_at :
    type_of% (Salt.HB.hb_lemma2_at_hb_rate (1 : DirichletCharacter ℂ 1) (one_pow 2)
      (coprimeSupport_empty 1) 0 (N := 1) 0 0 0
      (Salt.HB.overshootMajorant (1 : DirichletCharacter ℂ 1) ∅)
      (Lparam := 1) (ell := 1) (K := Salt.HB.twistedMertens (1 : DirichletCharacter ℂ 1) 1 / 2)
      le_rfl one_pos (by simp) (by simp)
      (le_of_eq (by simp only [Nat.cast_one, Real.log_one, Real.sqrt_one]; ring))) :=
  Salt.HB.hb_lemma2_at_hb_rate (1 : DirichletCharacter ℂ 1) (one_pow 2)
    (coprimeSupport_empty 1) 0 (N := 1) 0 0 0
    (Salt.HB.overshootMajorant (1 : DirichletCharacter ℂ 1) ∅)
    (Lparam := 1) (ell := 1) (K := Salt.HB.twistedMertens (1 : DirichletCharacter ℂ 1) 1 / 2)
    le_rfl one_pos (by simp) (by simp)
    (le_of_eq (by simp only [Nat.cast_one, Real.log_one, Real.sqrt_one]; ring))

/-! ## Row 539: the χ-summed free row at its trivial grade

`chiFreeRowSq_le_of_chiSummed` has one premise, the bundle. The twelve "side hypotheses" row 534
counted are the binders of its conclusion (`∀ H, R.Hlo ≤ H → …`), which a use does not
instantiate. -/

/-- `chiFreeRowSq_le_of_chiSummed` USED at `m4_chiSummedFreeRow_trivial`, the frame regime,
`M = 1`. -/
theorem chiFreeRowSq_le_of_chiSummed_at :
    type_of% (chiFreeRowSq_le_of_chiSummed (m4_chiSummedFreeRow_trivial frameRegime 1)) :=
  chiFreeRowSq_le_of_chiSummed (m4_chiSummedFreeRow_trivial frameRegime 1)

/-- `chiFreeRowSq_le_of_chiSummed_gk` USED at the same point, `K = 1`. -/
theorem chiFreeRowSq_le_of_chiSummed_gk_at :
    type_of% (chiFreeRowSq_le_of_chiSummed_gk 1 (m4_chiSummedFreeRow_trivial_gk 1 frameRegime 1)) :=
  chiFreeRowSq_le_of_chiSummed_gk 1 (m4_chiSummedFreeRow_trivial_gk 1 frameRegime 1)

/-! ## Row 538: the graded balance at the empty polynomial -/

/-- At `N = 0` the Dirichlet polynomial is the empty sum, so the integral is `0`. -/
theorem hUG_zero_integral :
    (∫ t in (seamAnn (Real.exp 1024) (Real.exp 1024 / 1024) \ seamBall (Real.exp 1024) 0) ∩
        UsetG (fun _ => (0 : ℂ)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0,
        ‖spoly 0 (fun _ => (0 : ℂ)) t‖ ^ 2)
      ≤ 2 * ((Real.exp 1024 / 1024 / Real.exp 1024 + 1)
        * (Real.log (Real.exp 1024)) ^ (-theta293 + 0)) := by
  have h0 : ∀ t : ℝ, spoly 0 (fun _ => (0 : ℂ)) t = 0 := fun t => by simp [spoly]
  simp only [h0, norm_zero]
  rw [Real.log_exp]
  have hz : ∫ _t in (seamAnn (Real.exp 1024) (Real.exp 1024 / 1024) \
      seamBall (Real.exp 1024) 0) ∩
        UsetG (fun _ => (0 : ℂ)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0,
        (0 : ℝ) ^ 2 = 0 := by simp
  rw [hz]
  positivity

/-- `hUG_balance_beats_door` USED at `tannGate_witness`, the empty polynomial (`N = 0`),
`ε = 0`. -/
theorem hUG_balance_beats_door_at :
    type_of% (hUG_balance_beats_door (fun _ => 0) (fun _ => 0) 0 (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) 0 (Real.exp 1024) (Real.exp 1024 / 1024) 0 0 (by norm_num)
      (by rw [Real.log_exp]; norm_num) (Real.exp_pos 1024) tannGate_witness hUG_zero_integral) :=
  hUG_balance_beats_door (fun _ => 0) (fun _ => 0) 0 (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) 0 (Real.exp 1024) (Real.exp 1024 / 1024) 0 0 (by norm_num)
    (by rw [Real.log_exp]; norm_num) (Real.exp_pos 1024) tannGate_witness hUG_zero_integral

/-! ## Row 538: the free shift block at the constant row datum `4` -/

/-- `m4_freeShiftBlock_at` USED at `m4RowDatumAt_four`, `M = H = q = 1`, `L = A = 4`, `B = 0`. -/
theorem m4_freeShiftBlock_at_at :
    type_of% (m4_freeShiftBlock_at (B := 0) (by norm_num) le_rfl (by norm_num)
      (m4RowDatumAt_four 1 1 4 (1 : DirichletCharacter ℂ 1) 4)) :=
  m4_freeShiftBlock_at (B := 0) (by norm_num) le_rfl (by norm_num)
    (m4RowDatumAt_four 1 1 4 (1 : DirichletCharacter ℂ 1) 4)

/-- `m4_freeShiftBlock_at_gk` USED at the same point, `K = 1`. -/
theorem m4_freeShiftBlock_at_gk_at :
    type_of% (m4_freeShiftBlock_at_gk 1 (B := 0) (by norm_num) le_rfl (by norm_num)
      (m4RowDatumAt_gk_four 1 1 1 4 (1 : DirichletCharacter ℂ 1) 4)) :=
  m4_freeShiftBlock_at_gk 1 (B := 0) (by norm_num) le_rfl (by norm_num)
    (m4RowDatumAt_gk_four 1 1 1 4 (1 : DirichletCharacter ℂ 1) 4)

/-- `m4_freeShiftBlock_at_L` USED at the same point. -/
theorem m4_freeShiftBlock_at_L_at :
    type_of% (m4_freeShiftBlock_at_L (B := 0) (by norm_num) le_rfl (by norm_num)
      (m4RowDatumAt_L_four 1 1 4 (1 : DirichletCharacter ℂ 1) 4)) :=
  m4_freeShiftBlock_at_L (B := 0) (by norm_num) le_rfl (by norm_num)
    (m4RowDatumAt_L_four 1 1 4 (1 : DirichletCharacter ℂ 1) 4)

/-- `m4_freeShiftBlock_at_L_gk` USED at the same point, `K = 1`. -/
theorem m4_freeShiftBlock_at_L_gk_at :
    type_of% (m4_freeShiftBlock_at_L_gk 1 (B := 0) (by norm_num) le_rfl (by norm_num)
      (m4RowDatumAt_L_gk_four 1 1 1 4 (1 : DirichletCharacter ℂ 1) 4)) :=
  m4_freeShiftBlock_at_L_gk 1 (B := 0) (by norm_num) le_rfl (by norm_num)
    (m4RowDatumAt_L_gk_four 1 1 1 4 (1 : DirichletCharacter ℂ 1) 4)


/-! ## Row 546: the eight points whose conclusions still open with binders

Seven `…_at` theorems above, and `EH_zero` in `Salt/MR/JointWitnesses.lean`, state a conclusion that
still begins with binders, so each is itself a theorem with a hypothesis, and the vacuity census
(tier B) asks for a use of each:

- `m4_freeShiftBlock_at_at` and its `_gk`, `_L`, `_L_gk` twins open with `j ≤ log₂ 4`,
  `s ≤ 4`; the point is the top of each range, `j = log₂ 4`, `s = 4`.
- `chiFreeRowSq_le_of_chiSummed_at` and `_gk_at` open with `H, L, q, χ, j, A, s` and twelve
  side conditions; the point is `H = H₋`, `L = 0`, `q = 1`, `χ = 1`, `j = 0`, `A = x`, `s = 0`
  of `frameRegime`.
- `s13_smallGradeFits_of_MSelect'_L_at` opens with `H ∈ [H₋, H₊]`; the point is `H = H₋` of
  `selRegime2`.
- `EH_zero` states `EH 0 = ∀ A > 0, …`; the point is `A = 1`.

At the χ point the side conditions hold because `H₋ ≤ H₊ ≤ x/ω ≤ x` (`hHlohi`, `hheadroom`):
so `√H₋ ≤ H₋ ≤ x`, and `16·ω·arcDen 12 H₋ ≥ 1` (`ω ≥ 2`, `H₋ ≥ 4·10⁶ ≥ 3`) gives
`x ≤ 16·ω·arcDen 12 H₋·x`. The four free-shift-block points remain degenerate as their parents are
(`Ioc (4 + s) (0 + s)` is empty). Each use shows only that the binders can be met together. -/

/-- The frame regime's floor sits under its outer scale: `H₋ ≤ H₊ ≤ x/ω ≤ x`. -/
theorem frameRegime_Hlo_le_x : frameRegime.Hlo ≤ frameRegime.x :=
  frameRegime.hHlohi.trans (frameRegime.hheadroom.trans (Nat.div_le_self _ _))

/-- `1 ≤ arcDen 12 H₋` at the frame regime (`H₋ ≥ 4·10⁶`), with `1` cast from `ℕ`. -/
theorem frameRegime_one_le_arcDen : ((1 : ℕ) : ℝ) ≤ arcDen 12 frameRegime.Hlo := by
  rw [Nat.cast_one]
  exact one_le_arcDen (by norm_num) (le_trans (by norm_num) frameRegime.hHlo_floor)

/-- `√H₋ ≤ x` at the frame regime. -/
theorem frameRegime_sqrt_Hlo_le_x : √(frameRegime.Hlo : ℝ) ≤ (frameRegime.x : ℝ) := by
  have hHx : (frameRegime.Hlo : ℝ) ≤ frameRegime.x := by exact_mod_cast frameRegime_Hlo_le_x
  have hx1 : (1 : ℝ) ≤ frameRegime.x := by exact_mod_cast le_trans (by norm_num) frameRegime.hx
  exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)

/-- `x ≤ 16·ω·arcDen 12 H₋·x` at the frame regime. -/
theorem frameRegime_x_le_arc :
    (frameRegime.x : ℝ) ≤ 16 * (frameRegime.ω : ℝ) * arcDen 12 frameRegime.Hlo * frameRegime.x := by
  have hω : (2 : ℝ) ≤ frameRegime.ω := by exact_mod_cast frameRegime.hω
  have ha : (1 : ℝ) ≤ arcDen 12 frameRegime.Hlo := by
    simpa using frameRegime_one_le_arcDen
  have hx0 : (0 : ℝ) ≤ frameRegime.x := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 16 * (frameRegime.ω : ℝ) * arcDen 12 frameRegime.Hlo := by nlinarith
  nlinarith

/-- `x ≤ 2x`, the top of the `A`-range at `A = x`. -/
theorem frameRegime_x_le_two_x : (frameRegime.x : ℝ) ≤ 2 * (frameRegime.x : ℝ) := by
  have hx0 : (0 : ℝ) ≤ frameRegime.x := Nat.cast_nonneg _
  linarith

/-- `m4_freeShiftBlock_at_at` USED at the top of its ranges, `j = log₂ 4`, `s = 4`. -/
theorem m4_freeShiftBlock_at_at_at :
    type_of% (m4_freeShiftBlock_at_at (Nat.log 2 4) le_rfl 4 le_rfl) :=
  m4_freeShiftBlock_at_at (Nat.log 2 4) le_rfl 4 le_rfl

/-- `m4_freeShiftBlock_at_gk_at` USED at the same point. -/
theorem m4_freeShiftBlock_at_gk_at_at :
    type_of% (m4_freeShiftBlock_at_gk_at (Nat.log 2 4) le_rfl 4 le_rfl) :=
  m4_freeShiftBlock_at_gk_at (Nat.log 2 4) le_rfl 4 le_rfl

/-- `m4_freeShiftBlock_at_L_at` USED at the same point. -/
theorem m4_freeShiftBlock_at_L_at_at :
    type_of% (m4_freeShiftBlock_at_L_at (Nat.log 2 4) le_rfl 4 le_rfl) :=
  m4_freeShiftBlock_at_L_at (Nat.log 2 4) le_rfl 4 le_rfl

/-- `m4_freeShiftBlock_at_L_gk_at` USED at the same point. -/
theorem m4_freeShiftBlock_at_L_gk_at_at :
    type_of% (m4_freeShiftBlock_at_L_gk_at (Nat.log 2 4) le_rfl 4 le_rfl) :=
  m4_freeShiftBlock_at_L_gk_at (Nat.log 2 4) le_rfl 4 le_rfl

/-- `chiFreeRowSq_le_of_chiSummed_at` USED at `H = H₋`, `L = 0`, `q = 1`, `χ = 1`, `j = 0`,
`A = x`, `s = 0` of `frameRegime`. -/
theorem chiFreeRowSq_le_of_chiSummed_at_at :
    type_of% (chiFreeRowSq_le_of_chiSummed_at frameRegime.Hlo le_rfl frameRegime.hHlohi
      0 (Nat.zero_le _) 1 Nat.one_pos frameRegime_one_le_arcDen (1 : DirichletCharacter ℂ 1)
      0 (Nat.zero_le _) frameRegime.x (lt_of_lt_of_le (by norm_num) frameRegime.hx)
      (le_trans (by norm_num) frameRegime.hx) frameRegime_sqrt_Hlo_le_x frameRegime_x_le_arc
      frameRegime_x_le_two_x 0 le_rfl) :=
  chiFreeRowSq_le_of_chiSummed_at frameRegime.Hlo le_rfl frameRegime.hHlohi
    0 (Nat.zero_le _) 1 Nat.one_pos frameRegime_one_le_arcDen (1 : DirichletCharacter ℂ 1)
    0 (Nat.zero_le _) frameRegime.x (lt_of_lt_of_le (by norm_num) frameRegime.hx)
    (le_trans (by norm_num) frameRegime.hx) frameRegime_sqrt_Hlo_le_x frameRegime_x_le_arc
    frameRegime_x_le_two_x 0 le_rfl

/-- `chiFreeRowSq_le_of_chiSummed_gk_at` USED at the same point. -/
theorem chiFreeRowSq_le_of_chiSummed_gk_at_at :
    type_of% (chiFreeRowSq_le_of_chiSummed_gk_at frameRegime.Hlo le_rfl frameRegime.hHlohi
      0 (Nat.zero_le _) 1 Nat.one_pos frameRegime_one_le_arcDen (1 : DirichletCharacter ℂ 1)
      0 (Nat.zero_le _) frameRegime.x (lt_of_lt_of_le (by norm_num) frameRegime.hx)
      (le_trans (by norm_num) frameRegime.hx) frameRegime_sqrt_Hlo_le_x frameRegime_x_le_arc
      frameRegime_x_le_two_x 0 le_rfl) :=
  chiFreeRowSq_le_of_chiSummed_gk_at frameRegime.Hlo le_rfl frameRegime.hHlohi
    0 (Nat.zero_le _) 1 Nat.one_pos frameRegime_one_le_arcDen (1 : DirichletCharacter ℂ 1)
    0 (Nat.zero_le _) frameRegime.x (lt_of_lt_of_le (by norm_num) frameRegime.hx)
    (le_trans (by norm_num) frameRegime.hx) frameRegime_sqrt_Hlo_le_x frameRegime_x_le_arc
    frameRegime_x_le_two_x 0 le_rfl

/-- `s13_smallGradeFits_of_MSelect'_L_at` USED at `H = H₋` of `selRegime2`. -/
theorem s13_smallGradeFits_of_MSelect'_L_at_at :
    type_of% (s13_smallGradeFits_of_MSelect'_L_at selRegime2.Hlo le_rfl selRegime2.hHlohi) :=
  s13_smallGradeFits_of_MSelect'_L_at selRegime2.Hlo le_rfl selRegime2.hHlohi

/-- `EH_zero` USED at `A = 1`: some constant `C` bounds the level-zero sum against
`x/log x`. -/
theorem EH_zero_at : type_of% (EH_zero 1 one_pos) :=
  EH_zero 1 one_pos

end Salt.MR

#audit_axioms Salt.MR.TannGate_mono_at Salt.MR.neutrality_rate_at
  Salt.MR.s13_g2_jfloor_of_MSelect'_L_at Salt.MR.s13_gate8_of_MSelect'_L_at
  Salt.MR.s14_p2_in_logs_L_at Salt.MR.zRough_oddOmega_infinite_of_affSupply_primorial_at
  Salt.MR.a2DoorGrade_pool_priced_gk_at Salt.MR.eval_FpolyM_abs_le_at
  Salt.MR.lamTildeGen_sub_support_classification_at
  Salt.MR.flat_conditional_uniform_win_ceiling_kwide_khoist_h_at
  Salt.MR.logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_khoist_h_at

#audit_axioms Salt.MR.flat_capstone_uniform_win_ceiling_h_at
  Salt.MR.s13_smallGradeFits_of_MSelect'_L_at Salt.MR.s13_abs8640_at_exponent_at
  Salt.MR.capfloor_floor4_of_sharp_at Salt.MR.door_absWindowSum_sq_le_dyadic_at
  Salt.MR.nearRatTight_dilate_door_at Salt.MR.chi_floor_real_uniform_at
  Salt.MR.mrtA3_first_summand_le_of_bands_ambient_at Salt.MR.mrtA3_first_summand_le_of_floor_at
  Salt.MR.strideDoor_zero_level_g12b_at

#audit_axioms Salt.MR.chi_floor_real_door_at Salt.MR.chi_floor_real_door_12_at
  Salt.MR.capfloor_floor4_of_design_at Salt.MR.eps_pool_const_pos_at_socket_flat_at
  Salt.MR.hUG_balance_beats_door_at Salt.MR.m4_freeShiftBlock_at_at
  Salt.MR.m4_freeShiftBlock_at_gk_at Salt.MR.m4_freeShiftBlock_at_L_at
  Salt.MR.m4_freeShiftBlock_at_L_gk_at

#audit_axioms Salt.MR.eps_pool_const_pos_at_socket_at Salt.MR.capfloor_QTann_L_at
  Salt.MR.capfloor_kappa30Q_L_at Salt.MR.s13CapGrid_all_at Salt.MR.s13CapFloor_all_at
  Salt.MR.s13CapFloor_all_L_at Salt.MR.s15_gRows_const_at_socket_flat_doorL_at

#audit_axioms Salt.MR.Rbd_grade_refuted_at Salt.MR.Rbd_and_Cq_gates_collide_at
  Salt.MR.hb_lemma2_at_hb_rate_at Salt.MR.chiFreeRowSq_le_of_chiSummed_at
  Salt.MR.chiFreeRowSq_le_of_chiSummed_gk_at

#audit_axioms Salt.MR.frameRegime_Hlo_le_x Salt.MR.frameRegime_one_le_arcDen
  Salt.MR.frameRegime_sqrt_Hlo_le_x Salt.MR.frameRegime_x_le_arc Salt.MR.frameRegime_x_le_two_x
  Salt.MR.m4_freeShiftBlock_at_at_at Salt.MR.m4_freeShiftBlock_at_gk_at_at
  Salt.MR.m4_freeShiftBlock_at_L_at_at Salt.MR.m4_freeShiftBlock_at_L_gk_at_at
  Salt.MR.chiFreeRowSq_le_of_chiSummed_at_at Salt.MR.chiFreeRowSq_le_of_chiSummed_gk_at_at
  Salt.MR.s13_smallGradeFits_of_MSelect'_L_at_at Salt.MR.EH_zero_at
