/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Chen.GlueFinal
import Salt.Entropy.Chowla.TowerExport
import Salt.HB.L2cGlue
import Salt.MR.ArithPageLinear
import Salt.MR.DoorFloor1500
import Salt.MR.FarL2
import Salt.MR.FarStar
import Salt.MR.HalaszCore
import Salt.MR.M4ArithPage
import Salt.MR.M4ArithPool
import Salt.MR.M4DoorL2
import Salt.MR.M4Dyadic
import Salt.MR.M4WaveClosed
import Salt.MR.MRTPort
import Salt.MR.MRTPropA3
import Salt.MR.MWindowExtend
import Salt.MR.PinFamily2
import Salt.MR.S12FuseCompose
import Salt.MR.S13CapGateLinearLH
import Salt.MR.S16ComposeLH
import Salt.MR.S16FlatTerminalLinearH
import Salt.MR.S16ProducersH
import Salt.MR.SieveGlue
import Salt.MR.StrideGradeReach
import Salt.MR.T0BandCapFree
import Salt.MR.ThmA2Open
import Salt.MR.TierSBridge
import Salt.MR.USetPins
import Salt.MR.VanDerCorput
import Salt.Maynard.FrontierFinal
import Salt.MR.S12Compose
import Salt.MR.VacuityWitnesses

/-!
# Joint points for orphan theorems at a numeric point, continued (O114 row 548)

The second leaf of `Salt/MR/JointWitnessesPoint.lean`, in the same form. Each `…_at` USES a
theorem that had no use in the corpus, at a point where its hypotheses hold together, in the
sense of `Salt/MR/JointWitnesses.lean`: the use shows that the hypotheses are jointly
satisfiable, and nothing more.

| theorem used | the point |
|---|---|
| `m4_closure_fuse_zero'_const_nonneg_H_L_gk_ceiling` | `h = 1`, `K = 0` |
| `far_price_floor_16` | `X = exp 1`, `L = 1` |
| `logChowla2_ineffective_v3_h` | `h = 1`, `A₀ = 0` |
| `cfb_floor_clears_gate`, `plog_floor_clears_gate` | `K = q = 0`, `X = 0` (every `log` is `0`) |
| `mrt_exponent_gap_at_Y` | `X = exp 2`, `ε = 0` |
| `renormalise_error_logpower_stronger` | `X = exp 1` |
| `m4DecayGrade_le_debit` | `X = exp 1`, `C₁ = K = 0`, `q = 0` |
| `h_le_exp_seven` | `h = 1` |
| `band_Hhi_unbounded_g12b`, `band_roof_unbounded_g12b` | `a = h = 1`, `M = 0` |
| `log_le_of_Jdef` | `X = 0`, `Q = 1` |
| `offdiag_int_bound` | `θ = 1`, `T = 0` |
| `caseAS2_absorbs_E_slot` | `W = exp 32768`, `c = C_b = M = C_E = 0` |
| `W_first_arm` | `H = exp 1`, `L = (log H)^1500` |
| `W_second_arm_of_scale` | `H = exp 36000000` |
| `five_le_loglog_transfer` | `X = (exp (exp 5))²`, `X' = √X`, `h = 2` |
| `seamGateRstar_le_two_mul` | `X = exp 8192`, `T = 0` |
| `loglog_sub_log_two_le` | `X = X' = 2`, `D = 1` |
| `two_le_H83` | `θ = 1`, `X = exp (exp (log 2))` |
| `hreg_of_small_h` | `Q = c = h_w = 1`, `X = exp (100²)` |
| `parseval_a3_join` | `X = exp 1`, `h = Q₁ = 1`, `T = X/h`, every other datum `0` |
| `capeps_Pbig_h` | `u = 10^21`, `μ = exp (u/2)` |
| `mrtA5_epsilon_ceiling`, `mrtA5_epsilon_ceiling34` | `ε = 1/10⁴`, with `π > 3.14` |
| `socketBlock_strip` | `U = 1`, `u = 1` (`1 ≤ 27π`) |
| `doorGrade_summand3_priced_rho_pool_of_decay` | `H = 0`, `X = exp (exp 6600)`, `π₀ = 0`, `ρ = 1` |
| `m4_fuse_ceil_at_sock` | `δ₀ = K = 1`, `H = H₋` of `frameRegime` |
| `hArcDen_mul_strataResidualH_sq_le` | `h = 1`, `H = H₋` of `frameRegime` |
| `m4_arith_rs_ceiling_met_rhoH_two` | `ρ = 1`, `δ₀ = 400`, `H = H₋` of `frameRegime` |
| `m4_doorL2_socket_ceiling_at_sock` | `δ_sock = 1`, `H = H₋` of `frameRegime` |
| `Entropy.Chowla.towerW_sub_eq_log_div` | `B = H₋` of `frameRegime`, `J = 0` |
| `s15ArmH_log_le_g14` | `h = δ₀ = K_c = 1`, `H_hi = H₋` of `frameRegime`, `ω = 0` |
| `m4_arith_anchor_of_C1`, `_rho_L` | `M = 2^2483` (`Nat.log 2 M = 2483`), `H = 0`, `ρ = 1` |
| `Maynard.k18_ge_five` | `k = 2^433` (`433·log 2 > 300`) |
| `Chen.habs_row` | `x = ⌈exp 4000⌉₊`, `D = 0`, `L = 0` |
| `HB.glue_scale` | `x = ⌈exp (20⁶)⌉₊` |
-/

namespace Salt.MR

/-! ## Batch 3: small points, and reals set to `exp c` -/

/-- `m4_closure_fuse_zero'_const_nonneg_H_L_gk_ceiling` USED at `h = 1`, `K = 0`. -/
theorem m4_closure_fuse_zero'_const_nonneg_H_L_gk_ceiling_at :
    type_of% (m4_closure_fuse_zero'_const_nonneg_H_L_gk_ceiling 1 one_pos (by norm_num) 0
      (Nat.zero_le _)) :=
  m4_closure_fuse_zero'_const_nonneg_H_L_gk_ceiling 1 one_pos (by norm_num) 0 (Nat.zero_le _)

/-- `far_price_floor_16` USED at `X = exp 1`, `L = 1`. -/
theorem far_price_floor_16_at :
    type_of% (far_price_floor_16 (X := Real.exp 1) (L := 1) le_rfl
      (by rw [Real.log_exp]; norm_num)) :=
  far_price_floor_16 (X := Real.exp 1) (L := 1) le_rfl (by rw [Real.log_exp]; norm_num)

/-- `logChowla2_ineffective_v3_h` USED at `h = 1`, `A₀ = 0`. -/
theorem logChowla2_ineffective_v3_h_at :
    type_of% (logChowla2_ineffective_v3_h 1 one_pos (by norm_num) 0) :=
  logChowla2_ineffective_v3_h 1 one_pos (by norm_num) 0

/-- `cfb_floor_clears_gate` USED at `K = 0`, `q = 0`, `X = 0` (every `log` is `0`). -/
theorem cfb_floor_clears_gate_at :
    type_of% (cfb_floor_clears_gate (K := 0) (q := 0) (X := 0) (by simp) (by simp)) :=
  cfb_floor_clears_gate (K := 0) (q := 0) (X := 0) (by simp) (by simp)

/-- `mrt_exponent_gap_at_Y` USED at `X = exp 2`, `ε = 0`. -/
theorem mrt_exponent_gap_at_Y_at :
    type_of% (mrt_exponent_gap_at_Y (Real.exp 2) 0 (by rw [Real.log_exp]; norm_num)) :=
  mrt_exponent_gap_at_Y (Real.exp 2) 0 (by rw [Real.log_exp]; norm_num)

/-- `renormalise_error_logpower_stronger` USED at `X = exp 1`. -/
theorem renormalise_error_logpower_stronger_at :
    type_of% (renormalise_error_logpower_stronger (X := Real.exp 1) le_rfl) :=
  renormalise_error_logpower_stronger (X := Real.exp 1) le_rfl

/-- `m4DecayGrade_le_debit` USED at `X = exp 1`, `C₁ = K = 0`, `q = 0`. -/
theorem m4DecayGrade_le_debit_at :
    type_of% (m4DecayGrade_le_debit (X := Real.exp 1) (C₁ := 0) (K := 0) (q := 0)
      (Real.log_exp 1).ge) :=
  m4DecayGrade_le_debit (X := Real.exp 1) (C₁ := 0) (K := 0) (q := 0) (Real.log_exp 1).ge

/-- `h_le_exp_seven` USED at `h = 1`. -/
theorem h_le_exp_seven_at :
    type_of% (h_le_exp_seven (h := 1) one_pos (by norm_num)) :=
  h_le_exp_seven (h := 1) one_pos (by norm_num)

/-- `band_Hhi_unbounded_g12b` USED at `a = h = 1`, `M = 0`. -/
theorem band_Hhi_unbounded_g12b_at :
    type_of% (band_Hhi_unbounded_g12b 1 1 one_pos one_pos (by norm_num) (by norm_num) 0) :=
  band_Hhi_unbounded_g12b 1 1 one_pos one_pos (by norm_num) (by norm_num) 0

/-- `band_roof_unbounded_g12b` USED at `a = h = 1`, `M = 0`. -/
theorem band_roof_unbounded_g12b_at :
    type_of% (band_roof_unbounded_g12b 1 1 one_pos one_pos (by norm_num) (by norm_num) 0) :=
  band_roof_unbounded_g12b 1 1 one_pos one_pos (by norm_num) (by norm_num) 0

/-- `log_le_of_Jdef` USED at `X = 0`, `Q = 1`. -/
theorem log_le_of_Jdef_at :
    type_of% (log_le_of_Jdef 0 1 one_pos
      (by rw [Nat.cast_one]; exact Real.one_le_exp (Real.rpow_nonneg Real.log_zero.ge _))) :=
  log_le_of_Jdef 0 1 one_pos
    (by rw [Nat.cast_one]; exact Real.one_le_exp (Real.rpow_nonneg Real.log_zero.ge _))

/-- `plog_floor_clears_gate` USED at `K = 0`, `q = 0`, `X = 0` (every `log` is `0`). -/
theorem plog_floor_clears_gate_at :
    type_of% (plog_floor_clears_gate (K := 0) (q := 0) (X := 0) (by simp) (by simp)) :=
  plog_floor_clears_gate (K := 0) (q := 0) (X := 0) (by simp) (by simp)

/-- `offdiag_int_bound` USED at `θ = 1`, `T = 0`. -/
theorem offdiag_int_bound_at :
    type_of% (offdiag_int_bound 1 0 one_ne_zero) :=
  offdiag_int_bound 1 0 one_ne_zero

/-- `caseAS2_absorbs_E_slot` USED at `W = exp 32768`, `c = C_b = M = C_E = 0`. -/
theorem caseAS2_absorbs_E_slot_at :
    type_of% (caseAS2_absorbs_E_slot (c := 0) (Cb := 0) (M := 0) (W := Real.exp 32768) (C_E := 0)
      (Real.log_exp _).ge (by rw [Real.log_exp]; positivity)) :=
  caseAS2_absorbs_E_slot (c := 0) (Cb := 0) (M := 0) (W := Real.exp 32768) (C_E := 0)
    (Real.log_exp _).ge (by rw [Real.log_exp]; positivity)

/-- `W_first_arm` USED at `H = exp 1`, `L = (log H)^1500`. -/
theorem W_first_arm_at :
    type_of% (W_first_arm (H := Real.exp 1) (L := Real.log (Real.exp 1) ^ (1500 : ℕ))
      (Real.log_exp 1).ge le_rfl) :=
  W_first_arm (H := Real.exp 1) (L := Real.log (Real.exp 1) ^ (1500 : ℕ)) (Real.log_exp 1).ge
    le_rfl

/-- `W_second_arm_of_scale` USED at `H = exp 36000000`. -/
theorem W_second_arm_of_scale_at :
    type_of% (W_second_arm_of_scale (H := Real.exp 36000000) (Real.exp_pos _)
      (Real.log_exp _).ge) :=
  W_second_arm_of_scale (H := Real.exp 36000000) (Real.exp_pos _) (Real.log_exp _).ge

/-- `2·√((exp (exp 5))²)/2 = exp (exp 5)`. -/
theorem two_mul_sqrt_exp_exp_five_sq_div_two_pt :
    2 * Real.sqrt (Real.exp (Real.exp 5) ^ 2) / 2 = Real.exp (Real.exp 5) := by
  rw [Real.sqrt_sq (Real.exp_pos _).le]
  ring

/-- `five_le_loglog_transfer` USED at `X = (exp (exp 5))²`, `X' = √X`, `h = 2`. -/
theorem five_le_loglog_transfer_at :
    type_of% (five_le_loglog_transfer (X := Real.exp (Real.exp 5) ^ 2)
      (X' := Real.sqrt (Real.exp (Real.exp 5) ^ 2)) (h := 2) two_pos le_rfl
      (by rw [two_mul_sqrt_exp_exp_five_sq_div_two_pt, Real.log_exp]
          exact Real.one_le_exp (by norm_num))
      (le_of_eq (by rw [two_mul_sqrt_exp_exp_five_sq_div_two_pt, Real.log_exp, Real.log_exp]))) :=
  five_le_loglog_transfer (X := Real.exp (Real.exp 5) ^ 2)
    (X' := Real.sqrt (Real.exp (Real.exp 5) ^ 2)) (h := 2) two_pos le_rfl
    (by rw [two_mul_sqrt_exp_exp_five_sq_div_two_pt, Real.log_exp]
        exact Real.one_le_exp (by norm_num))
    (le_of_eq (by rw [two_mul_sqrt_exp_exp_five_sq_div_two_pt, Real.log_exp, Real.log_exp]))

/-- `seamGateRstar_le_two_mul` USED at `X = exp 8192`, `T = 0`. -/
theorem seamGateRstar_le_two_mul_at :
    type_of% (seamGateRstar_le_two_mul (X := Real.exp 8192) (T := 0) le_rfl
      (Real.exp_pos _).le) :=
  seamGateRstar_le_two_mul (X := Real.exp 8192) (T := 0) le_rfl (Real.exp_pos _).le

/-- `loglog_sub_log_two_le` USED at `X = X' = 2`, `D = 1`. -/
theorem loglog_sub_log_two_le_at :
    type_of% (loglog_sub_log_two_le (X := 2) (D := 1) (X' := 2) one_lt_two one_pos
      (by rw [Real.log_one, mul_zero]; exact Real.log_nonneg one_le_two) (by norm_num)) :=
  loglog_sub_log_two_le (X := 2) (D := 1) (X' := 2) one_lt_two one_pos
    (by rw [Real.log_one, mul_zero]; exact Real.log_nonneg one_le_two) (by norm_num)

/-- `two_le_H83` USED at `θ = 1`, `X = exp (exp (log 2 / 1))`. -/
theorem two_le_H83_at :
    type_of% (two_le_H83 (Real.exp (Real.exp (Real.log 2 / 1))) 1 one_pos (Real.log_exp _).ge) :=
  two_le_H83 (Real.exp (Real.exp (Real.log 2 / 1))) 1 one_pos (Real.log_exp _).ge

/-- `hreg_of_small_h` USED at `Q = c = h_w = 1`, `X = exp (100²)`. -/
theorem hreg_of_small_h_at :
    type_of% (hreg_of_small_h (Q := 1) (hw := 1) (c := 1) (X := Real.exp (100 ^ 2)) le_rfl le_rfl
      (by rw [Real.log_one]; norm_num) (by norm_num) (by rw [Real.log_exp]; norm_num)
      (le_of_eq (by rw [Real.log_exp, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]))) :=
  hreg_of_small_h (Q := 1) (hw := 1) (c := 1) (X := Real.exp (100 ^ 2)) le_rfl le_rfl
    (by rw [Real.log_one]; norm_num) (by norm_num) (by rw [Real.log_exp]; norm_num)
    (le_of_eq (by rw [Real.log_exp, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]))

/-- `parseval_a3_join` USED at `X = exp 1`, `h = Q₁ = 1`, `T = X/h`, every other datum `0`. -/
theorem parseval_a3_join_at :
    type_of% (parseval_a3_join (Bpar := 0) (Iband := 0) (Msup := 0) (GM := 0) (GP := 0)
      (X := Real.exp 1) (h := 1) (Q₁ := 1) (T := Real.exp 1 / 1) (Cpar := 0) (Cker := 0)
      le_rfl one_pos one_pos le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by simp) (by simp)
      (by simp)) :=
  parseval_a3_join (Bpar := 0) (Iband := 0) (Msup := 0) (GM := 0) (GP := 0)
    (X := Real.exp 1) (h := 1) (Q₁ := 1) (T := Real.exp 1 / 1) (Cpar := 0) (Cker := 0)
    le_rfl one_pos one_pos le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by simp) (by simp)
    (by simp)

/-- `capeps_Pbig_h` USED at `u = 10^21`, `μ = exp (u/2)`. -/
theorem capeps_Pbig_h_at :
    type_of% (capeps_Pbig_h (u := 10 ^ 21) (μ := Real.exp (10 ^ 21 / 2)) le_rfl
      (le_trans (by norm_num) (Real.add_one_le_exp _)) (Real.log_exp _).ge) :=
  capeps_Pbig_h (u := 10 ^ 21) (μ := Real.exp (10 ^ 21 / 2)) le_rfl
    (le_trans (by norm_num) (Real.add_one_le_exp _)) (Real.log_exp _).ge

/-! ## Batch 4: `π`, the frame regime's `ℕ` tower, `Nat.log` at `M = 2^2483`, and the huge `ℕ`s -/

/-- `1/(3π) < 50/471`, from `π > 3.14`. -/
theorem one_div_three_pi_lt_pt : 1 / (3 * Real.pi) < 50 / 471 := by
  have hπ : (157 : ℝ) / 50 < Real.pi := by
    have h := Real.pi_gt_d2
    norm_num at h
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `1/(4π) < 50/628`, from `π > 3.14`. -/
theorem one_div_four_pi_lt_pt : 1 / (4 * Real.pi) < 50 / 628 := by
  have hπ : (157 : ℝ) / 50 < Real.pi := by
    have h := Real.pi_gt_d2
    norm_num at h
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `mrtA5_epsilon_ceiling` USED at `ε = 1/10⁴`. -/
theorem mrtA5_epsilon_ceiling_at :
    type_of% (mrtA5_epsilon_ceiling (ε := 1 / 10000) (by norm_num)
      (by linarith [one_div_three_pi_lt_pt])) :=
  mrtA5_epsilon_ceiling (ε := 1 / 10000) (by norm_num) (by linarith [one_div_three_pi_lt_pt])

/-- `mrtA5_epsilon_ceiling34` USED at `ε = 1/10⁴`. -/
theorem mrtA5_epsilon_ceiling34_at :
    type_of% (mrtA5_epsilon_ceiling34 (ε := 1 / 10000) (by norm_num)
      (by linarith [one_div_four_pi_lt_pt])) :=
  mrtA5_epsilon_ceiling34 (ε := 1 / 10000) (by norm_num) (by linarith [one_div_four_pi_lt_pt])

/-- `socketBlock_strip` USED at `U = 1`, `u = 1`. -/
theorem socketBlock_strip_at :
    type_of% (socketBlock_strip 1 1 le_rfl (by norm_num)
      (by rw [Nat.cast_one, mul_one]; linarith [Real.pi_gt_three])) :=
  socketBlock_strip 1 1 le_rfl (by norm_num)
    (by rw [Nat.cast_one, mul_one]; linarith [Real.pi_gt_three])

/-- `doorGrade_summand3_priced_rho_pool_of_decay` USED at `H = 0`, `X = exp (exp 6600)`,
`π₀ = 0`, `ρ = 1`. -/
theorem doorGrade_summand3_priced_rho_pool_of_decay_at :
    type_of% (doorGrade_summand3_priced_rho_pool_of_decay (H := 0)
      (X := Real.exp (Real.exp 6600)) (π₀ := 0) (ρ := 1) one_pos
      (by rw [Real.log_exp]; exact Real.one_lt_exp_iff.mpr (by norm_num))
      (by rw [Real.log_exp]; positivity) (by rw [Real.log_exp, Real.log_exp]; simp)) :=
  doorGrade_summand3_priced_rho_pool_of_decay (H := 0)
    (X := Real.exp (Real.exp 6600)) (π₀ := 0) (ρ := 1) one_pos
    (by rw [Real.log_exp]; exact Real.one_lt_exp_iff.mpr (by norm_num))
    (by rw [Real.log_exp]; positivity) (by rw [Real.log_exp, Real.log_exp]; simp)

/-- `log log H₋ ≥ 50` in the frame regime. -/
theorem frameRegime_fifty_le_loglog_Hlo_pt :
    50 ≤ Real.log (Real.log ((frameRegime.Hlo : ℕ) : ℝ)) :=
  (regime_Hfloor_of_loglogFloor50 frame_loglogFloor50).2

/-- `m4_fuse_ceil_at_sock` USED at `δ₀ = K = 1`, `H = H₋` of the frame regime. -/
theorem m4_fuse_ceil_at_sock_at :
    type_of% (m4_fuse_ceil_at_sock (δ₀ := 1) (K := 1) one_pos one_pos (H := frameRegime.Hlo)
      (Real.log_natCast_nonneg _) frameRegime_fifty_le_loglog_Hlo_pt) :=
  m4_fuse_ceil_at_sock (δ₀ := 1) (K := 1) one_pos one_pos (H := frameRegime.Hlo)
    (Real.log_natCast_nonneg _) frameRegime_fifty_le_loglog_Hlo_pt

/-- `hArcDen_mul_strataResidualH_sq_le` USED at `h = 1`, `H = H₋` of the frame regime. -/
theorem hArcDen_mul_strataResidualH_sq_le_at :
    type_of% (hArcDen_mul_strataResidualH_sq_le (h := 1) (H := frameRegime.Hlo) one_pos
      (by norm_num) (Real.log_natCast_nonneg _) frameRegime_fifty_le_loglog_Hlo_pt) :=
  hArcDen_mul_strataResidualH_sq_le (h := 1) (H := frameRegime.Hlo) one_pos
    (by norm_num) (Real.log_natCast_nonneg _) frameRegime_fifty_le_loglog_Hlo_pt

/-- `m4_arith_rs_ceiling_met_rhoH_two` USED at `ρ = 1`, `δ₀ = 400`, `H = H₋` of the frame
regime. -/
theorem m4_arith_rs_ceiling_met_rhoH_two_at :
    type_of% (m4_arith_rs_ceiling_met_rhoH_two (ρ := 1) (δ₀ := 400) one_pos (by norm_num)
      (H := frameRegime.Hlo) (Real.log_natCast_nonneg _) frameRegime_fifty_le_loglog_Hlo_pt) :=
  m4_arith_rs_ceiling_met_rhoH_two (ρ := 1) (δ₀ := 400) one_pos (by norm_num)
    (H := frameRegime.Hlo) (Real.log_natCast_nonneg _) frameRegime_fifty_le_loglog_Hlo_pt

/-- `m4_doorL2_socket_ceiling_at_sock` USED at `δ_sock = 1`, `H = H₋` of the frame regime. -/
theorem m4_doorL2_socket_ceiling_at_sock_at :
    type_of% (m4_doorL2_socket_ceiling_at_sock (δsock := 1) one_ne_zero (H := frameRegime.Hlo)
      (Real.log_natCast_nonneg _) frameRegime_fifty_le_loglog_Hlo_pt) :=
  m4_doorL2_socket_ceiling_at_sock (δsock := 1) one_ne_zero (H := frameRegime.Hlo)
    (Real.log_natCast_nonneg _) frameRegime_fifty_le_loglog_Hlo_pt

/-- `Entropy.Chowla.towerW_sub_eq_log_div` USED at `B = H₋` of the frame regime, `J = 0`. -/
theorem towerW_sub_eq_log_div_at :
    type_of% (Salt.Entropy.Chowla.towerW_sub_eq_log_div (B := frameRegime.Hlo)
      frameRegime.hHlo_floor frameRegime_fifty_le_loglog_Hlo_pt 0) :=
  Salt.Entropy.Chowla.towerW_sub_eq_log_div (B := frameRegime.Hlo)
    frameRegime.hHlo_floor frameRegime_fifty_le_loglog_Hlo_pt 0

/-- `s15ArmH_log_le_g14` USED at `h = δ₀ = K_c = 1`, `H_hi = H₋` of the frame regime, `ω = 0`. -/
theorem s15ArmH_log_le_g14_at :
    type_of% (s15ArmH_log_le_g14 (h := 1) one_pos (by norm_num) (δ₀ := 1) (Kc := 1) one_pos
      (by norm_num) one_pos (one_le_pow₀ (by norm_num)) (Hhi := frameRegime.Hlo) (ω := 0)
      frameRegime.hHlo_floor frameRegime_fifty_le_loglog_Hlo_pt) :=
  s15ArmH_log_le_g14 (h := 1) one_pos (by norm_num) (δ₀ := 1) (Kc := 1) one_pos
    (by norm_num) one_pos (one_le_pow₀ (by norm_num)) (Hhi := frameRegime.Hlo) (ω := 0)
    frameRegime.hHlo_floor frameRegime_fifty_le_loglog_Hlo_pt

/-- `2484 ≤ Nat.log 2 (2^2483) + 1`. -/
theorem le_natLog_two_pow_2483_pt : 2484 ≤ Nat.log 2 (2 ^ 2483) + 1 :=
  le_of_eq (by rw [Nat.log_pow one_lt_two])

/-- `m4_arith_anchor_of_C1` USED at `M = 2^2483`, `H = 0`. -/
theorem m4_arith_anchor_of_C1_at :
    type_of% (m4_arith_anchor_of_C1 (M := 2 ^ 2483) (H := 0) le_natLog_two_pow_2483_pt
      (by norm_num)) :=
  m4_arith_anchor_of_C1 (M := 2 ^ 2483) (H := 0) le_natLog_two_pow_2483_pt (by norm_num)

/-- `m4_arith_anchor_of_C1_rho_L` USED at `M = 2^2483`, `H = 0`, `ρ = 1`. -/
theorem m4_arith_anchor_of_C1_rho_L_at :
    type_of% (m4_arith_anchor_of_C1_rho_L (M := 2 ^ 2483) (H := 0) (ρ := 1)
      le_natLog_two_pow_2483_pt (by norm_num) (by norm_num)) :=
  m4_arith_anchor_of_C1_rho_L (M := 2 ^ 2483) (H := 0) (ρ := 1)
    le_natLog_two_pow_2483_pt (by norm_num) (by norm_num)

/-- `300 ≤ log 2^433`: `433 · log 2 > 300.1`. -/
theorem three_hundred_le_log_two_pow_433_pt : (300 : ℝ) ≤ Real.log ((2 ^ 433 : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]
  have h := Real.log_two_gt_d9
  push_cast
  norm_num at h
  linarith

/-- `Maynard.k18_ge_five` USED at `k = 2^433`. -/
theorem k18_ge_five_at :
    type_of% (Salt.Maynard.k18_ge_five (k := 2 ^ 433) (by positivity)
      three_hundred_le_log_two_pow_433_pt) :=
  Salt.Maynard.k18_ge_five (k := 2 ^ 433) (by positivity) three_hundred_le_log_two_pow_433_pt

/-- `0 ≤ log (4·⌈exp 4000⌉₊)`. -/
theorem log_four_mul_natCeil_exp_nonneg_pt :
    0 ≤ Real.log (4 * ((⌈Real.exp 4000⌉₊ : ℕ) : ℝ)) := by
  apply Real.log_nonneg
  have h1 := Nat.le_ceil (Real.exp 4000)
  have h2 := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4000)
  linarith

/-- `Chen.habs_row` USED at `x = ⌈exp 4000⌉₊`, `D = 0`, `L = 0`. -/
theorem habs_row_at :
    type_of% (Salt.Chen.habs_row (x := ⌈Real.exp 4000⌉₊) (Nat.le_ceil _) (D := 0)
      (by rw [Nat.cast_zero]; positivity) (L := 0) le_rfl log_four_mul_natCeil_exp_nonneg_pt) :=
  Salt.Chen.habs_row (x := ⌈Real.exp 4000⌉₊) (Nat.le_ceil _) (D := 0)
    (by rw [Nat.cast_zero]; positivity) (L := 0) le_rfl log_four_mul_natCeil_exp_nonneg_pt

/-- `exp (20⁶) ≤ 2·⌈exp (20⁶)⌉₊ + 2`. -/
theorem exp_twenty_pow_six_le_pt :
    Real.exp ((20 : ℝ) ^ 6) ≤ 2 * ((⌈Real.exp ((20 : ℝ) ^ 6)⌉₊ : ℕ) : ℝ) + 2 := by
  have h1 := Nat.le_ceil (Real.exp ((20 : ℝ) ^ 6))
  have h2 : (0 : ℝ) ≤ ((⌈Real.exp ((20 : ℝ) ^ 6)⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- `HB.glue_scale` USED at `x = ⌈exp (20⁶)⌉₊`. -/
theorem glue_scale_at :
    type_of% (Salt.HB.glue_scale (x := ⌈Real.exp ((20 : ℝ) ^ 6)⌉₊) exp_twenty_pow_six_le_pt) :=
  Salt.HB.glue_scale (x := ⌈Real.exp ((20 : ℝ) ^ 6)⌉₊) exp_twenty_pow_six_le_pt

end Salt.MR

#audit_axioms Salt.MR.m4_closure_fuse_zero'_const_nonneg_H_L_gk_ceiling_at
  Salt.MR.far_price_floor_16_at Salt.MR.logChowla2_ineffective_v3_h_at
  Salt.MR.cfb_floor_clears_gate_at Salt.MR.mrt_exponent_gap_at_Y_at
  Salt.MR.renormalise_error_logpower_stronger_at Salt.MR.m4DecayGrade_le_debit_at
  Salt.MR.h_le_exp_seven_at Salt.MR.band_Hhi_unbounded_g12b_at Salt.MR.log_le_of_Jdef_at
  Salt.MR.band_roof_unbounded_g12b_at

#audit_axioms Salt.MR.plog_floor_clears_gate_at Salt.MR.offdiag_int_bound_at
  Salt.MR.caseAS2_absorbs_E_slot_at Salt.MR.W_first_arm_at Salt.MR.W_second_arm_of_scale_at
  Salt.MR.two_mul_sqrt_exp_exp_five_sq_div_two_pt Salt.MR.five_le_loglog_transfer_at
  Salt.MR.seamGateRstar_le_two_mul_at Salt.MR.loglog_sub_log_two_le_at Salt.MR.two_le_H83_at

#audit_axioms Salt.MR.hreg_of_small_h_at Salt.MR.parseval_a3_join_at Salt.MR.capeps_Pbig_h_at

#audit_axioms Salt.MR.one_div_three_pi_lt_pt Salt.MR.one_div_four_pi_lt_pt
  Salt.MR.mrtA5_epsilon_ceiling_at Salt.MR.mrtA5_epsilon_ceiling34_at Salt.MR.socketBlock_strip_at
  Salt.MR.doorGrade_summand3_priced_rho_pool_of_decay_at Salt.MR.frameRegime_fifty_le_loglog_Hlo_pt
  Salt.MR.m4_fuse_ceil_at_sock_at Salt.MR.hArcDen_mul_strataResidualH_sq_le_at
  Salt.MR.m4_arith_rs_ceiling_met_rhoH_two_at

#audit_axioms Salt.MR.m4_doorL2_socket_ceiling_at_sock_at Salt.MR.towerW_sub_eq_log_div_at
  Salt.MR.s15ArmH_log_le_g14_at Salt.MR.le_natLog_two_pow_2483_pt Salt.MR.m4_arith_anchor_of_C1_at
  Salt.MR.m4_arith_anchor_of_C1_rho_L_at Salt.MR.three_hundred_le_log_two_pow_433_pt
  Salt.MR.k18_ge_five_at Salt.MR.log_four_mul_natCeil_exp_nonneg_pt Salt.MR.habs_row_at

#audit_axioms Salt.MR.exp_twenty_pow_six_le_pt Salt.MR.glue_scale_at
