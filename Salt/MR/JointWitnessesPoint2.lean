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
| `band_Hhi_unbounded_g12b` | `a = h = 1`, `M = 0` |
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

end Salt.MR

#audit_axioms Salt.MR.m4_closure_fuse_zero'_const_nonneg_H_L_gk_ceiling_at
  Salt.MR.far_price_floor_16_at Salt.MR.logChowla2_ineffective_v3_h_at
  Salt.MR.cfb_floor_clears_gate_at Salt.MR.mrt_exponent_gap_at_Y_at
  Salt.MR.renormalise_error_logpower_stronger_at Salt.MR.m4DecayGrade_le_debit_at
  Salt.MR.h_le_exp_seven_at Salt.MR.band_Hhi_unbounded_g12b_at Salt.MR.log_le_of_Jdef_at

#audit_axioms Salt.MR.plog_floor_clears_gate_at Salt.MR.offdiag_int_bound_at
  Salt.MR.caseAS2_absorbs_E_slot_at Salt.MR.W_first_arm_at Salt.MR.W_second_arm_of_scale_at
  Salt.MR.two_mul_sqrt_exp_exp_five_sq_div_two_pt Salt.MR.five_le_loglog_transfer_at
  Salt.MR.seamGateRstar_le_two_mul_at Salt.MR.loglog_sub_log_two_le_at Salt.MR.two_le_H83_at

#audit_axioms Salt.MR.hreg_of_small_h_at Salt.MR.parseval_a3_join_at Salt.MR.capeps_Pbig_h_at
