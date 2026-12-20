/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Chen.ChenRows1
import Salt.Chen.CountAtOp2
import Salt.Chen.CountClose
import Salt.Chen.GlueFinal
import Salt.Entropy.Chowla.HBudget
import Salt.Entropy.Chowla.TowerExport
import Salt.HB.L2cGlue
import Salt.MR.ArithPageLinear
import Salt.MR.CofactorLocal
import Salt.MR.DoorFloor1500
import Salt.MR.DoorLadderLinear
import Salt.MR.FarL2
import Salt.MR.FarStar
import Salt.MR.FlatFloorBump
import Salt.MR.FloorProvenance
import Salt.MR.HalaszCore
import Salt.MR.HalaszPrimes
import Salt.MR.LandauL1
import Salt.MR.M4ArithPage
import Salt.MR.M4ArithPool
import Salt.MR.M4ArithRho
import Salt.MR.M4Door
import Salt.MR.M4DoorL2
import Salt.MR.M4Dyadic
import Salt.MR.M4Quality
import Salt.MR.M4Residue
import Salt.MR.M4T0Discharge
import Salt.MR.M4WaveClosed
import Salt.MR.MRTPort
import Salt.MR.MRTPropA3
import Salt.MR.MWindowExtend
import Salt.MR.PinFamily2
import Salt.MR.Prop1Assembly
import Salt.MR.PropA3Core
import Salt.MR.S12FuseCompose
import Salt.MR.S13CapGateLinearLH
import Salt.MR.S16ComposeLH
import Salt.MR.S16FlatTerminalLinearH
import Salt.MR.S16ProducersH
import Salt.MR.SeamGate
import Salt.MR.SeamSplit
import Salt.MR.Sec9Glue
import Salt.MR.SiegelBand
import Salt.MR.SieveGlue
import Salt.MR.StrideEntropyReceipt
import Salt.MR.StrideGradeReach
import Salt.MR.StridePairReceiptG
import Salt.MR.T0BandCapFree
import Salt.MR.TLegKill
import Salt.MR.ThmA2Open
import Salt.MR.TierSBand
import Salt.MR.TierSBridge
import Salt.MR.USetPins
import Salt.MR.USetThinTS
import Salt.MR.VanDerCorput
import Salt.Maynard.FrontierFinal
import Salt.TwinBar.Constrained
import Salt.MR.S12Compose
import Salt.MR.VacuityWitnesses

/-!
# Joint points for orphan theorems at a numeric point (O114 row 548)

Each theorem below had no use in the corpus, and row 531's screen found its hypotheses jointly
satisfiable at a numeric point. Each `…_at` USES the theorem at a point where its hypotheses
hold together, in the sense of `Salt/MR/JointWitnesses.lean`: the use shows that the hypotheses
are jointly satisfiable, and nothing more.

The points are structured so that each hypothesis closes by a rewrite: a real set to `exp c`
makes `log` exact by `Real.log_exp`; a free bound set to the very term it must dominate closes by
`le_rfl`; `h = 1` gives `log 1 = 0`; and `log 0 = 0` closes the rows whose hypotheses are only
lower bounds on `log`s.

| theorem used | the point |
|---|---|
| `seam_gate_package` | `f = 0`, `X = 1`, `T = 0` |
| `Chen.row_exp_le_rpow` (private) | `x = 1`, `c = e = 0` |
| `Chen.tail187_integral_le` | `x = ⌈exp 9⌉₊`, `p₁ = exp 1` |
| `door_h_le_hTwo` | `X = exp 1`, `C = h = 0` |
| `dyadicPairs_card_le_exp` | `P_j = Q_j = 0`, `L = 0` |
| `band_gate_threshold_cfb` | `B = C = L = 0` |
| `cfb_exit_summand_le` | `X = exp (exp 1)`, `C₁ = 1`, `M₀` the gate's own left side |
| `seamAnn_subset_Mrange_window` | `X = 1`, `T = 0` |
| `expEM_le_of_floor` | `X = exp 1`, `M` the floor's own left side |
| `memS_dilate_door`, `_L` | `M = d = q = m = 1`, `J = 0`, `H = exp 1` |
| `memS_dilate_door_gk`, `_L_gk` | `K = 0`, `M = d = q = m = 1`, `J = 0`, `H = exp 1` |
| `door_L1_absorbed_subexp` | `K₁ = B = θ = w = 0`, `ε = 1` |
| `three_le_of_sqrt_le` | `X = 9`, `X' = √9` |
| `m4_arith_M0_window_lower` | `H = 0`, `X = C₁ = 0`, `M₀` the gate's own left side |
| `doorGrade_summand2_priced_rho_gk` | `K = 0`, `M = 1` (`Nat.log 2 1 = 0`), `H = 0`, `ρ = 1` |
| `log_chowla_aff_of_door_crowned_unslotted` | `a = h = 1`, `b = 0`, `A₀ = 0` |
| `pretFloorShape_quarter_sq` | `X = exp 4`, `b = 1` |
| `flatDoorM_ge_pow` | `n = 0`, `A` the hypothesis's own left side |
| `TannGate_fails_polylog_deg` | `X = exp 2`, `k = 0` |
| `mrtUniformityXiL2H_holds_flat_g` | `h = 1`, `A₀ = 0` |
| `quality_gate_threshold` | `B = C = L = W = 0` |
| `cap_gate_satisfiable` | `X = exp 1` |
| `m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist` | `h = 1` |
| `cell_geometry_collapse` | `H_j = α_p = 0`, `H_p = Q_p = 1`, `j = r = P₁ = Q_j = 0` |
| `t0d_envelope_decay` | `X = exp 1`, `C₁ = 0` |
| `h_ceiling_transfer` | `X = (exp 1)²`, `X' = exp 1`, `h = 0` |
| `H₈₃_pos` | `X = exp 2` |
| `Chen.ESW_main_fold` | `A = 2`, `x = exp 1`, `φ = M = K_sw = 0`, `log L = (log x)/6` |
| `door_norm_one_le` | `x = ω = 8` (`log 8 = 3·log 2 > 2`) |
| `TwinBar.enlarged_ceiling_ge_two` | `δ = 1` |
| `mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_band` | `a = h = 1`, `b = 0`, `A₀ = 0` |
| `Tstar_eq_pin` | `k = L = 0`, `y = 0⁴`, `η = 1/log y` |
| `one_le_m4W` | `H = ⌈exp 1⌉₊` |
| `farErr_local_window_ge` | `W = Y = exp (exp 1)` |
| `prime_contour_decay_frozen` | `P = p = 2`, `c = 0`, `T = exp (exp 1)` |
| `exp_one_le_of_sqrt_le` | `X = exp 2`, `X' = √X` |
| `level_kill_exp` | `η = H_j = 1`, `j = 2`, `v = 0`, `P_j = 1` |
| `Entropy.Chowla.hbudget_h_gate_implies_epssq_h` | `h = 0`, `ε = 1/2`, `c = 0` |
| `T1_mass_floor` | `X = exp 1`, `M = 0` |
-/

namespace Salt.MR

/-- `c ≤ log ⌈exp c⌉₊`. -/
theorem le_log_natCeil_exp_pt (c : ℝ) : c ≤ Real.log (⌈Real.exp c⌉₊ : ℝ) :=
  calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
    _ ≤ Real.log (⌈Real.exp c⌉₊ : ℝ) := Real.log_le_log (Real.exp_pos c) (Nat.le_ceil _)

/-! ## Batch 1: small points -/

/-- `seam_gate_package` USED at `f = 0`, `X = 1`, `T = 0`. -/
theorem seam_gate_package_at :
    type_of% (seam_gate_package (fun _ => 0) (X := 1) (T := 0) le_rfl Real.log_one.ge) :=
  seam_gate_package (fun _ => 0) (X := 1) (T := 0) le_rfl Real.log_one.ge

open private row_exp_le_rpow from Salt.Chen.ChenRows1 in
/-- `Chen.row_exp_le_rpow` (a `private` theorem) USED at `x = 1`, `c = e = 0`. -/
theorem row_exp_le_rpow_at :
    type_of% (row_exp_le_rpow (x := 1) (c := 0) (e := 0) one_pos (by simp)) :=
  row_exp_le_rpow (x := 1) (c := 0) (e := 0) one_pos (by simp)

/-- `Chen.tail187_integral_le` USED at `x = ⌈exp 9⌉₊`, `p₁ = exp 1`. -/
theorem tail187_integral_le_at :
    type_of% (Salt.Chen.tail187_integral_le (x := ⌈Real.exp 9⌉₊) (p₁ := Real.exp 1)
      (le_log_natCeil_exp_pt 9) (Real.one_lt_exp_iff.mpr one_pos)
      (by rw [Real.log_exp]; linarith [le_log_natCeil_exp_pt 9])) :=
  Salt.Chen.tail187_integral_le (x := ⌈Real.exp 9⌉₊) (p₁ := Real.exp 1)
    (le_log_natCeil_exp_pt 9) (Real.one_lt_exp_iff.mpr one_pos)
    (by rw [Real.log_exp]; linarith [le_log_natCeil_exp_pt 9])

/-- `door_h_le_hTwo` USED at `X = exp 1`, `C = h = 0`. -/
theorem door_h_le_hTwo_at :
    type_of% (door_h_le_hTwo (X := Real.exp 1) (C := 0) (h := 0)
      (by rw [Real.log_exp]; exact one_pos) (by simp)
      (by rw [zero_mul]; positivity)) :=
  door_h_le_hTwo (X := Real.exp 1) (C := 0) (h := 0)
    (by rw [Real.log_exp]; exact one_pos) (by simp)
    (by rw [zero_mul]; positivity)

/-- `dyadicPairs_card_le_exp` USED at `P_j = Q_j = 0`, `L = 0`. -/
theorem dyadicPairs_card_le_exp_at :
    type_of% (dyadicPairs_card_le_exp 0 0 0 (by norm_num)) :=
  dyadicPairs_card_le_exp 0 0 0 (by norm_num)

/-- `band_gate_threshold_cfb` USED at `B = C = L = 0`. -/
theorem band_gate_threshold_cfb_at :
    type_of% (band_gate_threshold_cfb (B := 0) (C := 0) (L := 0) (by simp)) :=
  band_gate_threshold_cfb (B := 0) (C := 0) (L := 0) (by simp)

/-- `cfb_exit_summand_le` USED at `X = exp (exp 1)`, `C₁ = 1`, `M₀` the gate's left side. -/
theorem cfb_exit_summand_le_at :
    type_of% (cfb_exit_summand_le (X := Real.exp (Real.exp 1)) (C₁ := 1)
      (M₀ := 1009 / 45000 * Real.exp 1 * Real.log (Real.log (Real.exp (Real.exp 1))))
      le_rfl le_rfl le_rfl) :=
  cfb_exit_summand_le (X := Real.exp (Real.exp 1)) (C₁ := 1)
    (M₀ := 1009 / 45000 * Real.exp 1 * Real.log (Real.log (Real.exp (Real.exp 1))))
    le_rfl le_rfl le_rfl

/-- `seamAnn_subset_Mrange_window` USED at `X = 1`, `T = 0`. -/
theorem seamAnn_subset_Mrange_window_at :
    type_of% (seamAnn_subset_Mrange_window (X := 1) (T := 0) zero_le_one Real.log_one.ge) :=
  seamAnn_subset_Mrange_window (X := 1) (T := 0) zero_le_one Real.log_one.ge

/-- `expEM_le_of_floor` USED at `X = exp 1`, `M` the floor's left side. -/
theorem expEM_le_of_floor_at :
    type_of% (expEM_le_of_floor (X := Real.exp 1)
      (M := 1 / 32 * Real.log (Real.log (Real.exp 1))) le_rfl le_rfl) :=
  expEM_le_of_floor (X := Real.exp 1) (M := 1 / 32 * Real.log (Real.log (Real.exp 1)))
    le_rfl le_rfl

/-- `log (exp 1) ≤ 2^21845`. -/
theorem log_exp_one_le_two_pow_21845_pt : Real.log (Real.exp 1) ≤ (2 : ℝ) ^ (21845 : ℕ) := by
  rw [Real.log_exp]
  exact one_le_pow₀ (by norm_num)

/-- `1 ≤ (log (exp 1))^12`, read with `q = 1`. -/
theorem one_le_log_exp_one_pow_twelve_pt : ((1 : ℕ) : ℝ) ≤ Real.log (Real.exp 1) ^ (12 : ℕ) := by
  rw [Real.log_exp]
  norm_num

/-- `memS_dilate_door` USED at `M = d = q = m = 1`, `J = 0`, `H = exp 1`. -/
theorem memS_dilate_door_at :
    type_of% (memS_dilate_door (M := 1) (J := 0) (d := 1) (q := 1) (m := 1) (H := Real.exp 1)
      le_rfl (Real.log_exp 1).ge log_exp_one_le_two_pow_21845_pt one_ne_zero one_ne_zero le_rfl
      one_le_log_exp_one_pow_twelve_pt) :=
  memS_dilate_door (M := 1) (J := 0) (d := 1) (q := 1) (m := 1) (H := Real.exp 1)
    le_rfl (Real.log_exp 1).ge log_exp_one_le_two_pow_21845_pt one_ne_zero one_ne_zero le_rfl
    one_le_log_exp_one_pow_twelve_pt

/-- `memS_dilate_door_gk` USED at `K = 0`, `M = d = q = m = 1`, `J = 0`, `H = exp 1`. -/
theorem memS_dilate_door_gk_at :
    type_of% (memS_dilate_door_gk 0 (M := 1) (J := 0) (d := 1) (q := 1) (m := 1)
      (H := Real.exp 1) le_rfl (Real.log_exp 1).ge log_exp_one_le_two_pow_21845_pt one_ne_zero
      one_ne_zero le_rfl one_le_log_exp_one_pow_twelve_pt) :=
  memS_dilate_door_gk 0 (M := 1) (J := 0) (d := 1) (q := 1) (m := 1)
    (H := Real.exp 1) le_rfl (Real.log_exp 1).ge log_exp_one_le_two_pow_21845_pt one_ne_zero
    one_ne_zero le_rfl one_le_log_exp_one_pow_twelve_pt

/-- `memS_dilate_door_L` USED at `M = d = q = m = 1`, `J = 0`, `H = exp 1`. -/
theorem memS_dilate_door_L_at :
    type_of% (memS_dilate_door_L (M := 1) (J := 0) (d := 1) (q := 1) (m := 1)
      (H := Real.exp 1) le_rfl (Real.log_exp 1).ge log_exp_one_le_two_pow_21845_pt one_ne_zero
      one_ne_zero le_rfl one_le_log_exp_one_pow_twelve_pt) :=
  memS_dilate_door_L (M := 1) (J := 0) (d := 1) (q := 1) (m := 1)
    (H := Real.exp 1) le_rfl (Real.log_exp 1).ge log_exp_one_le_two_pow_21845_pt one_ne_zero
    one_ne_zero le_rfl one_le_log_exp_one_pow_twelve_pt

/-- `memS_dilate_door_L_gk` USED at `K = 0`, `M = d = q = m = 1`, `J = 0`, `H = exp 1`. -/
theorem memS_dilate_door_L_gk_at :
    type_of% (memS_dilate_door_L_gk 0 (M := 1) (J := 0) (d := 1) (q := 1) (m := 1)
      (H := Real.exp 1) le_rfl (Real.log_exp 1).ge log_exp_one_le_two_pow_21845_pt one_ne_zero
      one_ne_zero le_rfl one_le_log_exp_one_pow_twelve_pt) :=
  memS_dilate_door_L_gk 0 (M := 1) (J := 0) (d := 1) (q := 1) (m := 1)
    (H := Real.exp 1) le_rfl (Real.log_exp 1).ge log_exp_one_le_two_pow_21845_pt one_ne_zero
    one_ne_zero le_rfl one_le_log_exp_one_pow_twelve_pt

/-- `door_L1_absorbed_subexp` USED at `K₁ = B = θ = w = 0`, `ε = 1`. -/
theorem door_L1_absorbed_subexp_at :
    type_of% (door_L1_absorbed_subexp (K₁ := 0) (B := 0) (θ := 0) (w := 0) (ε := 1)
      le_rfl le_rfl le_rfl (by norm_num) one_pos) :=
  door_L1_absorbed_subexp (K₁ := 0) (B := 0) (θ := 0) (w := 0) (ε := 1)
    le_rfl le_rfl le_rfl (by norm_num) one_pos

/-- `three_le_of_sqrt_le` USED at `X = 9`, `X' = √9`. -/
theorem three_le_of_sqrt_le_at :
    type_of% (three_le_of_sqrt_le (X := 9) (X' := Real.sqrt 9) le_rfl le_rfl) :=
  three_le_of_sqrt_le (X := 9) (X' := Real.sqrt 9) le_rfl le_rfl

/-- `m4_arith_M0_window_lower` USED at `H = 0`, `X = C₁ = 0`, `M₀` the gate's left side. -/
theorem m4_arith_M0_window_lower_at :
    type_of% (m4_arith_M0_window_lower (H := 0) (X := 0) (C₁ := 0)
      (M₀ := 0.062 * Real.log (Real.log 0) + 40 * Real.log (Real.log ((0 : ℕ) : ℝ))
        + 6 * Real.log (0 + 1) + 680) (by simp) (by simp) (by simp) le_rfl) :=
  m4_arith_M0_window_lower (H := 0) (X := 0) (C₁ := 0)
    (M₀ := 0.062 * Real.log (Real.log 0) + 40 * Real.log (Real.log ((0 : ℕ) : ℝ))
      + 6 * Real.log (0 + 1) + 680) (by simp) (by simp) (by simp) le_rfl

/-- `doorGrade_summand2_priced_rho_gk` USED at `K = 0`, `M = 1`, `H = 0`, `ρ = 1`. -/
theorem doorGrade_summand2_priced_rho_gk_at :
    type_of% (doorGrade_summand2_priced_rho_gk 0 (M := 1) (H := 0) (ρ := 1) one_pos le_rfl
      (by norm_num [Nat.log_one_right])) :=
  doorGrade_summand2_priced_rho_gk 0 (M := 1) (H := 0) (ρ := 1) one_pos le_rfl
    (by norm_num [Nat.log_one_right])

/-- `log_chowla_aff_of_door_crowned_unslotted` USED at `a = h = 1`, `b = 0`, `A₀ = 0`. -/
theorem log_chowla_aff_of_door_crowned_unslotted_at :
    type_of% (log_chowla_aff_of_door_crowned_unslotted 1 0 1 one_pos one_pos one_pos
      (by norm_num) (by norm_num) 0) :=
  log_chowla_aff_of_door_crowned_unslotted 1 0 1 one_pos one_pos one_pos
    (by norm_num) (by norm_num) 0

/-- `pretFloorShape_quarter_sq` USED at `X = exp 4`, `b = 1`. -/
theorem pretFloorShape_quarter_sq_at :
    type_of% (pretFloorShape_quarter_sq (X := Real.exp 4) (b := 1)
      (Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])) le_rfl
      (by rw [Real.rpow_two]; nlinarith [Real.add_one_le_exp 4])) :=
  pretFloorShape_quarter_sq (X := Real.exp 4) (b := 1)
    (Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])) le_rfl
    (by rw [Real.rpow_two]; nlinarith [Real.add_one_le_exp 4])

/-- `flatDoorM_ge_pow` USED at `n = 0`, `A` the hypothesis's left side. -/
theorem flatDoorM_ge_pow_at :
    type_of% (flatDoorM_ge_pow 0
      (A := (((0 : ℕ) : ℝ) * Real.log 2 + Real.log 310301 + 1) / 1.6) le_rfl) :=
  flatDoorM_ge_pow 0 (A := (((0 : ℕ) : ℝ) * Real.log 2 + Real.log 310301 + 1) / 1.6) le_rfl

/-- `TannGate_fails_polylog_deg` USED at `X = exp 2`, `k = 0`. -/
theorem TannGate_fails_polylog_deg_at :
    type_of% (TannGate_fails_polylog_deg (Real.exp 2) 0 (Nat.zero_le _)
      (by rw [Real.log_exp]; norm_num)) :=
  TannGate_fails_polylog_deg (Real.exp 2) 0 (Nat.zero_le _) (by rw [Real.log_exp]; norm_num)

/-! ## Batch 2: small points -/

/-- `mrtUniformityXiL2H_holds_flat_g` USED at `h = 1`, `A₀ = 0`. -/
theorem mrtUniformityXiL2H_holds_flat_g_at :
    type_of% (mrtUniformityXiL2H_holds_flat_g 1 one_pos (by norm_num) 0) :=
  mrtUniformityXiL2H_holds_flat_g 1 one_pos (by norm_num) 0

/-- `quality_gate_threshold` USED at `B = C = L = W = 0`. -/
theorem quality_gate_threshold_at :
    type_of% (quality_gate_threshold 0 0 0 0 (by simp)) :=
  quality_gate_threshold 0 0 0 0 (by simp)

/-- `cap_gate_satisfiable` USED at `X = exp 1`. -/
theorem cap_gate_satisfiable_at :
    type_of% (cap_gate_satisfiable (X := Real.exp 1) le_rfl) :=
  cap_gate_satisfiable (X := Real.exp 1) le_rfl

/-- `m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist` USED at `h = 1`. -/
theorem m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_at :
    type_of% (m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist (h := 1) one_pos (by norm_num)) :=
  m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist (h := 1) one_pos (by norm_num)

/-- `cell_geometry_collapse` USED at `H_j = 0`, `H_p = 1`, `α_p = 0`, `j = r = P₁ = Q_j = 0`,
`Q_p = 1`. -/
theorem cell_geometry_collapse_at :
    type_of% (cell_geometry_collapse 0 1 0 0 0 1 0 0 one_pos le_rfl (by norm_num) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp)) :=
  cell_geometry_collapse 0 1 0 0 0 1 0 0 one_pos le_rfl (by norm_num) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)

/-- `t0d_envelope_decay` USED at `X = exp 1`, `C₁ = 0`. -/
theorem t0d_envelope_decay_at :
    type_of% (t0d_envelope_decay (X := Real.exp 1) (C₁ := 0) (Real.log_exp 1).ge) :=
  t0d_envelope_decay (X := Real.exp 1) (C₁ := 0) (Real.log_exp 1).ge

/-- `h_ceiling_transfer` USED at `X = (exp 1)²`, `X' = exp 1`, `h = 0`. -/
theorem h_ceiling_transfer_at :
    type_of% (h_ceiling_transfer (X := Real.exp 1 ^ 2) (X' := Real.exp 1) (h := 0)
      (Real.log_exp 1).ge (by rw [Real.log_pow, Real.log_exp]; norm_num)
      (Real.sqrt_sq (Real.exp_pos 1).le).le (by rw [Real.log_pow, Real.log_exp]; positivity)) :=
  h_ceiling_transfer (X := Real.exp 1 ^ 2) (X' := Real.exp 1) (h := 0)
    (Real.log_exp 1).ge (by rw [Real.log_pow, Real.log_exp]; norm_num)
    (Real.sqrt_sq (Real.exp_pos 1).le).le (by rw [Real.log_pow, Real.log_exp]; positivity)

/-- `H₈₃_pos` USED at `X = exp 2`. -/
theorem H₈₃_pos_at :
    type_of% (H₈₃_pos (X := Real.exp 2) (by rw [Real.log_exp]; norm_num)) :=
  H₈₃_pos (X := Real.exp 2) (by rw [Real.log_exp]; norm_num)

/-- `Chen.ESW_main_fold` USED at `A = 2`, `x = exp 1`, `φ = M = K_sw = 0`,
`log L = (log x)/6`. -/
theorem ESW_main_fold_at :
    type_of% (Salt.Chen.ESW_main_fold (A := 2) (φ := 0) (x := Real.exp 1)
      (logLval := Real.log (Real.exp 1) / 6) (M := 0) (Ksw := 0) le_rfl le_rfl
      (by rw [Real.log_exp]; exact zero_le_one) (by rw [Real.log_exp]; exact one_pos) le_rfl
      le_rfl le_rfl (Real.exp_pos 1).le) :=
  Salt.Chen.ESW_main_fold (A := 2) (φ := 0) (x := Real.exp 1)
    (logLval := Real.log (Real.exp 1) / 6) (M := 0) (Ksw := 0) le_rfl le_rfl
    (by rw [Real.log_exp]; exact zero_le_one) (by rw [Real.log_exp]; exact one_pos) le_rfl
    le_rfl le_rfl (Real.exp_pos 1).le

/-- `2 ≤ log 8`: `log 8 = 3 · log 2 > 2.07`. -/
theorem two_le_log_eight_pt : (2 : ℝ) ≤ Real.log ((8 : ℕ) : ℝ) := by
  rw [show ((8 : ℕ) : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

/-- `door_norm_one_le` USED at `x = ω = 8`. -/
theorem door_norm_one_le_at :
    type_of% (door_norm_one_le (x := 8) (ω := 8) (by norm_num) (by norm_num) le_rfl
      two_le_log_eight_pt) :=
  door_norm_one_le (x := 8) (ω := 8) (by norm_num) (by norm_num) le_rfl two_le_log_eight_pt

/-- `TwinBar.enlarged_ceiling_ge_two` USED at `δ = 1`. -/
theorem enlarged_ceiling_ge_two_at :
    type_of% (Salt.TwinBar.enlarged_ceiling_ge_two (δ := 1)
      (by have h := Real.log_two_gt_d9; norm_num at h ⊢; linarith)) :=
  Salt.TwinBar.enlarged_ceiling_ge_two (δ := 1)
    (by have h := Real.log_two_gt_d9; norm_num at h ⊢; linarith)

/-- `mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_band` USED at `a = h = 1`, `b = 0`,
`A₀ = 0`. -/
theorem mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_band_at :
    type_of% (mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_band 1 0 1 one_pos one_pos one_pos
      (by norm_num) 0) :=
  mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_band 1 0 1 one_pos one_pos one_pos
    (by norm_num) 0

/-- `Tstar_eq_pin` USED at `k = L = 0`, `y = 0⁴`, `η = 1/log y`. -/
theorem Tstar_eq_pin_at :
    type_of% (Tstar_eq_pin (k := 0) (L := 0) (y := 0 ^ 4) (η := 1 / Real.log (0 ^ 4)) rfl rfl) :=
  Tstar_eq_pin (k := 0) (L := 0) (y := 0 ^ 4) (η := 1 / Real.log (0 ^ 4)) rfl rfl

/-- `one_le_m4W` USED at `H = ⌈exp 1⌉₊`. -/
theorem one_le_m4W_at :
    type_of% (one_le_m4W (H := ⌈Real.exp 1⌉₊) (le_log_natCeil_exp_pt 1)) :=
  one_le_m4W (H := ⌈Real.exp 1⌉₊) (le_log_natCeil_exp_pt 1)

/-- `farErr_local_window_ge` USED at `W = Y = exp (exp 1)`. -/
theorem farErr_local_window_ge_at :
    type_of% (farErr_local_window_ge (W := Real.exp (Real.exp 1)) (Y := Real.exp (Real.exp 1))
      le_rfl le_rfl (by rw [Real.log_exp]; linarith [Real.exp_pos 1])) :=
  farErr_local_window_ge (W := Real.exp (Real.exp 1)) (Y := Real.exp (Real.exp 1))
    le_rfl le_rfl (by rw [Real.log_exp]; linarith [Real.exp_pos 1])

/-- `prime_contour_decay_frozen` USED at `P = p = 2`, `c = 0`, `T = exp (exp 1)`. -/
theorem prime_contour_decay_frozen_at :
    type_of% (prime_contour_decay_frozen (P := 2) (p := 2) (c := 0)
      (Tval := Real.exp (Real.exp 1)) le_rfl le_rfl le_rfl
      (by rw [Real.log_exp, Real.log_exp]; positivity)) :=
  prime_contour_decay_frozen (P := 2) (p := 2) (c := 0)
    (Tval := Real.exp (Real.exp 1)) le_rfl le_rfl le_rfl
    (by rw [Real.log_exp, Real.log_exp]; positivity)

/-- `exp_one_le_of_sqrt_le` USED at `X = exp 2`, `X' = √(exp 2)`. -/
theorem exp_one_le_of_sqrt_le_at :
    type_of% (exp_one_le_of_sqrt_le (X := Real.exp 2) (X' := Real.sqrt (Real.exp 2)) le_rfl
      le_rfl) :=
  exp_one_le_of_sqrt_le (X := Real.exp 2) (X' := Real.sqrt (Real.exp 2)) le_rfl le_rfl

/-- `level_kill_exp` USED at `η = H_j = 1`, `j = 2`, `v = 0`, `P_j = 1`. -/
theorem level_kill_exp_at :
    type_of% (level_kill_exp 1 1 one_pos (j := 2) le_rfl 0 1 one_pos (by norm_num) (by simp)) :=
  level_kill_exp 1 1 one_pos (j := 2) le_rfl 0 1 one_pos (by norm_num) (by simp)

/-- `Entropy.Chowla.hbudget_h_gate_implies_epssq_h` USED at `h = 0`, `ε = 1/2`, `c = 0`. -/
theorem hbudget_h_gate_implies_epssq_h_at :
    type_of% (Salt.Entropy.Chowla.hbudget_h_gate_implies_epssq_h 0 (1 / 2) (c := 0)
      (by norm_num) (by norm_num) (by norm_num) (by simp)) :=
  Salt.Entropy.Chowla.hbudget_h_gate_implies_epssq_h 0 (1 / 2) (c := 0)
    (by norm_num) (by norm_num) (by norm_num) (by simp)

/-- `T1_mass_floor` USED at `X = exp 1`, `M = 0`. -/
theorem T1_mass_floor_at :
    type_of% (T1_mass_floor (X := Real.exp 1) (M := 0) le_rfl (by simp)) :=
  T1_mass_floor (X := Real.exp 1) (M := 0) le_rfl (by simp)

end Salt.MR

#audit_axioms Salt.MR.le_log_natCeil_exp_pt Salt.MR.seam_gate_package_at
  Salt.MR.row_exp_le_rpow_at Salt.MR.tail187_integral_le_at Salt.MR.door_h_le_hTwo_at
  Salt.MR.dyadicPairs_card_le_exp_at Salt.MR.band_gate_threshold_cfb_at
  Salt.MR.cfb_exit_summand_le_at Salt.MR.seamAnn_subset_Mrange_window_at
  Salt.MR.expEM_le_of_floor_at

#audit_axioms Salt.MR.log_exp_one_le_two_pow_21845_pt Salt.MR.one_le_log_exp_one_pow_twelve_pt
  Salt.MR.memS_dilate_door_at Salt.MR.memS_dilate_door_gk_at Salt.MR.memS_dilate_door_L_at
  Salt.MR.memS_dilate_door_L_gk_at Salt.MR.door_L1_absorbed_subexp_at
  Salt.MR.three_le_of_sqrt_le_at Salt.MR.m4_arith_M0_window_lower_at
  Salt.MR.doorGrade_summand2_priced_rho_gk_at

#audit_axioms Salt.MR.log_chowla_aff_of_door_crowned_unslotted_at
  Salt.MR.pretFloorShape_quarter_sq_at Salt.MR.flatDoorM_ge_pow_at
  Salt.MR.TannGate_fails_polylog_deg_at

#audit_axioms Salt.MR.mrtUniformityXiL2H_holds_flat_g_at Salt.MR.quality_gate_threshold_at
  Salt.MR.cap_gate_satisfiable_at Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_at
  Salt.MR.cell_geometry_collapse_at Salt.MR.t0d_envelope_decay_at Salt.MR.h_ceiling_transfer_at
  Salt.MR.H₈₃_pos_at Salt.MR.ESW_main_fold_at Salt.MR.two_le_log_eight_pt

#audit_axioms Salt.MR.door_norm_one_le_at Salt.MR.enlarged_ceiling_ge_two_at
  Salt.MR.mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_band_at Salt.MR.Tstar_eq_pin_at
  Salt.MR.one_le_m4W_at Salt.MR.farErr_local_window_ge_at Salt.MR.prime_contour_decay_frozen_at
  Salt.MR.exp_one_le_of_sqrt_le_at Salt.MR.level_kill_exp_at
  Salt.MR.hbudget_h_gate_implies_epssq_h_at Salt.MR.T1_mass_floor_at
