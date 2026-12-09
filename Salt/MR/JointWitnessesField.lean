/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.VacuityWitnesses
import Salt.MR.RegimeHead
import Salt.MR.XCeil
import Salt.MR.M4BaseNarrow
import Salt.MR.S16FlatTerminalLinearLH
import Salt.MR.S13FramesA
import Salt.MR.JFactor
import Salt.MR.Eq26Bridge
import Salt.MR.Sec9Glue
import Salt.Entropy.Chowla.TowerFlatBuilder
import Salt.Entropy.Chowla.Diverge
import Salt.Entropy.Chowla.StrideFork
import Salt.Entropy.Chowla.StridePair
import Salt.Entropy.Chowla.StrideDecrement
import Salt.Entropy.Mathlib.ConditionalProbability
import Salt.SW.JutilaResidue
import Salt.SW.DHExtractRho
import Salt.SW.BoxFold
import Salt.SW.DHFinal
import Salt.SW.DHTrunc
import Salt.SW.JutilaDetector
import Salt.SW.DHRepulsion
import Salt.Weil.PointCount
import Salt.HB.Lemma5Bilinear

/-!
# Joint points for the theorems that read a structure's fields and no bundle (O114 row 545)

Each theorem below USES one landed theorem at one point where all of its hypotheses hold. The
landed theorems are the orphans (no other declaration used them) whose hypotheses read a field of
a structure (`R.x ≤ x'`, `R.a = 1`, `ρ.re < 1`, `F.l₁ (2 * x) ≤ V₁`) and name no Tier A bundle. A
use makes each one non-vacuous at that point and nothing more: several points are degenerate (an
empty `Finset`, the zero function, the trivial character mod `1`).

The points:
- a regime of stride `1`, `strideOneRegime` (`chowlaRegime_exists`), for the regime
  enlargements, the stride-one identities and the field bounds `R.Hlo ≤ H ≤ R.Hhi` at
  `H = R.Hlo`;
- a flat regime at `A = 26`, `flatRegime26` (`chowlaRegimeFlat_exists_param_gen_ceiling`);
- for the four theorems whose hypothesis is an ARM `g R.Hhi R.ω ≤ R.x`, the regime of the head
  export at that `g` (`armRegime g`, `chowlaRegime_exists_param_head_tower45'_hloCap`);
- closed points in `ℂ` (`ρ = 1/2`, `s = 1/100`, `s = 2`), `ZMod 3`, the forms `HBForms.twin`,
  and the Dirac measure on `Unit`.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The regimes -/

/-- A regime of stride `1` (`chowlaRegime_exists`). -/
noncomputable def strideOneRegime : ChowlaRegime := Classical.choose chowlaRegime_exists

theorem strideOneRegime_a : strideOneRegime.a = 1 := Classical.choose_spec chowlaRegime_exists

/-- A flat regime at `A = 26`, `ε = 1/2`. -/
noncomputable def flatRegime26 : ChowlaRegimeFlat :=
  Classical.choose (chowlaRegimeFlat_exists_param_gen_ceiling 26 le_rfl (1 / 2) (by norm_num)
    (by norm_num) 0)

/-- The regime of the head export at the arm `g`: `g R.Hhi R.ω ≤ R.x`. -/
noncomputable def armRegime (g : ℕ → ℕ → ℕ) : ChowlaRegime :=
  Classical.choose (chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num)
    (by norm_num) 0 g)

theorem armRegime_arm (g : ℕ → ℕ → ℕ) :
    g (armRegime g).Hhi (armRegime g).ω ≤ (armRegime g).x :=
  (Classical.choose_spec (chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num)
    (by norm_num) 0 g)).2.2.1

theorem one_le_Hhi (R : ChowlaRegime) : (1 : ℝ) ≤ (R.Hhi : ℝ) := by
  exact_mod_cast le_trans (by norm_num) (R.hHlo_floor.trans R.hHlohi)

/-! ## At a regime: the free binder at the field -/

theorem regimeEnlargeX_x_at :
    type_of% (regimeEnlargeX_x strideOneRegime (le_refl strideOneRegime.x)) :=
  regimeEnlargeX_x strideOneRegime le_rfl

theorem regimeEnlargeX_omega_at :
    type_of% (regimeEnlargeX_omega strideOneRegime (le_refl strideOneRegime.x)) :=
  regimeEnlargeX_omega strideOneRegime le_rfl

theorem regimeEnlargeX_eps_at :
    type_of% (regimeEnlargeX_eps strideOneRegime (le_refl strideOneRegime.x)) :=
  regimeEnlargeX_eps strideOneRegime le_rfl

theorem regimeEnlargeX_Hlo_at :
    type_of% (regimeEnlargeX_Hlo strideOneRegime (le_refl strideOneRegime.x)) :=
  regimeEnlargeX_Hlo strideOneRegime le_rfl

theorem regimeEnlargeX_Hhi_at :
    type_of% (regimeEnlargeX_Hhi strideOneRegime (le_refl strideOneRegime.x)) :=
  regimeEnlargeX_Hhi strideOneRegime le_rfl

theorem regimeFlatEnlargeX_Hlo_at :
    type_of% (regimeFlatEnlargeX_Hlo flatRegime26 (le_refl flatRegime26.x)) :=
  regimeFlatEnlargeX_Hlo flatRegime26 le_rfl

theorem regimeFlatEnlargeX_Hhi_at :
    type_of% (regimeFlatEnlargeX_Hhi flatRegime26 (le_refl flatRegime26.x)) :=
  regimeFlatEnlargeX_Hhi flatRegime26 le_rfl

theorem regimeFlatEnlargeX_eps_at :
    type_of% (regimeFlatEnlargeX_eps flatRegime26 (le_refl flatRegime26.x)) :=
  regimeFlatEnlargeX_eps flatRegime26 le_rfl

theorem regimeFlatEnlargeX_A_at :
    type_of% (regimeFlatEnlargeX_A flatRegime26 (le_refl flatRegime26.x)) :=
  regimeFlatEnlargeX_A flatRegime26 le_rfl

theorem regimeFlatEnlargeX_omega_at :
    type_of% (regimeFlatEnlargeX_omega flatRegime26 (le_refl flatRegime26.x)) :=
  regimeFlatEnlargeX_omega flatRegime26 le_rfl

theorem regimeFlatEnlargeX_x_at :
    type_of% (regimeFlatEnlargeX_x flatRegime26 (le_refl flatRegime26.x)) :=
  regimeFlatEnlargeX_x flatRegime26 le_rfl

theorem m4_modulusCap_discharged_at :
    type_of% (m4_modulusCap_discharged strideOneRegime strideOneRegime.Hlo le_rfl
      strideOneRegime.hHlohi) :=
  m4_modulusCap_discharged strideOneRegime strideOneRegime.Hlo le_rfl strideOneRegime.hHlohi

theorem ofRegime_toChowlaRegime_at :
    type_of% (ChowlaRegimeAff.ofRegime_toChowlaRegime strideOneRegime strideOneRegime.Hlo le_rfl) :=
  ChowlaRegimeAff.ofRegime_toChowlaRegime strideOneRegime strideOneRegime.Hlo le_rfl

theorem regimeShrinkX_stride_tower_at :
    type_of% (regimeShrinkX_stride_tower strideOneRegime 1 (one_dvd _) 0) :=
  regimeShrinkX_stride_tower strideOneRegime 1 (one_dvd _) 0

theorem RSanDoorRhoH_le_RSanDoorRho_at :
    type_of% (RSanDoorRhoH_le_RSanDoorRho (ρ := 0) le_rfl (h := 1) le_rfl (R := strideOneRegime)
      (H := strideOneRegime.Hlo) le_rfl) :=
  RSanDoorRhoH_le_RSanDoorRho (ρ := 0) le_rfl (h := 1) le_rfl (R := strideOneRegime)
    (H := strideOneRegime.Hlo) le_rfl

/-! ## At stride one -/

theorem entropy_decrementAff_one_at :
    type_of% (entropy_decrementAff_one strideOneRegime strideOneRegime_a 0) :=
  entropy_decrementAff_one strideOneRegime strideOneRegime_a 0

theorem mrtUniformityXiH_eq_xiAff_one_zero_at :
    type_of% (mrtUniformityXiH_eq_xiAff_one_zero 1 strideOneRegime strideOneRegime_a 0) :=
  mrtUniformityXiH_eq_xiAff_one_zero 1 strideOneRegime strideOneRegime_a 0

theorem mrtUniformityXiL2H_eq_xiL2Aff_one_zero_at :
    type_of% (mrtUniformityXiL2H_eq_xiL2Aff_one_zero 1 strideOneRegime strideOneRegime_a 0) :=
  mrtUniformityXiL2H_eq_xiL2Aff_one_zero 1 strideOneRegime strideOneRegime_a 0

theorem mrtUniformityXiL2AffW_one_zero_eq_at :
    type_of% (mrtUniformityXiL2AffW_one_zero_eq 1 strideOneRegime strideOneRegime_a 0) :=
  mrtUniformityXiL2AffW_one_zero_eq 1 strideOneRegime strideOneRegime_a 0

/-! ## At the arm's regime -/

theorem mrThreshold_le_x_at :
    type_of% (mrThreshold_le_x (M0 := 0) (X0MR := fun _ => 0)
      (armRegime_arm (gJoin 0 fun _ => 0)) (H := (armRegime (gJoin 0 fun _ => 0)).Hhi) le_rfl) :=
  mrThreshold_le_x (M0 := 0) (X0MR := fun _ => 0)
    (armRegime_arm (gJoin 0 fun _ => 0)) (H := (armRegime (gJoin 0 fun _ => 0)).Hhi) le_rfl

theorem s5_at_regime_at :
    type_of% (s5_at_regime (M0 := 0) (X0MR := fun _ => 0) (armRegime_arm (gJoin 0 fun _ => 0))
      (t := 0) (by
        rw [abs_zero, sieveW]
        exact mul_nonneg (pow_nonneg (Real.log_nonneg (one_le_Hhi _)) 5) (Nat.cast_nonneg _))) :=
  s5_at_regime (M0 := 0) (X0MR := fun _ => 0) (armRegime_arm (gJoin 0 fun _ => 0)) (t := 0) (by
    rw [abs_zero, sieveW]
    exact mul_nonneg (pow_nonneg (Real.log_nonneg (one_le_Hhi _)) 5) (Nat.cast_nonneg _))

theorem s13_endpoint_of_arm_at :
    type_of% (s13_endpoint_of_arm (δ := 1) (M := 1) one_pos (armRegime_arm (s13GArm 1 1))) :=
  s13_endpoint_of_arm (δ := 1) (M := 1) one_pos (armRegime_arm (s13GArm 1 1))

theorem s13_endpoint_of_arm_gk_at :
    type_of% (s13_endpoint_of_arm_gk 1 (δ := 1) (M := 1) one_pos
      (armRegime_arm (s13GArm_gk 1 1 1))) :=
  s13_endpoint_of_arm_gk 1 (δ := 1) (M := 1) one_pos (armRegime_arm (s13GArm_gk 1 1 1))

/-! ## At closed or degenerate points -/

theorem jfactor_A11_middle_at :
    type_of% (jfactor_A11_middle (s := ∅) (S := fun _ => 0) (Efree := 0) (Efull := 0)
      (z := fun _ => 0) (by simp) (by simp)) :=
  jfactor_A11_middle (s := ∅) (S := fun _ => 0) (Efree := 0) (Efull := 0) (z := fun _ => 0)
    (by simp) (by simp)

theorem jfactor_alt_sum_le_euler_at :
    type_of% (jfactor_alt_sum_le_euler (f := fun _ => 0) (by simp) (s := ∅)
      (Pseq := fun _ => 0) (Qseq := fun _ => 0) (σ := 0) (t := 0) (C := 0) (y := 0)
      (S := fun _ => 0) (Sfull := 0) le_rfl (by simp)) :=
  jfactor_alt_sum_le_euler (f := fun _ => 0) (by simp) (s := ∅) (Pseq := fun _ => 0)
    (Qseq := fun _ => 0) (σ := 0) (t := 0) (C := 0) (y := 0) (S := fun _ => 0) (Sfull := 0) le_rfl
    (by simp)

theorem sec9_R_eq_zero_of_card_at :
    type_of% (sec9_R_eq_zero_of_card (Nsh := {0}) (Nlg := {0}) (h := 1) (X := 1) one_ne_zero
      one_ne_zero (by simp) (by simp)) :=
  sec9_R_eq_zero_of_card (Nsh := {0}) (Nlg := {0}) (h := 1) (X := 1) one_ne_zero one_ne_zero
    (by simp) (by simp)

theorem sec9_eq28_exit_at :
    type_of% (sec9_eq28_exit ∅ ∅ (fun _ => 0) (fun _ => 0) 0 (fun _ => 0) (by simp) (h := 1)
      (X := 1) (δ := 1) one_pos one_pos one_pos (A := 1) (G := 1) (M := 8) le_rfl le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)) :=
  sec9_eq28_exit ∅ ∅ (fun _ => 0) (fun _ => 0) 0 (fun _ => 0) (by simp) (h := 1) (X := 1) (δ := 1)
    one_pos one_pos one_pos (A := 1) (G := 1) (M := 8) le_rfl le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp)

theorem cond_isProbabilityMeasure_of_real_at :
    type_of% (ProbabilityTheory.cond_isProbabilityMeasure_of_real
      (μ := MeasureTheory.Measure.dirac ()) (s := (Set.univ : Set Unit))
      (by simp [MeasureTheory.Measure.real])) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_real (μ := MeasureTheory.Measure.dirac ())
    (s := (Set.univ : Set Unit)) (by simp [MeasureTheory.Measure.real])

theorem reducedPoly_eval_on_Na_at :
    type_of% (Salt.Weil.reducedPoly_eval_on_Na (F := ZMod 3) (J := 0) Polynomial.X 0 Fin.elim0
      Fin.elim0 Polynomial.X_ne_zero (by simp) (a := 0) (k := 0) le_rfl 0 (by simp)) :=
  Salt.Weil.reducedPoly_eval_on_Na (F := ZMod 3) (J := 0) Polynomial.X 0 Fin.elim0 Fin.elim0
    Polynomial.X_ne_zero (by simp) (a := 0) (k := 0) le_rfl 0 (by simp)

theorem norm_resKernel_le_div_at :
    type_of% (Salt.SW.norm_resKernel_le_div (s := ((1 / 100 : ℝ) : ℂ)) (by norm_num) (by simp)
      (by norm_num) (N := 1) (M := 1) le_rfl le_rfl) :=
  Salt.SW.norm_resKernel_le_div (s := ((1 / 100 : ℝ) : ℂ)) (by norm_num) (by simp) (by norm_num)
    (N := 1) (M := 1) le_rfl le_rfl

theorem emrho_perterm_at :
    type_of% (Salt.SW.emrho_perterm (ρ := ((1 / 2 : ℝ) : ℂ)) (by simp) (by norm_num) (by simp)
      (d := 1) (t := 1) le_rfl le_rfl) :=
  Salt.SW.emrho_perterm (ρ := ((1 / 2 : ℝ) : ℂ)) (by simp) (by norm_num) (by simp) (d := 1) (t := 1)
    le_rfl le_rfl

theorem zeta_fe_factor_ne_zero_at :
    type_of% (Salt.SW.zeta_fe_factor_ne_zero (ρ := ((1 / 2 : ℝ) : ℂ)) (by norm_num)
      (by norm_num)) :=
  Salt.SW.zeta_fe_factor_ne_zero (ρ := ((1 / 2 : ℝ) : ℂ)) (by norm_num) (by norm_num)

theorem norm_sum_Icc_cpow_neg_le_at :
    type_of% (Salt.SW.norm_sum_Icc_cpow_neg_le (ρ := ((1 / 2 : ℝ) : ℂ)) (by norm_num) (by norm_num)
      (M := 1) le_rfl) :=
  Salt.SW.norm_sum_Icc_cpow_neg_le (ρ := ((1 / 2 : ℝ) : ℂ)) (by norm_num) (by norm_num) (M := 1)
    le_rfl

theorem norm_dhDetectorShift_ge_at :
    type_of% (Salt.SW.norm_dhDetectorShift_ge (1 : DirichletCharacter ℂ 1) (z := 2) le_rfl
      (x := 2) (by norm_num) (N := 1) le_rfl (ρ := 1) (by norm_num)) :=
  Salt.SW.norm_dhDetectorShift_ge (1 : DirichletCharacter ℂ 1) (z := 2) le_rfl (x := 2)
    (by norm_num) (N := 1) le_rfl (ρ := 1) (by norm_num)

theorem jutilaDetector_mellin_at :
    type_of% (Salt.SW.jutilaDetector_mellin (1 : DirichletCharacter ℂ 1) (z₁ := 2) (z₂ := 3) le_rfl
      (by norm_num) 0 (x := 1) le_rfl (ρ := 1) (c := 1) one_pos (by norm_num)) :=
  Salt.SW.jutilaDetector_mellin (1 : DirichletCharacter ℂ 1) (z₁ := 2) (z₂ := 3) le_rfl
    (by norm_num) 0 (x := 1) le_rfl (ρ := 1) (c := 1) one_pos (by norm_num)

theorem dhLSeries_identity_at :
    type_of% (Salt.SW.dhLSeries_identity (1 : DirichletCharacter ℂ 1) (one_pow 2) (s := 2)
      (by norm_num)) :=
  Salt.SW.dhLSeries_identity (1 : DirichletCharacter ℂ 1) (one_pow 2) (s := 2) (by norm_num)

/-! ## At the forms `HBForms.twin`, `x = 0`, the trivial character mod `1` -/

theorem bilinearS_eq_zero_of_le₁_at :
    type_of% (Salt.N7.bilinearS_eq_zero_of_le₁ (1 : DirichletCharacter ℂ 1) Salt.N7.HBForms.twin 0
      1 1 (V₁ := ((Salt.N7.HBForms.twin.l₁ (2 * 0) : ℕ) : ℝ)) 0 le_rfl) :=
  Salt.N7.bilinearS_eq_zero_of_le₁ (1 : DirichletCharacter ℂ 1) Salt.N7.HBForms.twin 0 1 1
    (V₁ := ((Salt.N7.HBForms.twin.l₁ (2 * 0) : ℕ) : ℝ)) 0 le_rfl

theorem bilinearS_eq_zero_of_le₂_at :
    type_of% (Salt.N7.bilinearS_eq_zero_of_le₂ (1 : DirichletCharacter ℂ 1) Salt.N7.HBForms.twin 0
      1 1 0 (V₂ := ((Salt.N7.HBForms.twin.l₂ (2 * 0) : ℕ) : ℝ)) le_rfl) :=
  Salt.N7.bilinearS_eq_zero_of_le₂ (1 : DirichletCharacter ℂ 1) Salt.N7.HBForms.twin 0 1 1 0
    (V₂ := ((Salt.N7.HBForms.twin.l₂ (2 * 0) : ℕ) : ℝ)) le_rfl

theorem bilinearS_eq_sum_cells_at :
    type_of% (Salt.N7.bilinearS_eq_sum_cells (1 : DirichletCharacter ℂ 1) Salt.N7.HBForms.twin 0 1
      1 (Nat.coprime_one_left 1) (Nat.coprime_one_left 1) (V₁ := 4) (V₂ := 4) (by norm_num)
      (by norm_num) 0 3
      (by norm_num [Salt.N7.HBForms.l₁, Salt.N7.HBForms.twin])
      (by norm_num [Salt.N7.HBForms.l₂, Salt.N7.HBForms.twin])
      (by norm_num [Salt.N7.HBForms.l₁, Salt.N7.HBForms.twin])
      (by norm_num [Salt.N7.HBForms.l₂, Salt.N7.HBForms.twin])) :=
  Salt.N7.bilinearS_eq_sum_cells (1 : DirichletCharacter ℂ 1) Salt.N7.HBForms.twin 0 1 1
    (Nat.coprime_one_left 1) (Nat.coprime_one_left 1) (V₁ := 4) (V₂ := 4) (by norm_num)
    (by norm_num) 0 3
    (by norm_num [Salt.N7.HBForms.l₁, Salt.N7.HBForms.twin])
    (by norm_num [Salt.N7.HBForms.l₂, Salt.N7.HBForms.twin])
    (by norm_num [Salt.N7.HBForms.l₁, Salt.N7.HBForms.twin])
    (by norm_num [Salt.N7.HBForms.l₂, Salt.N7.HBForms.twin])

#audit_axioms Salt.MR.regimeEnlargeX_x_at Salt.MR.regimeEnlargeX_omega_at
  Salt.MR.regimeEnlargeX_eps_at Salt.MR.regimeEnlargeX_Hlo_at Salt.MR.regimeEnlargeX_Hhi_at
  Salt.MR.regimeFlatEnlargeX_Hlo_at Salt.MR.regimeFlatEnlargeX_Hhi_at
  Salt.MR.regimeFlatEnlargeX_eps_at Salt.MR.regimeFlatEnlargeX_A_at
  Salt.MR.regimeFlatEnlargeX_omega_at Salt.MR.regimeFlatEnlargeX_x_at
  Salt.MR.m4_modulusCap_discharged_at Salt.MR.ofRegime_toChowlaRegime_at
  Salt.MR.regimeShrinkX_stride_tower_at Salt.MR.RSanDoorRhoH_le_RSanDoorRho_at
  Salt.MR.entropy_decrementAff_one_at Salt.MR.mrtUniformityXiH_eq_xiAff_one_zero_at
  Salt.MR.mrtUniformityXiL2H_eq_xiL2Aff_one_zero_at Salt.MR.mrtUniformityXiL2AffW_one_zero_eq_at
  Salt.MR.mrThreshold_le_x_at Salt.MR.s5_at_regime_at Salt.MR.s13_endpoint_of_arm_at
  Salt.MR.s13_endpoint_of_arm_gk_at Salt.MR.jfactor_A11_middle_at
  Salt.MR.jfactor_alt_sum_le_euler_at Salt.MR.sec9_R_eq_zero_of_card_at Salt.MR.sec9_eq28_exit_at
  Salt.MR.cond_isProbabilityMeasure_of_real_at Salt.MR.reducedPoly_eval_on_Na_at
  Salt.MR.norm_resKernel_le_div_at Salt.MR.emrho_perterm_at Salt.MR.zeta_fe_factor_ne_zero_at
  Salt.MR.norm_sum_Icc_cpow_neg_le_at Salt.MR.norm_dhDetectorShift_ge_at
  Salt.MR.jutilaDetector_mellin_at Salt.MR.dhLSeries_identity_at
  Salt.MR.bilinearS_eq_zero_of_le₁_at Salt.MR.bilinearS_eq_zero_of_le₂_at
  Salt.MR.bilinearS_eq_sum_cells_at

end Salt.MR
