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
import Salt.MR.S16FlatTerminalLinear
import Salt.MR.S13FramesA
import Salt.MR.S13FramesLinear
import Salt.MR.S15SelLinear
import Salt.MR.CofactorDist
import Salt.Tactic.ExpLogNum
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
# Joint points for theorems that read a structure, a field or a def, and no bundle (O114 row 545)

Each theorem below USES one landed theorem at one point where all of its hypotheses hold. The
landed theorems are orphans: no other proof term used them (a `simp` call that uses an `rfl`
lemma, as the enlargement ones are, leaves no trace), and their hypotheses read a structure in
dot form, a field (`R.x ≤ x'`, `R.a = 1`, `ρ.re < 1`) or a def (`F.l₁ (2 * x) ≤ V₁`), and name
no Tier A bundle. A use makes each one non-vacuous at that point and nothing more: several
points are degenerate (an empty `Finset`, the zero function, the trivial character mod `1`).

The points:
- a regime of stride `1`, `strideOneRegime` (`chowlaRegime_exists`), for the regime
  enlargements, the stride-one identities and the field bounds `R.Hlo ≤ H ≤ R.Hhi` at
  `H = R.Hlo`;
- a flat regime at `A = 26`, `flatRegime26` (`chowlaRegimeFlat_exists_param_gen_ceiling`);
- for the four theorems whose hypothesis is an ARM `g R.Hhi R.ω ≤ R.x`, the regime of the head
  export at that `g` (`armRegime g`, `chowlaRegime_exists_param_head_tower45'_hloCap`);
- closed points in `ℂ` (`ρ = 1/2`, `s = 1/100`, `s = 2`), `ZMod 3`, the forms `HBForms.twin`,
  and the Dirac measure on `Unit`;
- for nine more, a short argument each (the sections below say which).

One theorem of the class has no point here: `chowlaRegimeFlat_tower_conjunct` takes
`R.Hhi = chowlaTowerFlat R.A 1 R.Hlo (towerFlatJmin R.A 1 R.Hlo)`, and no landed export states
that equation for a flat regime.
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

/-! ## Four more, each needing a short argument

`rectBI_zeta_LFunction_kernel` needs a character `χ ≠ 1`: the non-principal character mod `4` in
`ℂ` takes `-1` at `3`. `not_mem_bigXi_of_norm_lt` holds at `ε = 1/2`, `H = 2`, where the prime
window `(ε²H/2, ε²H] = (1/4, 1/2]` is empty, so the sum is `0`. `regime_W_cap_of_floor` needs
`1250·log log H₋ ≤ log H₋`, which holds once `log H₋ ≥ 10^7` (`log u ≤ 2√u` and `√u ≥ 2500`).
`s13_gate8_L` needs `12·Λ < 2^36·M·log 2` at `Λ = log log H₊`: take `M` above `Λ`. -/

/-- The non-principal character mod `4`, in `ℂ`. -/
noncomputable def chi4C : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem chi4C_ne_one : chi4C ≠ 1 := by
  intro h
  have h3 := DFunLike.congr_fun h 3
  have hu : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  have hχ : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rw [chi4C, MulChar.ringHomComp_apply, MulChar.one_apply hu, hχ] at h3
  norm_num at h3

theorem rectBI_zeta_LFunction_kernel_at :
    type_of% (Salt.SW.rectBI_zeta_LFunction_kernel (N := 4) chi4C_ne_one (z := ⟨1 / 2, -1⟩)
      (w := ⟨2, 1⟩) (x := 1) one_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
      (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)) :=
  Salt.SW.rectBI_zeta_LFunction_kernel (N := 4) chi4C_ne_one (z := ⟨1 / 2, -1⟩) (w := ⟨2, 1⟩)
    (x := 1) one_pos (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    (show (1 : ℝ) < 2 by norm_num) (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)

/-- At `ε = 1/2`, `H = 2` the prime window is empty, so the exponential sum is `0`. -/
theorem expSum_half_two (α : ℝ) : expSum (1 / 2) 2 α = 0 := by
  have hemp : Salt.Entropy.Chowla.primeWindow (1 / 2) 2 = ∅ :=
    primeWindow_eq_empty_of_lt_two (by norm_num)
  haveI : IsEmpty (Salt.Entropy.Chowla.primeWindow (1 / 2) 2) := Finset.isEmpty_coe_sort.mpr hemp
  simp [expSum]

theorem not_mem_bigXi_of_norm_lt_at :
    type_of% (not_mem_bigXi_of_norm_lt (eps := 1 / 2) (H := 2) (ξ := 0) (by
      rw [expSum_half_two, norm_zero]
      exact div_pos (by norm_num) (Real.log_pos (by norm_num)))) :=
  not_mem_bigXi_of_norm_lt (eps := 1 / 2) (H := 2) (ξ := 0) (by
    rw [expSum_half_two, norm_zero]
    exact div_pos (by norm_num) (Real.log_pos (by norm_num)))

theorem wcapFloor_exists : ∃ F : ℕ, Real.exp (10 ^ 7) ≤ (F : ℝ) := exists_nat_ge _

/-- A floor with `log F ≥ 10^7`; `Classical.choose`, never a ceiling of `exp` inside a `ℕ` term. -/
noncomputable def wcapFloor : ℕ := Classical.choose wcapFloor_exists

theorem wcap_hthr : 1250 * Real.log (Real.log ((socketRegime wcapFloor).Hlo : ℝ))
    ≤ Real.log ((socketRegime wcapFloor).Hlo : ℝ) := by
  have hlo : wcapFloor ≤ (socketRegime wcapFloor).Hlo :=
    (Classical.choose_spec
      (chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num) (by norm_num) wcapFloor)).2.1
  have hspec : Real.exp (10 ^ 7) ≤ (wcapFloor : ℝ) := Classical.choose_spec wcapFloor_exists
  have hF : Real.exp (10 ^ 7) ≤ ((socketRegime wcapFloor).Hlo : ℝ) :=
    hspec.trans (by exact_mod_cast hlo)
  have hu : (10 : ℝ) ^ 7 ≤ Real.log ((socketRegime wcapFloor).Hlo : ℝ) := by
    rw [← Real.log_exp ((10 : ℝ) ^ 7)]
    exact Real.log_le_log (Real.exp_pos _) hF
  set u := Real.log ((socketRegime wcapFloor).Hlo : ℝ)
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have hs0 : 0 ≤ u ^ (1 / 2 : ℝ) := Real.rpow_nonneg hu0 _
  have h1 : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div hu0 (show (0 : ℝ) < 1 / 2 by norm_num)
    have he : u ^ (1 / 2 : ℝ) / (1 / 2) = 2 * u ^ (1 / 2 : ℝ) := by ring
    linarith
  have hsq : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add' hu0 (by norm_num)]; norm_num
  have hs : (2500 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
    by_contra hlt
    have hlt' : u ^ (1 / 2 : ℝ) < 2500 := not_le.mp hlt
    nlinarith
  nlinarith

theorem regime_W_cap_of_floor_at :
    type_of% (regime_W_cap_of_floor (socketRegime wcapFloor) wcap_hthr) :=
  regime_W_cap_of_floor (socketRegime wcapFloor) wcap_hthr

theorem gate8M_exists :
    ∃ M : ℕ, Real.log (Real.log (strideOneRegime.Hhi : ℝ)) ≤ (M : ℝ) := exists_nat_ge _

/-- A door above `log log H₊` of `strideOneRegime`. -/
noncomputable def gate8M : ℕ := Classical.choose gate8M_exists + 1

theorem gate8_hgate : 12 * Real.log (Real.log (strideOneRegime.Hhi : ℝ))
    < ((AdoorL gate8M : ℕ) : ℝ) * Real.log 2 := by
  have hM : Real.log (Real.log (strideOneRegime.Hhi : ℝ)) + 1 ≤ (gate8M : ℝ) := by
    have := Classical.choose_spec gate8M_exists
    simp only [gate8M, Nat.cast_add, Nat.cast_one]
    linarith
  have hHhi : (4000000 : ℝ) ≤ (strideOneRegime.Hhi : ℝ) := by
    exact_mod_cast strideOneRegime.hHlo_floor.trans strideOneRegime.hHlohi
  have he : Real.exp 1 ≤ (strideOneRegime.Hhi : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hL : 0 ≤ Real.log (Real.log (strideOneRegime.Hhi : ℝ)) := by
    apply Real.log_nonneg
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hM0 : (0 : ℝ) ≤ (gate8M : ℝ) := Nat.cast_nonneg _
  have hML : (gate8M : ℝ) / 2 ≤ (gate8M : ℝ) * Real.log 2 := by nlinarith
  have hA : ((AdoorL gate8M : ℕ) : ℝ) = 2 ^ 36 * (gate8M : ℝ) := by
    rw [AdoorL]; push_cast; ring
  rw [hA]
  nlinarith

theorem s13_gate8_L_at :
    type_of% (s13_gate8_L (R := strideOneRegime) (M := gate8M)
      (Λ := Real.log (Real.log (strideOneRegime.Hhi : ℝ))) le_rfl gate8_hgate strideOneRegime.Hlo
      le_rfl strideOneRegime.hHlohi) :=
  s13_gate8_L (R := strideOneRegime) (M := gate8M)
    (Λ := Real.log (Real.log (strideOneRegime.Hhi : ℝ))) le_rfl gate8_hgate strideOneRegime.Hlo
    le_rfl strideOneRegime.hHlohi

/-! ## The four M-selections from headroom

`s13_MSelect{,_gk,_L,_L_gk}_of_headroom` take `Cg = Λ = 0`, `δ₀ = 1`, a door `M ≥ exp 7500` and
one socket regime whose `H`-floor covers `2^(row floor)` at both anchors and four times each of
the four block exponents. The binding demand is `habs`:
`log 8640 ≤ (θ₂₉₃ − 1/500)·log(log 2·doorRowFloor M)`. Here `θ₂₉₃ − 1/500 ≥ 0.0014`,
`log(log 2·d) ≥ 7499` once `d ≥ exp 7500`, and `log 8640 ≤ 10`. -/

theorem mselM_exists : ∃ M : ℕ, Real.exp 7500 ≤ (M : ℝ) := exists_nat_ge _

/-- A door with `M ≥ exp 7500`; `Classical.choose`, never a ceiling of `exp`. -/
noncomputable def mselM : ℕ := Classical.choose mselM_exists

theorem mselM_spec : Real.exp 7500 ≤ (mselM : ℝ) := Classical.choose_spec mselM_exists

theorem one_le_mselM : 1 ≤ mselM := by
  have h : (1 : ℝ) ≤ (mselM : ℝ) := (Real.one_le_exp (by norm_num)).trans mselM_spec
  exact_mod_cast h

theorem mselFloor_exists : ∃ F : ℕ, 2 ^ doorRowFloor mselM ≤ F ∧ 2 ^ doorRowFloorL mselM ≤ F ∧
    4 * s13BlockExp mselM ≤ F ∧ 4 * s13BlockExp_gk 0 mselM ≤ F ∧ 4 * s13BlockExp_L mselM ≤ F ∧
      4 * s13BlockExp_L_gk 0 mselM ≤ F := by
  generalize 2 ^ doorRowFloor mselM = A
  generalize 2 ^ doorRowFloorL mselM = B
  generalize s13BlockExp mselM = s₁
  generalize s13BlockExp_gk 0 mselM = s₂
  generalize s13BlockExp_L mselM = s₃
  generalize s13BlockExp_L_gk 0 mselM = s₄
  exact ⟨A + B + 4 * s₁ + 4 * s₂ + 4 * s₃ + 4 * s₄, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- The floor of the M-selection regime: `Classical.choose`, so no proof reduces the sum. -/
noncomputable def mselFloor : ℕ := Classical.choose mselFloor_exists

theorem mselFloor_spec : 2 ^ doorRowFloor mselM ≤ mselFloor ∧
    2 ^ doorRowFloorL mselM ≤ mselFloor ∧ 4 * s13BlockExp mselM ≤ mselFloor ∧
      4 * s13BlockExp_gk 0 mselM ≤ mselFloor ∧ 4 * s13BlockExp_L mselM ≤ mselFloor ∧
        4 * s13BlockExp_L_gk 0 mselM ≤ mselFloor :=
  Classical.choose_spec mselFloor_exists

/-- The regime of the four M-selections. -/
noncomputable def mselRegime : ChowlaRegime := socketRegime mselFloor

theorem mselRegime_spec : mselRegime.eps = 1 / 2 ∧ mselFloor ≤ mselRegime.Hlo :=
  ⟨(Classical.choose_spec
      (chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num) (by norm_num) mselFloor)).1,
    (Classical.choose_spec
      (chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num) (by norm_num)
        mselFloor)).2.1⟩

theorem theta293_sub_ge : (7 / 5000 : ℝ) ≤ theta293 - 1 / 500 := by
  have he := Real.exp_one_lt_d9
  have hpos : 0 < 32 * (3 * Real.exp 1 + 1) := by positivity
  have h294 : 32 * (3 * Real.exp 1 + 1) ≤ 294 := by linarith
  have h := one_div_le_one_div_of_le hpos h294
  unfold theta293
  linarith [show (7 : ℝ) / 5000 ≤ 1 / 294 - 1 / 500 by norm_num]

theorem msel_win {d : ℕ} (h2 : 2 ^ d ≤ mselRegime.Hlo) :
    Real.log 2 * (d : ℝ) ≤ Real.log (mselRegime.Hlo : ℝ) := by
  have h2' : (2 : ℝ) ^ d ≤ (mselRegime.Hlo : ℝ) := by exact_mod_cast h2
  have h := Real.log_le_log (by positivity) h2'
  rw [Real.log_pow] at h
  linarith

theorem msel_abs {d : ℕ} (hd : mselM ≤ d) :
    Real.log 8640 ≤ (theta293 - 1 / 500) * Real.log (Real.log 2 * (d : ℝ)) := by
  have hd' : Real.exp 7500 ≤ (d : ℝ) := mselM_spec.trans (by exact_mod_cast hd)
  have he1 := Real.exp_one_gt_d9
  have hl2 := Real.log_two_gt_d9
  have hp := Real.exp_pos 7499
  have he : Real.exp 7500 = Real.exp 7499 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : Real.exp 7499 ≤ Real.log 2 * (d : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hd' hlog2, mul_lt_mul_of_pos_right he1 hp,
      mul_lt_mul_of_pos_right hl2 (Real.exp_pos 7500)]
  have hL : (7499 : ℝ) ≤ Real.log (Real.log 2 * (d : ℝ)) := by
    rw [← Real.log_exp (7499 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have h8640 : Real.log 8640 ≤ ((10 : ℕ) : ℝ) :=
    Salt.Tactic.log_le_nat_of_le_pow 10 (by norm_num) (by norm_num)
  have ht := theta293_sub_ge
  have hprod : (7 / 5000 : ℝ) * 7499 ≤ (theta293 - 1 / 500) * Real.log (Real.log 2 * (d : ℝ)) :=
    mul_le_mul ht hL (by norm_num) (by linarith)
  push_cast at h8640
  linarith [show (10 : ℝ) ≤ 7 / 5000 * 7499 by norm_num]

theorem msel_head {s : ℕ} (hs : 4 * s ≤ mselRegime.Hhi) :
    s ≤ 4 * ⌊mselRegime.eps ^ 2 * (mselRegime.Hhi : ℚ)⌋₊ + 1 := by
  rw [mselRegime_spec.1]
  have hq : ((4 * s : ℕ) : ℚ) ≤ (mselRegime.Hhi : ℚ) := by exact_mod_cast hs
  have hfl : s ≤ ⌊(1 / 2 : ℚ) ^ 2 * (mselRegime.Hhi : ℚ)⌋₊ :=
    Nat.le_floor (by push_cast at hq ⊢; linarith)
  omega

theorem mselFloor_le_Hhi : mselFloor ≤ mselRegime.Hhi :=
  mselRegime_spec.2.trans mselRegime.hHlohi

theorem mselM_le_doorRowFloor : mselM ≤ doorRowFloor mselM :=
  Nat.le_mul_of_pos_right _ (by unfold Adoor; positivity)

theorem mselM_le_doorRowFloorL : mselM ≤ doorRowFloorL mselM :=
  Nat.le_mul_of_pos_right _ (by unfold AdoorL; have := one_le_mselM; positivity)

theorem msel_hbf0 {M : ℕ} : 24 * (0 : ℝ) / 1 ≤ (M : ℝ) := by
  rw [mul_zero, zero_div]; exact Nat.cast_nonneg _

theorem msel_hgr0 {n : ℕ} : 242 * (0 : ℝ) ≤ (n : ℝ) := by
  rw [mul_zero]; exact Nat.cast_nonneg _

/-- Six facts at the point, two rows and four block exponents, named so the uses stay short. -/
theorem msel_row : 2 ^ doorRowFloor mselM ≤ mselRegime.Hlo :=
  mselFloor_spec.1.trans mselRegime_spec.2

theorem msel_rowL : 2 ^ doorRowFloorL mselM ≤ mselRegime.Hlo :=
  mselFloor_spec.2.1.trans mselRegime_spec.2

theorem msel_h1 : 4 * s13BlockExp mselM ≤ mselRegime.Hhi :=
  mselFloor_spec.2.2.1.trans mselFloor_le_Hhi

theorem msel_h2 : 4 * s13BlockExp_gk 0 mselM ≤ mselRegime.Hhi :=
  mselFloor_spec.2.2.2.1.trans mselFloor_le_Hhi

theorem msel_h3 : 4 * s13BlockExp_L mselM ≤ mselRegime.Hhi :=
  mselFloor_spec.2.2.2.2.1.trans mselFloor_le_Hhi

theorem msel_h4 : 4 * s13BlockExp_L_gk 0 mselM ≤ mselRegime.Hhi :=
  mselFloor_spec.2.2.2.2.2.trans mselFloor_le_Hhi

theorem s13_MSelect_of_headroom_at :
    type_of% (s13_MSelect_of_headroom (Cg := 0) (δ₀ := 1) (Λ := 0) (R := mselRegime) (M := mselM)
      msel_hbf0 (msel_win msel_row) msel_hgr0 (msel_abs mselM_le_doorRowFloor)
      (msel_head msel_h1)) :=
  s13_MSelect_of_headroom (Cg := 0) (δ₀ := 1) (Λ := 0) (R := mselRegime) (M := mselM) msel_hbf0
    (msel_win msel_row) msel_hgr0 (msel_abs mselM_le_doorRowFloor) (msel_head msel_h1)

theorem s13_MSelect_of_headroom_gk_at :
    type_of% (s13_MSelect_of_headroom_gk 0 (Cg := 0) (δ₀ := 1) (Λ := 0) (R := mselRegime)
      (M := mselM) msel_hbf0 (msel_win msel_row) msel_hgr0 (msel_abs mselM_le_doorRowFloor)
      (msel_head msel_h2)) :=
  s13_MSelect_of_headroom_gk 0 (Cg := 0) (δ₀ := 1) (Λ := 0) (R := mselRegime) (M := mselM)
    msel_hbf0 (msel_win msel_row) msel_hgr0 (msel_abs mselM_le_doorRowFloor)
    (msel_head msel_h2)

theorem s13_MSelect_L_of_headroom_at :
    type_of% (s13_MSelect_L_of_headroom (Cg := 0) (δ₀ := 1) (Λ := 0) (R := mselRegime)
      (M := mselM) one_le_mselM msel_hbf0 (msel_win msel_rowL) msel_hgr0
      (msel_abs mselM_le_doorRowFloorL) (msel_head msel_h3)) :=
  s13_MSelect_L_of_headroom (Cg := 0) (δ₀ := 1) (Λ := 0) (R := mselRegime) (M := mselM)
    one_le_mselM msel_hbf0 (msel_win msel_rowL) msel_hgr0 (msel_abs mselM_le_doorRowFloorL)
    (msel_head msel_h3)

theorem s13_MSelect_L_of_headroom_gk_at :
    type_of% (s13_MSelect_L_of_headroom_gk 0 (Cg := 0) (δ₀ := 1) (Λ := 0) (R := mselRegime)
      (M := mselM) one_le_mselM msel_hbf0 (msel_win msel_rowL) msel_hgr0
      (msel_abs mselM_le_doorRowFloorL) (msel_head msel_h4)) :=
  s13_MSelect_L_of_headroom_gk 0 (Cg := 0) (δ₀ := 1) (Λ := 0) (R := mselRegime) (M := mselM)
    one_le_mselM msel_hbf0 (msel_win msel_rowL) msel_hgr0 (msel_abs mselM_le_doorRowFloorL)
    (msel_head msel_h4)

/-! ## The flat arm's width

`flat_L_width_of_flat_arm` at a socket regime with `log log H₋ ≥ 50`, where the export caps
`log log H₊ ≤ (log log H₋)^{9/2}`, and `A = max 162 (10·log log log H₋)`: then
`4^A ≥ (log log H₋)^{7/2}` pays for the width. -/

theorem flatWFloor_exists : ∃ F : ℕ, Real.exp (Real.exp 50) ≤ (F : ℝ) := exists_nat_ge _

/-- A floor with `log log F ≥ 50`; `Classical.choose`, never a ceiling of `exp`. -/
noncomputable def flatWFloor : ℕ := Classical.choose flatWFloor_exists

/-- The regime of the flat arm's width. -/
noncomputable def flatWRegime : ChowlaRegime := socketRegime flatWFloor

theorem flatWRegime_spec : flatWFloor ≤ flatWRegime.Hlo ∧
    (50 ≤ Real.log (Real.log (flatWRegime.Hlo : ℝ)) →
      Real.log (Real.log (flatWRegime.Hhi : ℝ))
        ≤ Real.log (Real.log (flatWRegime.Hlo : ℝ)) ^ ((9 : ℝ) / 2)) :=
  ⟨(Classical.choose_spec
      (chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num) (by norm_num)
        flatWFloor)).2.1,
    (Classical.choose_spec
      (chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num) (by norm_num)
        flatWFloor)).2.2.1⟩

theorem flatW_lo : 50 ≤ Real.log (Real.log (flatWRegime.Hlo : ℝ)) := by
  have hF : Real.exp (Real.exp 50) ≤ (flatWFloor : ℝ) := Classical.choose_spec flatWFloor_exists
  have hH : Real.exp (Real.exp 50) ≤ (flatWRegime.Hlo : ℝ) :=
    hF.trans (by exact_mod_cast flatWRegime_spec.1)
  have h1 : Real.exp 50 ≤ Real.log (flatWRegime.Hlo : ℝ) := by
    rw [← Real.log_exp (Real.exp 50)]
    exact Real.log_le_log (Real.exp_pos _) hH
  rw [← Real.log_exp (50 : ℝ)]
  exact Real.log_le_log (Real.exp_pos _) h1

/-- The width arithmetic, for any `L ≥ 50`, `Lh ≤ L^{9/2}` and `A ≥ max 162 (10·log L)`. -/
theorem flatW_hwid_gen {L Lh A : ℝ} (hL50 : 50 ≤ L) (hhi : Lh ≤ L ^ ((9 : ℝ) / 2))
    (hA162 : 162 ≤ A) (hAlog : 10 * Real.log L ≤ A) :
    flatC A + Lh ≤ (21 / 20 : ℝ) * ((4 : ℝ) ^ A * (flatC A + L)) := by
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog4 : 1 ≤ Real.log 4 := by
    have h2 := Real.log_two_gt_d9
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have h4A : L ^ ((7 : ℝ) / 2) ≤ (4 : ℝ) ^ A := by
    rw [Real.rpow_def_of_pos hL0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h4A1 : (1 : ℝ) ≤ (4 : ℝ) ^ A := Real.one_le_rpow (by norm_num) (by linarith)
  have hsplit : L ^ ((9 : ℝ) / 2) = L ^ ((7 : ℝ) / 2) * L := by
    rw [← Real.rpow_add_one hL0.ne']; norm_num
  have hC : 0 ≤ flatC A := by
    unfold flatC; exact Real.log_nonneg (by linarith)
  have h1 : Lh ≤ (4 : ℝ) ^ A * L := by
    calc Lh ≤ L ^ ((9 : ℝ) / 2) := hhi
      _ = L ^ ((7 : ℝ) / 2) * L := hsplit
      _ ≤ (4 : ℝ) ^ A * L := mul_le_mul_of_nonneg_right h4A hL0.le
  have h2 : flatC A ≤ (4 : ℝ) ^ A * flatC A := le_mul_of_one_le_left hC h4A1
  have h3 : 0 ≤ (4 : ℝ) ^ A * flatC A := mul_nonneg (by positivity) hC
  have h4 : 0 ≤ (4 : ℝ) ^ A * L := mul_nonneg (by positivity) hL0.le
  nlinarith

/-- The arm's `A`. -/
noncomputable def flatWA : ℝ :=
  max 162 (10 * Real.log (Real.log (Real.log (flatWRegime.Hlo : ℝ))))

theorem flatW_hbase : Real.log (Real.log (flatWRegime.Hlo : ℝ)) ≤ Real.exp (flatWA / 10) := by
  have hL0 : 0 < Real.log (Real.log (flatWRegime.Hlo : ℝ)) := by linarith [flatW_lo]
  have hA : 10 * Real.log (Real.log (Real.log (flatWRegime.Hlo : ℝ))) ≤ flatWA := le_max_right _ _
  calc Real.log (Real.log (flatWRegime.Hlo : ℝ))
      = Real.exp (Real.log (Real.log (Real.log (flatWRegime.Hlo : ℝ)))) := (Real.exp_log hL0).symm
    _ ≤ Real.exp (flatWA / 10) := Real.exp_le_exp.mpr (by linarith)

theorem flat_L_width_of_flat_arm_at :
    type_of% (flat_L_width_of_flat_arm (A := flatWA) (R := flatWRegime) (le_max_left _ _)
      (by linarith [flatW_lo]) flatW_hbase
      (flatW_hwid_gen flatW_lo (flatWRegime_spec.2 flatW_lo) (le_max_left _ _)
        (le_max_right _ _))) :=
  flat_L_width_of_flat_arm (A := flatWA) (R := flatWRegime) (le_max_left _ _)
    (by linarith [flatW_lo]) flatW_hbase
    (flatW_hwid_gen flatW_lo (flatWRegime_spec.2 flatW_lo) (le_max_left _ _) (le_max_right _ _))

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
  Salt.MR.bilinearS_eq_sum_cells_at Salt.MR.rectBI_zeta_LFunction_kernel_at
  Salt.MR.not_mem_bigXi_of_norm_lt_at Salt.MR.regime_W_cap_of_floor_at Salt.MR.s13_gate8_L_at
  Salt.MR.s13_MSelect_of_headroom_at Salt.MR.s13_MSelect_of_headroom_gk_at
  Salt.MR.s13_MSelect_L_of_headroom_at Salt.MR.s13_MSelect_L_of_headroom_gk_at
  Salt.MR.flat_L_width_of_flat_arm_at

end Salt.MR
