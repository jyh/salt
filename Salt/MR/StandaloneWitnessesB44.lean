/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.VacuityWitnesses
import Salt.MR.M4CoprimeSupply
import Salt.MR.M4RowLinear
import Salt.MR.M4LadderLinear
import Salt.MR.MRTPortRowLam

/-!
# ⟦O114 BATCH 44⟧ — four row mean squares at the trivial grade `4`

An O114 INHABITANT file: each `_trivial_witness` below is a witness of one hypothesis bundle at
its trivial grade `4`, from `1`-bounded data, and not a producer.  The trivial grade fails every
consumer's grade gate, so no consumer chain is discharged here; all of each bundle's content is
its grade.  Each holds at every regime.

Two families, each from the landed `meanSq_shortSum_le_four` (`VacuityWitnesses`), with one
witness per bundle:

1. the χ-free row over every door parameter pair `(Ad, zd)` (`m4ChiFreeRowMeanSq_four`'s shape),
   one bundle;
2. the phased ladder row (`m4RowMeanSq_four`'s shape) at the linear door, at its lever, and at
   the bare Liouville datum, three bundles.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace Salt.MR

open Salt.Entropy.Chowla
open G2Scaffold

/-! ## §1 — the χ-free row over `(Ad, zd)` -/

/-- `M4ChiFreeRowMeanSqAZ` holds at every `(Ad, zd)`, regime and `M`, at the trivial grade `4`
(`m4ChiFreeRowMeanSq_four`'s shape). -/
theorem m4ChiFreeRowMeanSqAZ_trivial_witness (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4ChiFreeRowMeanSqAZ Ad zd R M (fun _ _ => 4) := by
  intro H _ _ L _ q _ _ χ j _ A _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeffAZ_le_one Ad zd χ M) _ (Nat.cast_nonneg _)
    (2 ^ j)

/-! ## §2 — the phased ladder row -/

/-- `M4RowMeanSq_L` holds at every regime, `M` and depth `k`, at the trivial grade `4`
(`m4RowMeanSq_four`'s shape at the linear door's sieved datum). -/
theorem m4RowMeanSq_L_trivial_witness (R : ChowlaRegime) (M k : ℕ) :
    M4RowMeanSq_L R M k (fun _ => 4) := by
  intro H _ _ α _ i _
  exact meanSq_shortSum_le_four
    (norm_doorCoeffPhase_le_one
      (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) α)
    _ (Nat.cast_nonneg _) H

/-- `M4RowMeanSq_L_gk` holds at every lever, regime, `M` and `k`, at the trivial grade `4`. -/
theorem m4RowMeanSq_L_gk_trivial_witness (K : ℕ) (R : ChowlaRegime) (M k : ℕ) :
    M4RowMeanSq_L_gk K R M k (fun _ => 4) := by
  intro H _ _ α _ i _
  exact meanSq_shortSum_le_four
    (norm_doorCoeffPhase_le_one
      (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) α)
    _ (Nat.cast_nonneg _) H

/-- `M4RowMeanSqLam` holds at every regime and `k`, at the trivial grade `4` (the bare Liouville
datum `lamCoeff`, `1`-bounded by `norm_lamCoeff_le_one`). -/
theorem m4RowMeanSqLam_trivial_witness (R : ChowlaRegime) (k : ℕ) :
    M4RowMeanSqLam R k (fun _ => 4) := by
  intro H _ _ α _ i _
  exact meanSq_shortSum_le_four (norm_doorCoeffPhase_le_one norm_lamCoeff_le_one α)
    _ (Nat.cast_nonneg _) H

/-! ## §3 — each witness used at a point (the vacuity gate's Tier B)

Each of the four is used at every regime, at `H = H₋`. The uses show that the hypotheses of each
hold together there, and nothing more. -/

/-- `1 ≤ arcDen 12 H₋`, at the cast that the modulus gate has at `q = 1`. -/
theorem one_cast_le_arcDen_b44 (R : ChowlaRegime) : ((1 : ℕ) : ℝ) ≤ arcDen 12 R.Hlo := by
  rw [Nat.cast_one]
  exact one_le_arcDen_of_regime (R := R) le_rfl

/-- `m4ChiFreeRowMeanSqAZ_trivial_witness` USED at `L = H₋`, `q = 1`,
`χ = 1`, `j = 0`, `A = 1`, `s = 0`. -/
theorem m4ChiFreeRowMeanSqAZ_trivial_witness_at (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    type_of% (m4ChiFreeRowMeanSqAZ_trivial_witness Ad zd R M R.Hlo le_rfl R.hHlohi R.Hlo le_rfl 1
      one_pos (one_cast_le_arcDen_b44 R) 1 0 (Nat.zero_le _) 1 one_pos 0 (Nat.zero_le _)) :=
  m4ChiFreeRowMeanSqAZ_trivial_witness Ad zd R M R.Hlo le_rfl R.hHlohi R.Hlo le_rfl 1
    one_pos (one_cast_le_arcDen_b44 R) 1 0 (Nat.zero_le _) 1 one_pos 0 (Nat.zero_le _)

/-- `m4RowMeanSq_L_trivial_witness` USED at the depth `k = 1`, at `α = 0` and `i = 0`. -/
theorem m4RowMeanSq_L_trivial_witness_at (R : ChowlaRegime) (M : ℕ) :
    type_of% (m4RowMeanSq_L_trivial_witness R M 1 R.Hlo le_rfl R.hHlohi 0
      (nearRatTight_zero (one_le_arcDen_of_regime (R := R) le_rfl)) 0 one_pos) :=
  m4RowMeanSq_L_trivial_witness R M 1 R.Hlo le_rfl R.hHlohi 0
    (nearRatTight_zero (one_le_arcDen_of_regime (R := R) le_rfl)) 0 one_pos

/-- `m4RowMeanSq_L_gk_trivial_witness` USED at the same point, at every lever. -/
theorem m4RowMeanSq_L_gk_trivial_witness_at (K : ℕ) (R : ChowlaRegime) (M : ℕ) :
    type_of% (m4RowMeanSq_L_gk_trivial_witness K R M 1 R.Hlo le_rfl R.hHlohi 0
      (nearRatTight_zero (one_le_arcDen_of_regime (R := R) le_rfl)) 0 one_pos) :=
  m4RowMeanSq_L_gk_trivial_witness K R M 1 R.Hlo le_rfl R.hHlohi 0
    (nearRatTight_zero (one_le_arcDen_of_regime (R := R) le_rfl)) 0 one_pos

/-- `m4RowMeanSqLam_trivial_witness` USED at the same point. -/
theorem m4RowMeanSqLam_trivial_witness_at (R : ChowlaRegime) :
    type_of% (m4RowMeanSqLam_trivial_witness R 1 R.Hlo le_rfl R.hHlohi 0
      (nearRatTight_zero (one_le_arcDen_of_regime (R := R) le_rfl)) 0 one_pos) :=
  m4RowMeanSqLam_trivial_witness R 1 R.Hlo le_rfl R.hHlohi 0
    (nearRatTight_zero (one_le_arcDen_of_regime (R := R) le_rfl)) 0 one_pos

end Salt.MR

#audit_axioms Salt.MR.one_cast_le_arcDen_b44 Salt.MR.m4ChiFreeRowMeanSqAZ_trivial_witness_at
  Salt.MR.m4RowMeanSq_L_trivial_witness_at Salt.MR.m4RowMeanSq_L_gk_trivial_witness_at
  Salt.MR.m4RowMeanSqLam_trivial_witness_at Salt.MR.m4ChiFreeRowMeanSqAZ_trivial_witness
  Salt.MR.m4RowMeanSq_L_trivial_witness Salt.MR.m4RowMeanSq_L_gk_trivial_witness
  Salt.MR.m4RowMeanSqLam_trivial_witness
