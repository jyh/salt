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

end Salt.MR

#audit_axioms Salt.MR.m4ChiFreeRowMeanSqAZ_trivial_witness
  Salt.MR.m4RowMeanSq_L_trivial_witness Salt.MR.m4RowMeanSq_L_gk_trivial_witness
  Salt.MR.m4RowMeanSqLam_trivial_witness
 
 
