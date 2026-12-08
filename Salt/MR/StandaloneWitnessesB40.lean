/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.M4BridgeBlock
import Salt.MR.M4Join
import Salt.MR.M4BridgeCover
import Salt.MR.M4Maximal
import Salt.MR.M4CoprimeSupply
import Salt.MR.M4RowLinear
import Salt.MR.M4SecondRoad
import Salt.MR.M4RowSpineLinear
import Salt.MR.M4WaveClosed
import Salt.Entropy.Chowla.Diverge

/-!
# ⟦O114 BATCH 40⟧ — block, sup and χ-twisted bundles at the trivial grade

An O114 INHABITANT file: each `_trivial_witness` below is a witness of one hypothesis bundle at
the trivial grade `1`, from `1`-bounded data, and not a producer.  The trivial grade fails every
consumer's grade gate, so no consumer chain is discharged here; all of each bundle's content is
its grade.  Each witness is used at the unconditional regime `chowlaRegime_exists` gives
(`Salt.Entropy.Chowla.Diverge`), so the regime it binds is supplied, not assumed.

Seven families, each one generic core (names ending `_b40`) and one witness per bundle:

1. the `blockSupSq` door-ladder block sum (`m4_blockMeanSqBlk_trivial`'s shape), six bundles;
2. the `blockSupSq` integral (`m4_sievedDoorSqBlk_trivial`'s shape), six bundles;
3. the `absWindowSum` door-ladder block sum (`m4_blockMeanSq_trivial`'s shape), two bundles;
4. the `subWindowSup` door-ladder block sum (`m4_blockMeanSqSup_trivial`'s shape), three;
5. the χ-twisted shifted block over `(Ad, zd)` (`m4_chiShiftBlock_trivial`'s shape), three;
6. the χ-twisted free shifted block over `(Ad, zd)` (`m4_chiFreeShiftBlock_trivial`'s shape),
   two;
7. the χ-twisted block sup over `(Ad, zd)`, four bundles.

Families 5-7 hold at every door parameter pair `(Ad, zd)`; the named bundles are corners of the
`AZ` forms, each a definitional unfolding.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace Salt.MR

open Salt.Entropy.Chowla
open G2Scaffold

/-! ## §1 — the `blockSupSq` door-ladder block sum -/

/-- **THE BLOCKED LADDER SUM AT GRADE `1`** — `m4_blockMeanSqBlk_trivial` (`M4BridgeBlock`)
generic in a `1`-bounded coefficient `a` and the block length `L`. -/
theorem blockSupSq_ladder_sum_le_b40 (R : ChowlaRegime) {a : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    {H : ℕ} (hhi : H ≤ R.Hhi) (L i : ℕ) (β : ℝ) :
    ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i), blockSupSq a H L n β
      ≤ 1 * (numBlocks H L : ℝ) * (L : ℝ) ^ 2 * (doorLadder R.x H (i + 1) : ℝ) := by
  have hxH : H + 1 ≤ R.x := regime_window_headroom R hhi
  have hterm : ∀ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      blockSupSq a H L n β ≤ (numBlocks H L : ℝ) * (L : ℝ) ^ 2 := fun n _ =>
    blockSupSq_le_of_norm_le_one ha H L n β
  have hcard : ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      blockSupSq a H L n β
      ≤ ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ)
        * ((numBlocks H L : ℝ) * (L : ℝ) ^ 2) := by
    calc ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
          blockSupSq a H L n β
        ≤ ∑ _n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
            ((numBlocks H L : ℝ) * (L : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ)
            * ((numBlocks H L : ℝ) * (L : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc := doorLadder_card_Ioc_le R.x H i
  have hpos := doorLadder_pos hxH (i + 1)
  have hQ : (0 : ℝ) ≤ (numBlocks H L : ℝ) * (L : ℝ) ^ 2 := by positivity
  nlinarith only [hc, hQ, hcard]

/-- **Witness.** `M4BlockMeanSqBlk_L` at the trivial grade: `blockSupSq_ladder_sum_le_b40` at
`doorSievedCoeff_L M` (`m4_blockMeanSqBlk_trivial`'s shape). -/
theorem m4BlockMeanSqBlk_L_trivial_witness (M k : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqBlk_L R M k ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H _ hhi b q _ _ _ _ _ i _ => blockSupSq_ladder_sum_le_b40 R
    (a := doorSievedCoeff_L M) (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m)
    hhi (ℓ H q) i ((b : ℝ) / (q : ℝ))⟩

/-- **Witness.** `M4BlockMeanSqBlk_L_gk` at the trivial grade: `blockSupSq_ladder_sum_le_b40`
at `doorSievedCoeff_L_gk K M` (`m4_blockMeanSqBlk_trivial`'s shape). -/
theorem m4BlockMeanSqBlk_L_gk_trivial_witness (K M k : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqBlk_L_gk K R M k ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H _ hhi b q _ _ _ _ _ i _ => blockSupSq_ladder_sum_le_b40 R
    (a := doorSievedCoeff_L_gk K M)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m)
    hhi (ℓ H q) i ((b : ℝ) / (q : ℝ))⟩

/-- **Witness.** `M4BlockMeanSqBlk2` at the trivial grade: `blockSupSq_ladder_sum_le_b40` at
`doorSievedCoeff M` (`m4_blockMeanSqBlk_trivial`'s shape). -/
theorem m4BlockMeanSqBlk2_trivial_witness (M k : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqBlk2 R M k ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H _ hhi b q _ _ _ _ _ i _ => blockSupSq_ladder_sum_le_b40 R
    (norm_doorSievedCoeff_le_one M) hhi (ℓ H q) i ((b : ℝ) / (q : ℝ))⟩

/-- **Witness.** `M4BlockMeanSqBlk2_gk` at the trivial grade: `blockSupSq_ladder_sum_le_b40`
at `doorSievedCoeff_gk K M` (`m4_blockMeanSqBlk_trivial`'s shape). -/
theorem m4BlockMeanSqBlk2_gk_trivial_witness (K M k : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqBlk2_gk K R M k ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H _ hhi b q _ _ _ _ _ i _ => blockSupSq_ladder_sum_le_b40 R
    (norm_doorSievedCoeff_le_one_gk K M) hhi (ℓ H q) i ((b : ℝ) / (q : ℝ))⟩

/-- **Witness.** `M4BlockMeanSqBlk2_L` at the trivial grade: `blockSupSq_ladder_sum_le_b40` at
`doorSievedCoeff_L M` (`m4_blockMeanSqBlk_trivial`'s shape). -/
theorem m4BlockMeanSqBlk2_L_trivial_witness (M k : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqBlk2_L R M k ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H _ hhi b q _ _ _ _ _ i _ => blockSupSq_ladder_sum_le_b40 R
    (a := doorSievedCoeff_L M) (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m)
    hhi (ℓ H q) i ((b : ℝ) / (q : ℝ))⟩

/-- **Witness.** `M4BlockMeanSqBlk2_L_gk` at the trivial grade: `blockSupSq_ladder_sum_le_b40`
at `doorSievedCoeff_L_gk K M` (`m4_blockMeanSqBlk_trivial`'s shape). -/
theorem m4BlockMeanSqBlk2_L_gk_trivial_witness (K M k : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqBlk2_L_gk K R M k ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H _ hhi b q _ _ _ _ _ i _ => blockSupSq_ladder_sum_le_b40 R
    (a := doorSievedCoeff_L_gk K M)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m)
    hhi (ℓ H q) i ((b : ℝ) / (q : ℝ))⟩

/-! ## §2 — the `blockSupSq` integral -/

/-- **THE BLOCKED INTEGRAL AT GRADE `1`** — `m4_sievedDoorSqBlk_trivial` (`M4BridgeBlock`)
generic in a `1`-bounded coefficient `a`. -/
theorem blockSupSq_integral_le_b40 (R : ChowlaRegime) {a : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    (H L : ℕ) (β : ℝ) :
    (∫ n, blockSupSq a H L n β ∂(logMeasure R.x R.ω))
      ≤ 1 * (numBlocks H L : ℝ) * (L : ℝ) ^ 2 := by
  refine integral_logMeasure_le_of_le R.hx R.hω (fun n => ?_)
  have h := blockSupSq_le_of_norm_le_one ha H L n β
  linarith [h]

/-- **Witness.** `M4SievedDoorSqBlk_L` at the trivial grade: `blockSupSq_integral_le_b40` at
`doorSievedCoeff_L M` (`m4_sievedDoorSqBlk_trivial`'s shape). -/
theorem m4SievedDoorSqBlk_L_trivial_witness (M : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSqBlk_L R M ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro _ H _ _ _ b q _ _ _ _ _
  exact blockSupSq_integral_le_b40 R (a := doorSievedCoeff_L M)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) H (ℓ H q) _

/-- **Witness.** `M4SievedDoorSqBlk_L_gk` at the trivial grade: `blockSupSq_integral_le_b40` at
`doorSievedCoeff_L_gk K M` (`m4_sievedDoorSqBlk_trivial`'s shape). -/
theorem m4SievedDoorSqBlk_L_gk_trivial_witness (K M : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSqBlk_L_gk K R M ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro _ H _ _ _ b q _ _ _ _ _
  exact blockSupSq_integral_le_b40 R (a := doorSievedCoeff_L_gk K M)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) H (ℓ H q) _

/-- **Witness.** `M4SievedDoorSqBlk2` at the trivial grade: `blockSupSq_integral_le_b40` at
`doorSievedCoeff M` (`m4_sievedDoorSqBlk_trivial`'s shape). -/
theorem m4SievedDoorSqBlk2_trivial_witness (M : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSqBlk2 R M ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro _ H _ _ _ b q _ _ _ _ _
  exact blockSupSq_integral_le_b40 R (norm_doorSievedCoeff_le_one M) H (ℓ H q) _

/-- **Witness.** `M4SievedDoorSqBlk2_gk` at the trivial grade: `blockSupSq_integral_le_b40` at
`doorSievedCoeff_gk K M` (`m4_sievedDoorSqBlk_trivial`'s shape). -/
theorem m4SievedDoorSqBlk2_gk_trivial_witness (K M : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSqBlk2_gk K R M ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro _ H _ _ _ b q _ _ _ _ _
  exact blockSupSq_integral_le_b40 R (norm_doorSievedCoeff_le_one_gk K M) H (ℓ H q) _

/-- **Witness.** `M4SievedDoorSqBlk2_L` at the trivial grade: `blockSupSq_integral_le_b40` at
`doorSievedCoeff_L M` (`m4_sievedDoorSqBlk_trivial`'s shape). -/
theorem m4SievedDoorSqBlk2_L_trivial_witness (M : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSqBlk2_L R M ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro _ H _ _ _ b q _ _ _ _ _
  exact blockSupSq_integral_le_b40 R (a := doorSievedCoeff_L M)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) H (ℓ H q) _

/-- **Witness.** `M4SievedDoorSqBlk2_L_gk` at the trivial grade: `blockSupSq_integral_le_b40`
at `doorSievedCoeff_L_gk K M` (`m4_sievedDoorSqBlk_trivial`'s shape). -/
theorem m4SievedDoorSqBlk2_L_gk_trivial_witness (K M : ℕ) (ℓ : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSqBlk2_L_gk K R M ℓ (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro _ H _ _ _ b q _ _ _ _ _
  exact blockSupSq_integral_le_b40 R (a := doorSievedCoeff_L_gk K M)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) H (ℓ H q) _

/-! ## §3 — the `absWindowSum` door-ladder block sum -/

/-- **THE WINDOW LADDER SUM AT GRADE `1`** — `m4_blockMeanSq_trivial` (`M4BridgeCover`) generic
in a `1`-bounded coefficient `a`. -/
theorem absWindowSum_ladder_sum_le_b40 (R : ChowlaRegime) {a : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    {H : ℕ} (hhi : H ≤ R.Hhi) (i : ℕ) (α : ℝ) :
    ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i), ‖absWindowSum a H n α‖ ^ 2
      ≤ 1 * (H : ℝ) ^ 2 * (doorLadder R.x H (i + 1) : ℝ) := by
  have hxH : H + 1 ≤ R.x := regime_window_headroom R hhi
  have hterm : ∀ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      ‖absWindowSum a H n α‖ ^ 2 ≤ (H : ℝ) ^ 2 := by
    intro n _
    have h := norm_absWindowSum_le ha H n α
    have h0 := norm_nonneg (absWindowSum a H n α)
    nlinarith only [h, h0, (Nat.cast_nonneg _ : 0 ≤ ↑H)]
  have hcard : ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      ‖absWindowSum a H n α‖ ^ 2
      ≤ ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ) * (H : ℝ) ^ 2 := by
    calc ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
          ‖absWindowSum a H n α‖ ^ 2
        ≤ ∑ _n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i), (H : ℝ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ)
            * (H : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc := doorLadder_card_Ioc_le R.x H i
  have hpos := doorLadder_pos hxH (i + 1)
  nlinarith only [hc, hcard, sq_nonneg (H : ℝ)]

/-- **Witness.** `M4BlockMeanSq_L` at the trivial grade: `absWindowSum_ladder_sum_le_b40` at
`doorSievedCoeff_L M` (`m4_blockMeanSq_trivial`'s shape). -/
theorem m4BlockMeanSq_L_trivial_witness (M k : ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSq_L R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H _ hhi α _ i _ => absWindowSum_ladder_sum_le_b40 R
    (a := doorSievedCoeff_L M) (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m)
    hhi i α⟩

/-- **Witness.** `M4BlockMeanSq_L_gk` at the trivial grade: `absWindowSum_ladder_sum_le_b40` at
`doorSievedCoeff_L_gk K M` (`m4_blockMeanSq_trivial`'s shape). -/
theorem m4BlockMeanSq_L_gk_trivial_witness (K M k : ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSq_L_gk K R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H _ hhi α _ i _ => absWindowSum_ladder_sum_le_b40 R
    (a := doorSievedCoeff_L_gk K M)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) hhi i α⟩

/-! ## §4 — the `subWindowSup` door-ladder block sum -/

/-- **THE SUB-WINDOW SUP LADDER SUM AT GRADE `1`** — `m4_blockMeanSqSup_trivial` (`M4Join`)
generic in a `1`-bounded coefficient `a`. -/
theorem subWindowSup_ladder_sum_le_b40 (R : ChowlaRegime) {a : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    {H : ℕ} (hhi : H ≤ R.Hhi) (i : ℕ) (β : ℝ) :
    ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i), (subWindowSup a H n β) ^ 2
      ≤ 1 * (H : ℝ) ^ 2 * (doorLadder R.x H (i + 1) : ℝ) := by
  have hxH : H + 1 ≤ R.x := regime_window_headroom R hhi
  have hterm : ∀ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      (subWindowSup a H n β) ^ 2 ≤ (H : ℝ) ^ 2 := by
    intro n _
    have h := subWindowSup_le_of_norm_le_one ha H n β
    have h0 := subWindowSup_nonneg a H n β
    nlinarith
  have hcard : ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      (subWindowSup a H n β) ^ 2
      ≤ ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ)
        * (H : ℝ) ^ 2 := by
    calc ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
          (subWindowSup a H n β) ^ 2
        ≤ ∑ _n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i), (H : ℝ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ)
            * (H : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc := doorLadder_card_Ioc_le R.x H i
  have hpos := doorLadder_pos hxH (i + 1)
  nlinarith

/-- **Witness.** `M4BlockMeanSqSup_L` at the trivial grade: `subWindowSup_ladder_sum_le_b40` at
`doorSievedCoeff_L M` (`m4_blockMeanSqSup_trivial`'s shape). -/
theorem m4BlockMeanSqSup_L_trivial_witness (M k : ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqSup_L R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H _ hhi b q _ _ i _ => subWindowSup_ladder_sum_le_b40 R
    (a := doorSievedCoeff_L M) (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m)
    hhi i ((b : ℝ) / (q : ℝ))⟩

/-- **Witness.** `M4BlockMeanSqSupQ_L` at the trivial grade: `subWindowSup_ladder_sum_le_b40` at
`doorSievedCoeff_L M`, then `1 ≤ q²` (`m4_blockMeanSqSup_trivial`'s shape). -/
theorem m4BlockMeanSqSupQ_L_trivial_witness (M k : ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqSupQ_L R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro H _ hhi b q hq _ i _
  have h := subWindowSup_ladder_sum_le_b40 R (a := doorSievedCoeff_L M)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) hhi i ((b : ℝ) / (q : ℝ))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hP : (0 : ℝ) ≤ (H : ℝ) ^ 2 * (doorLadder R.x H (i + 1) : ℝ) := by positivity
  try dsimp only
  nlinarith

/-- **Witness.** `M4BlockMeanSqSupQ_L_gk` at the trivial grade: `subWindowSup_ladder_sum_le_b40`
at `doorSievedCoeff_L_gk K M`, then `1 ≤ q²` (`m4_blockMeanSqSup_trivial`'s shape). -/
theorem m4BlockMeanSqSupQ_L_gk_trivial_witness (K M k : ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqSupQ_L_gk K R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro H _ hhi b q hq _ i _
  have h := subWindowSup_ladder_sum_le_b40 R (a := doorSievedCoeff_L_gk K M)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) hhi i ((b : ℝ) / (q : ℝ))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hP : (0 : ℝ) ≤ (H : ℝ) ^ 2 * (doorLadder R.x H (i + 1) : ℝ) := by positivity
  try dsimp only
  nlinarith

/-! ## §5 — the χ-twisted shifted block over `(Ad, zd)` -/

/-- **THE SHIFTED FAMILY AT GRADE `1`, OVER `(Ad, zd)`** — `m4_chiShiftBlock_trivial`
(`M4Maximal`) at every door parameter pair, with `norm_sum_doorWinAZ_le` as the window bound. -/
theorem m4_chiShiftBlockAZ_trivial_b40 (Ad zd : ℕ) (R : ChowlaRegime) (M k : ℕ) :
    M4ChiShiftBlockMeanSqAZ Ad zd R M k (fun _ _ => 1) := by
  intro H _ _ q _ _ i _ χ j _ s _
  have hfit := doorLadder_fit R.x H i
  set A := doorLadder R.x H (i + 1) with hA
  set B := doorLadder R.x H i with hB
  have hterm : ∀ n ∈ Finset.Ioc (A + s) (B + s),
      ‖∑ m ∈ doorWinAZ Ad zd M (2 ^ j) n, liouChi χ m‖ ^ 2 ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 := by
    intro n _
    have h := norm_sum_doorWinAZ_le Ad zd χ M (2 ^ j) n
    have h0 : (0 : ℝ) ≤ ‖∑ m ∈ doorWinAZ Ad zd M (2 ^ j) n, liouChi χ m‖ := norm_nonneg _
    have h2 : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h, h0, h2]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hcast : ((B + s - (A + s) : ℕ) : ℝ) ≤ (A : ℝ) := by
    have hnat : B + s - (A + s) ≤ A := by omega
    exact_mod_cast hnat
  have h2j : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 := by positivity
  calc ((B + s - (A + s) : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ 2
      ≤ (A : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcast h2j
    _ = 1 * ((2 ^ j : ℕ) : ℝ) ^ 2 * (A : ℝ) := by ring

/-- **Witness.** `M4ChiShiftBlockMeanSqAZ` at the trivial grade, at every `(Ad, zd)`:
`m4_chiShiftBlockAZ_trivial_b40` (`m4_chiShiftBlock_trivial`'s shape). -/
theorem m4ChiShiftBlockMeanSqAZ_trivial_witness (Ad zd M k : ℕ) :
    ∃ R : ChowlaRegime, M4ChiShiftBlockMeanSqAZ Ad zd R M k (fun _ _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiShiftBlockAZ_trivial_b40 Ad zd R M k⟩

/-- **Witness.** `M4ChiShiftBlockMeanSq_L` at the trivial grade: the `AZ` corner at
`(AdoorL M, 3072 * M)` (`m4_chiShiftBlock_trivial`'s shape). -/
theorem m4ChiShiftBlockMeanSq_L_trivial_witness (M k : ℕ) :
    ∃ R : ChowlaRegime, M4ChiShiftBlockMeanSq_L R M k (fun _ _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiShiftBlockAZ_trivial_b40 (AdoorL M) (3072 * M) R M k⟩

/-- **Witness.** `M4ChiShiftBlockMeanSq_L_gk` at the trivial grade: the `AZ` corner at
`(AdoorL M, s13GK K M)` (`m4_chiShiftBlock_trivial`'s shape). -/
theorem m4ChiShiftBlockMeanSq_L_gk_trivial_witness (K M k : ℕ) :
    ∃ R : ChowlaRegime, M4ChiShiftBlockMeanSq_L_gk K R M k (fun _ _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiShiftBlockAZ_trivial_b40 (AdoorL M) (s13GK K M) R M k⟩

/-! ## §6 — the χ-twisted free shifted block over `(Ad, zd)` -/

/-- **THE FREE SHIFTED FAMILY AT GRADE `1`, OVER `(Ad, zd)`** — `m4_chiFreeShiftBlock_trivial`
(`M4CoprimeSupply`) at every door parameter pair, with `norm_sum_doorWinAZ_le`. -/
theorem m4_chiFreeShiftBlockAZ_trivial_b40 (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4ChiFreeShiftBlockMeanSqAZ Ad zd R M (fun _ _ => 1) := by
  intro _ _ _ L _ q _ _ χ j _ s _ A B hA hL4 hfit
  have hterm : ∀ n ∈ Finset.Ioc (A + s) (B + s),
      ‖∑ m ∈ doorWinAZ Ad zd M (2 ^ j) n, liouChi χ m‖ ^ 2 ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 := by
    intro n _
    have h := norm_sum_doorWinAZ_le Ad zd χ M (2 ^ j) n
    have h0 : (0 : ℝ) ≤ ‖∑ m ∈ doorWinAZ Ad zd M (2 ^ j) n, liouChi χ m‖ := norm_nonneg _
    have h2 : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h, h0, h2]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hcast : ((B + s - (A + s) : ℕ) : ℝ) ≤ (A : ℝ) := by
    have hnat : B + s - (A + s) ≤ A := by omega
    exact_mod_cast hnat
  have h2j : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith only [hcast, h2j, sq_nonneg ((2 ^ j : ℕ) : ℝ)]

/-- **Witness.** `M4ChiFreeShiftBlockMeanSq_L` at the trivial grade: the `AZ` corner at
`(AdoorL M, 3072 * M)` (`m4_chiFreeShiftBlock_trivial`'s shape). -/
theorem m4ChiFreeShiftBlockMeanSq_L_trivial_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiFreeShiftBlockMeanSq_L R M (fun _ _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiFreeShiftBlockAZ_trivial_b40 (AdoorL M) (3072 * M) R M⟩

/-- **Witness.** `M4ChiFreeShiftBlockMeanSq_L_gk` at the trivial grade: the `AZ` corner at
`(AdoorL M, s13GK K M)` (`m4_chiFreeShiftBlock_trivial`'s shape). -/
theorem m4ChiFreeShiftBlockMeanSq_L_gk_trivial_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiFreeShiftBlockMeanSq_L_gk K R M (fun _ _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiFreeShiftBlockAZ_trivial_b40 (AdoorL M) (s13GK K M) R M⟩

/-! ## §7 — the χ-twisted block sup over `(Ad, zd)` -/

/-- **THE χ-TWISTED SUP LADDER SUM AT GRADE `1`, OVER `(Ad, zd)`** — `doorChiSupAZ ≤ H`
(`doorChiSup_le_len`'s route at `doorWinAZ`), then `m4_blockMeanSq_trivial`'s card bound. -/
theorem m4_chiBlockAZ_trivial_b40 (Ad zd : ℕ) (R : ChowlaRegime) (M k : ℕ) :
    M4ChiBlockMeanSqAZ Ad zd R M k (fun _ => 1) := by
  intro H _ hhi q _ _ i _ χ
  have hxH : H + 1 ≤ R.x := regime_window_headroom R hhi
  have hsup : ∀ n, doorChiSupAZ Ad zd χ M H n ≤ (H : ℝ) := by
    intro n
    unfold doorChiSupAZ
    refine Finset.sup'_le _ _ fun Kw hKw => ?_
    exact le_trans (norm_sum_doorWinAZ_le Ad zd χ M Kw n)
      (by exact_mod_cast (Finset.mem_Icc.mp hKw).2)
  have hnn : ∀ n, 0 ≤ doorChiSupAZ Ad zd χ M H n := fun n =>
    le_trans (norm_nonneg _) (le_doorChiSupAZ Ad zd χ M H n (Nat.zero_le H))
  have hterm : ∀ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      (doorChiSupAZ Ad zd χ M H n) ^ 2 ≤ (H : ℝ) ^ 2 := by
    intro n _
    have h := hsup n
    have h0 := hnn n
    nlinarith only [h, h0]
  have hcard : ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      (doorChiSupAZ Ad zd χ M H n) ^ 2
      ≤ ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ)
        * (H : ℝ) ^ 2 := by
    calc ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
          (doorChiSupAZ Ad zd χ M H n) ^ 2
        ≤ ∑ _n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i), (H : ℝ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ)
            * (H : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc := doorLadder_card_Ioc_le R.x H i
  have hpos := doorLadder_pos hxH (i + 1)
  nlinarith only [hc, hcard, sq_nonneg (H : ℝ)]

/-- **Witness.** `M4ChiBlockMeanSq` at the trivial grade: the `AZ` corner at
`(Adoor M, 3072 * M)` (`m4_chiBlockAZ_trivial_b40`). -/
theorem m4ChiBlockMeanSq_trivial_witness (M k : ℕ) :
    ∃ R : ChowlaRegime, M4ChiBlockMeanSq R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiBlockAZ_trivial_b40 (Adoor M) (3072 * M) R M k⟩

/-- **Witness.** `M4ChiBlockMeanSq_gk` at the trivial grade: the `AZ` corner at
`(Adoor M, s13GK K M)` (`m4_chiBlockAZ_trivial_b40`). -/
theorem m4ChiBlockMeanSq_gk_trivial_witness (K M k : ℕ) :
    ∃ R : ChowlaRegime, M4ChiBlockMeanSq_gk K R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiBlockAZ_trivial_b40 (Adoor M) (s13GK K M) R M k⟩

/-- **Witness.** `M4ChiBlockMeanSq_L` at the trivial grade: the `AZ` corner at
`(AdoorL M, 3072 * M)` (`m4_chiBlockAZ_trivial_b40`). -/
theorem m4ChiBlockMeanSq_L_trivial_witness (M k : ℕ) :
    ∃ R : ChowlaRegime, M4ChiBlockMeanSq_L R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiBlockAZ_trivial_b40 (AdoorL M) (3072 * M) R M k⟩

/-- **Witness.** `M4ChiBlockMeanSq_L_gk` at the trivial grade: the `AZ` corner at
`(AdoorL M, s13GK K M)` (`m4_chiBlockAZ_trivial_b40`). -/
theorem m4ChiBlockMeanSq_L_gk_trivial_witness (K M k : ℕ) :
    ∃ R : ChowlaRegime, M4ChiBlockMeanSq_L_gk K R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiBlockAZ_trivial_b40 (AdoorL M) (s13GK K M) R M k⟩

end Salt.MR

#audit_axioms Salt.MR.blockSupSq_ladder_sum_le_b40
  Salt.MR.m4BlockMeanSqBlk_L_trivial_witness Salt.MR.m4BlockMeanSqBlk_L_gk_trivial_witness
  Salt.MR.m4BlockMeanSqBlk2_trivial_witness Salt.MR.m4BlockMeanSqBlk2_gk_trivial_witness
  Salt.MR.m4BlockMeanSqBlk2_L_trivial_witness Salt.MR.m4BlockMeanSqBlk2_L_gk_trivial_witness
  Salt.MR.blockSupSq_integral_le_b40
  Salt.MR.m4SievedDoorSqBlk_L_trivial_witness Salt.MR.m4SievedDoorSqBlk_L_gk_trivial_witness
  Salt.MR.m4SievedDoorSqBlk2_trivial_witness Salt.MR.m4SievedDoorSqBlk2_gk_trivial_witness
  Salt.MR.m4SievedDoorSqBlk2_L_trivial_witness Salt.MR.m4SievedDoorSqBlk2_L_gk_trivial_witness
  Salt.MR.absWindowSum_ladder_sum_le_b40
  Salt.MR.m4BlockMeanSq_L_trivial_witness Salt.MR.m4BlockMeanSq_L_gk_trivial_witness
  Salt.MR.subWindowSup_ladder_sum_le_b40 Salt.MR.m4BlockMeanSqSup_L_trivial_witness
  Salt.MR.m4BlockMeanSqSupQ_L_trivial_witness Salt.MR.m4BlockMeanSqSupQ_L_gk_trivial_witness
  Salt.MR.m4_chiShiftBlockAZ_trivial_b40 Salt.MR.m4ChiShiftBlockMeanSqAZ_trivial_witness
  Salt.MR.m4ChiShiftBlockMeanSq_L_trivial_witness Salt.MR.m4ChiShiftBlockMeanSq_L_gk_trivial_witness
  Salt.MR.m4_chiFreeShiftBlockAZ_trivial_b40
  Salt.MR.m4ChiFreeShiftBlockMeanSq_L_trivial_witness
  Salt.MR.m4ChiFreeShiftBlockMeanSq_L_gk_trivial_witness
  Salt.MR.m4_chiBlockAZ_trivial_b40 Salt.MR.m4ChiBlockMeanSq_trivial_witness
  Salt.MR.m4ChiBlockMeanSq_gk_trivial_witness Salt.MR.m4ChiBlockMeanSq_L_trivial_witness
  Salt.MR.m4ChiBlockMeanSq_L_gk_trivial_witness
