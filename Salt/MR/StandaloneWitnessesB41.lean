/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.M4ChiSummed
import Salt.MR.M4RowLinear
import Salt.MR.M4WaveClosed
import Salt.MR.M4WaveLinear
import Salt.MR.M4NonCoprime
import Salt.MR.M4CoprimeSupply
import Salt.MR.M4Maximal
import Salt.MR.M4BridgeCover
import Salt.Entropy.Chowla.Diverge

/-!
# ⟦O114 BATCH 41⟧ — χ-summed, class and coprime bundles at the trivial grade

An O114 INHABITANT file: each `_trivial_witness` below is a witness of one hypothesis bundle at
its trivial grade, from `1`-bounded data, and not a producer.  The trivial grade fails every
consumer's grade gate, so no consumer chain is discharged here; all of each bundle's content is
its grade.  Each witness is used at the unconditional regime `chowlaRegime_exists` gives
(`Salt.Entropy.Chowla.Diverge`), so the regime it binds is supplied, not assumed.

Five families, each with generic cores (names ending `_b41`) and one witness per bundle:

1. the χ-summed shifted block over `(Ad, zd)` (`m4_chiSummedShiftBlock_trivial`'s shape), grade
   `arcDen 12 H`, two bundles;
2. the χ-summed narrowed block sup over `(Ad, zd)` (`m4_chiSummedBlockN_trivial`'s shape), grade
   `5 * arcDen 12 H`, two bundles;
3. the χ-summed BIG row (`m4_chiSummedFreeRow_trivial_L` with the door floor dropped), grade
   `4 * arcDen 12 H`, two bundles;
4. the class sup over `(Ad, zd)` (`m4_classBlockMeanSq_trivial`'s shape), grade `1`, three;
5. the coprime class sups over `(Ad, zd)` (`m4_coprimeBlockMeanSq_trivial`'s,
   `m4_coprimeBlockMeanSqN_trivial`'s and `m4_coprimeChiBlockMeanSqN_trivial`'s shapes), grade
   `5`, eight bundles.

Families 1, 2, 4 and 5 hold at every door parameter pair `(Ad, zd)`; the named `_L` and `_L_gk`
bundles are corners of the `AZ` forms, each a definitional unfolding.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace Salt.MR

open Salt.Entropy.Chowla
open G2Scaffold

/-! ## §1 — the χ-summed shifted block over `(Ad, zd)` -/

/-- **THE χ-SUMMED SHIFTED BLOCK AT GRADE `arcDen 12 H`, OVER `(Ad, zd)`** —
`m4_chiSummedShiftBlock_trivial` (`M4ChiSummed`) at every door parameter pair. -/
theorem m4_chiSummedShiftBlockAZ_trivial_b41 (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4ChiSummedFreeShiftBlockAZ Ad zd R M (fun _ H => arcDen 12 H) := by
  intro H _ _ L _ q hq hqQ j _ s _ A B hA _ _ _ _ hL4 hfit
  haveI : NeZero q := ⟨hq.ne'⟩
  have harc0 : (0 : ℝ) ≤ arcDen 12 H := le_trans (by positivity) hqQ
  have hP0 : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ 2 := sq_nonneg _
  have hper : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      ∑ n ∈ Finset.Ioc (A + s) (B + s),
          ‖∑ m ∈ doorWinAZ Ad zd M (2 ^ j) n, liouChi χ m‖ ^ 2
        ≤ (A : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ 2 := by
    intro χ _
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
    nlinarith only [hcast, hP0]
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_dirichletCharacter_nat q] at hsum
  have hφq : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hφarc : (q.totient : ℝ) ≤ arcDen 12 H := le_trans hφq hqQ
  have hmid : (q.totient : ℝ) * ((A : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ 2)
      ≤ arcDen 12 H * ((A : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ 2) := by
    refine mul_le_mul_of_nonneg_right hφarc ?_
    positivity
  linarith only [hmid, hsum, mul_nonneg harc0 hP0]

/-- **Witness.** `M4ChiSummedFreeShiftBlock_L` at the trivial grade: the `AZ` corner at
`(AdoorL M, 3072 * M)` (`m4_chiSummedShiftBlock_trivial`'s shape). -/
theorem m4ChiSummedFreeShiftBlock_L_trivial_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiSummedFreeShiftBlock_L R M (fun _ H => arcDen 12 H) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiSummedShiftBlockAZ_trivial_b41 (AdoorL M) (3072 * M) R M⟩

/-- **Witness.** `M4ChiSummedFreeShiftBlock_L_gk` at the trivial grade: the `AZ` corner at
`(AdoorL M, s13GK K M)` (`m4_chiSummedShiftBlock_trivial`'s shape). -/
theorem m4ChiSummedFreeShiftBlock_L_gk_trivial_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiSummedFreeShiftBlock_L_gk K R M (fun _ H => arcDen 12 H) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiSummedShiftBlockAZ_trivial_b41 (AdoorL M) (s13GK K M) R M⟩

/-! ## §2 — the χ-summed narrowed block sup over `(Ad, zd)` -/

/-- `doorChiSup_le_len` (`M4CoprimeSupply`) at `doorChiSupAZ`, by `norm_sum_doorWinAZ_le`. -/
theorem doorChiSupAZ_le_len_b41 (Ad zd : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (M L n : ℕ) :
    doorChiSupAZ Ad zd χ M L n ≤ (L : ℝ) := by
  unfold doorChiSupAZ
  refine Finset.sup'_le _ _ fun Kw hKw => ?_
  exact le_trans (norm_sum_doorWinAZ_le Ad zd χ M Kw n)
    (by exact_mod_cast (Finset.mem_Icc.mp hKw).2)

/-- `doorChiSupAZ` is nonnegative: it dominates the norm of its empty-window term. -/
theorem doorChiSupAZ_nonneg_b41 (Ad zd : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (M L n : ℕ) :
    0 ≤ doorChiSupAZ Ad zd χ M L n :=
  le_trans (norm_nonneg _) (le_doorChiSupAZ Ad zd χ M L n (Nat.zero_le L))

/-- **THE χ-SUMMED NARROWED BLOCK AT GRADE `5 * arcDen 12 H`, OVER `(Ad, zd)`** —
`m4_chiSummedBlockN_trivial` (`M4ChiSummed`) at every door parameter pair. -/
theorem m4_chiSummedBlockNAZ_trivial_b41 (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4ChiSummedBlockMeanSqNAZ Ad zd R M (fun H => 5 * arcDen 12 H) := by
  intro H _ _ L _ _ q hq hqQ A B hA _ _ _ _ hfit
  haveI : NeZero q := ⟨hq.ne'⟩
  have hper : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      ∑ n ∈ Finset.Ioc A B, (doorChiSupAZ Ad zd χ M L n) ^ 2
        ≤ 5 * (L : ℝ) ^ 2 * (A : ℝ) := by
    intro χ _
    have hterm : ∀ n ∈ Finset.Ioc A B, (doorChiSupAZ Ad zd χ M L n) ^ 2 ≤ (L : ℝ) ^ 2 := by
      intro n _
      have h := doorChiSupAZ_le_len_b41 Ad zd χ M L n
      have h0 := doorChiSupAZ_nonneg_b41 Ad zd χ M L n
      nlinarith only [h, h0]
    have hsum : ∑ n ∈ Finset.Ioc A B, (doorChiSupAZ Ad zd χ M L n) ^ 2
        ≤ ((Finset.Ioc A B).card : ℝ) * (L : ℝ) ^ 2 := by
      calc ∑ n ∈ Finset.Ioc A B, (doorChiSupAZ Ad zd χ M L n) ^ 2
          ≤ ∑ _n ∈ Finset.Ioc A B, (L : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ = ((Finset.Ioc A B).card : ℝ) * (L : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.Ioc A B).card : ℝ) ≤ 5 * (A : ℝ) := by
      rw [Nat.card_Ioc]
      have hn : B - A ≤ 5 * A := by omega
      exact_mod_cast hn
    nlinarith only [hc, hsum, sq_nonneg (L : ℝ)]
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_dirichletCharacter_nat q] at hsum
  have hφq : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hφarc : (q.totient : ℝ) ≤ arcDen 12 H := le_trans hφq hqQ
  have hmid : (q.totient : ℝ) * (5 * (L : ℝ) ^ 2 * (A : ℝ))
      ≤ arcDen 12 H * (5 * (L : ℝ) ^ 2 * (A : ℝ)) := by
    refine mul_le_mul_of_nonneg_right hφarc ?_
    positivity
  linarith only [hmid, hsum]

/-- **Witness.** `M4ChiSummedBlockMeanSqN_L` at the trivial grade: the `AZ` corner at
`(AdoorL M, 3072 * M)` (`m4_chiSummedBlockN_trivial`'s shape). -/
theorem m4ChiSummedBlockMeanSqN_L_trivial_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiSummedBlockMeanSqN_L R M (fun H => 5 * arcDen 12 H) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiSummedBlockNAZ_trivial_b41 (AdoorL M) (3072 * M) R M⟩

/-- **Witness.** `M4ChiSummedBlockMeanSqN_L_gk` at the trivial grade: the `AZ` corner at
`(AdoorL M, s13GK K M)` (`m4_chiSummedBlockN_trivial`'s shape). -/
theorem m4ChiSummedBlockMeanSqN_L_gk_trivial_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiSummedBlockMeanSqN_L_gk K R M (fun H => 5 * arcDen 12 H) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiSummedBlockNAZ_trivial_b41 (AdoorL M) (s13GK K M) R M⟩

/-! ## §3 — the χ-summed BIG row -/

/-- **Witness.** `M4ChiSummedFreeRowBig_L` at the trivial grade: the landed
`m4_chiSummedFreeRow_trivial_L`, with the door-floor binder `doorRowFloorL M ≤ j` dropped. -/
theorem m4ChiSummedFreeRowBig_L_trivial_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiSummedFreeRowBig_L R M (fun _ H => 4 * arcDen 12 H) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H hlo hhi L hLH q hq hqQ j hjL _ A hA hAj hAsq hAx hAcap s hsL =>
    m4_chiSummedFreeRow_trivial_L R M H hlo hhi L hLH q hq hqQ j hjL A hA hAj hAsq hAx hAcap
      s hsL⟩

/-- **Witness.** `M4ChiSummedFreeRowBig_L_gk` at the trivial grade: the landed
`m4_chiSummedFreeRow_trivial_L_gk`, with the door-floor binder `doorRowFloorL M ≤ j` dropped. -/
theorem m4ChiSummedFreeRowBig_L_gk_trivial_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiSummedFreeRowBig_L_gk K R M (fun _ H => 4 * arcDen 12 H) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H hlo hhi L hLH q hq hqQ j hjL _ A hA hAj hAsq hAx hAcap s hsL =>
    m4_chiSummedFreeRow_trivial_L_gk K R M H hlo hhi L hLH q hq hqQ j hjL A hA hAj hAsq hAx
      hAcap s hsL⟩

/-! ## §4 — the class sup over `(Ad, zd)` -/

/-- The door's sieved coefficient over `(Ad, zd)` is `1`-bounded (`norm_memSCoeff_le_one`). -/
theorem norm_doorSievedCoeffAZ_le_one_b41 (Ad zd M : ℕ) (m : ℕ) :
    ‖doorSievedCoeffAZ Ad zd M m‖ ≤ 1 :=
  norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m

/-- **THE CLASS SUP AT GRADE `1`, OVER `(Ad, zd)`** — `m4_classBlockMeanSq_trivial`
(`M4WaveClosed`) at every door parameter pair. -/
theorem m4_classBlockMeanSqAZ_trivial_b41 (Ad zd : ℕ) (R : ChowlaRegime) (M k : ℕ) :
    M4ClassBlockMeanSqAZ Ad zd R M k (fun _ => 1) := by
  intro H _ hhi q _ _ i _ r _
  have hxH : H + 1 ≤ R.x := regime_window_headroom R hhi
  have hterm : ∀ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      (classSup (doorSievedCoeffAZ Ad zd M) H n q r) ^ 2 ≤ (H : ℝ) ^ 2 := by
    intro n _
    have h := classSup_le_of_norm_le_one (norm_doorSievedCoeffAZ_le_one_b41 Ad zd M) H n q r
    have h0 := classSup_nonneg (doorSievedCoeffAZ Ad zd M) H n q r
    nlinarith only [h, h0]
  have hsum : ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
      (classSup (doorSievedCoeffAZ Ad zd M) H n q r) ^ 2
      ≤ ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ)
        * (H : ℝ) ^ 2 := by
    calc ∑ n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i),
          (classSup (doorSievedCoeffAZ Ad zd M) H n q r) ^ 2
        ≤ ∑ _n ∈ Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i), (H : ℝ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ioc (doorLadder R.x H (i + 1)) (doorLadder R.x H i)).card : ℝ)
            * (H : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc := doorLadder_card_Ioc_le R.x H i
  have hpos := doorLadder_pos hxH (i + 1)
  nlinarith only [hc, hsum, sq_nonneg (H : ℝ)]

/-- **Witness.** `M4ClassBlockMeanSqAZ` at the trivial grade, at every `(Ad, zd)`:
`m4_classBlockMeanSqAZ_trivial_b41` (`m4_classBlockMeanSq_trivial`'s shape). -/
theorem m4ClassBlockMeanSqAZ_trivial_witness (Ad zd M k : ℕ) :
    ∃ R : ChowlaRegime, M4ClassBlockMeanSqAZ Ad zd R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_classBlockMeanSqAZ_trivial_b41 Ad zd R M k⟩

/-- **Witness.** `M4ClassBlockMeanSq_L` at the trivial grade: the `AZ` corner at
`(AdoorL M, 3072 * M)` (`m4_classBlockMeanSq_trivial`'s shape). -/
theorem m4ClassBlockMeanSq_L_trivial_witness (M k : ℕ) :
    ∃ R : ChowlaRegime, M4ClassBlockMeanSq_L R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_classBlockMeanSqAZ_trivial_b41 (AdoorL M) (3072 * M) R M k⟩

/-- **Witness.** `M4ClassBlockMeanSq_L_gk` at the trivial grade: the `AZ` corner at
`(AdoorL M, s13GK K M)` (`m4_classBlockMeanSq_trivial`'s shape). -/
theorem m4ClassBlockMeanSq_L_gk_trivial_witness (K M k : ℕ) :
    ∃ R : ChowlaRegime, M4ClassBlockMeanSq_L_gk K R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_classBlockMeanSqAZ_trivial_b41 (AdoorL M) (s13GK K M) R M k⟩

/-! ## §5 — the coprime class sups over `(Ad, zd)` -/

/-- **THE COPRIME FAMILY AT GRADE `5`, OVER `(Ad, zd)`** — `m4_coprimeBlockMeanSq_trivial`
(`M4NonCoprime`) at every door parameter pair. -/
theorem m4_coprimeBlockMeanSqAZ_trivial_b41 (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4CoprimeBlockMeanSqAZ Ad zd R M (fun _ => 5) := by
  intro _ _ _ L _ q _ _ r _ _ A B hA hfit
  have hterm : ∀ n ∈ Finset.Ioc A B,
      (classSup (doorSievedCoeffAZ Ad zd M) L n q r) ^ 2 ≤ (L : ℝ) ^ 2 := by
    intro n _
    have h := classSup_le_of_norm_le_one (norm_doorSievedCoeffAZ_le_one_b41 Ad zd M) L n q r
    have h0 := classSup_nonneg (doorSievedCoeffAZ Ad zd M) L n q r
    nlinarith only [h, h0]
  have hsum : ∑ n ∈ Finset.Ioc A B, (classSup (doorSievedCoeffAZ Ad zd M) L n q r) ^ 2
      ≤ ((Finset.Ioc A B).card : ℝ) * (L : ℝ) ^ 2 := by
    calc ∑ n ∈ Finset.Ioc A B, (classSup (doorSievedCoeffAZ Ad zd M) L n q r) ^ 2
        ≤ ∑ _n ∈ Finset.Ioc A B, (L : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = ((Finset.Ioc A B).card : ℝ) * (L : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.Ioc A B).card : ℝ) ≤ 5 * (A : ℝ) := by
    rw [Nat.card_Ioc]
    have hn : B - A ≤ 5 * A := by omega
    exact_mod_cast hn
  nlinarith only [hc, hsum, sq_nonneg (L : ℝ)]

/-- **THE NARROWED COPRIME FAMILY AT GRADE `5`, OVER `(Ad, zd)`** — the full family with the
narrowing binder dropped (`m4_coprimeBlockMeanSqN_trivial`'s route). -/
theorem m4_coprimeBlockMeanSqNAZ_trivial_b41 (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4CoprimeBlockMeanSqNAZ Ad zd R M (fun _ => 5) :=
  fun H hlo hhi L hLH _ q hq hqQ r hrq hcop A B hA hfit =>
    m4_coprimeBlockMeanSqAZ_trivial_b41 Ad zd R M H hlo hhi L hLH q hq hqQ r hrq hcop A B hA
      hfit

/-- **THE χ-LAYER AT GRADE `5`, OVER `(Ad, zd)`** — `m4_coprimeChiBlockMeanSqN_trivial`
(`M4CoprimeSupply`) at every door parameter pair, with `doorChiSupAZ_le_len_b41`. -/
theorem m4_coprimeChiBlockMeanSqNAZ_trivial_b41 (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4CoprimeChiBlockMeanSqNAZ Ad zd R M (fun _ => 5) := by
  intro _ _ _ L _ _ q _ _ χ A B hA hfit
  have hterm : ∀ n ∈ Finset.Ioc A B, (doorChiSupAZ Ad zd χ M L n) ^ 2 ≤ (L : ℝ) ^ 2 := by
    intro n _
    have h := doorChiSupAZ_le_len_b41 Ad zd χ M L n
    have h0 := doorChiSupAZ_nonneg_b41 Ad zd χ M L n
    nlinarith only [h, h0]
  have hsum : ∑ n ∈ Finset.Ioc A B, (doorChiSupAZ Ad zd χ M L n) ^ 2
      ≤ ((Finset.Ioc A B).card : ℝ) * (L : ℝ) ^ 2 := by
    calc ∑ n ∈ Finset.Ioc A B, (doorChiSupAZ Ad zd χ M L n) ^ 2
        ≤ ∑ _n ∈ Finset.Ioc A B, (L : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = ((Finset.Ioc A B).card : ℝ) * (L : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.Ioc A B).card : ℝ) ≤ 5 * (A : ℝ) := by
    rw [Nat.card_Ioc]
    have hn : B - A ≤ 5 * A := by omega
    exact_mod_cast hn
  nlinarith only [hc, hsum, sq_nonneg (L : ℝ)]

/-- **Witness.** `M4CoprimeBlockMeanSqAZ` at the trivial grade, at every `(Ad, zd)`:
`m4_coprimeBlockMeanSqAZ_trivial_b41` (`m4_coprimeBlockMeanSq_trivial`'s shape). -/
theorem m4CoprimeBlockMeanSqAZ_trivial_witness (Ad zd M : ℕ) :
    ∃ R : ChowlaRegime, M4CoprimeBlockMeanSqAZ Ad zd R M (fun _ => 5) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_coprimeBlockMeanSqAZ_trivial_b41 Ad zd R M⟩

/-- **Witness.** `M4CoprimeBlockMeanSqNAZ` at the trivial grade, at every `(Ad, zd)`:
`m4_coprimeBlockMeanSqNAZ_trivial_b41` (`m4_coprimeBlockMeanSqN_trivial`'s shape). -/
theorem m4CoprimeBlockMeanSqNAZ_trivial_witness (Ad zd M : ℕ) :
    ∃ R : ChowlaRegime, M4CoprimeBlockMeanSqNAZ Ad zd R M (fun _ => 5) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_coprimeBlockMeanSqNAZ_trivial_b41 Ad zd R M⟩

/-- **Witness.** `M4CoprimeBlockMeanSq_L` at the trivial grade: the `AZ` corner at
`(AdoorL M, 3072 * M)` (`m4_coprimeBlockMeanSq_trivial`'s shape). -/
theorem m4CoprimeBlockMeanSq_L_trivial_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4CoprimeBlockMeanSq_L R M (fun _ => 5) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_coprimeBlockMeanSqAZ_trivial_b41 (AdoorL M) (3072 * M) R M⟩

/-- **Witness.** `M4CoprimeBlockMeanSq_L_gk` at the trivial grade: the `AZ` corner at
`(AdoorL M, s13GK K M)` (`m4_coprimeBlockMeanSq_trivial`'s shape). -/
theorem m4CoprimeBlockMeanSq_L_gk_trivial_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4CoprimeBlockMeanSq_L_gk K R M (fun _ => 5) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_coprimeBlockMeanSqAZ_trivial_b41 (AdoorL M) (s13GK K M) R M⟩

/-- **Witness.** `M4CoprimeBlockMeanSqN_L` at the trivial grade: the `AZ` corner at
`(AdoorL M, 3072 * M)` (`m4_coprimeBlockMeanSqN_trivial`'s shape). -/
theorem m4CoprimeBlockMeanSqN_L_trivial_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4CoprimeBlockMeanSqN_L R M (fun _ => 5) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_coprimeBlockMeanSqNAZ_trivial_b41 (AdoorL M) (3072 * M) R M⟩

/-- **Witness.** `M4CoprimeBlockMeanSqN_L_gk` at the trivial grade: the `AZ` corner at
`(AdoorL M, s13GK K M)` (`m4_coprimeBlockMeanSqN_trivial`'s shape). -/
theorem m4CoprimeBlockMeanSqN_L_gk_trivial_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4CoprimeBlockMeanSqN_L_gk K R M (fun _ => 5) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_coprimeBlockMeanSqNAZ_trivial_b41 (AdoorL M) (s13GK K M) R M⟩

/-- **Witness.** `M4CoprimeChiBlockMeanSqN_L` at the trivial grade: the `AZ` corner at
`(AdoorL M, 3072 * M)` (`m4_coprimeChiBlockMeanSqN_trivial`'s shape). -/
theorem m4CoprimeChiBlockMeanSqN_L_trivial_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4CoprimeChiBlockMeanSqN_L R M (fun _ => 5) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_coprimeChiBlockMeanSqNAZ_trivial_b41 (AdoorL M) (3072 * M) R M⟩

/-- **Witness.** `M4CoprimeChiBlockMeanSqN_L_gk` at the trivial grade: the `AZ` corner at
`(AdoorL M, s13GK K M)` (`m4_coprimeChiBlockMeanSqN_trivial`'s shape). -/
theorem m4CoprimeChiBlockMeanSqN_L_gk_trivial_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4CoprimeChiBlockMeanSqN_L_gk K R M (fun _ => 5) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_coprimeChiBlockMeanSqNAZ_trivial_b41 (AdoorL M) (s13GK K M) R M⟩

end Salt.MR

#audit_axioms Salt.MR.m4_chiSummedShiftBlockAZ_trivial_b41
  Salt.MR.m4ChiSummedFreeShiftBlock_L_trivial_witness
  Salt.MR.m4ChiSummedFreeShiftBlock_L_gk_trivial_witness
  Salt.MR.doorChiSupAZ_le_len_b41 Salt.MR.doorChiSupAZ_nonneg_b41
  Salt.MR.m4_chiSummedBlockNAZ_trivial_b41
  Salt.MR.m4ChiSummedBlockMeanSqN_L_trivial_witness
  Salt.MR.m4ChiSummedBlockMeanSqN_L_gk_trivial_witness
  Salt.MR.m4ChiSummedFreeRowBig_L_trivial_witness
  Salt.MR.m4ChiSummedFreeRowBig_L_gk_trivial_witness
  Salt.MR.norm_doorSievedCoeffAZ_le_one_b41 Salt.MR.m4_classBlockMeanSqAZ_trivial_b41
  Salt.MR.m4ClassBlockMeanSqAZ_trivial_witness Salt.MR.m4ClassBlockMeanSq_L_trivial_witness
  Salt.MR.m4ClassBlockMeanSq_L_gk_trivial_witness
  Salt.MR.m4_coprimeBlockMeanSqAZ_trivial_b41 Salt.MR.m4_coprimeBlockMeanSqNAZ_trivial_b41
  Salt.MR.m4_coprimeChiBlockMeanSqNAZ_trivial_b41
  Salt.MR.m4CoprimeBlockMeanSqAZ_trivial_witness Salt.MR.m4CoprimeBlockMeanSqNAZ_trivial_witness
  Salt.MR.m4CoprimeBlockMeanSq_L_trivial_witness Salt.MR.m4CoprimeBlockMeanSq_L_gk_trivial_witness
  Salt.MR.m4CoprimeBlockMeanSqN_L_trivial_witness
  Salt.MR.m4CoprimeBlockMeanSqN_L_gk_trivial_witness
  Salt.MR.m4CoprimeChiBlockMeanSqN_L_trivial_witness
  Salt.MR.m4CoprimeChiBlockMeanSqN_L_gk_trivial_witness
