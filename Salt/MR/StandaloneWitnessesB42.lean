/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.M4ClassPrice
import Salt.MR.M4Join
import Salt.MR.M4ChiSummed
import Salt.MR.M4ChiSocketWire
import Salt.MR.M4LadderLinear
import Salt.MR.M4BridgePhase
import Salt.MR.M4CoprimeSupply
import Salt.MR.S16FlatTerminalLinearH
import Salt.MR.TierSSocket
import Salt.Entropy.Chowla.Diverge

/-!
# ⟦O114 BATCH 42⟧ — q-graded sups, χ-summed rows and the linear door sup at the trivial grade

An O114 INHABITANT file: each `_trivial_witness` below is a witness of one hypothesis bundle at
its trivial grade, from `1`-bounded data, and not a producer.  The trivial grade fails every
consumer's grade gate, so no consumer chain is discharged here; all of each bundle's content is
its grade.  The forms over `(Ad, zd)` hold at every regime; the others at the regime that
`chowlaRegime_exists` gives (`Salt.Entropy.Chowla.Diverge`), supplied and not assumed.

Five families, with generic cores (names ending `_b42`) and one witness per bundle:

1. the `q`-graded block sup (`m4_blockMeanSqSup_trivial` and its `_gk` twin, then `1 ≤ q²`),
   grade `1`, two bundles;
2. the χ-summed free row over `(Ad, zd)` (`m4_chiSummedFreeRow_trivial`'s shape), grade
   `4 * arcDen 12 H`, one bundle;
3. the χ-summed BIG rows (the landed free-row witnesses with the door floor dropped), grade
   `4 * arcDen 12 H` (`4 * (h * arcDen 12 H)` at the `h`-cap), three bundles;
4. the sieved door sup at the linear door (`m4_sievedDoorSqSup_trivial`'s shape), grade `1`,
   two bundles;
5. the χ-summed shifted block at the `h`-cap (`m4_chiSummedShiftBlock_of_freeRowH_L_gk` at
   the landed `h`-cap free-row witness), grade `2 * (4 * (h * arcDen 12 H))`, one bundle.

Family 2 holds at every door parameter pair `(Ad, zd)`; families 3 and 5 add no new core.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## §1 — the `q`-graded block sup -/

/-- A bound at grade `1` holds at grade `1` against `q²` as well, since `1 ≤ q²` at `0 < q`. -/
theorem le_qsq_grade_b42 {S P X : ℝ} {q : ℕ} (hq : 0 < q) (hP : 0 ≤ P) (hX : 0 ≤ X)
    (h : S ≤ 1 * P * X) : S ≤ 1 * (q : ℝ) ^ 2 * P * X := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq1]
  have hPX : 0 ≤ P * X := mul_nonneg hP hX
  nlinarith only [h, hq2, hPX]

/-- **Witness.** `M4BlockMeanSqSupQ` at the trivial grade: the landed
`m4_blockMeanSqSup_trivial`, then `le_qsq_grade_b42`. -/
theorem m4BlockMeanSqSupQ_trivial_witness (M k : ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqSupQ R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H hlo hhi b q hq hqQ i hi =>
    le_qsq_grade_b42 hq (sq_nonneg _) (Nat.cast_nonneg _)
      (m4_blockMeanSqSup_trivial R M k H hlo hhi b q hq hqQ i hi)⟩

/-- **Witness.** `M4BlockMeanSqSupQ_gk` at the trivial grade: the landed
`m4_blockMeanSqSup_trivial_gk`, then `le_qsq_grade_b42`. -/
theorem m4BlockMeanSqSupQ_gk_trivial_witness (K M k : ℕ) :
    ∃ R : ChowlaRegime, M4BlockMeanSqSupQ_gk K R M k (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H hlo hhi b q hq hqQ i hi =>
    le_qsq_grade_b42 hq (sq_nonneg _) (Nat.cast_nonneg _)
      (m4_blockMeanSqSup_trivial_gk K R M k H hlo hhi b q hq hqQ i hi)⟩

/-! ## §2 — the χ-summed free row over `(Ad, zd)` -/

/-- **THE ROW MEAN SQUARE AT GRADE `4`** — `doorRow_trivial_grade` (`M4DoorClose`) generic in a
`1`-bounded coefficient `a` and a support `s0`. -/
theorem meanSq_shortSum_le_four_b42 {a : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (s0 : Finset ℕ)
    (j : ℕ) {Xd : ℕ} (hXd : 0 < Xd) :
    1 / ((Xd : ℕ) : ℝ)
        * (∫ y in ((Xd : ℕ) : ℝ)..(2 * ((Xd : ℕ) : ℝ)),
            ‖((1 / ((2 ^ j : ℕ) : ℝ) : ℝ) : ℂ) * shortSum a s0 y ((2 ^ j : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 := by
  have hXd0 : (0 : ℝ) < ((Xd : ℕ) : ℝ) := by exact_mod_cast hXd
  have hhN : 0 < 2 ^ j := Nat.two_pow_pos j
  have hh1 : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hhN
  have hh0 : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by linarith
  have hpt : ∀ y ∈ Set.Icc ((Xd : ℕ) : ℝ) (2 * ((Xd : ℕ) : ℝ)),
      ‖((1 / ((2 ^ j : ℕ) : ℝ) : ℝ) : ℂ) * shortSum a s0 y ((2 ^ j : ℕ) : ℝ)‖ ^ 2 ≤ 4 := by
    intro y hy
    have hy0 : (0 : ℝ) ≤ y := le_trans hXd0.le hy.1
    have hs := norm_shortSum_le ha s0 (x := y) (hlen := ((2 ^ j : ℕ) : ℝ)) hy0 hh0.le
    have hnm : ‖((1 / ((2 ^ j : ℕ) : ℝ) : ℝ) : ℂ) * shortSum a s0 y ((2 ^ j : ℕ) : ℝ)‖
        = 1 / ((2 ^ j : ℕ) : ℝ) * ‖shortSum a s0 y ((2 ^ j : ℕ) : ℝ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hb : ‖((1 / ((2 ^ j : ℕ) : ℝ) : ℝ) : ℂ) * shortSum a s0 y ((2 ^ j : ℕ) : ℝ)‖ ≤ 2 := by
      rw [hnm]
      have h2h : ‖shortSum a s0 y ((2 ^ j : ℕ) : ℝ)‖ ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by linarith
      calc 1 / ((2 ^ j : ℕ) : ℝ) * ‖shortSum a s0 y ((2 ^ j : ℕ) : ℝ)‖
          ≤ 1 / ((2 ^ j : ℕ) : ℝ) * (2 * ((2 ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2h (by positivity)
        _ = 2 := by field_simp
    have h0 := norm_nonneg (((1 / ((2 ^ j : ℕ) : ℝ) : ℝ) : ℂ) * shortSum a s0 y ((2 ^ j : ℕ) : ℝ))
    nlinarith
  have hint := shortSum_sq_intervalIntegrable a s0 ((2 ^ j : ℕ) : ℝ) ((Xd : ℕ) : ℝ)
    (2 * ((Xd : ℕ) : ℝ))
  have hmono := intervalIntegral.integral_mono_on (a := ((Xd : ℕ) : ℝ))
    (b := 2 * ((Xd : ℕ) : ℝ)) (by linarith) hint intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hbound : (∫ y in ((Xd : ℕ) : ℝ)..(2 * ((Xd : ℕ) : ℝ)),
      ‖((1 / ((2 ^ j : ℕ) : ℝ) : ℝ) : ℂ) * shortSum a s0 y ((2 ^ j : ℕ) : ℝ)‖ ^ 2)
        ≤ ((Xd : ℕ) : ℝ) * 4 := by
    calc _ ≤ (2 * ((Xd : ℕ) : ℝ) - ((Xd : ℕ) : ℝ)) * 4 := hmono
      _ = ((Xd : ℕ) : ℝ) * 4 := by ring
  calc 1 / ((Xd : ℕ) : ℝ)
        * (∫ y in ((Xd : ℕ) : ℝ)..(2 * ((Xd : ℕ) : ℝ)),
            ‖((1 / ((2 ^ j : ℕ) : ℝ) : ℝ) : ℂ) * shortSum a s0 y ((2 ^ j : ℕ) : ℝ)‖ ^ 2)
      ≤ 1 / ((Xd : ℕ) : ℝ) * (((Xd : ℕ) : ℝ) * 4) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 4 := by field_simp

/-- `chiFreeRowSq_le_four` (`M4ChiSummed`) at every door parameter pair `(Ad, zd)`. -/
theorem chiFreeRowSqAZ_le_four_b42 (Ad zd : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (M j : ℕ)
    {X : ℕ} (hX : 0 < X) : chiFreeRowSqAZ Ad zd χ M j X ≤ 4 := by
  unfold chiFreeRowSqAZ
  exact meanSq_shortSum_le_four_b42 (norm_doorChiCoeffAZ_le_one Ad zd χ M) _ j hX

/-- **THE χ-SUMMED FREE ROW AT GRADE `4 * arcDen 12 H`, OVER `(Ad, zd)`** —
`m4_chiSummedFreeRow_trivial` (`M4ChiSummed`) at every door parameter pair. -/
theorem m4ChiSummedFreeRowAZ_trivial_witness (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4ChiSummedFreeRowAZ Ad zd R M (fun _ H => 4 * arcDen 12 H) := by
  intro H _ _ L _ q hq hqQ j _ A hA _ _ _ _ s _
  haveI : NeZero q := ⟨hq.ne'⟩
  have hAs : 0 < A + s := by omega
  have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      chiFreeRowSqAZ Ad zd χ M j (A + s) ≤ 4 := fun χ _ =>
    chiFreeRowSqAZ_le_four_b42 Ad zd χ M j hAs
  have hsum : ∑ χ : DirichletCharacter ℂ q, chiFreeRowSqAZ Ad zd χ M j (A + s)
      ≤ ((Fintype.card (DirichletCharacter ℂ q) : ℕ) : ℝ) * 4 := by
    calc ∑ χ : DirichletCharacter ℂ q, chiFreeRowSqAZ Ad zd χ M j (A + s)
        ≤ ∑ _χ : DirichletCharacter ℂ q, (4 : ℝ) := Finset.sum_le_sum hterm
      _ = ((Fintype.card (DirichletCharacter ℂ q) : ℕ) : ℝ) * 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_dirichletCharacter_nat q] at hsum
  have hφq : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  linarith

/-- `m4ChiSummedFreeRowAZ_trivial_witness` USED at every regime, at `H = L = H₋`, `q = 1`, `j = 0`,
`A = 2x` and `s = 0` (the vacuity gate's Tier B): its gates hold together there, by the three facts
of `TierSSocket` about `A = 2x`. The use shows that, and nothing more. -/
theorem m4ChiSummedFreeRowAZ_trivial_witness_at (Ad zd : ℕ) (R : ChowlaRegime) (M : ℕ) :
    ∑ χ : DirichletCharacter ℂ 1, chiFreeRowSqAZ Ad zd χ M 0 (2 * R.x + 0)
      ≤ 4 * arcDen 12 R.Hlo := by
  have hx : 0 < 2 * R.x := Nat.mul_pos two_pos (lt_of_lt_of_le two_pos R.hx)
  have hD : (1 : ℝ) ≤ arcDen 12 R.Hlo := one_le_arcDen_of_regime (R := R) le_rfl
  exact m4ChiSummedFreeRowAZ_trivial_witness Ad zd R M R.Hlo le_rfl R.hHlohi R.Hlo le_rfl 1 one_pos
    (by rw [Nat.cast_one]; exact hD) 0 (Nat.zero_le _) (2 * R.x) hx (by rw [pow_zero]; exact hx)
    (tierS_sqrt_le_twice_x R.hHlohi) (tierS_window_of_one_le hD) (by push_cast; exact le_rfl) 0
    (Nat.zero_le _)

/-! ## §3 — the χ-summed BIG rows -/

/-- **Witness.** `M4ChiSummedFreeRowBig` at the trivial grade: the landed
`m4_chiSummedFreeRow_trivial`, with the door-floor binder `doorRowFloor M ≤ j` dropped. -/
theorem m4ChiSummedFreeRowBig_trivial_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiSummedFreeRowBig R M (fun _ H => 4 * arcDen 12 H) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H hlo hhi L hLH q hq hqQ j hjL _ A hA hAj hAsq hAx hAcap s hsL =>
    m4_chiSummedFreeRow_trivial R M H hlo hhi L hLH q hq hqQ j hjL A hA hAj hAsq hAx hAcap
      s hsL⟩

/-- **Witness.** `M4ChiSummedFreeRowBig_gk` at the trivial grade: the landed
`m4_chiSummedFreeRow_trivial_gk`, with the door-floor binder `doorRowFloor M ≤ j` dropped. -/
theorem m4ChiSummedFreeRowBig_gk_trivial_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiSummedFreeRowBig_gk K R M (fun _ H => 4 * arcDen 12 H) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H hlo hhi L hLH q hq hqQ j hjL _ A hA hAj hAsq hAx hAcap s hsL =>
    m4_chiSummedFreeRow_trivial_gk K R M H hlo hhi L hLH q hq hqQ j hjL A hA hAj hAsq hAx
      hAcap s hsL⟩

/-- **Witness.** `M4ChiSummedFreeRowBigH_L_gk` at the trivial grade: the landed
`m4_chiSummedFreeRow_trivialH_L_gk`, with the binder `doorRowFloorL M ≤ j` dropped. -/
theorem m4ChiSummedFreeRowBigH_L_gk_trivial_witness (h K M : ℕ) :
    ∃ R : ChowlaRegime,
      M4ChiSummedFreeRowBigH_L_gk h K R M (fun _ H => 4 * ((h : ℝ) * arcDen 12 H)) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, fun H hlo hhi L hLH q hq hqQ j hjL _ A hA hAj hAsq hAx hAcap s hsL =>
    m4_chiSummedFreeRow_trivialH_L_gk h K R M H hlo hhi L hLH q hq hqQ j hjL A hA hAj hAsq
      hAx hAcap s hsL⟩

/-! ## §4 — the sieved door sup at the linear door -/

/-- **THE SIEVED DOOR SUP AT GRADE `1`** — `m4_sievedDoorSqSup_trivial` (`M4BridgePhase`)
generic in a `1`-bounded coefficient `a`. -/
theorem sievedDoorSqSup_le_b42 (R : ChowlaRegime) {a : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (H : ℕ)
    (b : ℤ) {q : ℕ} (hq : 0 < q) :
    (∫ n, (subWindowSup a H n ((b : ℝ) / (q : ℝ))) ^ 2 ∂(logMeasure R.x R.ω))
      ≤ 1 * (q : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq1, (Nat.cast_nonneg _ : 0 ≤ ↑q)]
  refine integral_logMeasure_le_of_le R.hx R.hω (fun n => ?_)
  have hle := subWindowSup_le_of_norm_le_one ha H n ((b : ℝ) / (q : ℝ))
  have h0 := subWindowSup_nonneg a H n ((b : ℝ) / (q : ℝ))
  have hsq : (subWindowSup a H n ((b : ℝ) / (q : ℝ))) ^ 2 ≤ (H : ℝ) ^ 2 := by
    nlinarith only [hle, h0, (Nat.cast_nonneg _ : 0 ≤ ↑H)]
  nlinarith only [hq2, hsq, sq_nonneg (H : ℝ)]

/-- **Witness.** `M4SievedDoorSqSup_L` at the trivial grade: `sievedDoorSqSup_le_b42` at the
linear door's sieved coefficient (`m4_sievedDoorSqSup_trivial`'s shape). -/
theorem m4SievedDoorSqSup_L_trivial_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSqSup_L R M (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro _ H _ _ _ b q hq _
  exact sievedDoorSqSup_le_b42 R
    (a := memSCoeff (calP (AdoorL M) (3072 * M)) (calQK (AdoorL M) (3072 * M) M) 2 liouvilleC)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) H b hq

/-- **Witness.** `M4SievedDoorSqSup_L_gk` at the trivial grade: `sievedDoorSqSup_le_b42` at the
linear door's sieved coefficient at the lever (`m4_sievedDoorSqSup_trivial_gk`'s shape). -/
theorem m4SievedDoorSqSup_L_gk_trivial_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSqSup_L_gk K R M (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  refine ⟨R, ?_⟩
  intro _ H _ _ _ b q hq _
  exact sievedDoorSqSup_le_b42 R
    (a := memSCoeff (calP (AdoorL M) (s13GK K M)) (calQK (AdoorL M) (s13GK K M) M) 2 liouvilleC)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) H b hq

/-! ## §5 — the χ-summed shifted block at the `h`-cap -/

/-- **Witness.** `M4ChiSummedFreeShiftBlockH_L_gk` at the trivial grade: the landed
`m4_chiSummedShiftBlock_of_freeRowH_L_gk` at `m4_chiSummedFreeRow_trivialH_L_gk`. -/
theorem m4ChiSummedFreeShiftBlockH_L_gk_trivial_witness (h K M : ℕ) :
    ∃ R : ChowlaRegime, M4ChiSummedFreeShiftBlockH_L_gk h K R M
      (fun _ H => 2 * (4 * ((h : ℝ) * arcDen 12 H))) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_chiSummedShiftBlock_of_freeRowH_L_gk h K
    (m4_chiSummedFreeRow_trivialH_L_gk h K R M)⟩

end Salt.MR

#audit_axioms Salt.MR.le_qsq_grade_b42 Salt.MR.m4BlockMeanSqSupQ_trivial_witness
  Salt.MR.m4BlockMeanSqSupQ_gk_trivial_witness
  Salt.MR.meanSq_shortSum_le_four_b42 Salt.MR.chiFreeRowSqAZ_le_four_b42
  Salt.MR.m4ChiSummedFreeRowAZ_trivial_witness Salt.MR.m4ChiSummedFreeRowAZ_trivial_witness_at
  Salt.MR.m4ChiSummedFreeRowBig_trivial_witness Salt.MR.m4ChiSummedFreeRowBig_gk_trivial_witness
  Salt.MR.m4ChiSummedFreeRowBigH_L_gk_trivial_witness
  Salt.MR.sievedDoorSqSup_le_b42 Salt.MR.m4SievedDoorSqSup_L_trivial_witness
  Salt.MR.m4SievedDoorSqSup_L_gk_trivial_witness
  Salt.MR.m4ChiSummedFreeShiftBlockH_L_gk_trivial_witness
