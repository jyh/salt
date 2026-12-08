/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Maynard.GehTypeI
import Salt.Chen.WindowedStep
import Salt.MaynardK.Capstone105
import Salt.MaynardK.Slack105
import Salt.MaynardK.Tuple600
import Salt.Maynard.Complete
import Salt.MR.StrideGradeReceipt
import Salt.MR.StridePairReceipt
import Salt.Twelve.GapsUncond
import Salt.Fulcrum.Basic
import Salt.Fulcrum.Gadget
import Salt.Maynard.ShiuDecomp
import Salt.Vk.Spacing

/-!
# O114 inhabitants: standalone bundles at their landed producers' points

PURELY ADDITIVE: no landed declaration is touched.

This is an O114 INHABITANT file. Each theorem below is a closed witness of one hypothesis bundle
at a stated point, read off a landed producer (or, where the producer gives the point only
inside an `∃`, the witness keeps that `∃`). Its theorems are witnesses, not producers: none
adds mathematics the corpus did not already hold; each records that the bundle is inhabited at
the named point.

| bundle | point | landed producer |
|---|---|---|
| `PieceObligation` | `θ = 3999/4000`, head weight `vErr` | `head_obligation` at `y := x` |
| `StepHypW` | `ε = 1/10000`, every `τ` | `stepHypW_holds` |
| `SlackEv105` | `engelsmaTuple` | `winSlackM105_ev` |
| `CompatFrontier` | `k₀ = 2^433`, `T = k₀^{1/8}/log k₀` | `compatFrontier_holds` |
| `LogChowlaAffSupplyW` | `(6, 5, 2)` | `logChowlaAffSupplyW_holds` |
| `GradedAffHeadAt` | `(6, 5, 2)`, `A₀ = 162` | `log_chowla_aff_of_door_crowned_unslotted_g` |
| `MRTUniformityXiL2H` | `h = 1`, a flat regime, `ρ ≤ 1/837782` | `mrtUniformityXiL2H_holds_flat` |
| `MRTUniformityXiL2Set` | `Xi = bigXiH 1`, as above | the same, by the anti-drift `rfl` |
| `MRTUniformityXiL2AffW` | `h = 1`, `(a, b) = (2, 1)` | `mrtUniformityXiL2AffW_holds_flat_stride` |
| `WinFrontierMW` | `D = D₀` of `winSlackM_ev` | `winFrontierMW_of` |
| `SiegelModulusUnbounded` | (no parameters) | `siegel_zeros_isolated_below`, contrapositive |
| `shiuClassII` | `(w, W, n) = (4, 2, 8)` | direct computation |
| `VkSpaced` | `(π·72³/6, 72, 2, 2, 2, 0, 3)` | direct computation |
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-- **Witness.** `PieceObligation` holds at `θ = 3999/4000` for the head weight
`vErr (cbrt x) (cbrt x)`: `head_obligation` at `y := x`. -/
theorem pieceObligation_witness :
    PieceObligation (3999 / 4000) (fun x n => vErr (cbrt x) (cbrt x) n) := by
  intro A hA
  obtain ⟨B, C, hB0, hb⟩ := head_obligation A hA
  exact ⟨B, C, hB0, fun x hx => hb x x hx le_rfl⟩

/-- **Witness.** `StepHypW` holds at `ε = 1/10000` for every `τ`: `stepHypW_holds`. -/
theorem stepHypW_witness : ∀ τ : ℕ → ℝ, Salt.Chen.StepHypW (1 / 10000) τ :=
  fun τ => Salt.Chen.stepHypW_holds (1 / 10000) (by norm_num) τ

/-- **Witness.** `SlackEv105` holds at `TupleChoice := engelsmaTuple`: `winSlackM105_ev`, as
`gaps_le_600` uses it. -/
theorem slackEv105_witness : @Salt.MaynardK.SlackEv105 Salt.MaynardK.engelsmaTuple :=
  @Salt.MaynardK.winSlackM105_ev Salt.MaynardK.engelsmaTuple Salt.MaynardK.hSeq_engelsma_le_743

/-- **Witness.** `CompatFrontier` holds at `k₀ = 2^433`, `T = k₀^{1/8}/log k₀`:
`compatFrontier_holds`, with `log k₀ = 433 · log 2 ≥ 300`. -/
theorem compatFrontier_witness :
    Salt.Maynard.CompatFrontier (2 ^ 433)
      (((2 ^ 433 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) / Real.log ((2 ^ 433 : ℕ) : ℝ)) := by
  have h3072 : ∀ k : ℕ, 12 ≤ k → (3072 : ℕ) ≤ 2 ^ k := fun k hk =>
    le_trans (by norm_num : (3072 : ℕ) ≤ 2 ^ 12) (Nat.pow_le_pow_right (by norm_num) hk)
  have hlog : (300 : ℝ) ≤ Real.log ((2 ^ 433 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  exact Salt.Maynard.compatFrontier_holds (2 ^ 433) (h3072 433 (by norm_num)) hlog

/-- **Witness.** `LogChowlaAffSupplyW` holds at `(a, b, h) = (6, 5, 2)` (the primorial-3 point):
`logChowlaAffSupplyW_holds`, with `gcd(7, 6) ∣ 2` and `log 12 ≤ 7`. -/
theorem logChowlaAffSupplyW_witness : LogChowlaAffSupplyW 6 5 2 := by
  have hah7 : Real.log ((6 * 2 : ℕ) : ℝ) ≤ 7 := by
    have h16 : Real.log ((6 * 2 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ 4) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h16
    have := Real.log_two_lt_d9
    push_cast at h16 ⊢
    linarith
  exact logChowlaAffSupplyW_holds 6 5 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hah7

/-- **Witness.** `GradedAffHeadAt` holds at `(a, b, h) = (6, 5, 2)`, `A₀ = 162`:
`log_chowla_aff_of_door_crowned_unslotted_g`. -/
theorem gradedAffHeadAt_witness : GradedAffHeadAt 6 5 2 162 := by
  have hah7 : Real.log ((6 * 2 : ℕ) : ℝ) ≤ 7 := by
    have h16 : Real.log ((6 * 2 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ 4) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h16
    have := Real.log_two_lt_d9
    push_cast at h16 ⊢
    linarith
  exact log_chowla_aff_of_door_crowned_unslotted_g 6 5 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hah7 162

/-- **Witness.** `MRTUniformityXiL2H` holds at `h = 1`, at some flat regime, at a rate
`ρ ≤ 1/837782`: `mrtUniformityXiL2H_holds_flat` at `A₀ = 162`. -/
theorem mrtUniformityXiL2H_witness :
    ∃ (R : ChowlaRegime) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 837782 ∧ MRTUniformityXiL2H 1 R ρ := by
  obtain ⟨_, _, -, -, -, -, R, -, -, -, ρ, hρ, hρle, hdoor⟩ :=
    mrtUniformityXiL2H_holds_flat 1 one_pos (by norm_num) 162
  refine ⟨R, ρ, hρ, le_trans hρle (le_of_eq ?_), hdoor⟩
  norm_num

/-- **Witness.** `MRTUniformityXiL2Set` holds at `Xi = bigXiH 1`, at the regime and rate of
`mrtUniformityXiL2H_witness`, through the anti-drift `mrtUniformityXiL2Set_bigXiH_eq`. -/
theorem mrtUniformityXiL2Set_witness :
    ∃ (R : ChowlaRegime) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 / 837782 ∧
      MRTUniformityXiL2Set (fun eps H _ => bigXiH 1 eps H) R ρ := by
  obtain ⟨R, ρ, hρ, hρle, hdoor⟩ := mrtUniformityXiL2H_witness
  exact ⟨R, ρ, hρ, hρle, (mrtUniformityXiL2Set_bigXiH_eq 1 R ρ).mpr hdoor⟩

/-- **Witness.** `MRTUniformityXiL2AffW` holds at `h = 1`, stride `(a, b) = (2, 1)`, at the
crown's regime and rate: `mrtUniformityXiL2AffW_holds_flat_stride` at `A₀ = 162`. -/
theorem mrtUniformityXiL2AffW_witness :
    ∃ Ra : ChowlaRegimeAff, Ra.a = 2 ∧ Ra.b = 1 ∧
      ∃ (ρ Zr E : ℝ), 0 < ρ ∧ ρ ≤ 1 / (837782 * ((2 * 1 : ℕ) : ℝ) ^ 2) ∧
        1 ≤ Zr ∧ Zr ≤ 1.02 ∧ 0 ≤ E ∧
        E ≤ 2 ^ 539 * ((2 : ℕ) : ℝ) / ((((2 : ℕ) : ℝ) * ((Ra.x / Ra.ω : ℕ) : ℝ) + 1)
            * (Real.log (Ra.ω : ℝ) - 1)) ∧
        MRTUniformityXiL2AffW 1 Ra (((2 : ℕ) : ℝ) * Zr * ρ + E) := by
  have hlog : Real.log ((2 * 1 : ℕ) : ℝ) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((2 * 1 : ℕ) : ℝ) by norm_num)
    push_cast at this ⊢
    linarith
  obtain ⟨_, _, -, -, -, -, -, Ra, hRa, hRb, -, -, -, hrest⟩ :=
    mrtUniformityXiL2AffW_holds_flat_stride 2 1 1 (by norm_num) one_pos (by norm_num) hlog 162
  exact ⟨Ra, hRa, hRb, hrest⟩

/-- **Witness.** `WinFrontierMW` holds at the cutoff `D₀` of `winSlackM_ev`: `winFrontierMW_of`,
as the `hFrontier` step of `gaps_le_twelve` builds it. -/
theorem winFrontierMW_witness : ∃ D : ℕ, 300 ≤ D ∧ Salt.Twelve.WinFrontierMW D := by
  obtain ⟨D₀, hD₀300, hslackfun⟩ := Salt.Twelve.winSlackM_ev
  exact ⟨D₀, hD₀300, Salt.Twelve.winFrontierMW_of D₀ hD₀300 (hslackfun D₀ le_rfl)⟩

/-- **Witness.** `SiegelModulusUnbounded` holds: the contrapositive of
`siegel_zeros_isolated_below`, at the quality `c · log 2` (since `1 < q` gives
`c · log 2 / log q ≤ c`). -/
theorem siegelModulusUnbounded_witness : Salt.Fulcrum.SiegelModulusUnbounded := by
  intro Q
  obtain ⟨c, hc, hiso⟩ := Salt.Fulcrum.siegel_zeros_isolated_below Q
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c * Real.log 2, mul_pos hc hlog2, ?_⟩
  intro q hq0 χ β hq hprim hsq hne hzero hβlo hβ1
  haveI := hq0
  by_contra hqQ
  have hqle : q ≤ Q := not_lt.mp hqQ
  have hb := hiso q χ hqle hprim hsq hne β hzero hβ1
  have hq2n : 2 ≤ q := by omega
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2n
  have hlogq : Real.log 2 ≤ Real.log (q : ℝ) := Real.log_le_log (by norm_num) hq2
  have hlogqpos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlog2 hlogq
  have hle : c * Real.log 2 / Real.log (q : ℝ) ≤ c := by
    rw [div_le_iff₀ hlogqpos]
    exact mul_le_mul_of_nonneg_left hlogq hc.le
  linarith

/-- **Witness.** `shiuClassII` holds at `(w, W, n) = (4, 2, 8)`: the chunk list of `8` is `[8]`,
`8 > 4` so the smooth prefix is `c = 1`, `d = 8`, and `minFac 8 = 2 ≤ 2`. -/
theorem shiuClassII_witness : Salt.Maynard.shiuClassII 4 2 8 := by
  have hpf : (8 : ℕ).primeFactors = {2} := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two
  have hfac : (8 : ℕ).factorization 2 = 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  have hchunks : Salt.Maynard.shiuChunks 8 = [8] := by
    unfold Salt.Maynard.shiuChunks
    rw [hpf, Finset.sort_singleton]
    simp [hfac]
  have hC : Salt.Maynard.shiuC 4 8 = 1 := by
    simp [Salt.Maynard.shiuC, hchunks, Salt.Maynard.greedyPrefix]
  have hD : Salt.Maynard.shiuD 4 8 = 8 := by
    simp [Salt.Maynard.shiuD, hC]
  unfold Salt.Maynard.shiuClassII
  rw [hD, hC]
  exact ⟨by norm_num, Nat.minFac_le_of_dvd le_rfl ⟨4, by norm_num⟩, by norm_num⟩

/-- **Witness.** `VkSpaced` holds at `(t, N₀, P, Y, js, ρbl, k) = (π·72³/6, 72, 2, 2, 2, 0, 3)`:
`W2a` is `1/48 ≤ 1/12`, `W2b` is `1/6 ≤ 1/6`, `W2c` is `72 ≤ 72`. -/
theorem vkSpaced_witness : Salt.Vk.VkSpaced (Real.pi * 72 ^ 3 / 6) 72 2 2 2 0 3 := by
  unfold Salt.Vk.VkSpaced
  have hD : (2 * Real.pi * ((72 : ℕ) : ℝ) ^ (2 + 1)) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_zero, Real.rpow_neg (show (0 : ℝ) ≤ ((2 : ℕ) : ℝ) by positivity),
      Real.rpow_natCast]
    have hR : (1 : ℝ) / 12 ≤ Real.pi * 72 ^ 3 / 6 / (2 * Real.pi * ((72 : ℕ) : ℝ) ^ (2 + 1)) :=
      le_of_eq (by rw [div_eq_div_iff (by norm_num) hD]; push_cast; ring)
    refine le_trans ?_ hR
    norm_num
  · exact le_of_eq (by rw [div_eq_div_iff hD (by norm_num)]; push_cast; ring)
  · norm_num

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.pieceObligation_witness Salt.MR.stepHypW_witness
  Salt.MR.slackEv105_witness Salt.MR.compatFrontier_witness
  Salt.MR.logChowlaAffSupplyW_witness Salt.MR.gradedAffHeadAt_witness
  Salt.MR.mrtUniformityXiL2H_witness Salt.MR.mrtUniformityXiL2Set_witness
  Salt.MR.mrtUniformityXiL2AffW_witness Salt.MR.winFrontierMW_witness
  Salt.MR.siegelModulusUnbounded_witness Salt.MR.shiuClassII_witness
  Salt.MR.vkSpaced_witness
