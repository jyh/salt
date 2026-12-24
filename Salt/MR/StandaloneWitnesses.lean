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
import Salt.MR.ExitClose
import Salt.MR.M4MeanSq
import Salt.MR.M4Close
import Salt.MR.M4Exit
import Salt.MR.GatedWitnesses
import Salt.MR.M4RowsChiEnd
import Salt.MR.S13FramesA
import Salt.MR.DoorFrame
import Salt.MR.S15Compose
import Salt.MR.VacuityWitnesses
import Salt.MR.S16FlatTerminalLinear
import Salt.MR.XThread
import Salt.MR.KLever
import Salt.MR.V7RatedH
import Salt.MR.CaseASocket
import Salt.MR.GradeConst
import Salt.MR.M4Residue
import Salt.MR.CofactorDist
import Salt.MR.VkTwistLadder
import Salt.MR.Transfer34
import Salt.MR.M4AssemblyFrames
import Salt.MR.S16UniformLH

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
| `VkSpaced` | `k = 19`, `js = 2`, `ρbl = 1/(16 k r)`, `P = ⌈exp B⌉` | `vkSpaced_of_box_b34` (this file) |
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-- **Witness.** `PieceObligation` holds at `θ = 3999/4000` for the head weight
`vErr (cbrt x) (cbrt x)`: `head_obligation` at `y := x`. The consumer takes
the bundle at four weights together (`vErr`, `vP1`, `vP2`, `vP3`); this is the first. -/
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

/-- `VkSpaced` at `t = 2π N₀ ^ (js + 1) / (6 Y)`, for every `k ≥ 2`, `js ≥ 1`, `ρbl ≥ 0`,
`1 ≤ Y ≤ P` and `N₀ ≥ 4 k² Y`: the step is `1 / (6 Y)`, so `W2b` is an equality. -/
theorem vkSpaced_of_box_b34 {k P Y js N₀ : ℕ} {ρ : ℝ} (hk : 2 ≤ k) (hY : 1 ≤ Y) (hYP : Y ≤ P)
    (hjs : 1 ≤ js) (hρ : 0 ≤ ρ) (hN : 4 * k ^ 2 * Y ≤ N₀) :
    Salt.Vk.VkSpaced (2 * Real.pi * (N₀ : ℝ) ^ (js + 1) / (6 * (Y : ℝ))) N₀ P Y js ρ k := by
  have hk0 : 0 < k := by omega
  have hYn : 0 < Y := hY
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hYn
  have hYPR : (Y : ℝ) ≤ (P : ℝ) := by exact_mod_cast hYP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast le_trans hY hYP
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hjR : (1 : ℝ) ≤ (js : ℝ) := by exact_mod_cast hjs
  have hNn : 0 < N₀ := lt_of_lt_of_le (by positivity) hN
  have hN0 : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hNn
  have hD : (0 : ℝ) < 2 * Real.pi * (N₀ : ℝ) ^ (js + 1) := by positivity
  unfold Salt.Vk.VkSpaced
  generalize 2 * Real.pi * (N₀ : ℝ) ^ (js + 1) = D at hD ⊢
  have hs : D / (6 * (Y : ℝ)) / D = 1 / (6 * (Y : ℝ)) := by
    field_simp
  refine ⟨?_, ?_, by exact_mod_cast hN⟩
  · have hle : (P : ℝ) ^ (-(js : ℝ) - ρ) ≤ 1 / (Y : ℝ) := by
      calc (P : ℝ) ^ (-(js : ℝ) - ρ) ≤ (P : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
        _ = 1 / (P : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le hY0 hYPR
    rw [hs]
    calc (P : ℝ) ^ (-(js : ℝ) - ρ) / (4 * (k : ℝ)) ≤ 1 / (Y : ℝ) / (4 * (k : ℝ)) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = 1 / ((Y : ℝ) * (4 * (k : ℝ))) := by rw [div_div]
      _ ≤ 1 / (6 * (Y : ℝ)) :=
          one_div_le_one_div_of_le (by positivity)
            (by nlinarith only [mul_le_mul_of_nonneg_left hkR hY0.le, hY0])
  · refine le_of_eq ?_
    field_simp

/-- **Witness.** `VkSpaced` holds at `k = 19`, `js = 2`, at the `r`, `ρbl`, `Y` and size of `P`
that `Salt.Vk.vk_block_core` and its twist ask beside it: `vkSpaced_of_box_b34` with
`P = ⌈exp B⌉` and `N₀ = 4 · 19² Y`. Their gate `hW1` on `t` is not claimed here. -/
theorem vkSpaced_witness :
    ∃ (r N₀ P Y : ℕ) (t ρbl : ℝ),
      r = ⌈((19 : ℕ) : ℝ) * Real.log (4 * ((19 : ℕ) : ℝ) ^ 2)⌉₊ ∧
      ρbl = 1 / (16 * ((19 : ℕ) : ℝ) * r) ∧ Y = ⌈(P : ℝ) ^ ((1 : ℝ) / 2)⌉₊ ∧
      8 * (((19 : ℕ) : ℝ) * Real.log (16 * ((19 : ℕ) : ℝ))
        + 24 * ((19 : ℕ) : ℝ) ^ 2 * r * Real.log ((19 : ℕ) : ℝ)) ≤ Real.log P ∧
      Salt.Vk.VkSpaced t N₀ P Y 2 ρbl 19 := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈((19 : ℕ) : ℝ) * Real.log (4 * ((19 : ℕ) : ℝ) ^ 2)⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 8 * (((19 : ℕ) : ℝ) * Real.log (16 * ((19 : ℕ) : ℝ))
      + 24 * ((19 : ℕ) : ℝ) ^ 2 * r * Real.log ((19 : ℕ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, Real.exp B ≤ (P : ℝ) := ⟨_, Nat.le_ceil _⟩
  have hP0 : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (Real.exp_pos B) hP
  have hPn : 1 ≤ P := by exact_mod_cast hP0
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPn
  have hY1 : 1 ≤ ⌈(P : ℝ) ^ ((1 : ℝ) / 2)⌉₊ :=
    Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos hP0 _)
  have hYP : ⌈(P : ℝ) ^ ((1 : ℝ) / 2)⌉₊ ≤ P := by
    refine Nat.ceil_le.mpr ?_
    calc (P : ℝ) ^ ((1 : ℝ) / 2) ≤ (P : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      _ = (P : ℝ) := Real.rpow_one _
  refine ⟨r, _, P, _, _, _, hr, rfl, rfl, ?_,
    vkSpaced_of_box_b34 (by norm_num) hY1 hYP (by norm_num) (by positivity) le_rfl⟩
  rw [← hB]
  exact (Real.le_log_iff_exp_le hP0).mpr hP

/-! ### Batch b35: Salt.MR rows with landed producers

Sixteen `Salt.MR` bundles, each at the point its landed producer gives.

| bundle | point | landed producer |
|---|---|---|
| `BigXiArc` | `B₅ = 12` | `bigXiArc_of_bigXiArcTight` |
| `MinorArcBound` | `B₅ = 12` | `minorArcBound_of_minorArcBoundTight` |
| `M4LiveAgree` | `χ = 1` mod `1`, `t₀ = 0`, `X = 2`, `N = 10`, the band datum | `m4BandDatum_eq` |
| `mrtGate` | `C = 2`, `H = H0scale 2` | `mrtGate_of_sq_le` |
| `DoorRowEndBase` | `M = 2`, `X_d = s13BlockFloor 2`, `j = doorRowFloor 2` | `s13_sieveBlockGate` |
| `DoorRowEndBase_gk` | `K = 1`, `M = 2` | `s13_sieveBlockGate_gk` |
| `LevelGates` | the door at `M = 1`, `j = 2` | `levelGates_calibrated_door` |
| `S13BandGate'` | `selRegime`, `M = s15WitM 1 1 1 1`, `x₀ = C' = 1` | `s15_bandGate'_of_grade` |
| `S13BandGate'_gk` | `K = 170000000`, as above | `s15_bandGate'_of_grade_gk` |
| `S13BandGate'_L_gk` | as above, `selRegime2`, `flatDoorM 26` | `s15_bandGate''_of_grade_L_gk` |
| `S16BaseScaleCap96_L_gk` | `K = KlevF 162`, `M = 1` | `s16_baseScaleCap96_L_at_klevF` |
| `S16BaseScaleCap96_LH_gk` | `h = 1`, as above | `…_LH_at_klevF_b9` |
| `CaseASocket2` | `λ`, `P = Q = 2`, `c = 1/e`, `t = 0`, `X = M = 2k₀` | `caseASocket2_discharged` |
| `VkTwistUB` | a nonprincipal `ψ` mod `3`, `X = e`, `t = exp (exp 100)` | `vkTwistUB_holds` |
| `S16BandLaneCBoundedLH_win` | `h = 1`, every `K` | `s16_bandLaneWinLH_holds` |
| `S16BandLaneCBoundedLH_winU` | `h = 1` | `s16_bandLaneWinLH_holdsU` |
-/

/-- **Witness.** `BigXiArc` holds at `B₅ = 12`: `bigXiArc_of_bigXiArcTight bigXiArcTight_twelve`. -/
theorem bigXiArc_witness : BigXiArc 12 :=
  bigXiArc_of_bigXiArcTight bigXiArcTight_twelve

/-- **Witness.** `MinorArcBound` holds at `B₅ = 12`: `minorArcBound_of_minorArcBoundTight`
at `minorArcBoundTight_twelve`. -/
theorem minorArcBound_witness : MinorArcBound 12 :=
  minorArcBound_of_minorArcBoundTight minorArcBoundTight_twelve

/-- **Witness.** `M4LiveAgree` holds at the trivial character mod `1`, `t₀ = 0`, `X = 2`,
`N = 10`, for the band datum `m4BandDatum`: `m4BandDatum_eq`. -/
theorem m4LiveAgree_witness :
    M4LiveAgree (1 : DirichletCharacter ℂ 1) 0 2 10
      (m4BandDatum (1 : DirichletCharacter ℂ 1) 0 2) :=
  fun n hn _ => m4BandDatum_eq _ 0 2 n hn

/-- **Witness.** `mrtGate` holds at `C = 2`, `H = H0scale 2`: `mrtGate_of_sq_le`, with
`4 ≤ log H` from `sq_le_log_of_H0scale_le`. -/
theorem mrtGate_witness : mrtGate 2 (H0scale 2) := by
  have h := sq_le_log_of_H0scale_le (C := 2) (H := H0scale 2) le_rfl
  exact mrtGate_of_sq_le (by norm_num) (lt_of_lt_of_le (by norm_num) h) h

/-- **Witness.** `DoorRowEndBase` holds at the door `M = 2`, `X_d = s13BlockFloor 2`,
`j = doorRowFloor 2`: the six fields of `doorRowZeroBase_witness`, `dom` from
`s13_sieveBlockGate`. -/
theorem doorRowEndBase_witness :
    DoorRowEndBase 2 (s13BlockFloor 2) (doorRowFloor 2) liouvilleC
      (fun i => memSPunctCoeff (calP (Adoor 2) (3072 * 2)) (calQK (Adoor 2) (3072 * 2) 2) 2 i
        liouvilleC) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := doorRowZeroBase_witness
  exact ⟨h1, h2, h3, h4,
    (s13_sieveBlockGate (M := 2) (X := s13BlockFloor 2) (by norm_num) le_rfl).2.2.2, h5, h6⟩

/-- **Witness.** `DoorRowEndBase_gk` holds at the lever `K = 1`, the door `M = 2`,
`X_d = s13BlockFloor_gk 1 2`, `j = doorRowFloor 2`: the six fields of
`doorRowZeroBase_gk_witness`, `dom` from `s13_sieveBlockGate_gk`. -/
theorem doorRowEndBase_gk_witness :
    DoorRowEndBase_gk 1 2 (s13BlockFloor_gk 1 2) (doorRowFloor 2) liouvilleC
      (fun i => memSPunctCoeff (calP (Adoor 2) (s13GK 1 2)) (calQK (Adoor 2) (s13GK 1 2) 2) 2 i
        liouvilleC) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := doorRowZeroBase_gk_witness
  exact ⟨h1, h2, h3, h4,
    (s13_sieveBlockGate_gk 1 (M := 2) (X := s13BlockFloor_gk 1 2) (by norm_num) le_rfl).2.2.2,
    h5, h6⟩

/-- **Witness.** `LevelGates` holds at the door family `M = 1`, level `j = 2`:
`levelGates_calibrated_door`. -/
theorem levelGates_witness :
    LevelGates (calP (Adoor 1) (3072 * 1)) (calQK (Adoor 1) (3072 * 1) 1)
      (calH ((((calP (Adoor 1) (3072 * 1) 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)))) (1 / 12)
      ((calP (Adoor 1) (3072 * 1)) 1) (calQK (Adoor 1) (3072 * 1) 1 2) 2 :=
  levelGates_calibrated_door 1 le_rfl 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)

/-- **Witness.** `S13BandGate'` holds at `selRegime`, `M = s15WitM 1 1 1 1`, `x₀ = 1`,
`C' = 1`: `s15_bandGate'_of_grade` at `s15Sel'_witness_reg`; the grade line holds because
`doorRowFloor M ≥ 2^36`. -/
theorem s13BandGate'_witness : S13BandGate' selRegime (s15WitM 1 1 1 1) 1 1 (fun _ => 1) := by
  have hgr : ∀ D : ℕ, 68719476736 ≤ D →
      8 * (1 : ℝ) ≤ (Real.log 2 * ((D : ℕ) : ℝ)) ^ (s13Aexp + (-(1 : ℝ) / 2 + 1 / 1000)) := by
    intro D hD
    have hDr : (68719476736 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hx : (8 : ℝ) ≤ Real.log 2 * (D : ℝ) := by
      have h := mul_le_mul Real.log_two_gt_d9.le hDr (by norm_num) (Real.log_nonneg one_le_two)
      linarith
    have he : (1 : ℝ) ≤ s13Aexp + (-(1 : ℝ) / 2 + 1 / 1000) := by rw [s13Aexp]; norm_num
    calc 8 * (1 : ℝ) ≤ Real.log 2 * (D : ℝ) := by linarith
      _ = (Real.log 2 * (D : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) he
  have hD : 68719476736 ≤ doorRowFloor (s15WitM 1 1 1 1) := by
    unfold doorRowFloor Adoor
    calc 68719476736 = 1 * (2 ^ 36 * 1) := by norm_num
      _ ≤ _ := Nat.mul_le_mul (s15WitM_one_le 1 1 1 1) (Nat.mul_le_mul_left _ (by omega))
  exact s15_bandGate'_of_grade selRegime_loglogFloor50 s15Sel'_witness_reg (hgr _ hD)

/-- **Witness.** `S13BandGate'_gk` holds at the lever `K = 170000000`, at the point of
`s13BandGate'_witness`: `s15_bandGate'_of_grade_gk` at `s15Sel'_gk_witness_reg`. -/
theorem s13BandGate'_gk_witness :
    S13BandGate'_gk 170000000 selRegime (s15WitM 1 1 1 1) 1 1 (fun _ => 1) :=
  s15_bandGate'_of_grade_gk 170000000 selRegime_loglogFloor50 s15Sel'_gk_witness_reg
    s13BandGate'_witness.grade

/-- **Witness.** `S13BandGate'_L_gk` holds at `K = 170000000`, `selRegime2`, `M = flatDoorM 26`,
`x₀ = 1`, `C' = 1`: `s15_bandGate''_of_grade_L_gk` at `s15Sel''_L_gk_witness_reg2`; the grade
line holds because `doorRowFloorL M ≥ doorRowFloor M ≥ 2^36`. -/
theorem s13BandGate'_L_gk_witness :
    S13BandGate'_L_gk 170000000 selRegime2 (flatDoorM 26) 1 1 (fun _ => 1) := by
  have hgr : ∀ D : ℕ, 68719476736 ≤ D →
      8 * (1 : ℝ) ≤ (Real.log 2 * ((D : ℕ) : ℝ)) ^ (s13Aexp + (-(1 : ℝ) / 2 + 1 / 1000)) := by
    intro D hD
    have hDr : (68719476736 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hx : (8 : ℝ) ≤ Real.log 2 * (D : ℝ) := by
      have h := mul_le_mul Real.log_two_gt_d9.le hDr (by norm_num) (Real.log_nonneg one_le_two)
      linarith
    have he : (1 : ℝ) ≤ s13Aexp + (-(1 : ℝ) / 2 + 1 / 1000) := by rw [s13Aexp]; norm_num
    calc 8 * (1 : ℝ) ≤ Real.log 2 * (D : ℝ) := by linarith
      _ = (Real.log 2 * (D : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) he
  have hM : 1 ≤ flatDoorM 26 := flatDoorM_one_le le_rfl
  have hD : 68719476736 ≤ doorRowFloor (flatDoorM 26) := by
    unfold doorRowFloor Adoor
    calc 68719476736 = 1 * (2 ^ 36 * 1) := by norm_num
      _ ≤ _ := Nat.mul_le_mul hM (Nat.mul_le_mul_left _ (by omega))
  exact s15_bandGate''_of_grade_L_gk 170000000 selRegime2_loglogFloor50
    s15Sel''_L_gk_witness_reg2 (hgr _ (le_trans hD (doorRowFloor_le_doorRowFloorL hM)))

/-- **Witness.** `S16BaseScaleCap96_L_gk` holds at `K = KlevF 162`, `M = 1`, at a flat regime
of `chowlaRegimeFlat_exists_param_head_xceil 162 (1/500)`, which also carries the `x`-ceiling
and the width line `loglog H₊ ≤ 2·e^{3.2·162/2}`: `s16_baseScaleCap96_L_at_klevF`. -/
theorem s16BaseScaleCap96_L_gk_witness :
    ∃ R : ChowlaRegime, R.eps = 1 / 500 ∧
      Real.log ((R.x : ℕ) : ℝ) ≤ 31 / (R.eps : ℝ) * ((R.Hhi : ℕ) : ℝ) ∧
      Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * 162 / 2) ∧
      S16BaseScaleCap96_L_gk (KlevF 162) R 1 := by
  have hg : XCeilRider (1 / 500) (fun _ _ => 0) := fun Hhi _ _ => by
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  obtain ⟨R, hReps, -, -, -, hHloEq, htow, hRx⟩ :=
    chowlaRegimeFlat_exists_param_head_xceil 162 (by norm_num) (1 / 500) (by norm_num)
      (by norm_num) 0 (fun _ _ => 0) hg
  have hfd := flat_designFloor_eq_designBase (A := 162) le_rfl
  have harm := flat_arm_eps_le (A := 162) (ε := 1 / 500) le_rfl (by norm_num) le_rfl
  have hdb : R.Hlo = flatDesignBase 162 := by
    rw [hHloEq, hfd]
    omega
  have hbase : Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ≤ 3.2 * 162 + Real.log 2 := by
    rw [hdb]; exact flatDesignBase_loglog_le le_rfl
  have hdes : 3.2 * (162 : ℝ) ≤ Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) := by
    rw [hdb]; exact flatDesignFloor_design hfd.le
  have hwin : Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * 162 / 2) :=
    flat_L_width_priced (A := 162) (R := R.toChowlaRegime) le_rfl hbase hdes (fun _ => htow)
  have hx : Real.log ((R.x : ℕ) : ℝ) ≤ 31 / (R.eps : ℝ) * ((R.Hhi : ℕ) : ℝ) := by
    rw [hReps]; exact hRx
  exact ⟨R.toChowlaRegime, hReps, hx, hwin,
    s16_baseScaleCap96_L_at_klevF (A := 162) (R := R.toChowlaRegime) (M := 1) (by norm_num)
      le_rfl hReps.ge hx hwin⟩

/-- **Witness.** `S16BaseScaleCap96_LH_gk` holds at `h = 1`, `K = KlevF 162`, `M = 1`, at the
regime of `s16BaseScaleCap96_L_gk_witness`: `s16_baseScaleCap96_LH_at_klevF_b9`. -/
theorem s16BaseScaleCap96_LH_gk_witness :
    ∃ R : ChowlaRegime, S16BaseScaleCap96_LH_gk 1 (KlevF 162) R 1 := by
  obtain ⟨R, hReps, hx, hwin, -⟩ := s16BaseScaleCap96_L_gk_witness
  refine ⟨R, s16_baseScaleCap96_LH_at_klevF_b9 (h := 1) (A := 162) one_pos ?_ (by norm_num)
    le_rfl ?_ hx hwin⟩
  · simp
  · rw [hReps]; norm_num

/-- `S(2k) − S(k) ≤ 1` for `S(t) = ∑_{p ≤ t} 1/p`: at most `k` primes lie in `(k, 2k]`, and each
gives at most `1/k`. -/
theorem sPartial_two_mul_sub_le_one_b34 {k : ℕ} (hk : 0 < k) :
    Salt.Mertens.SPartial (2 * (k : ℝ)) - Salt.Mertens.SPartial (k : ℝ) ≤ 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hf2 : ⌊2 * (k : ℝ)⌋₊ = 2 * k := by
    rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  have hsub : (Finset.range (k + 1)).filter Nat.Prime
      ⊆ (Finset.range (2 * k + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega))
  unfold Salt.Mertens.SPartial
  rw [hf2, Nat.floor_natCast, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  calc ∑ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime \ (Finset.range (k + 1)).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ Finset.Ioc k (2 * k), (1 : ℝ) / (p : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hp
        have h2 : ¬ p < k + 1 := fun h => hp.2 ⟨h, hp.1.2⟩
        rw [Finset.mem_Ioc]
        omega
    _ ≤ ∑ _p ∈ Finset.Ioc k (2 * k), (1 : ℝ) / (k : ℝ) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        exact one_div_le_one_div_of_le hk0 (by exact_mod_cast (Finset.mem_Ioc.mp hp).1.le)
    _ = 1 := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * k - k = k by omega]
        exact mul_one_div_cancel hk0.ne'

/-- **Witness.** `CaseASocket2` holds at `g = λ`, `P = Q = 2`, `c = 1/e`, `θ = θ₂₉₃`, `t = 0`,
`X = M = 2 k₀`, at some `k₀ ≥ ballQuarterThreshold` above the opaque floor of
`caseASocket2_discharged`, and the short-interval constant of `exists_shortIntervalDatum`. The
range `[k₀, 2 k₀]` and the threshold are those of `cofactor_Rbd34_local_nocap`. -/
theorem caseASocket2_witness :
    ∃ (Cb : ℝ) (k₀ : ℕ), ballQuarterThreshold ≤ (k₀ : ℝ) ∧
      CaseASocket2 liouvilleC 2 2 (1 / Real.exp 1) Cb (2 * (k₀ : ℝ)) theta293 k₀ (2 * k₀) 0 := by
  obtain ⟨X₀, -, hsock⟩ := caseASocket2_discharged
  obtain ⟨Cb, hCb0, hCb⟩ := exists_shortIntervalDatum
  obtain ⟨k₀, hk⟩ : ∃ k : ℕ, max X₀ ballQuarterThreshold ≤ (k : ℝ) := ⟨_, Nat.le_ceil _⟩
  have hX₀k : X₀ ≤ (k₀ : ℝ) := le_trans (le_max_left _ _) hk
  have hth : ballQuarterThreshold ≤ (k₀ : ℝ) := le_trans (le_max_right _ _) hk
  have hk0R : (0 : ℝ) < (k₀ : ℝ) := by linarith [three_le_ballQuarterThreshold]
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hc0 : (0 : ℝ) < 1 / Real.exp 1 := by positivity
  have hc1 : 2 * (1 / Real.exp 1) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  have hMfl : 0 ≤ cofactorMfl (2 * (k₀ : ℝ)) theta293 (k₀ : ℝ) := by
    have hS := sPartial_two_mul_sub_le_one_b34 (k := k₀) (by exact_mod_cast hk0R)
    have hll := (loglog_ge_oneSixtyFive (X := 2 * (k₀ : ℝ)) (by linarith)).2
    have hθ := frames_theta293_le
    have hm : (1 / 32 - 1 / 100 : ℝ) * 165
        ≤ (1 / 32 - theta293) * Real.log (Real.log (2 * (k₀ : ℝ))) :=
      mul_le_mul (by linarith) hll (by norm_num) (by linarith)
    unfold cofactorMfl
    linarith
  exact ⟨Cb, k₀, hth, hsock liouvilleC (fun p _ => liouvilleC_norm_le_one p) 2 2 _ Cb _ theta293
    k₀ (2 * k₀) 0 hc0 le_rfl hc1 hCb0 hCb hX₀k (le_trans pin2Gate_le_ballQuarterThreshold hth)
    (by omega) (by push_cast; exact le_rfl) hMfl⟩

/-- **Witness.** `VkTwistUB` holds at a nonprincipal character `ψ` mod `3` (there are two
characters mod `3`), `X = e`, `t = exp (exp 100)`: `vkTwistUB_holds`. -/
theorem vkTwistUB_witness :
    ∃ ψ : DirichletCharacter ℂ 3, ψ ≠ 1 ∧
      VkTwistUB (vkEulerCorr 3 * vkTwistConst 3) ψ (Real.exp 1) (Real.exp (Real.exp 100)) := by
  have hcard : Fintype.card (DirichletCharacter ℂ 3) = 2 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 3]
    exact (Nat.totient_prime Nat.prime_three).trans (by norm_num)
  obtain ⟨ψ, hψ⟩ :=
    Fintype.exists_ne_of_one_lt_card (by rw [hcard]; norm_num) (1 : DirichletCharacter ℂ 3)
  exact ⟨ψ, hψ, vkTwistUB_holds ψ hψ le_rfl (le_abs_self _)⟩

/-- **Witness.** `S16BandLaneCBoundedLH_win` holds at `h = 1`, every lever `K`, at some
`Awin ≥ 162`: `s16_bandLaneWinLH_holds`. -/
theorem s16BandLaneCBoundedLH_win_witness :
    ∀ K : ℕ, ∃ Awin : ℝ, 162 ≤ Awin ∧ S16BandLaneCBoundedLH_win 1 Awin K :=
  fun K => s16_bandLaneWinLH_holds 1 one_pos K

/-- **Witness.** `S16BandLaneCBoundedLH_winU` holds at `h = 1`, at some `Awin ≥ 162`:
`s16_bandLaneWinLH_holdsU`. -/
theorem s16BandLaneCBoundedLH_winU_witness :
    ∃ Awin : ℝ, 162 ≤ Awin ∧ S16BandLaneCBoundedLH_winU 1 Awin :=
  s16_bandLaneWinLH_holdsU 1 one_pos

/-! ## Five witnesses used (the vacuity gate's Tier B) -/

/-- `pieceObligation_witness` USED at `A = 1`: its one hypothesis, `0 < A`, holds there. The use
shows that the hypothesis is satisfiable, and nothing more. -/
theorem pieceObligation_witness_at : type_of% (pieceObligation_witness 1 one_pos) :=
  pieceObligation_witness 1 one_pos

/-- `bigXiArc_witness` USED at `ε = 1/2`: its one hypothesis, `0 < ε`, holds there. -/
theorem bigXiArc_witness_at : type_of% (bigXiArc_witness (1 / 2) (by norm_num)) :=
  bigXiArc_witness (1 / 2) (by norm_num)

/-- `minorArcBound_witness` USED at `ε = 1/2`: its one hypothesis, `0 < ε`, holds there. -/
theorem minorArcBound_witness_at : type_of% (minorArcBound_witness (1 / 2) (by norm_num)) :=
  minorArcBound_witness (1 / 2) (by norm_num)

/-- `m4LiveAgree_witness` USED at `n = 3`: its hypotheses `2 < n ≤ 10` hold there. -/
theorem m4LiveAgree_witness_at :
    type_of% (m4LiveAgree_witness 3 (by norm_num) (by norm_num)) :=
  m4LiveAgree_witness 3 (by norm_num) (by norm_num)

/-- A sieve with nothing to sift: `prodPrimes = 1` and `ν = 1`. -/
noncomputable def unitSieveStepHypW : BoundingSieve where
  support := {1}
  prodPrimes := 1
  prodPrimes_squarefree := squarefree_one
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := 1
  nu := 1
  nu_mult := ArithmeticFunction.isMultiplicative_one
  nu_pos_of_prime := fun _ hp hd => absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
  nu_lt_one_of_prime := fun _ hp hd =>
    absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)

/-- The step weight of the point below: `0` except at `n + 1 = 2`, where it is the one value
that meets the recursion's demand with equality. -/
noncomputable def tauStepHypW : ℕ → ℝ := fun m =>
  if m = 2 then Salt.Chen.cf_const 1 (1 / 10000) / ((1 / 10000) * Real.exp 2) else 0

theorem tauStepHypW_rec :
    Salt.Chen.cf_const 1 (1 / 10000)
        + 1 / 10000 * Real.exp 2 * Salt.Chen.ch_const 1 (1 / 10000) * tauStepHypW 1
      ≤ 1 / 10000 * Real.exp 2 * tauStepHypW (1 + 1) := by
  have he : (1 / 10000 : ℝ) * Real.exp 2 ≠ 0 := by positivity
  have h1 : tauStepHypW 1 = 0 := by simp [tauStepHypW]
  have h2 : tauStepHypW (1 + 1)
      = Salt.Chen.cf_const 1 (1 / 10000) / ((1 / 10000) * Real.exp 2) := by
    simp [tauStepHypW]
  have h3 : (1 / 10000 : ℝ) * Real.exp 2
      * (Salt.Chen.cf_const 1 (1 / 10000) / ((1 / 10000) * Real.exp 2))
      = Salt.Chen.cf_const 1 (1 / 10000) := by
    field_simp
  rw [h1, h2, mul_zero, add_zero, h3]

/-- `logRatio 2 2 = log 2 / log 2 = 1`. -/
theorem logRatio_two_two : Salt.Chen.logRatio 2 2 = 1 := by
  rw [Salt.Chen.logRatio, div_self (Real.log_pos (by norm_num)).ne']

/-- `stepHypW_witness` USED at the sieve with nothing to sift, `z = D = 2` (`logRatio = 1`),
`side = 1`, `n = 1`, and `τ = tauStepHypW`: its ten hypotheses hold together there (the three
over the sieve's prime factors hold because `1` has none). The use shows that they are jointly
satisfiable, and nothing more. -/
theorem stepHypW_witness_at :
    type_of% (stepHypW_witness tauStepHypW unitSieveStepHypW 2 1 2 1 (Or.inl rfl)
      (by norm_num) le_rfl (by simp [tauStepHypW])
      (fun _ hq => absurd hq (by simp [unitSieveStepHypW]))
      (fun _ hq => absurd hq (by simp [unitSieveStepHypW]))
      (fun _ hq => absurd hq (by simp [unitSieveStepHypW]))
      (le_of_eq logRatio_two_two.symm) (by rw [logRatio_two_two]; norm_num)
      tauStepHypW_rec) :=
  stepHypW_witness tauStepHypW unitSieveStepHypW 2 1 2 1 (Or.inl rfl)
    (by norm_num) le_rfl (by simp [tauStepHypW])
    (fun _ hq => absurd hq (by simp [unitSieveStepHypW]))
    (fun _ hq => absurd hq (by simp [unitSieveStepHypW]))
    (fun _ hq => absurd hq (by simp [unitSieveStepHypW]))
    (le_of_eq logRatio_two_two.symm) (by rw [logRatio_two_two]; norm_num)
    tauStepHypW_rec

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.pieceObligation_witness Salt.MR.stepHypW_witness
  Salt.MR.slackEv105_witness Salt.MR.compatFrontier_witness
  Salt.MR.logChowlaAffSupplyW_witness Salt.MR.gradedAffHeadAt_witness
  Salt.MR.mrtUniformityXiL2H_witness Salt.MR.mrtUniformityXiL2Set_witness
  Salt.MR.mrtUniformityXiL2AffW_witness Salt.MR.winFrontierMW_witness
  Salt.MR.siegelModulusUnbounded_witness Salt.MR.shiuClassII_witness
  Salt.MR.vkSpaced_of_box_b34 Salt.MR.vkSpaced_witness
  Salt.MR.bigXiArc_witness Salt.MR.minorArcBound_witness
  Salt.MR.m4LiveAgree_witness Salt.MR.mrtGate_witness
  Salt.MR.doorRowEndBase_witness Salt.MR.doorRowEndBase_gk_witness
  Salt.MR.levelGates_witness Salt.MR.s13BandGate'_witness
  Salt.MR.s13BandGate'_gk_witness Salt.MR.s13BandGate'_L_gk_witness
  Salt.MR.s16BaseScaleCap96_L_gk_witness Salt.MR.s16BaseScaleCap96_LH_gk_witness
  Salt.MR.sPartial_two_mul_sub_le_one_b34
  Salt.MR.caseASocket2_witness Salt.MR.vkTwistUB_witness
  Salt.MR.s16BandLaneCBoundedLH_win_witness Salt.MR.s16BandLaneCBoundedLH_winU_witness
  Salt.MR.pieceObligation_witness_at Salt.MR.bigXiArc_witness_at
  Salt.MR.minorArcBound_witness_at Salt.MR.m4LiveAgree_witness_at
  Salt.MR.tauStepHypW_rec Salt.MR.logRatio_two_two Salt.MR.stepHypW_witness_at
