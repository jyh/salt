/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.VacuityWitnesses
import Salt.MR.AffineSupplyH
import Salt.MR.StridePairReceipt
import Salt.Maynard.CollisionQuant
import Salt.MR.KLever
import Salt.MR.XThread
import Salt.MR.M4ArithZero
import Salt.MR.M4ArithZeroLinear
import Salt.MR.S16FlatTerminalLinear
import Salt.MR.M4ClosureRepair
import Salt.MR.M4AssemblyPrime
import Salt.MR.FlatConsumers
import Salt.MR.S15Compose
import Salt.MR.M4Close
import Salt.MR.M4DoorL2
import Salt.MR.V7RatedH

/-!
# O114 inhabitants, batch 36: seventeen hypothesis bundles at their producers' points

PURELY ADDITIVE: no landed declaration is touched.

This is an O114 INHABITANT file. Each theorem below is a closed witness of one hypothesis bundle
at a stated point, obtained by instantiating a landed producer there (or, for the `gRows` gates,
by direct numerals at `M = 2`, `X_d = 2 ^ 20`). Its theorems are witnesses, not producers: none
is consumed by the corpus, and none bears on the open content of the bundle it inhabits.

Where a landed theorem gives the point only inside an `∃` (a regime from a builder, a door's
grade from a receipt), the witness keeps the `∃`. Two witnesses carry a regime binder `R`
(the grade gates hold at every regime); the rest carry none.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The Chowla supply and the affine door -/

/-- `LogChowlaAffSupply` holds at `(a, b, h) = (1, 0, 1)`: `logChowlaAffSupply_one_zero`. -/
theorem logChowlaAffSupply_witness : LogChowlaAffSupply 1 0 1 :=
  logChowlaAffSupply_one_zero 1 one_pos (by norm_num)

/-- `MRTUniformityXiL2Aff` holds at `h = 1`, `(a, b) = (1, 0)`, at the regime and grade of
`mrtUniformityXiL2AffW_holds_flat_stride 1 0 1` (at `a = 1` its range is the wide one). -/
theorem mrtUniformityXiL2Aff_witness :
    ∃ (Ra : ChowlaRegimeAff) (ρ : ℝ), Ra.a = 1 ∧ Ra.b = 0 ∧ MRTUniformityXiL2Aff 1 Ra ρ := by
  have h7 : Real.log (((1 * 1 : ℕ)) : ℝ) ≤ 7 := by norm_num
  obtain ⟨_, _, -, -, -, -, -, Ra, ha, hb, -, -, -, ρ, Zr, E, -, -, -, -, -, -, hd⟩ :=
    mrtUniformityXiL2AffW_holds_flat_stride 1 0 1 one_pos one_pos one_pos h7 0
  refine ⟨Ra, ((1 : ℕ) : ℝ) * Zr * ρ + E, ha, hb, ?_⟩
  intro H _ hlo hhi
  exact hd H (by rw [ha]; exact one_dvd H) (by rw [ha, one_mul]; exact hlo) hhi

/-! ## The inner `S₁` bound -/

/-- `S1InnerBound` holds at every `k`, `R`, `W'`, for the tensor weight of `f₀ ≡ 1` on the sieve
index: `inner_abs_le`, with the weight passed explicitly. Stated with binders so no tactic sees
a concrete index. -/
theorem s1InnerBound_indicator_b36 (k R W' : ℕ) :
    Salt.Maynard.S1InnerBound k R W'
      (fun r => if r ∈ Salt.Maynard.kSieveIndex k R W' then ∏ _i : Fin k, (1 : ℝ) else 0) := by
  intro s hs α hα
  exact Salt.Maynard.inner_abs_le k R W'
    (fun r => if r ∈ Salt.Maynard.kSieveIndex k R W' then ∏ _i : Fin k, (1 : ℝ) else 0)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ _ => le_rfl) (fun _ => rfl) hs α hα

/-- `S1InnerBound` holds at `k = 2`, `R = 2`, `W' = 1`, for the tensor weight of `f₀ ≡ 1`:
`s1InnerBound_indicator_b36` (from `inner_abs_le`) at that point. -/
theorem s1InnerBound_witness :
    Salt.Maynard.S1InnerBound 2 2 1
      (fun r => if r ∈ Salt.Maynard.kSieveIndex 2 2 1 then ∏ _i : Fin 2, (1 : ℝ) else 0) :=
  s1InnerBound_indicator_b36 2 2 1

/-! ## The base-scale caps in endpoint form -/

/-- `S16BaseScaleCapEnd_L_gk` holds at `M = 1`, at the flat regime of
`chowlaRegimeFlat_exists_param_head_gceil` (`A = 26`, `ε = 1/500`, `Hlo₀ = 0`, `g ≡ 1`):
`s16_baseScaleCapEnd_L_of_xceil`. -/
theorem s16BaseScaleCapEnd_L_gk_witness :
    ∃ R : ChowlaRegime, R.eps = 1 / 500 ∧ S16BaseScaleCapEnd_L_gk R 1 := by
  obtain ⟨R, hReps, -, -, -, -, -, hx⟩ :=
    chowlaRegimeFlat_exists_param_head_gceil 26 le_rfl (1 / 500) (by norm_num) (by norm_num) 0
      (fun _ _ => 1) (by
        intro Hhi _
        simp only [Nat.cast_one, Real.log_one]
        positivity)
  refine ⟨R.toChowlaRegime, hReps, s16_baseScaleCapEnd_L_of_xceil ?_⟩
  rw [hReps]
  exact hx

/-- `S16BaseScaleCapEnd_LH_gk` holds at `h = 1`, `M = 1`, at the flat regime of
`chowlaRegimeFlat_exists_param_head_xceil` (`A = 26`, `ε = 1/500`, `Hlo₀ = 2 ^ 2 ^ 37`,
`g ≡ 0`): `s16_baseScaleCapEnd_LH_of_xceil`. -/
theorem s16BaseScaleCapEnd_LH_gk_witness :
    ∃ R : ChowlaRegime, R.eps = 1 / 500 ∧ 2 ^ 2 ^ 37 ≤ R.Hlo ∧
      S16BaseScaleCapEnd_LH_gk 1 R 1 := by
  obtain ⟨R, hReps, -, hHlo, -, -, -, hx⟩ :=
    chowlaRegimeFlat_exists_param_head_xceil 26 le_rfl (1 / 500) (by norm_num) (by norm_num)
      (2 ^ 2 ^ 37) (fun _ _ => 0) (by
        intro Hhi _ _
        simp only [Nat.cast_zero, Real.log_zero]
        positivity)
  refine ⟨R.toChowlaRegime, hReps, hHlo, s16_baseScaleCapEnd_LH_of_xceil ?_⟩
  rw [hReps]
  exact hx

/-! ## The zero-density `gRows` gates at `M = 2`, `X_d = 2 ^ 20`

Every field is a numeral: `log X_d = 20·log 2 ∈ [13.86, 13.87]`, so `μ = loglog X_d` lies in
`[0, 13]` (`log L ≤ L − 1`); the door's anchor is `Adoor 2 = AdoorL 2 = 2 ^ 37`
(`adoor_two`, `adoorL_two`), whose budget `(1/12)·2 ^ 37·log 2 ≥ 7.9·10⁹` (`budget_rhs_two`)
covers `loglog 𝒬₁ ≤ 38` (`loglog_calQK_two_le`). At the lever the level-1 seam is the plain
one (`calQK_one_gk_eq_two`, `calQK_L_one_gk_eq`). -/

/-- The endpoint slot over abstract reals: `13.8 ≤ L` and `μ ≤ L − 1` give `μ/500 + 13 ≤ L`. -/
theorem endpt_numeral_b36 {L μ : ℝ} (hL : 13.8 ≤ L) (hμ : μ ≤ L - 1) : μ / 500 + 13 ≤ L := by
  linarith

/-- The four facts at `X_d = 2 ^ 20` the gates read: `1 ≤ log X_d`, `0 ≤ μ ≤ 13` and the
endpoint slot `μ/500 + 13 ≤ log X_d`, at `μ = loglog X_d`. -/
theorem log_two_pow_twenty_facts :
    1 ≤ Real.log ((2 ^ 20 : ℕ) : ℝ) ∧
      0 ≤ Real.log (Real.log ((2 ^ 20 : ℕ) : ℝ)) ∧
      Real.log (Real.log ((2 ^ 20 : ℕ) : ℝ)) ≤ 13 ∧
      Real.log (Real.log ((2 ^ 20 : ℕ) : ℝ)) / 500 + 13 ≤ Real.log ((2 ^ 20 : ℕ) : ℝ) := by
  have hl : Real.log ((2 ^ 20 : ℕ) : ℝ) = 20 * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hL1 : 1 ≤ Real.log ((2 ^ 20 : ℕ) : ℝ) := by rw [hl]; linarith
  have hL138 : 13.8 ≤ Real.log ((2 ^ 20 : ℕ) : ℝ) := by rw [hl]; linarith
  have hLpos : 0 < Real.log ((2 ^ 20 : ℕ) : ℝ) := by linarith
  have hμ0 : 0 ≤ Real.log (Real.log ((2 ^ 20 : ℕ) : ℝ)) := Real.log_nonneg hL1
  have hμ : Real.log (Real.log ((2 ^ 20 : ℕ) : ℝ)) ≤ Real.log ((2 ^ 20 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hLpos
  refine ⟨hL1, hμ0, ?_, endpt_numeral_b36 hL138 hμ⟩
  linarith

/-- The three non-endpoint slots of the `gRows` gates, over abstract reals: `μ ≤ 13`,
`q ≤ 38` and `7.9·10⁹ ≤ (1/12)·A·log 2` cover them. -/
theorem gRows_numerals_b36 {μ q A : ℝ} (hμ : μ ≤ 13) (hq : q ≤ 38)
    (hA : 7900000000 ≤ 1 / 12 * A * Real.log 2) :
    μ / 500 + q / 3 + 14 ≤ Real.log 2 / 12 * A ∧
      μ * (1 + 1 / 500) + 15 ≤ Real.log 2 * A ∧ μ * (1 / 500) + 15 ≤ Real.log 2 * A := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- `GRowsZeroGate` holds at `M = 2`, `X_d = 2 ^ 20`: direct numerals. -/
theorem gRowsZeroGate_witness : GRowsZeroGate 2 (2 ^ 20) := by
  obtain ⟨hb, -, hμ, he⟩ := log_two_pow_twenty_facts
  have hQ := loglog_calQK_two_le (A := Adoor 2) (by rw [adoor_two]; norm_num) (by rw [adoor_two])
  obtain ⟨h1, h2, -⟩ := gRows_numerals_b36 hμ hQ (budget_rhs_two adoor_two)
  exact ⟨hb, h1, he, h2⟩

/-- `GRowsZeroGate'` holds at `M = 2`, `X_d = 2 ^ 20`: direct numerals. -/
theorem gRowsZeroGate'_witness : GRowsZeroGate' 2 (2 ^ 20) := by
  obtain ⟨hb, -, hμ, he⟩ := log_two_pow_twenty_facts
  have hQ := loglog_calQK_two_le (A := Adoor 2) (by rw [adoor_two]; norm_num) (by rw [adoor_two])
  obtain ⟨h1, -, h3⟩ := gRows_numerals_b36 hμ hQ (budget_rhs_two adoor_two)
  exact ⟨hb, h1, he, h3⟩

/-- `GRowsZeroGate_gk` holds at `K = 1`, `M = 2`, `X_d = 2 ^ 20`: `gRowsZeroGate_witness` at the
level-1 seam `calQK_one_gk_eq_two`. -/
theorem gRowsZeroGate_gk_witness : GRowsZeroGate_gk 1 2 (2 ^ 20) := by
  have h := gRowsZeroGate_witness
  exact ⟨h.base, by rw [calQK_one_gk_eq_two]; exact h.level1, h.endpt, h.p2⟩

/-- `GRowsZeroGate'_gk` holds at `K = 1`, `M = 2`, `X_d = 2 ^ 20`: `gRowsZeroGate'_witness` at
the level-1 seam `calQK_one_gk_eq_two`. -/
theorem gRowsZeroGate'_gk_witness : GRowsZeroGate'_gk 1 2 (2 ^ 20) := by
  have h := gRowsZeroGate'_witness
  exact ⟨h.base, by rw [calQK_one_gk_eq_two]; exact h.level1, h.endpt, h.p2⟩

/-- `GRowsZeroGate_L` holds at `M = 2`, `X_d = 2 ^ 20`: direct numerals at `AdoorL 2 = 2 ^ 37`. -/
theorem gRowsZeroGate_L_witness : GRowsZeroGate_L 2 (2 ^ 20) := by
  obtain ⟨hb, -, hμ, he⟩ := log_two_pow_twenty_facts
  have hQ :=
    loglog_calQK_two_le (A := AdoorL 2) (by rw [adoorL_two]; norm_num) (by rw [adoorL_two])
  obtain ⟨h1, h2, -⟩ := gRows_numerals_b36 hμ hQ (budget_rhs_two adoorL_two)
  exact ⟨hb, h1, he, h2⟩

/-- `GRowsZeroGate'_L` holds at `M = 2`, `X_d = 2 ^ 20`: direct numerals at
`AdoorL 2 = 2 ^ 37`. -/
theorem gRowsZeroGate'_L_witness : GRowsZeroGate'_L 2 (2 ^ 20) := by
  obtain ⟨hb, -, hμ, he⟩ := log_two_pow_twenty_facts
  have hQ :=
    loglog_calQK_two_le (A := AdoorL 2) (by rw [adoorL_two]; norm_num) (by rw [adoorL_two])
  obtain ⟨h1, -, h3⟩ := gRows_numerals_b36 hμ hQ (budget_rhs_two adoorL_two)
  exact ⟨hb, h1, he, h3⟩

/-- `GRowsZeroGate_L_gk` holds at `K = 1`, `M = 2`, `X_d = 2 ^ 20`: `gRowsZeroGate_L_witness` at
the level-1 seam `calQK_L_one_gk_eq`. -/
theorem gRowsZeroGate_L_gk_witness : GRowsZeroGate_L_gk 1 2 (2 ^ 20) := by
  have h := gRowsZeroGate_L_witness
  exact ⟨h.base, by rw [calQK_L_one_gk_eq]; exact h.level1, h.endpt, h.p2⟩

/-- `GRowsZeroGate'_L_gk` holds at `K = 1`, `M = 2`, `X_d = 2 ^ 20`: `gRowsZeroGate'_L_witness`
at the level-1 seam `calQK_L_one_gk_eq`. -/
theorem gRowsZeroGate'_L_gk_witness : GRowsZeroGate'_L_gk 1 2 (2 ^ 20) := by
  have h := gRowsZeroGate'_L_witness
  exact ⟨h.base, by rw [calQK_L_one_gk_eq]; exact h.level1, h.endpt, h.p2⟩

/-! ## The pooled fuse frame at the constant pool

A composition of landed pieces in the frame regime (`VacuityWitnesses`, batches 5 and 7): the
base frame `doorBaseFrame_witness`, the `𝒯`-leg gate from its budget (`s15_gP1_of_budget`), the
four-slot `gRows` gate `gRowsZeroGate'''_witness`, and the two pool thresholds at the flat
socket (`s15_heps293_at_socket_flat`, `s15_hband4096_at_socket_flat`). -/

/-- The `𝒯`-leg budget in the frame regime at the door `M = 2`, `Cs = 1`, `ρ = 1`. -/
theorem frame_hbud_gP1 :
    29 + Real.log 1 + 14 * Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ))
      ≤ ((Adoor 2 : ℕ) : ℝ) * Real.log 2 + Real.log 1 := by
  have hH := frame_loglog_Hhi_le
  have hR := budget_rhs_two adoor_two
  rw [Real.log_one]
  linarith

/-- The frame regime's `loglog H₋` clears `50`. -/
theorem frame_hlam50 : 50 ≤ Real.log (Real.log ((frameRegime.Hlo : ℕ) : ℝ)) := by
  rw [frame_loglog_Hlo]
  exact frame_L_bounds.1

/-- `-log ρ` at `ρ = 1` is inside the threshold producers' cap. -/
theorem neg_log_one_le_cap : -Real.log 1 ≤ 100000000000000 := by
  rw [Real.log_one]
  norm_num

/-- `DoorFuseFrame_pool'` holds in the frame regime at `M = 2`, `X_d = 2·x`,
`j = doorRowFloorL 2`, `Cs = 1`, `C_cc = 0`, `ε = 0`, the constant pool at `ρ = 1`:
`doorFuseFrame_pool'_of_gates_const`. -/
theorem doorFuseFrame_pool'_witness :
    DoorFuseFrame_pool' 2 (2 * frameRegime.x + 0) (doorRowFloorL 2) 1 0 0
      (constPool 1 frameRegime.Hhi) :=
  doorFuseFrame_pool'_of_gates_const doorBaseFrame_witness
    (s15_gP1_of_budget one_pos one_pos frame_hbud_gP1) gRowsZeroGate'''_witness le_rfl
    (by norm_num) (by have := frameRegime.hx; omega)
    (s15_heps293_at_socket_flat frame_loglogFloor50 frame_socket one_pos frame_hlam50
      frame_htow neg_log_one_le_cap)
    (s15_hband4096_at_socket_flat frame_loglogFloor50 frame_socket one_pos frame_hlam50
      frame_htow neg_log_one_le_cap)

/-- `DoorFuseFrame_pool'_gk` holds at `K = 1`, at the point of `doorFuseFrame_pool'_witness`:
`doorFuseFrame_pool'_of_gates_const_gk`. -/
theorem doorFuseFrame_pool'_gk_witness :
    DoorFuseFrame_pool'_gk 1 2 (2 * frameRegime.x + 0) (doorRowFloorL 2) 1 0 0
      (constPool 1 frameRegime.Hhi) :=
  doorFuseFrame_pool'_of_gates_const_gk 1 doorBaseFrame_witness
    (s15_gP1_of_budget_gk 1 one_pos one_pos frame_hbud_gP1) (gRowsZeroGate'''_gk_witness 1)
    le_rfl (by norm_num) (by have := frameRegime.hx; omega)
    (s15_heps293_at_socket_flat frame_loglogFloor50 frame_socket one_pos frame_hlam50
      frame_htow neg_log_one_le_cap)
    (s15_hband4096_at_socket_flat frame_loglogFloor50 frame_socket one_pos frame_hlam50
      frame_htow neg_log_one_le_cap)

/-! ## The split grade gates, at every regime -/

/-- Every regime's outer scale clears `4·10⁶ + 1`: `H₋ + 1 ≤ x` and `4·10⁶ ≤ H₋`. -/
theorem chowlaRegime_x_floor_b36 (R : ChowlaRegime) : (4000001 : ℝ) ≤ (R.x : ℝ) := by
  have h1 := R.add_one_le_x R.Hlo R.hHlohi
  have h2 := R.hHlo_floor
  have h3 : 4000001 ≤ R.x := by omega
  exact_mod_cast h3

/-- `M4GradeGateSplit` holds at every regime, at `δ₀ = 1`, `δ = 1`, `Braw ≡ 1/16`, `k = 0`:
`m4_gradeGate_of_pricing_split`. -/
theorem m4GradeGateSplit_witness (R : ChowlaRegime) :
    M4GradeGateSplit R 1 1 (fun _ => 1 / 16) 0 := by
  have hx := chowlaRegime_x_floor_b36 R
  have hxpos : (0 : ℝ) < (R.x : ℝ) := by linarith
  refine m4_gradeGate_of_pricing_split zero_le_one (fun _ _ _ => by norm_num) ?_
  intro H _ _
  have hfrac : 4 * (2 : ℝ) ^ 0 / (R.x : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hxpos, pow_zero, mul_one]
    linarith
  linarith

/-- `M4GradeGateL2` holds at every regime, at `c₀ε = 1`, `K = 1`, `δ = 1/4`, `Braw ≡ 1/16`,
`k = 0`: `m4_gradeGateL2_of_binder_split` at `δ_sock = δ₀' = 1/4`. -/
theorem m4GradeGateL2_witness (R : ChowlaRegime) :
    M4GradeGateL2 R 1 1 (1 / 4) (fun _ => 1 / 16) 0 := by
  have hx := chowlaRegime_x_floor_b36 R
  have hxpos : (0 : ℝ) < (R.x : ℝ) := by linarith
  refine m4_gradeGateL2_of_binder_split (δsock := 1 / 4) (δ₀' := 1 / 4) one_pos one_pos
    (fun _ _ _ => by norm_num) (by norm_num) le_rfl (by norm_num) ?_
  rw [div_le_iff₀ hxpos, pow_zero, mul_one]
  linarith

/-! ## Three witnesses used (the vacuity gate's Tier B) -/

/-- `s1InnerBound_witness` USED at `s = 1`, whose one assignment is the empty one (`1` has no
prime factor): its hypotheses, `Squarefree 1` and the membership, hold there. The use shows that
they are jointly satisfiable, and nothing more. -/
theorem s1InnerBound_witness_at :
    type_of% (s1InnerBound_witness (s := 1) squarefree_one (fun _ hp => absurd hp (by simp))
      (Finset.mem_pi.mpr fun _ hp => absurd hp (by simp))) :=
  s1InnerBound_witness (s := 1) squarefree_one (fun _ hp => absurd hp (by simp))
    (Finset.mem_pi.mpr fun _ hp => absurd hp (by simp))

/-- `m4GradeGateL2_witness` USED at every regime, at `H = H₋`: its hypotheses `H₋ ≤ H ≤ H₊`
hold there. -/
theorem m4GradeGateL2_witness_at (R : ChowlaRegime) :
    type_of% (m4GradeGateL2_witness R R.Hlo le_rfl R.hHlohi) :=
  m4GradeGateL2_witness R R.Hlo le_rfl R.hHlohi

/-- `m4GradeGateSplit_witness` USED at every regime, at `H = H₋`: its hypotheses `H₋ ≤ H ≤ H₊`
hold there. -/
theorem m4GradeGateSplit_witness_at (R : ChowlaRegime) :
    type_of% (m4GradeGateSplit_witness R R.Hlo le_rfl R.hHlohi) :=
  m4GradeGateSplit_witness R R.Hlo le_rfl R.hHlohi

end Salt.MR

#audit_axioms Salt.MR.logChowlaAffSupply_witness Salt.MR.mrtUniformityXiL2Aff_witness
  Salt.MR.s1InnerBound_indicator_b36 Salt.MR.s1InnerBound_witness
  Salt.MR.s16BaseScaleCapEnd_L_gk_witness Salt.MR.s16BaseScaleCapEnd_LH_gk_witness
  Salt.MR.endpt_numeral_b36 Salt.MR.log_two_pow_twenty_facts Salt.MR.gRows_numerals_b36
  Salt.MR.gRowsZeroGate_witness Salt.MR.gRowsZeroGate'_witness Salt.MR.gRowsZeroGate_gk_witness
  Salt.MR.gRowsZeroGate'_gk_witness Salt.MR.gRowsZeroGate_L_witness Salt.MR.gRowsZeroGate'_L_witness
  Salt.MR.gRowsZeroGate_L_gk_witness Salt.MR.gRowsZeroGate'_L_gk_witness Salt.MR.frame_hbud_gP1
  Salt.MR.frame_hlam50 Salt.MR.neg_log_one_le_cap Salt.MR.doorFuseFrame_pool'_witness
  Salt.MR.doorFuseFrame_pool'_gk_witness Salt.MR.chowlaRegime_x_floor_b36
  Salt.MR.m4GradeGateSplit_witness Salt.MR.m4GradeGateL2_witness
  Salt.MR.s1InnerBound_witness_at Salt.MR.m4GradeGateL2_witness_at
  Salt.MR.m4GradeGateSplit_witness_at
