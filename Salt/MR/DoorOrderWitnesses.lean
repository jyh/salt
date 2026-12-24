/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Certs.ChowlaSpine
import Salt.Entropy.Chowla.SiegelFree
import Salt.Entropy.Chowla.SignSplit
import Salt.MR.DoorFailsWitnesses
import Salt.MR.DoorFloor
import Salt.MR.FlatDoorParityFloor

/-!
# Statements that choose `δ₀` together with the regime whose door it bounds (O114)

`log_chowla_two_door_only` reads `∃ δ₀ R, 0 < δ₀ ∧ ∀ δ ≤ δ₀, MRTUniformity R δ → ¬ Fails R`. The
regime is fixed before `δ₀` is used, and at a FIXED regime the door fails for small `δ`: at an odd
window `H` the sum of `H` Liouville values is odd, so the door at `α = 0` forces `1 ≤ δ·H`
(`crownK6_window_sum_odd`). So `δ₀` below `1/(H₋ + 1)` makes the hypothesis false, and the
implication holds with ANY conclusion (`door_only_any_free`).

* `mrtUniformity_floor`: at EVERY regime the full door forces `1 ≤ δ·(H₋ + 1)`.
* `mrtUniformityXi_floor`: the Ξ door forces the same at every regime with `0 ∈ Ξ_H` on its range;
  `exists_regime_zero_mem_bigXi` gives such a regime, through a Mertens lower bound.
* `<name>_isFree`: the landed statement's exact type (`type_of% @<name>`), by a proof that never
  names the landed theorem. Thirteen statements: the full and the Ξ door, the two `_final` forms,
  the sign split, the outside-reader certificate, three Siegel-free twins, and the four
  `budget_head_…_at_mrt_floors` forms, whose floors do not mention `δ₀`.

What this does not touch: `log_chowla_two_budget_head` and its family fix `ε` and `δ₀` BEFORE the
floor and the regime, so `H₋` can be taken large against `1/δ₀`. That is the form to cite.
-/

open MeasureTheory

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The door fails for small `δ` at a fixed regime -/

/-- At odd `H`, `∫ ‖windowExpSum H n 0‖ ≥ 1` against the regime's log measure. -/
theorem one_le_integral_window_zero (R : ChowlaRegime) {H : ℕ} (hodd : Odd H) :
    (1 : ℝ) ≤ ∫ n, ‖windowExpSum H n 0‖ ∂(logMeasure R.x R.ω) := by
  haveI : IsProbabilityMeasure (logMeasure R.x R.ω) := isProbabilityMeasure_logMeasure R.hx R.hω
  have hpt : ∀ n : ℕ, (1 : ℝ) ≤ ‖windowExpSum H n 0‖ := fun n => by
    rw [crownK6_windowExpSum_zero]
    exact crownK6_one_le_norm_of_odd (crownK6_window_sum_odd hodd n)
  have hint : Integrable (fun n : ℕ => ‖windowExpSum H n 0‖) (logMeasure R.x R.ω) :=
    ProbabilityTheory.integrable_of_finiteSupport _
  have := integral_mono (μ := logMeasure R.x R.ω) (integrable_const (1 : ℝ)) hint hpt
  simpa using this

/-- `1 ≤ δ·H` and `0 < H ≤ N + 1` give `1 ≤ δ·(N + 1)`. -/
theorem one_le_mul_succ_of_le {δ : ℝ} {H N : ℕ} (hH : 0 < H) (hle : H ≤ N + 1)
    (h : (1 : ℝ) ≤ δ * (H : ℝ)) : 1 ≤ δ * ((N : ℝ) + 1) := by
  have hH0 : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hδ : 0 < δ := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hH0.le
    linarith
  have hHle : (H : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hle
  exact h.trans (mul_le_mul_of_nonneg_left hHle hδ.le)

/-- **At EVERY regime the full door at grade `δ` forces `1 ≤ δ·(H₋ + 1)`.** -/
theorem mrtUniformity_floor (R : ChowlaRegime) {δ : ℝ} (hdoor : MRTUniformity R δ) :
    1 ≤ δ * ((R.Hlo : ℝ) + 1) := by
  obtain ⟨H, hodd, hlo, hle, hhi⟩ := crownK6_odd_in_range R
  exact one_le_mul_succ_of_le (by have := R.hHlo_floor; omega) hle
    ((one_le_integral_window_zero R hodd).trans (hdoor H hlo hhi 0))

/-- **The Ξ door forces the same floor at a regime with `0 ∈ Ξ_H` at every `H` in its range.** -/
theorem mrtUniformityXi_floor (R : ChowlaRegime)
    (h0 : ∀ (H : ℕ) [NeZero H], R.Hlo ≤ H → H ≤ R.Hhi → (0 : ZMod H) ∈ bigXi R.eps H) {δ : ℝ}
    (hdoor : MRTUniformityXi R δ) : 1 ≤ δ * ((R.Hlo : ℝ) + 1) := by
  obtain ⟨H, hodd, hlo, hle, hhi⟩ := crownK6_odd_in_range R
  haveI : NeZero H := ⟨by have := R.hHlo_floor; omega⟩
  have h := hdoor H hlo hhi 0 (h0 H hlo hhi)
  simp only [ZMod.val_zero, Nat.cast_zero, neg_zero, zero_div] at h
  exact one_le_mul_succ_of_le (NeZero.pos H) hle ((one_le_integral_window_zero R hodd).trans h)

/-- A regime with `0 ∈ Ξ_H` at every `H` in its range: `crownNV_zero_mem_bigXi` above its floor. -/
theorem exists_regime_zero_mem_bigXi :
    ∃ R : ChowlaRegime,
      ∀ (H : ℕ) [NeZero H], R.Hlo ≤ H → H ≤ R.Hhi → (0 : ZMod H) ∈ bigXi R.eps H := by
  obtain ⟨H₀, hmem⟩ := crownNV_zero_mem_bigXi
  obtain ⟨R, hReps, hfl⟩ := chowlaRegime_exists_param (1 / 2) (by norm_num) le_rfl H₀
  refine ⟨R, fun H _ hlo hhi => hmem R.eps H (hfl.trans hlo) (sqrt_le_window_at R hlo hhi) ?_⟩
  rw [hReps]
  norm_num

/-- If a door `D` forces `1 ≤ δ·(N + 1)`, then for some `δ₀ > 0` (proof: `1/(2(N + 1))`) every
implication from the door at `δ ≤ δ₀` holds, whatever its conclusion. -/
theorem door_only_any_free {D : ℝ → Prop} {N : ℕ}
    (hfloor : ∀ δ : ℝ, D δ → 1 ≤ δ * ((N : ℝ) + 1)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, δ ≤ δ₀ → ¬ D δ := by
  have hp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨1 / (2 * ((N : ℝ) + 1)), by positivity, fun δ hle hd => ?_⟩
  have h2 : δ * ((N : ℝ) + 1) ≤ 1 / (2 * ((N : ℝ) + 1)) * ((N : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hle hp.le
  have h3 : 1 / (2 * ((N : ℝ) + 1)) * ((N : ℝ) + 1) = 1 / 2 := by field_simp
  linarith [hfloor δ hd]

/-! ## The landed statements -/

/-- `log_chowla_two_door_only` (SpineFinal.lean) is satisfied at any regime by a small `δ₀`. -/
theorem log_chowla_two_door_only_isFree : type_of% @log_chowla_two_door_only := by
  obtain ⟨R, _⟩ := chowlaRegime_exists
  obtain ⟨δ₀, h0, h⟩ := door_only_any_free fun _ => mrtUniformity_floor R
  exact ⟨δ₀, R, h0, fun δ _ hle hd => absurd hd (h δ hle)⟩

/-- `log_chowla_two_door_only_xi` (SpineFinal.lean) is satisfied by a small `δ₀`. -/
theorem log_chowla_two_door_only_xi_isFree : type_of% @log_chowla_two_door_only_xi := by
  obtain ⟨R, h0R⟩ := exists_regime_zero_mem_bigXi
  obtain ⟨δ₀, h0, h⟩ := door_only_any_free fun _ => mrtUniformityXi_floor R h0R
  exact ⟨δ₀, R, h0, fun δ _ hle hd => absurd hd (h δ hle)⟩

/-- `log_chowla_two_final` (SpineFinal.lean) is satisfied by a small `δ₀`, at `H = H₋`. -/
theorem log_chowla_two_final_isFree : type_of% @log_chowla_two_final := by
  obtain ⟨R, _⟩ := chowlaRegime_exists
  obtain ⟨δ₀, h0, h⟩ := door_only_any_free fun _ => mrtUniformity_floor R
  exact ⟨δ₀, R, R.Hlo, 1, 1, h0, one_pos, one_pos, le_rfl, R.hHlohi,
    fun δ _ hle hd => absurd hd (h δ hle)⟩

/-- `log_chowla_two_final_xi` (SpineFinal.lean) is satisfied by a small `δ₀`, at `H = H₋`. -/
theorem log_chowla_two_final_xi_isFree : type_of% @log_chowla_two_final_xi := by
  obtain ⟨R, h0R⟩ := exists_regime_zero_mem_bigXi
  obtain ⟨δ₀, h0, h⟩ := door_only_any_free fun _ => mrtUniformityXi_floor R h0R
  exact ⟨δ₀, R, R.Hlo, 1, 1, h0, one_pos, one_pos, le_rfl, R.hHlohi,
    fun δ _ hle hd => absurd hd (h δ hle)⟩

/-- `sign_split_door_only` (SignSplit.lean) is satisfied by a small `δ₀`. -/
theorem sign_split_door_only_isFree : type_of% @sign_split_door_only := by
  obtain ⟨R, h0R⟩ := exists_regime_zero_mem_bigXi
  obtain ⟨δ₀, h0, h⟩ := door_only_any_free fun _ => mrtUniformityXi_floor R h0R
  exact ⟨δ₀, R, h0, fun δ _ hle hd => absurd hd (h δ hle)⟩

/-- `cert_log_chowla_door_only` (Certs/ChowlaSpine.lean) is satisfied by a small `δ₀`. -/
theorem cert_log_chowla_door_only_isFree :
    type_of% @Salt.Certs.cert_log_chowla_door_only := by
  obtain ⟨R, _⟩ := chowlaRegime_exists
  obtain ⟨δ₀, h0, h⟩ := door_only_any_free fun _ => mrtUniformity_floor R
  exact ⟨δ₀, R, h0, fun δ _ hle hd => absurd hd (h δ hle)⟩

/-- `log_chowla_two_door_only_xi_of_standoff` (SiegelFree.lean) without its hypotheses. -/
theorem log_chowla_two_door_only_xi_of_standoff_isFree :
    type_of% @log_chowla_two_door_only_xi_of_standoff := fun _ _ =>
  log_chowla_two_door_only_xi_isFree

/-- `log_chowla_two_door_only_of_standoff` (SiegelFree.lean) without its hypotheses. -/
theorem log_chowla_two_door_only_of_standoff_isFree :
    type_of% @log_chowla_two_door_only_of_standoff := fun _ _ => log_chowla_two_door_only_isFree

/-- `log_chowla_two_door_only_of_sevenEighths` (SiegelFree.lean) without its hypothesis. -/
theorem log_chowla_two_door_only_of_sevenEighths_isFree :
    type_of% @log_chowla_two_door_only_of_sevenEighths := fun _ =>
  log_chowla_two_door_only_isFree

/-! ## The regime at two floors (DoorFloor.lean)

`budget_head_at_mrt_floors` and its three variants put a regime above two floors that do not mention
`δ₀`, so `δ₀` can again be chosen below what the door forces at that regime. -/

/-- A regime above a window floor and an outer-scale floor, with `0 ∈ Ξ_H` on its range. -/
theorem exists_regime_floors_zero_mem (N X : ℕ) :
    ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧ N ≤ R.Hlo ∧ X ≤ R.x ∧
      ∀ (H : ℕ) [NeZero H], R.Hlo ≤ H → H ≤ R.Hhi → (0 : ZMod H) ∈ bigXi R.eps H := by
  obtain ⟨H₀, hmem⟩ := crownNV_zero_mem_bigXi
  obtain ⟨R, hReps, hfl, hx⟩ :=
    chowlaRegime_exists_param_head' (1 / 2) (by norm_num) le_rfl (max N H₀) (fun _ _ => X)
  refine ⟨R, hReps, (le_max_left _ _).trans hfl, hx, fun H _ hlo hhi =>
    hmem R.eps H ((le_max_right _ _).trans (hfl.trans hlo)) (sqrt_le_window_at R hlo hhi) ?_⟩
  rw [hReps]
  norm_num

/-- The `L²` door forces `1 ≤ ρ·(H₋ + 1)²` at a regime with `0 ∈ Ξ_H` on its range. -/
theorem mrtUniformityXiL2_floor (R : ChowlaRegime)
    (h0 : ∀ (H : ℕ) [NeZero H], R.Hlo ≤ H → H ≤ R.Hhi → (0 : ZMod H) ∈ bigXi R.eps H) {ρ : ℝ}
    (hdoor : MRTUniformityXiL2 R ρ) : 1 / ((R.Hlo : ℝ) + 1) ^ 2 ≤ ρ := by
  obtain ⟨H, hodd, hlo, hle, hhi⟩ := crownK6_odd_in_range R
  haveI : NeZero H := ⟨by have := R.hHlo_floor; omega⟩
  refine le_trans ?_ (crownK6_grade_floor_at R hodd hlo hhi (h0 H hlo hhi) hdoor)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast NeZero.pos H
  have hHle : (H : ℝ) ≤ (R.Hlo : ℝ) + 1 := by exact_mod_cast hle
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hHpos.le hHle 2)

/-- `|Ξ_H| ≤ H₊` for `H ≤ H₊`: `Ξ_H` is a set of residues mod `H`. -/
theorem card_bigXi_le_Hhi (R : ChowlaRegime) {H : ℕ} [NeZero H] (hhi : H ≤ R.Hhi) :
    ((bigXi R.eps H).card : ℝ) ≤ (R.Hhi : ℝ) := by
  have h := Finset.card_le_univ (bigXi R.eps H)
  rw [ZMod.card] at h
  exact_mod_cast h.trans hhi

/-- `budget_head_at_mrt_floors` (DoorFloor.lean) is satisfied by a small `δ₀`. -/
theorem budget_head_at_mrt_floors_isFree : type_of% @budget_head_at_mrt_floors := by
  intro ε hε hε1
  obtain ⟨R, hReps, hN, hX, h0R⟩ := exists_regime_floors_zero_mem (H0mrt ε) (HplusStar ε)
  obtain ⟨δ₀, h0, h⟩ := door_only_any_free fun _ => mrtUniformityXi_floor R h0R
  exact ⟨1 / 2, δ₀, by norm_num, h0, R, hReps, hN, hX,
    fun u hu => mrt_middle_le_of_H0mrt hε hε1 (le_trans (by exact_mod_cast hN) hu),
    fun X hXu => mrt_tail_le_of_HplusStar hε (le_trans (by exact_mod_cast hX) hXu),
    fun δ _ hle hd => absurd hd (h δ hle)⟩

/-- `budget_head_at_mrt_floors_34` (DoorFloor.lean) is satisfied by a small `δ₀`. -/
theorem budget_head_at_mrt_floors_34_isFree : type_of% @budget_head_at_mrt_floors_34 := by
  intro ε hε hε1
  obtain ⟨R, hReps, hN, hX, h0R⟩ := exists_regime_floors_zero_mem (H0mrt ε) (HplusStar70 ε)
  obtain ⟨δ₀, h0, h⟩ := door_only_any_free fun _ => mrtUniformityXi_floor R h0R
  exact ⟨1 / 2, δ₀, by norm_num, h0, R, hReps, hN, hX,
    fun u hu => mrt_middle_le_of_H0mrt hε hε1 (le_trans (by exact_mod_cast hN) hu),
    fun X hXu => mrt_tail_le_of_HplusStar70 hε (le_trans (by exact_mod_cast hX) hXu),
    fun δ _ hle hd => absurd hd (h δ hle)⟩

/-- `budget_head_sq_at_mrt_floors` (DoorFloor.lean) is satisfied by a small `δ₀` and `K = H₊`. -/
theorem budget_head_sq_at_mrt_floors_isFree : type_of% @budget_head_sq_at_mrt_floors := by
  intro ε hε hε1
  obtain ⟨R, hReps, hN, hX, h0R⟩ := exists_regime_floors_zero_mem (H0mrt ε) (HplusStar ε)
  have hK : (0 : ℝ) < (R.Hhi : ℝ) := by
    have := R.hHlo_floor.trans R.hHlohi
    exact_mod_cast (by omega : 0 < R.Hhi)
  have hp : (0 : ℝ) < 1 / ((R.Hlo : ℝ) + 1) ^ 2 := by positivity
  exact ⟨1 / 2, R.Hhi, 1 / ((R.Hlo : ℝ) + 1) ^ 2 / 2, by norm_num, hK, half_pos hp, R, hReps,
    hN, hX, fun H _ _ hhi => card_bigXi_le_Hhi R hhi,
    fun u hu => mrt_middle_le_of_H0mrt hε hε1 (le_trans (by exact_mod_cast hN) hu),
    fun X hXu => mrt_tail_le_of_HplusStar hε (le_trans (by exact_mod_cast hX) hXu),
    fun ρ _ hle hd => absurd (mrtUniformityXiL2_floor R h0R hd) (by linarith)⟩

/-- `budget_head_sq_at_mrt_floors_34` (DoorFloor.lean) is satisfied by a small `δ₀` and `K = H₊`. -/
theorem budget_head_sq_at_mrt_floors_34_isFree : type_of% @budget_head_sq_at_mrt_floors_34 := by
  intro ε hε hε1
  obtain ⟨R, hReps, hN, hX, h0R⟩ := exists_regime_floors_zero_mem (H0mrt ε) (HplusStar70 ε)
  have hK : (0 : ℝ) < (R.Hhi : ℝ) := by
    have := R.hHlo_floor.trans R.hHlohi
    exact_mod_cast (by omega : 0 < R.Hhi)
  have hp : (0 : ℝ) < 1 / ((R.Hlo : ℝ) + 1) ^ 2 := by positivity
  exact ⟨1 / 2, R.Hhi, 1 / ((R.Hlo : ℝ) + 1) ^ 2 / 2, by norm_num, hK, half_pos hp, R, hReps,
    hN, hX, fun H _ _ hhi => card_bigXi_le_Hhi R hhi,
    fun u hu => mrt_middle_le_of_H0mrt hε hε1 (le_trans (by exact_mod_cast hN) hu),
    fun X hXu => mrt_tail_le_of_HplusStar70 hε (le_trans (by exact_mod_cast hX) hXu),
    fun ρ _ hle hd => absurd (mrtUniformityXiL2_floor R h0R hd) (by linarith)⟩

/-! ## Two of the three floors used at a point (Tier B; `mrtUniformityXiL2_floor` has no `_at`) -/

/-- `mrtUniformity_floor` USED: the door holds at `δ = 1` (`mrtUniformity_one`), so its hypothesis
is met at a regime. -/
theorem mrtUniformity_floor_at : ∃ R : ChowlaRegime, (1 : ℝ) ≤ 1 * ((R.Hlo : ℝ) + 1) := by
  obtain ⟨R, _⟩ := chowlaRegime_exists
  exact ⟨R, mrtUniformity_floor R (mrtUniformity_one R)⟩

/-- `mrtUniformityXi_floor` USED at the regime of `exists_regime_zero_mem_bigXi` and `δ = 1`. -/
theorem mrtUniformityXi_floor_at : ∃ R : ChowlaRegime, (1 : ℝ) ≤ 1 * ((R.Hlo : ℝ) + 1) := by
  obtain ⟨R, h0R⟩ := exists_regime_zero_mem_bigXi
  exact ⟨R, mrtUniformityXi_floor R h0R (mrtUniformityXi_one R)⟩

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.one_le_integral_window_zero
  Salt.MR.one_le_mul_succ_of_le
  Salt.MR.mrtUniformity_floor
  Salt.MR.mrtUniformityXi_floor
  Salt.MR.exists_regime_zero_mem_bigXi
  Salt.MR.door_only_any_free
  Salt.MR.log_chowla_two_door_only_isFree
  Salt.MR.log_chowla_two_door_only_xi_isFree
  Salt.MR.log_chowla_two_final_isFree
  Salt.MR.log_chowla_two_final_xi_isFree
  Salt.MR.sign_split_door_only_isFree
  Salt.MR.cert_log_chowla_door_only_isFree
  Salt.MR.log_chowla_two_door_only_xi_of_standoff_isFree
  Salt.MR.log_chowla_two_door_only_of_standoff_isFree
  Salt.MR.log_chowla_two_door_only_of_sevenEighths_isFree
  Salt.MR.exists_regime_floors_zero_mem
  Salt.MR.mrtUniformityXiL2_floor
  Salt.MR.card_bigXi_le_Hhi
  Salt.MR.budget_head_at_mrt_floors_isFree
  Salt.MR.budget_head_at_mrt_floors_34_isFree
  Salt.MR.budget_head_sq_at_mrt_floors_isFree
  Salt.MR.budget_head_sq_at_mrt_floors_34_isFree
  Salt.MR.mrtUniformity_floor_at
  Salt.MR.mrtUniformityXi_floor_at
