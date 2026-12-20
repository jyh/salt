/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.S15Compose
import Salt.MR.DoorFuseFrameReach
import Salt.Tactic.AuditAxioms

/-!
# ⟦WIDTH-REGISTER-VACUITY⟧ — the four `err`-line registers are empty under the regime floor

`S13BandGate`, `S13BandGate_gk`, `S15Sel` and `S15Sel_gk` each carry a numeral line on the
window top: `S13BandGate.err_res` reads `14·loglog H₊ + 2·log(C₁ n + 1) + log(1/ρ) + 15 ≤ 347900`
and `S15Sel.err` reads `14·loglog H₊ + log(1/ρ) + 17 ≤ 347900`.  At `ρ ∈ [0, 1]` the term
`log(1/ρ)` is nonnegative, so each line caps `loglog H₊ ≤ 24849`.
`chowlaRegime_loglog_Hhi_ge` (`DoorFuseFrameReach`) gives `loglog H₊ ≥ 125000` at every regime
with `loglogFloor50 ≤ H₋`, at every `C₀ ≥ 2` and every stride `a` (both are fields of the
regime).  So under the floor, at every `ρ ∈ [0, 1]`, each register is EMPTY.

These are CONSUMER-SLICE records, not global refutations: the theorems carry `ρ ∈ [0, 1]` and
leave `ρ > 1` (global satisfiability when every binder is free) undecided.  The composes that
carry `S15Sel` (`logChowla2_conditional`, `logChowla2_conditional_graded`,
`s15_compose_nonvacuous` and their `_gk` twins) feed `ρ = doorRhoOfDelta …`, which lies in
`[0, 1]` (`doorRhoOfDelta_nonneg`, `doorRhoOfDelta_le_one`), and return a regime with
`H₋ = U1floor ≥ loglogFloor50` (intermediate lemmas keep a free `ρ`).
At that regime their `∀ M, S15Sel … → …` conjunct holds vacuously (`s15Sel_doorRho_empty`).
The graded supplies, `∃ M, Mfl ≤ M ∧ S15Sel… ∧ …`, are empty at each such regime too
(`s15SupplyGraded_empty_of_floor`, `_gk_`).

These records replace the 2026-07-30 ERR-REF probe (flags), which assumed `C₀ = 2` and `a = 1`.
The width law of `DoorFuseFrameReach` §1 (`chowlaRegime_loglog_cube_le`) holds at every `C₀ ≥ 2`
and every stride `a` whenever `50 ≤ loglog(a·H₋)`, so neither assumption is needed.

NOT here: regimes with `H₋ < loglogFloor50` (not covered by this file's statements;
`chowlaRegime_loglog_cube_le` already gives `loglog H₊ ≥ 125000` when `50 ≤ loglog(a·H₋)`,
leaving the slice `loglog(a·H₋) < 50` undecided by landed lemmas).
-/

noncomputable section

namespace Salt.MR

open Salt.Entropy.Chowla

/-- `log(1/ρ) ≥ 0` for `ρ ∈ [0, 1]` (at `ρ = 0` it reads `log 0 = 0`). -/
theorem log_one_div_nonneg_of_le_one {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    0 ≤ Real.log (1 / ρ) := by
  rw [one_div, Real.log_inv]
  linarith [Real.log_nonpos h0 h1]

/-- `doorRhoOfDelta δ₀ ≥ 0` at every `δ₀`. -/
theorem doorRhoOfDelta_nonneg (δ₀ : ℝ) : 0 ≤ doorRhoOfDelta δ₀ := by
  unfold doorRhoOfDelta
  exact le_min zero_le_one (div_nonneg (sq_nonneg _) (by norm_num))

/-- A regime under the floor exists: the builder at `Hlo₀ = loglogFloor50`. -/
theorem chowlaRegime_exists_floor50 : ∃ R : ChowlaRegime, loglogFloor50 ≤ R.Hlo := by
  obtain ⟨R, -, hR⟩ := chowlaRegime_exists_param (1 / 2) (by norm_num) le_rfl loglogFloor50
  exact ⟨R, hR⟩

/-! ## §1 — THE FOUR REGISTERS, AT EVERY `ρ ∈ [0, 1]` -/

/-- **⟦`S13BandGate` IS EMPTY UNDER THE FLOOR⟧** (`s13BandGate_empty_of_floor`) — `err_res` at
`n = 0` caps `loglog H₊` below `24849`; the floor puts it at `125000` or more. -/
theorem s13BandGate_empty_of_floor {R : ChowlaRegime} (hfl : loglogFloor50 ≤ R.Hlo)
    {M x₀ : ℕ} {C' ρ : ℝ} {C₁ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ¬ S13BandGate R M x₀ C' ρ C₁ := by
  intro h
  have h125 := chowlaRegime_loglog_Hhi_ge hfl
  have hr := log_one_div_nonneg_of_le_one hρ0 hρ1
  have hc : 0 ≤ Real.log (C₁ 0 + 1) := Real.log_nonneg (by linarith [h.C1_one 0])
  have he := h.err_res 0
  linarith

/-- `s13BandGate_empty_of_floor` at the lever, for every `K` (`err_res` does not read `K`). -/
theorem s13BandGate_gk_empty_of_floor {K : ℕ} {R : ChowlaRegime} (hfl : loglogFloor50 ≤ R.Hlo)
    {M x₀ : ℕ} {C' ρ : ℝ} {C₁ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ¬ S13BandGate_gk K R M x₀ C' ρ C₁ := by
  intro h
  have h125 := chowlaRegime_loglog_Hhi_ge hfl
  have hr := log_one_div_nonneg_of_le_one hρ0 hρ1
  have hc : 0 ≤ Real.log (C₁ 0 + 1) := Real.log_nonneg (by linarith [h.C1_one 0])
  have he := h.err_res 0
  linarith

/-- **⟦`S15Sel` IS EMPTY UNDER THE FLOOR⟧** (`s15Sel_empty_of_floor`) — `err` caps `loglog H₊`
below `24849`; the floor puts it at `125000` or more. -/
theorem s15Sel_empty_of_floor {Cg δ₀ Ct ρ : ℝ} {x₀ : ℕ} {R : ChowlaRegime}
    (hfl : loglogFloor50 ≤ R.Hlo) {M : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ¬ S15Sel Cg δ₀ Ct ρ x₀ R M := by
  intro h
  have h125 := chowlaRegime_loglog_Hhi_ge hfl
  have hr := log_one_div_nonneg_of_le_one hρ0 hρ1
  have he := h.err
  linarith

/-- `s15Sel_empty_of_floor` at the lever, for every `K` (`err` does not read `K`). -/
theorem s15Sel_gk_empty_of_floor {K : ℕ} {Cg δ₀ Ct ρ : ℝ} {x₀ : ℕ} {R : ChowlaRegime}
    (hfl : loglogFloor50 ≤ R.Hlo) {M : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ¬ S15Sel_gk K Cg δ₀ Ct ρ x₀ R M := by
  intro h
  have h125 := chowlaRegime_loglog_Hhi_ge hfl
  have hr := log_one_div_nonneg_of_le_one hρ0 hρ1
  have he := h.err
  linarith

/-- **⟦THE GRADED SUPPLY IS EMPTY UNDER THE FLOOR⟧** (`s15SupplyGraded_empty_of_floor`) — its
`S15Sel` conjunct is, at every `M`.  Pointwise at each regime, where `S15SupplyGraded_not_forall`
(`S15SupplyVacuity`) refutes the `∀ R` form. -/
theorem s15SupplyGraded_empty_of_floor {Cg δ₀ Ct ρ : ℝ} {x₀ Mfl : ℕ} {R : ChowlaRegime}
    (hfl : loglogFloor50 ≤ R.Hlo) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ¬ S15SupplyGraded Cg δ₀ Ct ρ x₀ Mfl R := by
  rintro ⟨M, -, hsel, -⟩
  exact s15Sel_empty_of_floor hfl hρ0 hρ1 hsel

/-- `s15SupplyGraded_empty_of_floor` at the lever, for every `K`. -/
theorem s15SupplyGraded_gk_empty_of_floor {K : ℕ} {Cg δ₀ Ct ρ : ℝ} {x₀ Mfl : ℕ}
    {R : ChowlaRegime} (hfl : loglogFloor50 ≤ R.Hlo) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ¬ S15SupplyGraded_gk K Cg δ₀ Ct ρ x₀ Mfl R := by
  rintro ⟨M, -, hsel, -⟩
  exact s15Sel_gk_empty_of_floor hfl hρ0 hρ1 hsel

/-! ## §2 — THE CONSUMER FORMS, AT `ρ = doorRhoOfDelta …` -/

/-- `S13BandGate` at the consumers' `ρ = doorRhoOfDelta δ`, at every `δ`: empty under the floor. -/
theorem s13BandGate_doorRho_empty (δ : ℝ) {R : ChowlaRegime} (hfl : loglogFloor50 ≤ R.Hlo)
    (M x₀ : ℕ) (C' : ℝ) (C₁ : ℕ → ℝ) :
    ¬ S13BandGate R M x₀ C' (doorRhoOfDelta δ) C₁ :=
  s13BandGate_empty_of_floor hfl (doorRhoOfDelta_nonneg δ) (doorRhoOfDelta_le_one δ)

/-- `S13BandGate_gk K` at the consumers' `ρ = doorRhoOfDelta δ`: empty under the floor. -/
theorem s13BandGate_gk_doorRho_empty (K : ℕ) (δ : ℝ) {R : ChowlaRegime}
    (hfl : loglogFloor50 ≤ R.Hlo) (M x₀ : ℕ) (C' : ℝ) (C₁ : ℕ → ℝ) :
    ¬ S13BandGate_gk K R M x₀ C' (doorRhoOfDelta δ) C₁ :=
  s13BandGate_gk_empty_of_floor hfl (doorRhoOfDelta_nonneg δ) (doorRhoOfDelta_le_one δ)

/-- **⟦THE COMPOSES' REGISTER SELECTS NOTHING⟧** (`s15Sel_doorRho_empty`) — at the register the
`S15Sel` composes carry, `ρ = doorRhoOfDelta (s12DeltaSock δ₀ Kc)`, every constant tuple and every
regime under the floor: no `M` is selected. -/
theorem s15Sel_doorRho_empty (Cg δ₀ Ct Kc : ℝ) (x₀ : ℕ) {R : ChowlaRegime}
    (hfl : loglogFloor50 ≤ R.Hlo) (M : ℕ) :
    ¬ S15Sel Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ R M :=
  s15Sel_empty_of_floor hfl (doorRhoOfDelta_nonneg _) (doorRhoOfDelta_le_one _)

/-- `s15Sel_doorRho_empty` at the lever, for every `K`. -/
theorem s15Sel_gk_doorRho_empty (K : ℕ) (Cg δ₀ Ct Kc : ℝ) (x₀ : ℕ) {R : ChowlaRegime}
    (hfl : loglogFloor50 ≤ R.Hlo) (M : ℕ) :
    ¬ S15Sel_gk K Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ R M :=
  s15Sel_gk_empty_of_floor hfl (doorRhoOfDelta_nonneg _) (doorRhoOfDelta_le_one _)

/-! ## §3 — THE WITNESS, AT A REGIME THE BUILDER RETURNS -/

/-- **⟦THE WITNESS⟧** (`widthRegisters_empty_witness`) — at a regime under the floor, built by
`chowlaRegime_exists_param`, all four consumer registers and both graded supplies are empty, at
every constant tuple. -/
theorem widthRegisters_empty_witness :
    ∃ R : ChowlaRegime, loglogFloor50 ≤ R.Hlo ∧
      (∀ (δ : ℝ) (M x₀ : ℕ) (C' : ℝ) (C₁ : ℕ → ℝ),
        ¬ S13BandGate R M x₀ C' (doorRhoOfDelta δ) C₁) ∧
      (∀ (K : ℕ) (δ : ℝ) (M x₀ : ℕ) (C' : ℝ) (C₁ : ℕ → ℝ),
        ¬ S13BandGate_gk K R M x₀ C' (doorRhoOfDelta δ) C₁) ∧
      (∀ (Cg δ₀ Ct Kc : ℝ) (x₀ M : ℕ),
        ¬ S15Sel Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ R M) ∧
      (∀ (K : ℕ) (Cg δ₀ Ct Kc : ℝ) (x₀ M : ℕ),
        ¬ S15Sel_gk K Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ R M) ∧
      (∀ (Cg δ₀ Ct Kc : ℝ) (x₀ Mfl : ℕ),
        ¬ S15SupplyGraded Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ Mfl R) ∧
      (∀ (K : ℕ) (Cg δ₀ Ct Kc : ℝ) (x₀ Mfl : ℕ),
        ¬ S15SupplyGraded_gk K Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ Mfl R) := by
  obtain ⟨R, hfl⟩ := chowlaRegime_exists_floor50
  exact ⟨R, hfl,
    fun δ M x₀ C' C₁ => s13BandGate_doorRho_empty δ hfl M x₀ C' C₁,
    fun K δ M x₀ C' C₁ => s13BandGate_gk_doorRho_empty K δ hfl M x₀ C' C₁,
    fun Cg δ₀ Ct Kc x₀ M => s15Sel_doorRho_empty Cg δ₀ Ct Kc x₀ hfl M,
    fun K Cg δ₀ Ct Kc x₀ M => s15Sel_gk_doorRho_empty K Cg δ₀ Ct Kc x₀ hfl M,
    fun _ _ _ _ _ _ =>
      s15SupplyGraded_empty_of_floor hfl (doorRhoOfDelta_nonneg _) (doorRhoOfDelta_le_one _),
    fun _ _ _ _ _ _ _ =>
      s15SupplyGraded_gk_empty_of_floor hfl (doorRhoOfDelta_nonneg _) (doorRhoOfDelta_le_one _)⟩

end Salt.MR

end

#audit_axioms Salt.MR.log_one_div_nonneg_of_le_one
#audit_axioms Salt.MR.doorRhoOfDelta_nonneg
#audit_axioms Salt.MR.chowlaRegime_exists_floor50
#audit_axioms Salt.MR.s13BandGate_empty_of_floor
#audit_axioms Salt.MR.s13BandGate_gk_empty_of_floor
#audit_axioms Salt.MR.s15Sel_empty_of_floor
#audit_axioms Salt.MR.s15Sel_gk_empty_of_floor
#audit_axioms Salt.MR.s15SupplyGraded_empty_of_floor
#audit_axioms Salt.MR.s15SupplyGraded_gk_empty_of_floor
#audit_axioms Salt.MR.s13BandGate_doorRho_empty
#audit_axioms Salt.MR.s13BandGate_gk_doorRho_empty
#audit_axioms Salt.MR.s15Sel_doorRho_empty
#audit_axioms Salt.MR.s15Sel_gk_doorRho_empty
#audit_axioms Salt.MR.widthRegisters_empty_witness
