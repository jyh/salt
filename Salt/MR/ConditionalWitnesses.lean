/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.S15Compose
import Salt.Entropy.Chowla.HloExport

/-!
# The conditional terminals choose the constant of their own antecedent (O114)

`logChowla2_conditional` and `logChowla2_conditional_gk` (S15Compose.lean) end, at each regime and
each `M` that meets their selection, in `∃ C' : ℝ, 0 < C' ∧ (8·C' ≤ X_M → … → ¬ logChowla2Fails …)`
with `X_M = (log 2 · doorRowFloor M)^(s13Aexp − 1/2 + 1/1000)`. The `C'` is the statement's own
and only its sign is exported, so `C' = max 1 X_M` makes the antecedent false (`8·C' ≤ X_M ≤ C'`
would give `C' ≤ 0`), and the statements hold whatever their conclusion says.

Each `<name>_isFree` below has EXACTLY the landed statement's type (`type_of% @<name>`) and a proof
that never names a landed terminal. Its regime, with `H₋` equal to the caller's floor and the
caller's outer-scale request met, comes from the builder
`chowlaRegime_exists_param_head_tower45'_hloCap` at `ε = 1/2` (`conditional_regime_free`); its
other constants are numerals. No Liouville sum and no L-function is read.

What this does not say: no proof of a landed terminal is wrong; the proofs build their `C'`.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-- **The regime of the two witnesses.** For every floor `U` with `4·10⁶ ≤ U` and every request
`g`, a regime at `ε = 1/2` with `H₋ = U`, the request met, and the `9/2` tower conjunct. -/
theorem conditional_regime_free (U : ℕ) (hU : 4000000 ≤ U) (g : ℕ → ℕ → ℕ) :
    ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧ R.Hlo = U ∧ g R.Hhi R.ω ≤ R.x ∧
      (50 ≤ Real.log (Real.log (R.Hlo : ℝ)) →
        Real.log (Real.log (R.Hhi : ℝ))
          ≤ Real.log (Real.log (R.Hlo : ℝ)) ^ ((9 : ℝ) / 2)) := by
  obtain ⟨R, hReps, -, hgx, htow, hcap⟩ :=
    chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num) (by norm_num) U g
  have hc : ⌈(1 / (1 / 2 : ℚ) : ℚ)⌉₊ = 2 := by norm_num
  have h64 : 4 * 2 ^ 4 ≤ U := by omega
  refine ⟨R, hReps, ?_, hgx, htow⟩
  rw [hcap, hc, max_eq_left h64, max_eq_right hU]

/-- The antecedent `8·C' ≤ X` is false at `C' = max 1 X`. -/
theorem not_eight_max_one_le (X : ℝ) : ¬ 8 * max 1 X ≤ X := by
  intro h
  have h1 := le_max_left (1 : ℝ) X
  have h2 := le_max_right (1 : ℝ) X
  linarith

/-- `logChowla2_conditional` (S15Compose.lean) is satisfied by `C' = max 1 X_M`. -/
theorem logChowla2_conditional_isFree : type_of% @logChowla2_conditional := by
  refine ⟨1 / 2, 1, 1, 1, 1, 0, 4000000, by norm_num, le_rfl, one_pos, one_pos, one_pos,
    fun U g hU => ?_⟩
  obtain ⟨R, h1, h2, h3, h4⟩ := conditional_regime_free U (le_trans (le_max_left _ _) hU) g
  exact ⟨R, h1, h2, h3, h4, fun M _ =>
    ⟨max 1 ((Real.log 2 * ((doorRowFloor M : ℕ) : ℝ)) ^ (s13Aexp + (-(1 : ℝ) / 2 + 1 / 1000))),
      lt_of_lt_of_le one_pos (le_max_left _ _),
      fun h _ => absurd h (not_eight_max_one_le _)⟩⟩

/-- `logChowla2_conditional_gk` (S15Compose.lean) is satisfied by `C' = max 1 X_M`, at every
`K ≤ 1.7·10⁸`. -/
theorem logChowla2_conditional_gk_isFree : type_of% @logChowla2_conditional_gk := by
  intro K _
  refine ⟨1 / 2, 1, 1, 1, 1, 0, 4000000, by norm_num, le_rfl, one_pos, one_pos, one_pos,
    fun U g hU => ?_⟩
  obtain ⟨R, h1, h2, h3, h4⟩ := conditional_regime_free U (le_trans (le_max_left _ _) hU) g
  exact ⟨R, h1, h2, h3, h4, fun M _ =>
    ⟨max 1 ((Real.log 2 * ((doorRowFloor M : ℕ) : ℝ)) ^ (s13Aexp + (-(1 : ℝ) / 2 + 1 / 1000))),
      lt_of_lt_of_le one_pos (le_max_left _ _),
      fun h _ => absurd h (not_eight_max_one_le _)⟩⟩

/-! ## The witness with a hypothesis, used at a point (the vacuity gate's Tier B) -/

/-- `logChowla2_conditional_gk_isFree` USED at `K = 0`. -/
theorem logChowla2_conditional_gk_isFree_at :
    type_of% (logChowla2_conditional_gk_isFree 0 (by norm_num)) :=
  logChowla2_conditional_gk_isFree 0 (by norm_num)

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.conditional_regime_free
  Salt.MR.not_eight_max_one_le
  Salt.MR.logChowla2_conditional_isFree
  Salt.MR.logChowla2_conditional_gk_isFree
  Salt.MR.logChowla2_conditional_gk_isFree_at
