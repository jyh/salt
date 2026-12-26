/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Entropy.Chowla.SpineFinal

/-!
# `log_chowla_two_conditional_hoisted` is satisfied by a floor of its own (O114)

`log_chowla_two_conditional_hoisted` (`SpineFinal.lean`) states, for each regime `R`,
`∃ (K : ℝ) (H₀ : ℕ), 0 < K ∧ ∀ H, R.Hlo ≤ H → H ≤ R.Hhi → H₀ ≤ H → …`. The floor `H₀` is chosen
after `R` and nothing about it is exported, so `H₀ = R.Hhi + 1` leaves no `H` with
`H₀ ≤ H ≤ R.Hhi`, and the statement holds whatever it concludes.

This is the witness of `log_chowla_two_conditional` (`Salt/MR/RiderWitnessesSteps.lean`), which
has the same two antecedents. The hoisted form had none: the rider gate lists the unhoisted form
by its constant `cE`, which here is bound before `R`, and this one by its floor (`later`).

`log_chowla_two_conditional_hoisted_isFree` has exactly the landed statement's type, and its
proof names no landed theorem.

What this does not say: the landed proof is not wrong, and no theorem consumes the landed one
(`Salt/Entropy/All.lean` names it in its roll-call only).
-/

namespace Salt.Entropy.Chowla

/-- `log_chowla_two_conditional_hoisted` is satisfied by `c₁ = C = cE = 1` and, at each regime,
`K = 1` and the floor `H₀ = R.Hhi + 1`. -/
theorem log_chowla_two_conditional_hoisted_isFree :
    type_of% @log_chowla_two_conditional_hoisted := by
  refine ⟨1, 1, 1, one_pos, one_pos, one_pos, ?_⟩
  intro R δ _
  refine ⟨1, R.Hhi + 1, one_pos, ?_⟩
  intro H _ _ h2 h3
  exact absurd (le_trans h3 h2) (Nat.not_succ_le_self _)

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Entropy.Chowla.log_chowla_two_conditional_hoisted_isFree

end Salt.Entropy.Chowla
