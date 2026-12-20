/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Chen.MiddleK

/-!
# `middle_k_price` is satisfied by a constant of its own (O114)

`middle_k_price` (`MiddleK.lean`) takes `y` as an argument and then states
`∃ (Kc : ℝ) (N₀ x₁ : ℕ), 0 < Kc ∧ ∀ x …, … → N₀ ≤ y → …`. The threshold `N₀` is chosen after `y`,
so `N₀ = y + 1` makes the antecedent `N₀ ≤ y` false, and the statement holds whatever its
conclusion says. `middle_k_price_isFree` below has exactly the landed statement's type
(`type_of% @middle_k_price`), and its proof never names the landed theorem or any `apDisc` fact.

What this does not say: the landed proof is not wrong, and no theorem consumes the landed one
(`Salt/Chen/All.lean` names it in its roll-call only).
-/

namespace Salt.Chen

/-- `middle_k_price` is satisfied by `Kc = 1`, `N₀ = y + 1`, `x₁ = 0`. -/
theorem middle_k_price_isFree : type_of% @middle_k_price := by
  intro _ y _ _ _ _ _ _ _ _
  exact ⟨1, y + 1, 0, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN => absurd hN (by omega)⟩

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Chen.middle_k_price_isFree

end Salt.Chen
