/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Chen.AssembleA3b

/-!
# The three `…_price_at_op` statements are satisfied by a threshold of their own (O114)

`box_price_at_op` (`AssembleA3.lean`), `low_price_at_op` and `sym_price_at_op`
(`AssembleA3b.lean`) take their operating data as arguments and then state
`∃ … x₁ : ℝ, … ∧ ∀ x ε₀, x₁ ≤ x → …`. The threshold `x₁` is chosen after the arguments and
nothing about it is exported, and a later antecedent bounds `x` from above by an argument:

* `low_price_at_op`, `sym_price_at_op`: `x ≤ X`. At `x₁ = X + 1` no `x` passes both.
* `box_price_at_op`: `x ^ (11/24) / 8 ≤ D`. At `x₁ = (8 D) ^ (24/11) + 1` no `x` passes both.

So each statement holds whatever it concludes. Each `<name>_isFree` below has exactly the landed
statement's type (`type_of% @<name>`), and its proof names no landed theorem and no sieve fact.

The corpus saw the cause before this file: `FinA3.lean` §3 says the three statements fix their
arguments before the `∃`, so the witnesses may depend on them, and restates each with the
constants bound first (`box_price_indep`, `low_price_indep`, `sym_price_indep`). Those forms do
not have this shape, since their `X` and `D` are bound after `x₁`. This file adds the kernel's
word that the earlier three, as stated, say nothing.

What this does not say: no landed proof is wrong. The landed proofs build a threshold that does
not depend on the arguments; the statements do not export that. No theorem consumes the three
(`Salt/Chen/All.lean` names them in its roll-call only).
Neither text gate reads this shape: the threshold's antecedent names a variable bound after it,
which is the ordinary form, and the bound from the other side stands in a second antecedent.
-/

namespace Salt.Chen

/-- No natural number lies in `[X + 1, X]`. -/
theorem no_nat_between_succ_free {X x : ℕ} (h1 : (X : ℝ) + 1 ≤ (x : ℝ)) (h2 : x ≤ X) : False := by
  have h : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
  linarith

/-- Above `(8 D) ^ (24/11)` the floor `x ^ (11/24) / 8 ≤ D` fails. -/
theorem pow_floor_false_free {D x : ℕ}
    (h1 : (8 * (D : ℝ)) ^ ((24 : ℝ) / 11) + 1 ≤ (x : ℝ))
    (h2 : (x : ℝ) ^ ((11 : ℝ) / 24) / 8 ≤ (D : ℝ)) : False := by
  have hD : (0 : ℝ) ≤ 8 * (D : ℝ) := by positivity
  have hb : (0 : ℝ) ≤ (8 * (D : ℝ)) ^ ((24 : ℝ) / 11) := Real.rpow_nonneg hD _
  have hlt : (8 * (D : ℝ)) ^ ((24 : ℝ) / 11) < (x : ℝ) := by linarith
  have h3 : ((8 * (D : ℝ)) ^ ((24 : ℝ) / 11)) ^ ((11 : ℝ) / 24) < (x : ℝ) ^ ((11 : ℝ) / 24) :=
    Real.rpow_lt_rpow hb hlt (by norm_num)
  have e : (24 : ℝ) / 11 * (11 / 24) = 1 := by norm_num
  have h4 : ((8 * (D : ℝ)) ^ ((24 : ℝ) / 11)) ^ ((11 : ℝ) / 24) = 8 * (D : ℝ) := by
    rw [← Real.rpow_mul hD, e, Real.rpow_one]
  rw [h4] at h3
  linarith

/-- `box_price_at_op` is satisfied by `Kc = 1` and the threshold `x₁ = (8 D) ^ (24/11) + 1`. -/
theorem box_price_at_op_isFree : type_of% @box_price_at_op := by
  intro Ps _ _ _ _ K QR Dlev D _
  exact ⟨1, (8 * (D : ℝ)) ^ ((24 : ℝ) / 11) + 1, one_pos,
    fun x _ h1 h2 => (pow_floor_false_free h1 h2).elim⟩

/-- `low_price_at_op` is satisfied by `Kb = 1` and the threshold `x₁ = X + 1`. -/
theorem low_price_at_op_isFree : type_of% @low_price_at_op := by
  intro Ps _ _ _ _ X K QR Dlev D _ _
  exact ⟨1, (X : ℝ) + 1, one_pos, fun x _ h1 h2 => (no_nat_between_succ_free h1 h2).elim⟩

/-- `sym_price_at_op` is satisfied by `Kb = Km = 1` and the threshold `x₁ = X + 1`. -/
theorem sym_price_at_op_isFree : type_of% @sym_price_at_op := by
  intro Ps _ _ _ _ X K QR Dlev D _ _
  exact ⟨1, 1, (X : ℝ) + 1, one_pos, one_pos,
    fun x _ h1 h2 => (no_nat_between_succ_free h1 h2).elim⟩

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Chen.no_nat_between_succ_free
  Salt.Chen.pow_floor_false_free
  Salt.Chen.box_price_at_op_isFree
  Salt.Chen.low_price_at_op_isFree
  Salt.Chen.sym_price_at_op_isFree

end Salt.Chen
