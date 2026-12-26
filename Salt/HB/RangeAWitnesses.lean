/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.HB.Lemma7EF

/-!
# `psiDefect_norm_le_rangeA` is satisfied by a constant of its own (O114)

`psiDefect_norm_le_rangeA` (`Lemma7EF.lean`) states `∃ b c k : ℝ, 0 < b ∧ 0 < c ∧ 0 ≤ k ∧ (… →
0 ≤ log (1/(1 - β₀)) - log (1/c) - k · log (log (q (T₀ + 3)) + 2) → …)`. It exports only the signs
of `b`, `c` and `k`. The witness `c = (1 - β₀)/2`, `k = 0` makes that last antecedent read
`0 ≤ -log 2`, which is false, so the statement holds whatever its conclusion says.

Its proof takes `(b, c, k)` from `dh_repulsion_tall`; the statement does not export them, so a
caller cannot discharge the antecedent for the `c` it is handed. `psiDefect_norm_le_rangeA_isFree`
below has exactly the landed statement's type (`type_of% @psiDefect_norm_le_rangeA`), and its
proof never names the landed theorem, `dh_repulsion_tall`, or an L-function fact.

Its producer has the same shape. `exists_repulsion_ceiling_of_ne` (same file; the lemma the landed
proof calls) states `∃ b c k : ℝ, 0 < b ∧ 0 < c ∧ 0 ≤ k ∧ ∀ T, … →
0 ≤ log (1/(1 - β₀)) - log (1/c) - k · log (log (q (T + 2)) + 2) → …`, and the same witness makes
that antecedent false at every `T` (`exists_repulsion_ceiling_of_ne_isFree`). The rider gate reads
this shape, an antecedent under a `∀` inside the `∃`, as `later`; its list names both witnesses.

What this does not say: the landed proofs are not wrong. No theorem consumes
`psiDefect_norm_le_rangeA` (`Salt/HB/All.lean` names it in its roll-call only), and it is the only
consumer of `exists_repulsion_ceiling_of_ne`.
-/

namespace Salt.HB

/-- At `c = (1 - β₀)/2` and `k = 0` the last antecedent of `psiDefect_norm_le_rangeA` is false:
the difference of the two logarithms is `-log 2`. -/
theorem rangeA_log_antecedent_false {β₀ L : ℝ} (hβ₀1 : β₀ < 1) :
    ¬ 0 ≤ Real.log (1 / (1 - β₀)) - Real.log (1 / ((1 - β₀) / 2)) - 0 * L := by
  have hpos : 0 < 1 - β₀ := by linarith
  have e1 : Real.log (1 / (1 - β₀)) = -Real.log (1 - β₀) := by rw [one_div, Real.log_inv]
  have e2 : Real.log (1 / ((1 - β₀) / 2)) = Real.log 2 - Real.log (1 - β₀) := by
    rw [one_div_div, Real.log_div (by norm_num) hpos.ne']
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [e1, e2, zero_mul, sub_zero]
  linarith

/-- `psiDefect_norm_le_rangeA` is satisfied by `b = 1`, `c = (1 - β₀)/2`, `k = 0`. -/
theorem psiDefect_norm_le_rangeA_isFree : type_of% @psiDefect_norm_le_rangeA := by
  intro q _ χ _ _ _ β₀ _ _ _ _ T₀ _ _ _ _ _ _ _ hβ₀1 _ _
  exact ⟨1, (1 - β₀) / 2, 0, one_pos, by linarith, le_refl 0,
    fun _ _ _ h4 => absurd h4 (rangeA_log_antecedent_false hβ₀1)⟩

/-- `exists_repulsion_ceiling_of_ne` is satisfied by the same `b = 1`, `c = (1 - β₀)/2`, `k = 0`:
its last antecedent is the one `rangeA_log_antecedent_false` refutes, at every height `T`. -/
theorem exists_repulsion_ceiling_of_ne_isFree : type_of% @exists_repulsion_ceiling_of_ne := by
  intro q _ χ _ _ _ _ β₀ _ _ hβ₀1
  exact ⟨1, (1 - β₀) / 2, 0, one_pos, by linarith, le_refl 0,
    fun _ _ _ _ h4 => absurd h4 (rangeA_log_antecedent_false hβ₀1)⟩

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.HB.rangeA_log_antecedent_false
  Salt.HB.psiDefect_norm_le_rangeA_isFree
  Salt.HB.exists_repulsion_ceiling_of_ne_isFree

end Salt.HB
