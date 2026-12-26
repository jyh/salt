/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Chen.AssembleA3b
import Salt.Chen.ChenRows2

/-!
# Five `…_at_op` statements are satisfied by a threshold of their own (O114)

`box_price_at_op` (`AssembleA3.lean`), `low_price_at_op` and `sym_price_at_op`
(`AssembleA3b.lean`) take their operating data as arguments and then state
`∃ … x₁ : ℝ, … ∧ ∀ x ε₀, x₁ ≤ x → …`. The threshold `x₁` is chosen after the arguments and
nothing about it is exported, and a later antecedent bounds `x` from above by an argument:

* `low_price_at_op`, `sym_price_at_op`: `x ≤ X`. At `x₁ = X + 1` no `x` passes both.
* `box_price_at_op`: `x ^ (11/24) / 8 ≤ D`. At `x₁ = (8 D) ^ (24/11) + 1` no `x` passes both.
* `low_rows_at_op`, `sym_rows_at_op` (`ChenRows2.lean`), whose arguments are `z` and `y`:
  `x ^ (1/3) / 8 ≤ y`. At `x₁ = ⌈(8 y) ^ 3⌉₊ + 1` no `x` passes both.

So each statement holds whatever it concludes. Each `<name>_isFree` below has exactly the landed
statement's type (`type_of% @<name>`), and its proof names no landed theorem and no sieve fact.

The corpus saw the cause before this file, for the three price statements: `FinA3.lean` §3 says
that they fix their arguments before the `∃`, so the witnesses may depend on them. It restates
`box_price_at_op` with the constants bound first (`box_price_indep`), and `FinA3b.lean` does the
same for the other two (`low_price_indep`, `sym_price_indep`). Those forms do not have this
shape, since their `X` and `D` are bound after `x₁`. §3 does not speak of the two rows
statements. This file adds the kernel's word that the five, as stated, say nothing.

What this does not say: no landed proof is wrong. The landed proofs build a threshold that does
not depend on the arguments; the statements do not export that. No theorem consumes any of the
five (`Salt/Chen/All.lean` names them in its roll-call only).
The rider gate reads this shape as `later`: the threshold's antecedent names a variable bound after
it, and a second antecedent bounds that variable from the other side (`check_free_riders.py`).
-/

namespace Salt.Chen

/-- No natural number lies in `[X + 1, X]`. -/
theorem no_nat_between_succ_free {X x : ℕ} (h1 : (X : ℝ) + 1 ≤ (x : ℝ)) (h2 : x ≤ X) : False := by
  have h : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
  linarith

/-- From `(8 D) ^ (24/11) + 1` on, the floor `x ^ (11/24) / 8 ≤ D` fails. -/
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

/-- Above `(8 B) ^ (1/p)` the floor `x ^ p / 8 ≤ B` fails, for `B ≥ 0` and `p > 0`. -/
theorem rpow_floor_false_free {B x p : ℝ} (hB : 0 ≤ B) (hp : 0 < p)
    (h1 : (8 * B) ^ (1 / p) < x) (h2 : x ^ p / 8 ≤ B) : False := by
  have hb : (0 : ℝ) ≤ 8 * B := by positivity
  have h3 : ((8 * B) ^ (1 / p)) ^ p < x ^ p := Real.rpow_lt_rpow (Real.rpow_nonneg hb _) h1 hp
  have e : 1 / p * p = 1 := one_div_mul_cancel hp.ne'
  rw [← Real.rpow_mul hb, e, Real.rpow_one] at h3
  linarith

/-- A natural number past `⌈r⌉₊ + 1` is above `r`. -/
theorem lt_of_ceil_succ_le_free {r : ℝ} {x : ℕ} (h : ⌈r⌉₊ + 1 ≤ x) : r < (x : ℝ) := by
  have h0 := Nat.le_ceil r
  have h1 : ((⌈r⌉₊ + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
  push_cast at h1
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

/-- `low_rows_at_op` is satisfied by `Kc = 1`, `N₀ = 0` and `x₁ = ⌈(8 y) ^ 3⌉₊ + 1`. -/
theorem low_rows_at_op_isFree : type_of% @low_rows_at_op := by
  intro z y Ps Q a _ _ _ _ _
  refine ⟨1, 0, ⌈(8 * (y : ℝ)) ^ (1 / ((1 : ℝ) / 3))⌉₊ + 1, one_pos, ?_⟩
  intro x _ _ _ _ _ _ _ _ h1 _ _ h4
  exact (rpow_floor_false_free (Nat.cast_nonneg y) (by norm_num)
    (lt_of_ceil_succ_le_free h1) h4).elim

/-- `sym_rows_at_op` is satisfied by `Kc = 1`, `N₀ = 0` and `x₁ = ⌈(8 y) ^ 3⌉₊ + 1`. -/
theorem sym_rows_at_op_isFree : type_of% @sym_rows_at_op := by
  intro z y Ps Q a _ _ _ _ _
  refine ⟨1, 0, ⌈(8 * (y : ℝ)) ^ (1 / ((1 : ℝ) / 3))⌉₊ + 1, one_pos, ?_⟩
  intro x _ _ _ _ _ _ _ _ h1 _ _ h4
  exact (rpow_floor_false_free (Nat.cast_nonneg y) (by norm_num)
    (lt_of_ceil_succ_le_free h1) h4).elim

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Chen.no_nat_between_succ_free
  Salt.Chen.pow_floor_false_free
  Salt.Chen.box_price_at_op_isFree
  Salt.Chen.low_price_at_op_isFree
  Salt.Chen.sym_price_at_op_isFree
  Salt.Chen.rpow_floor_false_free
  Salt.Chen.lt_of_ceil_succ_le_free
  Salt.Chen.low_rows_at_op_isFree
  Salt.Chen.sym_rows_at_op_isFree

end Salt.Chen
