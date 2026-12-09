/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.HExit
import Salt.MR.HalaszIdentity
import Salt.MR.RampSliver
import Salt.MR.ShortIntervalPsi

/-!
# The `free` class of the ramp-sliver and `prop21` lines of `Salt/MR`, driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, or its size can make the antecedent false,
so the WITNESS ALONE satisfies the statement.

In the four statements below the constant multiplies `(X / log X) · log y` or
`((X + h) / log (X + h)) · log y`, which the statement's own hypotheses (`e ≤ X` or `1 ≤ X`,
`0 < h` or `h = X/√(log X)`, `10 ≤ y`) make positive, so the witness read off the two sides
closes each. Each theorem `<name>_isFree` has EXACTLY the landed statement's type
(`type_of% @<name>`) and a proof that never names the landed theorem nor any bound on its left
side (`rampSliverMass`, the `seamCoeff` series, `prop21RHS`).

| statement | the witness that satisfies it alone |
|---|---|
| `ramp_sliver_bound` | `C = max 0 (v / P)`, `P = (X / log X) · log y` |
| `rampSliverMass_bound_unconditional` | the same |
| `prop21_unconditional` | `C_E = max 0 ((v − E_ramp) / P)`, `P = ((X+h) / log (X+h)) · log y` |
| `prop21_unconditional_final` | `C_E = max 0 (v / P)` with that `P`, and `C_R = 0` |

The helpers state no `∃`: a statement of the free shape would itself be a new baseline line.
-/

namespace Salt.MR

/-- `v ≤ max 0 (v / (u w)) · u · w` when `u w > 0`. -/
theorem le_max_mul_ramp_free {v u w : ℝ} (hP : 0 < u * w) : v ≤ max 0 (v / (u * w)) * u * w := by
  have h1 : v / (u * w) ≤ max 0 (v / (u * w)) := le_max_right _ _
  have h2 : v ≤ max 0 (v / (u * w)) * (u * w) := (div_le_iff₀ hP).1 h1
  have h3 : max 0 (v / (u * w)) * u * w = max 0 (v / (u * w)) * (u * w) := by ring
  rw [h3]
  exact h2

/-- `v ≤ max 0 ((v − E) / (u w)) · u · w + E` when `u w > 0`. -/
theorem le_max_mul_add_ramp_free {v u w E : ℝ} (hP : 0 < u * w) :
    v ≤ max 0 ((v - E) / (u * w)) * u * w + E := by
  have h1 : (v - E) / (u * w) ≤ max 0 ((v - E) / (u * w)) := le_max_right _ _
  have h2 : v - E ≤ max 0 ((v - E) / (u * w)) * (u * w) := (div_le_iff₀ hP).1 h1
  have h3 : max 0 ((v - E) / (u * w)) * u * w = max 0 ((v - E) / (u * w)) * (u * w) := by ring
  rw [h3]
  linarith

/-- `v ≤ max 0 (v / (u w)) · u · w + 0 · a · b` when `u w > 0`. -/
theorem le_max_mul_add_zero_ramp_free {v u w a b : ℝ} (hP : 0 < u * w) :
    v ≤ max 0 (v / (u * w)) * u * w + 0 * a * b := by
  have h := le_max_mul_ramp_free (v := v) hP
  simp only [zero_mul, add_zero]
  exact h

/-- `(Y / log Y) · log y > 0` for `1 < Y` and `10 ≤ y`. -/
theorem div_log_mul_log_pos_free {Y y : ℝ} (hY : 1 < Y) (hy : 10 ≤ y) :
    0 < Y / Real.log Y * Real.log y :=
  mul_pos (div_pos (by linarith) (Real.log_pos hY)) (Real.log_pos (by linarith))

/-- `1 < X` from `e ≤ X`. -/
theorem one_lt_of_exp_one_le_free {X : ℝ} (hX : Real.exp 1 ≤ X) : 1 < X := by
  have := Real.exp_one_gt_d9
  linarith

/-- `ramp_sliver_bound` (RampSliver.lean) is satisfied by its witness alone. -/
theorem ramp_sliver_bound_isFree : type_of% @ramp_sliver_bound := by
  intro g hg X h y hX hh hy hyX C_cheb hC hcheb
  exact ⟨_, le_max_mul_ramp_free (div_log_mul_log_pos_free (one_lt_of_exp_one_le_free hX) hy)⟩

/-- `rampSliverMass_bound_unconditional` (ShortIntervalPsi.lean) is satisfied by its witness
alone. -/
theorem rampSliverMass_bound_unconditional_isFree :
    type_of% @rampSliverMass_bound_unconditional := by
  intro g hg X h y hX hh hy hyX hl
  exact ⟨_, le_max_mul_ramp_free (div_log_mul_log_pos_free (one_lt_of_exp_one_le_free hX) hy)⟩

/-- `prop21_unconditional` (HalaszIdentity.lean) is satisfied by its witness alone. -/
theorem prop21_unconditional_isFree : type_of% @prop21_unconditional := by
  intro g hg t₀ X h c₀ y η E_ramp hX hh hc hη hcη hy hyX hE
  exact ⟨_, le_max_mul_add_ramp_free (div_log_mul_log_pos_free (by linarith) hy)⟩

/-- `prop21_unconditional_final` (HExit.lean) is satisfied by its witnesses alone. -/
theorem prop21_unconditional_final_isFree : type_of% @prop21_unconditional_final := by
  intro g hg t₀ X h c₀ y η hX hh hc hη hcη hy hyX hyl hl
  have hX1 := one_lt_of_exp_one_le_free hX
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  exact ⟨_, 0, le_max_mul_add_zero_ramp_free (div_log_mul_log_pos_free (by linarith) hy)⟩

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.ramp_sliver_bound_isFree Salt.MR.rampSliverMass_bound_unconditional_isFree
  Salt.MR.prop21_unconditional_isFree Salt.MR.prop21_unconditional_final_isFree
