/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Maynard.CollisionQuantW
import Salt.Maynard.Endgame
import Salt.Maynard.Lemma53
import Salt.Maynard.S1Bound

/-!
# The `free` class of the Maynard `S1` and Lemma 5.3 lines, driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, or its size can make the antecedent false,
so the WITNESS ALONE satisfies the statement.

In the eight statements below the constant `C` multiplies a factor that the statement's own
hypothesis `2 ≤ R` makes positive (`R² (1 + log R)^(4k+2)`, `log R`, `log R / D₀ k` with
`12 k² ≤ D₀ k` and `1 ≤ k`), so the witness `C = max 0 ((v − a) / P)` (or `max 1 (v / P)`) read
off the two sides closes each. Each theorem `<name>_isFree` has EXACTLY the landed statement's
type (`type_of% @<name>`) and a proof that never names the landed theorem nor any bound on its
left side (`S1`, `lam`, `yM`, the `totient` sums).

| statement | the factor `C` multiplies |
|---|---|
| `S1_upper_of`, `S1_upper_A1`, `S1_upper_tensor` | `R² (1 + log R)^(4k+2)` |
| `S1_upper`, `S1_upperW` | the same |
| `S1_trivial_error_le'` | the same |
| `abs_mainSum_le` | `log R` (and `1 ≤ C`) |
| `lemma53` | `log R / D₀ k` |

The helpers state no `∃`: a statement of the free shape would itself be a new baseline line.
-/

namespace Salt.Maynard

/-- `R² (1 + log R)^(4k+2) > 0` for `R ≥ 2`. -/
theorem R_sq_log_pow_pos_free {R : ℕ} (hR : 2 ≤ R) (k : ℕ) :
    0 < (R : ℝ) ^ 2 * (1 + Real.log R) ^ (4 * k + 2) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hl : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1
  positivity

/-- `log R > 0` for `R ≥ 2`. -/
theorem log_R_pos_free {R : ℕ} (hR : 2 ≤ R) : 0 < Real.log (R : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < R))

/-- `v ≤ a + max 0 ((v − a) / (u w)) · u · w` when `u w > 0`. -/
theorem le_add_max_mul_free {v a u w : ℝ} (hP : 0 < u * w) :
    v ≤ a + max 0 ((v - a) / (u * w)) * u * w := by
  have h1 : (v - a) / (u * w) ≤ max 0 ((v - a) / (u * w)) := le_max_right _ _
  have h2 : v - a ≤ max 0 ((v - a) / (u * w)) * (u * w) := (div_le_iff₀ hP).1 h1
  have h3 : max 0 ((v - a) / (u * w)) * u * w = max 0 ((v - a) / (u * w)) * (u * w) := by ring
  rw [h3]
  linarith

/-- `v ≤ max 0 (v / (u w)) · u · w` when `u w > 0`. -/
theorem le_max_mul_free {v u w : ℝ} (hP : 0 < u * w) : v ≤ max 0 (v / (u * w)) * u * w := by
  have h1 : v / (u * w) ≤ max 0 (v / (u * w)) := le_max_right _ _
  have h2 : v ≤ max 0 (v / (u * w)) * (u * w) := (div_le_iff₀ hP).1 h1
  have h3 : max 0 (v / (u * w)) * u * w = max 0 (v / (u * w)) * (u * w) := by ring
  rw [h3]
  exact h2

/-- `v ≤ max 1 (v / P) · P` when `P > 0`. -/
theorem le_max_one_mul_free {v P : ℝ} (hP : 0 < P) : v ≤ max 1 (v / P) * P :=
  (div_le_iff₀ hP).1 (le_max_right _ _)

/-- `v ≤ max 0 (v w / u) · u / w` when `u, w > 0`. -/
theorem le_max_mul_div_free {v u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    v ≤ max 0 (v * w / u) * u / w := by
  have h1 : v * w / u ≤ max 0 (v * w / u) := le_max_right _ _
  have h2 : v * w ≤ max 0 (v * w / u) * u := (div_le_iff₀ hu).1 h1
  rw [le_div_iff₀ hw]
  linarith

/-- `S1_upper_of` (CollisionQuantW.lean) is satisfied by its witness alone. -/
theorem S1_upper_of_isFree : type_of% @S1_upper_of := by
  intro inst k K₀ N R W' ν₀ D y hy0 hy1 hInner hW' hDlt hlt hk hDk hK₀ hR hsol
  refine ⟨_, ?_, le_add_max_mul_free (R_sq_log_pow_pos_free hR k)⟩
  exact le_max_left _ _

/-- `S1_upper_A1` (Endgame.lean) is satisfied by its witness alone. -/
theorem S1_upper_A1_isFree : type_of% @S1_upper_A1 := by
  intro inst k K₀ N R ν₀ T hk hD hK₀ hR
  refine ⟨_, ?_, le_add_max_mul_free (R_sq_log_pow_pos_free hR k)⟩
  exact le_max_left _ _

/-- `S1_upper_tensor` (Endgame.lean) is satisfied by its witness alone. -/
theorem S1_upper_tensor_isFree : type_of% @S1_upper_tensor := by
  intro inst k K₀ N R ν₀ T hk hD hK₀ hR
  refine ⟨_, ?_, le_add_max_mul_free (R_sq_log_pow_pos_free hR k)⟩
  exact le_max_left _ _

/-- `S1_upper` (S1Bound.lean) is satisfied by its witness alone. -/
theorem S1_upper_isFree : type_of% @S1_upper := by
  intro inst k K₀ N R W' ν₀ y f₀ hf01 hfmono hy hW hk hD hK₀ hR hsol
  refine ⟨_, ?_, le_add_max_mul_free (R_sq_log_pow_pos_free hR k)⟩
  exact le_max_left _ _

/-- `S1_upperW` (S1Bound.lean) is satisfied by its witness alone. -/
theorem S1_upperW_isFree : type_of% @S1_upperW := by
  intro inst k K₀ N R W' ν₀ D y f₀ hf01 hfmono hy hW' hDlt hlt hk hDk hK₀ hR hsol
  refine ⟨_, ?_, le_add_max_mul_free (R_sq_log_pow_pos_free hR k)⟩
  exact le_max_left _ _

/-- `S1_trivial_error_le'` (S1Bound.lean) is satisfied by its witness alone. -/
theorem S1_trivial_error_le'_isFree : type_of% @S1_trivial_error_le' := by
  intro k R W' y hy1 hR hW0
  refine ⟨_, ?_, le_max_mul_free (R_sq_log_pow_pos_free hR k)⟩
  exact le_max_left _ _

/-- `abs_mainSum_le` (Lemma53.lean) is satisfied by its witness alone. -/
theorem abs_mainSum_le_isFree : type_of% @abs_mainSum_le := by
  intro inst k R m y hy1 hysupp r hR
  refine ⟨_, ?_, le_max_one_mul_free (log_R_pos_free hR)⟩
  exact le_max_left _ _

/-- `lemma53` (Lemma53.lean) is satisfied by its witness alone. -/
theorem lemma53_isFree : type_of% @lemma53 := by
  intro inst k R m y hy1 hysupp r hrm hR hrsupp hk hD
  have hD0 : (0 : ℝ) < (D₀ k : ℝ) := by
    have h12 : 0 < 12 * k ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hk 2)
    exact_mod_cast lt_of_lt_of_le h12 hD
  refine ⟨_, ?_, le_max_mul_div_free (log_R_pos_free hR) hD0⟩
  exact le_max_left _ _

end Salt.Maynard

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Maynard.S1_upper_of_isFree Salt.Maynard.S1_upper_A1_isFree
  Salt.Maynard.S1_upper_tensor_isFree Salt.Maynard.S1_upper_isFree Salt.Maynard.S1_upperW_isFree
  Salt.Maynard.S1_trivial_error_le'_isFree Salt.Maynard.abs_mainSum_le_isFree
  Salt.Maynard.lemma53_isFree
