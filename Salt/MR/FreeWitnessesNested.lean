/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DistWindow
import Salt.MR.HExit

/-!
# The nested `free` lines of `Salt/MR`, driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier (`last`) or the innermost `∃` under a `∀` (`nested`), and a reader gave each a class.
The class `free` says the unbounded constant stands on the slack side of the statement's one
inequality, so the WITNESS ALONE satisfies the statement.

The four `nested` statements below open with an outer threshold `∃ X₀` (and, in
`dist_split_A4_N2_final`, `e ≤ X₀`). The witness `X₀ = e` gives `X > 1` and, with
`h = X/√(log X) ≥ 0`, `X + h > 1`. The inner constant then closes as in the coefficient-one and
ramp families: it enters with coefficient one (`… − C ≤ R`), or it multiplies
`((X + h) / log (X + h)) · log y > 0` beside a second constant set to `0`. Each theorem
`<name>_isFree` has EXACTLY the landed statement's type (`type_of% @<name>`) and a proof that
never names the landed theorem nor any bound on either side.

| statement | the witnesses |
|---|---|
| `dist_split_A4_N2_final` | `X₀ = e`; `C = max 0 (a − b − R)` |
| `T1_head_supplied_joint` | `X₀ = e`; `C_E = max 0 ((v − A) / P)`, `C_R = 0` |
| `T1_head_wire` | the same |
| `prop21_unconditional_clean` | `X₀ = e`; `C_E = max 0 (v / P)`, `C_R = 0` |

The helpers state no `∃`: a statement of the free shape would itself be a new baseline line.
-/

namespace Salt.MR

/-- `a − b − max 0 (a − b − R) ≤ R`. -/
theorem sub_sub_max_le_nested_free (a b R : ℝ) : a - b - max 0 (a - b - R) ≤ R := by
  have := le_max_right 0 (a - b - R)
  linarith

/-- `v ≤ A + (max 0 ((v − A) / (u w)) · u · w + 0 · a · b)` when `u w > 0`. -/
theorem le_add_max_mul_add_zero_nested_free {v A u w a b : ℝ} (hP : 0 < u * w) :
    v ≤ A + (max 0 ((v - A) / (u * w)) * u * w + 0 * a * b) := by
  have h1 : (v - A) / (u * w) ≤ max 0 ((v - A) / (u * w)) := le_max_right _ _
  have h2 : v - A ≤ max 0 ((v - A) / (u * w)) * (u * w) := (div_le_iff₀ hP).1 h1
  have h3 : max 0 ((v - A) / (u * w)) * u * w + 0 * a * b
      = max 0 ((v - A) / (u * w)) * (u * w) := by ring
  rw [h3]
  linarith

/-- `v ≤ max 0 (v / (u w)) · u · w + 0 · a · b` when `u w > 0`. -/
theorem le_max_mul_add_zero_nested_free {v u w a b : ℝ} (hP : 0 < u * w) :
    v ≤ max 0 (v / (u * w)) * u * w + 0 * a * b := by
  have h1 : v / (u * w) ≤ max 0 (v / (u * w)) := le_max_right _ _
  have h2 : v ≤ max 0 (v / (u * w)) * (u * w) := (div_le_iff₀ hP).1 h1
  have h3 : max 0 (v / (u * w)) * u * w + 0 * a * b = max 0 (v / (u * w)) * (u * w) := by ring
  rw [h3]
  exact h2

/-- `((X + h) / log (X + h)) · log y > 0` when `e ≤ X`, `h = X/√(log X)` and `10 ≤ y`. -/
theorem seam_factor_pos_nested_free {X h y : ℝ} (hX : Real.exp 1 ≤ X)
    (hh : h = X / Real.sqrt (Real.log X)) (hy : 10 ≤ y) :
    0 < (X + h) / Real.log (X + h) * Real.log y := by
  have he := Real.exp_one_gt_d9
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hXh : 1 < X + h := by linarith
  exact mul_pos (div_pos (by linarith) (Real.log_pos hXh)) (Real.log_pos (by linarith))

/-- `dist_split_A4_N2_final` (DistWindow.lean) is satisfied by its witnesses alone. -/
theorem dist_split_A4_N2_final_isFree : type_of% @dist_split_A4_N2_final := by
  intro f hf t₀ y t A hA
  refine ⟨Real.exp 1, le_rfl, ?_⟩
  intro X hX hy hyA hP
  refine ⟨_, ?_, sub_sub_max_le_nested_free _ _ _⟩
  exact le_max_left _ _

/-- `T1_head_supplied_joint` (HExit.lean) is satisfied by its witnesses alone. -/
theorem T1_head_supplied_joint_isFree : type_of% @T1_head_supplied_joint := by
  intro g hg t₀ T
  refine ⟨Real.exp 1, ?_⟩
  intro X h c₀ y η C₁ Agrade hX hh hc hη hcη hy hyX hyl hM hP hA
  exact ⟨_, 0, le_add_max_mul_add_zero_nested_free (seam_factor_pos_nested_free hX hh hy)⟩

/-- `T1_head_wire` (HExit.lean) is satisfied by its witnesses alone. -/
theorem T1_head_wire_isFree : type_of% @T1_head_wire := by
  intro g hg t₀ T
  refine ⟨Real.exp 1, ?_⟩
  intro X h c₀ y η C₁ hX hh hc hη hcη hy hyX hyl hP
  exact ⟨_, 0, le_add_max_mul_add_zero_nested_free (seam_factor_pos_nested_free hX hh hy)⟩

/-- `prop21_unconditional_clean` (HExit.lean) is satisfied by its witnesses alone. -/
theorem prop21_unconditional_clean_isFree : type_of% @prop21_unconditional_clean := by
  intro g hg t₀
  refine ⟨Real.exp 1, ?_⟩
  intro X h c₀ y η hX hh hc hη hcη hy hyX hyl
  exact ⟨_, 0, le_max_mul_add_zero_nested_free (seam_factor_pos_nested_free hX hh hy)⟩

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.dist_split_A4_N2_final_isFree Salt.MR.T1_head_supplied_joint_isFree
  Salt.MR.T1_head_wire_isFree Salt.MR.prop21_unconditional_clean_isFree
