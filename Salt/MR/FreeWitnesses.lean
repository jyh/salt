/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.A4FMidRange
import Salt.MR.Dist
import Salt.MR.DistWindow
import Salt.MR.MRTPropA3

/-!
# The coefficient-one `free` lines of `Salt/MR`, driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, or its size can make the antecedent false,
so the WITNESS ALONE satisfies the statement.

In the seven statements below the constant enters the inequality with coefficient one on the
slack side (`… + C`, `… - C`, or a free shift `M` beside a free `C`), so a witness read off the
two sides closes it with no hypothesis and no sign of any object. Each theorem `<name>_isFree`
has EXACTLY the landed statement's type (`type_of% @<name>`) and a proof that never names the
landed theorem nor any bound on either side (`pretDistSq`, `outWindowMass`, the prime sums).

| statement | the witness that satisfies it alone |
|---|---|
| `mrtA4ii_far_mid34_unconditional` | `C = max 0 (A − 2R)` in `½(A − C) ≤ R` |
| `mrtA4ii_far_mid_unconditional` | the same |
| `mrtA4ii_far_of_named_splitting` | the same |
| `pretDistSq_principal_eval` | `M = P/2 − log log ⌊x⌋`, `C = 0`: the left side is `|0|` |
| `dist_split_A4_N2_windowed` | `C = max 0 (a − b − R)` in `a − b − C ≤ R` |
| `lowerTail_le` | `C = max 0 (S − B)` in `S ≤ B + C` |
| `out_of_window_mass_le` | the same |

The helpers state no `∃`: a statement of the free shape would itself be a new baseline line.
-/

namespace Salt.MR

/-- `½(A − max 0 (A − 2R)) ≤ R`. -/
theorem half_sub_max_le_free (A R : ℝ) : 1 / 2 * (A - max 0 (A - 2 * R)) ≤ R := by
  have := le_max_right 0 (A - 2 * R)
  linarith

/-- `a − b − max 0 (a − b − R) ≤ R`. -/
theorem sub_sub_max_le_free (a b R : ℝ) : a - b - max 0 (a - b - R) ≤ R := by
  have := le_max_right 0 (a - b - R)
  linarith

/-- `a ≤ b + max 0 (a − b)`. -/
theorem le_add_max_free (a b : ℝ) : a ≤ b + max 0 (a - b) := by
  have := le_max_right 0 (a - b)
  linarith

/-- `|P − 2(L + (P/2 − L))| ≤ 2·0/D`: the shift `P/2 − L` empties the left side. -/
theorem abs_sub_two_mul_shift_free (P L D : ℝ) : |P - 2 * (L + (P / 2 - L))| ≤ 2 * 0 / D := by
  have h : P - 2 * (L + (P / 2 - L)) = 0 := by ring
  rw [h]
  simp

/-- `mrtA4ii_far_mid34_unconditional` (A4FMidRange.lean) is satisfied by its witness alone. -/
theorem mrtA4ii_far_mid34_unconditional_isFree : type_of% @mrtA4ii_far_mid34_unconditional := by
  intro f Pseq Qseq 𝒥 X t t₁ ε hf hε hX ht1 ht2 hP
  refine ⟨_, ?_, half_sub_max_le_free _ _⟩
  exact le_max_left _ _

/-- `mrtA4ii_far_mid_unconditional` (A4FMidRange.lean) is satisfied by its witness alone. -/
theorem mrtA4ii_far_mid_unconditional_isFree : type_of% @mrtA4ii_far_mid_unconditional := by
  intro f Pseq Qseq 𝒥 X t t₁ ε hf hε hX ht1 ht2 hP
  refine ⟨_, ?_, half_sub_max_le_free _ _⟩
  exact le_max_left _ _

/-- `mrtA4ii_far_of_named_splitting` (MRTPropA3.lean) is satisfied by its witness alone. -/
theorem mrtA4ii_far_of_named_splitting_isFree : type_of% @mrtA4ii_far_of_named_splitting := by
  intro hsplit f Pseq Qseq 𝒥 X t t₁ ε hf hε hX ht1 ht2 hP
  refine ⟨_, ?_, half_sub_max_le_free _ _⟩
  exact le_max_left _ _

/-- `pretDistSq_principal_eval` (Dist.lean) is satisfied by its witnesses alone. -/
theorem pretDistSq_principal_eval_isFree : type_of% @pretDistSq_principal_eval := by
  intro f x hx hf
  exact ⟨_, 0, le_rfl, abs_sub_two_mul_shift_free _ _ _⟩

/-- `dist_split_A4_N2_windowed` (DistWindow.lean) is satisfied by its witness alone. -/
theorem dist_split_A4_N2_windowed_isFree : type_of% @dist_split_A4_N2_windowed := by
  intro f hf t₀ y t X A hX hA hy hyA hfl Cupper hC hsum hP
  refine ⟨_, ?_, sub_sub_max_le_free _ _ _⟩
  exact le_max_left _ _

/-- `lowerTail_le` (DistWindow.lean) is satisfied by its witness alone. -/
theorem lowerTail_le_isFree : type_of% @lowerTail_le := by
  intro X y A hX hA hy hyA hfl
  refine ⟨_, ?_, le_add_max_free _ _⟩
  exact le_max_left _ _

/-- `out_of_window_mass_le` (DistWindow.lean) is satisfied by its witness alone. -/
theorem out_of_window_mass_le_isFree : type_of% @out_of_window_mass_le := by
  intro X y A hX hA hy hyA hfl Cupper hC hsum
  refine ⟨_, ?_, le_add_max_free _ _⟩
  exact le_max_left _ _

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.mrtA4ii_far_mid34_unconditional_isFree
  Salt.MR.mrtA4ii_far_mid_unconditional_isFree Salt.MR.mrtA4ii_far_of_named_splitting_isFree
  Salt.MR.pretDistSq_principal_eval_isFree Salt.MR.dist_split_A4_N2_windowed_isFree
  Salt.MR.lowerTail_le_isFree Salt.MR.out_of_window_mass_le_isFree
