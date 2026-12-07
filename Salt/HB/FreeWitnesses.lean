/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.HB.StarWindow

/-!
# The `free` class of `Salt/HB/StarWindow`, driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, or its size can make the antecedent false,
so the WITNESS ALONE satisfies the statement.

The four statements of `StarWindow.lean` share one right side,
`2 · (C · (2x+2)^ε · log (2x+2))² · (2x/z + √(2x+2))`, which is `C²` times a positive number
(`(2x+2)^ε > 0`, `log (2x+2) ≥ log 2 > 0`, `√(2x+2) ≥ 1`). So a large `C` puts it above any real
left side. Each theorem `<name>_isFree` below has EXACTLY the landed statement's type
(`type_of% @<name>`) and a proof that never names the landed theorem nor any bound on the
statement's left side (`S2`, `S3`, `starErrBound`, `tauLog`): the witness is
`max 1 (|v| / k + 1)`, with `v` the left side and `k` the positive factor.

| statement | the witness that satisfies it alone |
|---|---|
| `S2_sub_S3_honestWindow` | a large `C` |
| `S2_sub_S3_window` | a large `C` |
| `hstar_honestWindow` | a large `C` |
| `hstar_window` | a large `C` |

The helper states no `∃`: a statement of the free shape would itself be a new baseline line.
-/

namespace Salt.HB

/-- For `a, L, M > 0`, the witness `C = max 1 (|v| / (2(aL)²M) + 1)` puts `2(C·a·L)²·M` above `v`. -/
theorem le_two_sq_witness_free {v a L M : ℝ} (ha : 0 < a) (hL : 0 < L) (hM : 0 < M) :
    v ≤ 2 * (max 1 (|v| / (2 * (a * L) ^ 2 * M) + 1) * a * L) ^ 2 * M := by
  have hk : 0 < 2 * (a * L) ^ 2 * M := by positivity
  have h1 : 1 ≤ max 1 (|v| / (2 * (a * L) ^ 2 * M) + 1) := le_max_left _ _
  have h2 : |v| / (2 * (a * L) ^ 2 * M) + 1 ≤ max 1 (|v| / (2 * (a * L) ^ 2 * M) + 1) :=
    le_max_right _ _
  generalize max 1 (|v| / (2 * (a * L) ^ 2 * M) + 1) = C at h1 h2 ⊢
  generalize hk' : 2 * (a * L) ^ 2 * M = k at hk h2
  have heq : 2 * (C * a * L) ^ 2 * M = C ^ 2 * k := by rw [← hk']; ring
  rw [heq]
  have hCsq : C ≤ C ^ 2 := by nlinarith
  have hv : |v| ≤ C * k := (div_le_iff₀ hk).1 (by linarith)
  calc v ≤ |v| := le_abs_self v
    _ ≤ C * k := hv
    _ ≤ C ^ 2 * k := mul_le_mul_of_nonneg_right hCsq hk.le

/-- The three positive factors of the shared right side. -/
theorem starWindow_factors_pos_free (x z : ℕ) (ε : ℝ) :
    0 < ((2 : ℝ) * x + 2) ^ ε ∧ 0 < Real.log (2 * (x : ℝ) + 2)
      ∧ 0 < 2 * (x : ℝ) / z + ((Nat.sqrt (2 * x + 2) : ℕ) : ℝ) := by
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  refine ⟨Real.rpow_pos_of_pos (by linarith) ε, Real.log_pos (by linarith), ?_⟩
  have hs : (0 : ℝ) < ((Nat.sqrt (2 * x + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sqrt_pos.2 (by omega)
  have hd : 0 ≤ 2 * (x : ℝ) / z := by positivity
  linarith

/-- `S2_sub_S3_honestWindow` (StarWindow.lean) is satisfied by its witness alone. -/
theorem S2_sub_S3_honestWindow_isFree : type_of% @S2_sub_S3_honestWindow := by
  intro q χ hχ z x hz ε hε
  obtain ⟨ha, hL, hM⟩ := starWindow_factors_pos_free x z ε
  refine ⟨_, ?_, le_two_sq_witness_free ha hL hM⟩
  exact lt_of_lt_of_le one_pos (le_max_left _ _)

/-- `S2_sub_S3_window` (StarWindow.lean) is satisfied by its witness alone. -/
theorem S2_sub_S3_window_isFree : type_of% @S2_sub_S3_window := by
  intro q χ hχ z x hz A hA hcop ε hε
  obtain ⟨ha, hL, hM⟩ := starWindow_factors_pos_free x z ε
  refine ⟨_, ?_, le_two_sq_witness_free ha hL hM⟩
  exact lt_of_lt_of_le one_pos (le_max_left _ _)

/-- `hstar_honestWindow` (StarWindow.lean) is satisfied by its witness alone. -/
theorem hstar_honestWindow_isFree : type_of% @hstar_honestWindow := by
  intro q χ z x hz ε hε
  obtain ⟨ha, hL, hM⟩ := starWindow_factors_pos_free x z ε
  refine ⟨_, ?_, le_two_sq_witness_free ha hL hM⟩
  exact lt_of_lt_of_le one_pos (le_max_left _ _)

/-- `hstar_window` (StarWindow.lean) is satisfied by its witness alone. -/
theorem hstar_window_isFree : type_of% @hstar_window := by
  intro q χ z x hz A hA hcop ε hε
  obtain ⟨ha, hL, hM⟩ := starWindow_factors_pos_free x z ε
  refine ⟨_, ?_, le_two_sq_witness_free ha hL hM⟩
  exact lt_of_lt_of_le one_pos (le_max_left _ _)

end Salt.HB

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.HB.S2_sub_S3_honestWindow_isFree Salt.HB.S2_sub_S3_window_isFree
  Salt.HB.hstar_honestWindow_isFree Salt.HB.hstar_window_isFree
