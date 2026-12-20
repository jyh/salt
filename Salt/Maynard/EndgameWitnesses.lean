/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Maynard.Endgame

/-!
# `s2CompatFormM_ge_sixteenth` is satisfied by a constant of its own (O114)

`s2CompatFormM_ge_sixteenth` (`Endgame.lean`) states
`∃ C : ℝ, 0 ≤ C ∧ (32 · C · log R ≤ B₁ · D₀ → (1/16) B₁² A₁^(k-1) ≤ s2CompatFormM …)`. It exports
only `0 ≤ C`. Since `log R > 0` at `R ≥ 2`, the witness `C = B₁ D₀ / (32 log R) + 1` makes the
antecedent false (`32 C log R = B₁ D₀ + 32 log R`), and the statement holds whatever its
conclusion says. `s2CompatFormM_ge_sixteenth_isFree` below has exactly the landed statement's
type (`type_of% @s2CompatFormM_ge_sixteenth`), and its proof never names the landed theorem or
`s2CompatFormM_ge_cheb`.

What this does not say: the landed proof is not wrong, and no theorem consumes the landed one.
-/

namespace Salt.Maynard

/-- `s2CompatFormM_ge_sixteenth` is satisfied by `C = B₁ D₀ / (32 log R) + 1`. -/
theorem s2CompatFormM_ge_sixteenth_isFree : type_of% @s2CompatFormM_ge_sixteenth := by
  intro _ k R T m hR _ _ hB1pos _ _
  have hR' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hL : 0 < Real.log R := Real.log_pos (by linarith)
  have hX : 0 ≤ B1 k R (W k) T * (D₀ k : ℝ) := mul_nonneg hB1pos.le (Nat.cast_nonneg _)
  have hq : 0 ≤ B1 k R (W k) T * (D₀ k : ℝ) / (32 * Real.log R) := div_nonneg hX (by linarith)
  refine ⟨B1 k R (W k) T * (D₀ k : ℝ) / (32 * Real.log R) + 1, by linarith, fun h => absurd h ?_⟩
  have e : 32 * (B1 k R (W k) T * (D₀ k : ℝ) / (32 * Real.log R) + 1) * Real.log R
      = B1 k R (W k) T * (D₀ k : ℝ) + 32 * Real.log R := by
    field_simp
  rw [e, not_le]
  linarith

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Maynard.s2CompatFormM_ge_sixteenth_isFree

end Salt.Maynard
