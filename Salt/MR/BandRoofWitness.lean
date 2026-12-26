/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.TierSBridge

/-!
# `band_Hhi_unbounded_g12b` is satisfied by a threshold past its own roof (O114)

`band_Hhi_unbounded_g12b` (`TierSBridge.lean`) states, for every `M`,
`∃ A₀ ε A, A₀ ≤ A ∧ ∃ x₀ ω₀ Hhi₀, M ≤ Hhi₀ ∧ ∀ b, … → ∀ y, x₀ ≤ y →
log (a y) ≤ 31/ε · Hhi₀ → ¬ logChowlaFailsAff a b h ε y ω₀`. The window of `y` runs from `x₀` to the
roof `exp (31 Hhi₀ / ε) / a`, and the statement exports nothing about `x₀`. At
`x₀ = ⌈exp (31 Hhi₀ / ε)⌉₊ + 1` the window is empty, so the statement holds whatever it concludes:
`ε = 1`, `Hhi₀ = M`, `A₀ = A = 0`.

Its docstring says as much: it keeps no bound on `ε`, `x₀` or `ω₀`. The receipt that the band is not
inert is `band_roof_unbounded_g12b` (same file). It keeps what the band theorem exports: the value
of `ε`, floors for `x₀` and `ω₀`, and three ceilings, `log (a x₀) ≤ 31/ε · Hhi₀` among them. The
witness below takes `x₀` past that ceiling, so it does not serve there.

`band_Hhi_unbounded_g12b_isFree` has exactly the landed statement's type, and its proof names no
landed theorem and no Liouville sum.

What this does not say: the landed proof is not wrong, and the band theorem itself is not of this
shape. The landed statement has one use, `band_Hhi_unbounded_g12b_at`
(`JointWitnessesPoint2.lean`), which applies it at one point to show that its hypotheses can be
met.
-/

namespace Salt.MR

/-- Past `exp c` no `y` has `log (a y) ≤ c`, for `a ≥ 1`. -/
theorem log_roof_false_free {a y : ℕ} {c : ℝ} (ha : 0 < a) (h1 : ⌈Real.exp c⌉₊ + 1 ≤ y)
    (h2 : Real.log ((a * y : ℕ) : ℝ) ≤ c) : False := by
  have hy : Real.exp c < (y : ℝ) := by
    have h0 := Nat.le_ceil (Real.exp c)
    have h1' : ((⌈Real.exp c⌉₊ + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast h1
    push_cast at h1'
    linarith
  have hay : (y : ℝ) ≤ ((a * y : ℕ) : ℝ) := by
    have h : y ≤ a * y := Nat.le_mul_of_pos_left y ha
    exact_mod_cast h
  have h3 : Real.exp c < ((a * y : ℕ) : ℝ) := lt_of_lt_of_le hy hay
  have hpos : (0 : ℝ) < ((a * y : ℕ) : ℝ) := lt_trans (Real.exp_pos c) h3
  have h4 : c < Real.log ((a * y : ℕ) : ℝ) := (Real.lt_log_iff_exp_lt hpos).mpr h3
  linarith

/-- `band_Hhi_unbounded_g12b` is satisfied by `ε = 1`, `Hhi₀ = M` and a threshold past the roof. -/
theorem band_Hhi_unbounded_g12b_isFree : type_of% @band_Hhi_unbounded_g12b := by
  intro a h ha _ _ _ M
  refine ⟨0, 1, 0, le_rfl,
    ⌈Real.exp (31 / ((1 : ℚ) : ℝ) * ((M : ℕ) : ℝ))⌉₊ + 1, 0, M, le_rfl, ?_⟩
  intro b _ _ y h1 h2
  exact (log_roof_false_free ha h1 h2).elim

/-- `band_Hhi_unbounded_g12b_isFree` USED at `a = h = 1`, `M = 0`, the point of the landed
`band_Hhi_unbounded_g12b_at`: its hypotheses can be met. -/
theorem band_Hhi_unbounded_g12b_isFree_at :
    type_of%
      (band_Hhi_unbounded_g12b_isFree 1 1 one_pos one_pos (by norm_num) (by norm_num) 0) :=
  band_Hhi_unbounded_g12b_isFree 1 1 one_pos one_pos (by norm_num) (by norm_num) 0

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.log_roof_false_free
  Salt.MR.band_Hhi_unbounded_g12b_isFree Salt.MR.band_Hhi_unbounded_g12b_isFree_at

end Salt.MR
