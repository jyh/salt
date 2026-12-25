/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.LambdaRateTwisted
import Salt.Tactic.AuditAxioms

/-! # O114 row 502, N1: the twisted Möbius rate at any constant `ε > 0`
`MmuChiRate` quantifies every saving `A > 0`, with a free threshold. Spending one unit of saving
buys any constant: at saving `A + 1` with constant `C₁`, every `y` with `log y ≥ C₁/ε` has
`C₁·y/(log y)^{A+1} ≤ ε·y/(log y)^A`. The threshold grows to `exp(C₁/ε)`, and it was already
ineffective (Siegel, `PortClose.mmuChiRate_holds_gated`). This names the rate at one saving with
its constant exposed, which a `_bounded` twin of the `MlambdaChi_rate` chain consumes. -/

namespace Salt.MR

/-- **The twisted Möbius rate at ONE saving `A`, with its constant `C` and threshold `x₀` named**
(`MmuChiRate`'s body at `A`, the `∃` removed). -/
def MmuChiRateAt (A C : ℝ) (x₀ : ℕ) : Prop :=
  ∀ y : ℕ, x₀ ≤ y → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    (q : ℝ) ≤ (Real.log y) ^ (12 : ℕ) → ∀ t : ℝ, |t| ≤ (y : ℝ) →
      ‖MmuChi χ t y‖ ≤ C * y / (Real.log y) ^ A

/-- **N1 — the constant is free.**  From `MmuChiRate` at saving `A + 1`, the rate at saving `A`
holds with constant `ε`, for every `ε > 0`, past the threshold `max x₁ (⌈exp(C₁/ε)⌉₊ + 2)`. -/
theorem mmuChiRate_eps (hMmu : MmuChiRate) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ x₀ : ℕ, MmuChiRateAt A ε x₀ := by
  obtain ⟨C₁, x₁, hC₁, h₁⟩ := hMmu (A + 1) (by linarith)
  refine ⟨max x₁ (⌈Real.exp (C₁ / ε)⌉₊ + 2), ?_⟩
  intro y hy q _ χ hq t ht
  have hy1 : x₁ ≤ y := le_trans (le_max_left _ _) hy
  have hy2 : ⌈Real.exp (C₁ / ε)⌉₊ + 2 ≤ y := le_trans (le_max_right _ _) hy
  have hexp : Real.exp (C₁ / ε) ≤ (y : ℝ) := by
    have hc := Nat.le_ceil (Real.exp (C₁ / ε))
    have hcy : ((⌈Real.exp (C₁ / ε)⌉₊ : ℕ) : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ 2) hy2)
    linarith
  have hlog : C₁ / ε ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos (C₁ / ε)) hexp
    rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log y := lt_of_lt_of_le (div_pos hC₁ hε) hlog
  have hLA : 0 < (Real.log y) ^ A := Real.rpow_pos_of_pos hLpos A
  have hsplit : (Real.log y) ^ (A + 1) = (Real.log y) ^ A * Real.log y := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
  have hCle : C₁ / Real.log y ≤ ε := by
    rw [div_le_iff₀ hLpos]
    have := (div_le_iff₀ hε).mp hlog
    linarith [mul_comm (Real.log y) ε]
  have hy0 : (0 : ℝ) ≤ (y : ℝ) / (Real.log y) ^ A := div_nonneg (Nat.cast_nonneg y) hLA.le
  calc ‖MmuChi χ t y‖ ≤ C₁ * y / (Real.log y) ^ (A + 1) := h₁ y hy1 q χ hq t ht
    _ = (C₁ / Real.log y) * ((y : ℝ) / (Real.log y) ^ A) := by
        rw [hsplit]; field_simp
    _ ≤ ε * ((y : ℝ) / (Real.log y) ^ A) := mul_le_mul_of_nonneg_right hCle hy0
    _ = ε * y / (Real.log y) ^ A := by ring

/-- **`MmuChiRate` back from the named form** (the converse direction, for the twin chain's
control): a family of named rates at every saving is the `Prop`. -/
theorem mmuChiRate_of_at (h : ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ MmuChiRateAt A C x₀) :
    MmuChiRate := by
  intro A hA
  obtain ⟨C, x₀, hC, hrate⟩ := h A hA
  exact ⟨C, x₀, hC, hrate⟩

/-- **`MmuChiRate` is the named family** (`mmuChiRate_iff_at`): the `Prop` holds exactly when a
named rate exists at every saving. -/
theorem mmuChiRate_iff_at :
    MmuChiRate ↔ ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ MmuChiRateAt A C x₀ := by
  refine ⟨fun h A hA => ?_, mmuChiRate_of_at⟩
  obtain ⟨C, x₀, hC, hrate⟩ := h A hA
  exact ⟨C, x₀, hC, hrate⟩

open Salt.Tactic in
#audit_axioms Salt.MR.mmuChiRate_eps Salt.MR.mmuChiRate_of_at Salt.MR.mmuChiRate_iff_at

end Salt.MR
