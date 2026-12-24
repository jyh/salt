/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Fulcrum.Basic

/-!
# The zero-free-region constant `c₀` as a kernel-checked NUMERAL (`fulcrum`)

`Salt.SW.zero_free_region_all` delivers the S5-facing zero-free region at an
EXISTENTIALLY-packaged constant `∃ c₀ > 0, …`; its two arms refine at the explicit
literals `1/50456` (`zero_free_region_primitive`, `χ² ≠ 1`) and `1/126848`
(`zero_free_region_real`, `χ² = 1`, complex zero), and the combined witness is
`min = 1/126848`. But the numeral is unrecoverable through the `∃`: `obtain` yields
an opaque `c₀` with no lower bound, so the fulcrum calibration `2 ≤ C·c₀`
(equivalently `C ≥ 2/c₀`) can never be discharged at a fixed `C`.

This module states the region with the numeral PINNED (fulcrum-pass1.md R6:
"restate `zero_free_region_all` with the explicit numeral"). The two arms stand at
their literals in `Salt.SW` (`zero_free_region_real_at`, `zero_free_region_primitive_at`);
here they are combined into `zero_free_region_all_numeral`, the region at the citable value

  **`c₀ = 1/126848`**  (so `2/c₀ = 253696`).

`fulcrum_zero_real_numeral` instantiates `fulcrum_zero_real` at that numeral: the
calibration `hC` becomes the honest arithmetic threshold `253696 ≤ C`, i.e. the
`2/c₀` arm of `C⋆ = max C⁽¹⁾ (2/c₀) = max C⁽¹⁾ 253696` (`c_star_second_arm`).

Nothing here is a new estimate: the analytic content is exactly the landed
`zero_free_region_primitive` / `zero_free_region_real`; only the packaging changes
from `∃` to a definite numeral.
-/

open Complex DirichletCharacter

namespace Salt.Fulcrum

open Salt.SW

/-- **The combined zero-free region at the explicit numeral `c₀ = 1/126848`.** The
numeral form of `Salt.SW.zero_free_region_all`: every zero of `L(·,χ)` with
`Re ρ ≥ 1/2` that is not a real zero of a real character obeys
`Re ρ ≤ 1 − (1/126848)/log(q(|Im ρ|+2))`. Combines `zero_free_region_real_at` (the
`χ²=1`, `Im ρ ≠ 0` arm, exactly `1/126848`) with `zero_free_region_primitive_at` (the `χ²≠1`
arm at `1/50456`, weakened to the smaller `1/126848`). This is precisely the `hZFR`
hypothesis of `fulcrum_zero_real`, now available at a definite numeral. -/
theorem zero_free_region_all_numeral :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → (χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
        ρ.re ≤ 1 - 1 / 126848 / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
  intro q hNe χ hχ hχ1 ρ hzero hre hor
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne q)
    exact_mod_cast this
  have hLpos : 0 < Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
    apply Real.log_pos
    nlinarith [abs_nonneg ρ.im, hq1]
  by_cases hsq : χ ^ 2 = 1
  · have hγ : ρ.im ≠ 0 := by
      rcases hor with h | h
      · exact absurd hsq h
      · exact h
    exact zero_free_region_real_at q χ hχ hsq hχ1 hzero hre hγ
  · have hb := zero_free_region_primitive_at q χ hχ hsq hzero hre
    have hmono : (1 : ℝ) / 126848 / Real.log ((q : ℝ) * (|ρ.im| + 2))
        ≤ 1 / 50456 / Real.log ((q : ℝ) * (|ρ.im| + 2)) := by
      rw [div_le_div_iff_of_pos_right hLpos]
      norm_num
    linarith [hb, hmono]

/-- **The `2/c₀` arm of `C⋆` at the extracted numeral.** With `c₀ = 1/126848`,
`2/c₀ = 253696`, so `C⋆ = max C⁽¹⁾ (2/c₀) = max C⁽¹⁾ 253696`. -/
lemma c_star_second_arm : (2 : ℝ) / (1 / 126848) = 253696 := by norm_num

/-- **Fulcrum calibration at the numeral.** The abstract threshold `2 ≤ C·c₀` of
`fulcrum_zero_real` becomes the honest arithmetic bound `253696 ≤ C` at
`c₀ = 1/126848`. -/
lemma fulcrum_calibration_numeral (C : ℝ) :
    (2 : ℝ) ≤ C * (1 / 126848) ↔ 253696 ≤ C := by
  constructor <;> intro h <;> nlinarith [h]

/-- **Reality from the region at the explicit numeral.** `fulcrum_zero_real`
instantiated at `c₀ = 1/126848` and `zero_free_region_all_numeral`: a fulcrum witness
whose fixed constant clears the `2/c₀` arm `C ≥ 253696` (with `q ≥ 3`) has its zero
`ρ` REAL with `1/2 ≤ Re ρ < 1`. The calibration `hC` is now a bare numeral threshold,
no residual `hcal`. -/
theorem fulcrum_zero_real_numeral (C : ℝ) (hC : 253696 ≤ C)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (hq3 : 3 ≤ q) (hprim : χ.IsPrimitive) (hne : χ ≠ 1)
    (hzero : LFunction χ ρ = 0)
    (hball : ‖(1 : ℂ) - ρ‖ * (C * Real.log q) ≤ 1) :
    ρ.im = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 := by
  have hCc₀ : (2 : ℝ) ≤ C * (1 / 126848) := by
    rw [show (2 : ℝ) = 253696 * (1 / 126848) by norm_num]
    exact mul_le_mul_of_nonneg_right hC (by norm_num)
  exact fulcrum_zero_real C (1 / 126848) (by norm_num) (by norm_num) hCc₀
    zero_free_region_all_numeral hq3 hprim hne hzero hball

end Salt.Fulcrum
