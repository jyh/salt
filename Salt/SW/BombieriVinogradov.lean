/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.SW.Gate

/-!
# The Bombieri–Vinogradov theorem, with no hypothesis

The chain of `Salt/BV/` proves Bombieri–Vinogradov from Siegel–Walfisz, and
`siegelWalfisz_holds` (`Gate.lean`) proves Siegel–Walfisz. `bounded_gaps_unconditional` composed
the two through to bounded gaps, and the theorem in the middle had no name of its own. This module
names it, in the two forms that the chain has. Each proof is one application.

* `psi_BV`: the `ψ`-form, over `q ≤ √x / (log x)^B`, for each `y ≤ x` with the same `B`, `C`.
* `hasLevel_half`: the `π`-form, `HasLevel (1/2)`, which the Maynard chain takes.

⛔ What neither says. Here `y` is fixed before the sum over `q`; for the maximum over `y ≤ x` INSIDE
it see `psi_BV_choice` and `pi_BV_choice` (`BombieriVinogradovMax.lean`). No modulus above
`√x / (log x)^B`, so not `EH (1/2)`. `C` rests on Siegel's theorem: no value of it can be read off.
-/

namespace Salt.SW

open Finset

/-- **Bombieri–Vinogradov, `ψ`-form.** For every `A > 0` there are `B, C ≥ 0` such that, for
each `y ≤ x` with `x ≥ 2`, the discrepancy of `ψ(y; q, a)` over reduced residues `a`, summed over
`q ≤ √x / (log x)^B`, is at most `C · x / (log x)^A`. No hypothesis. -/
theorem psi_BV : ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x y : ℕ, 2 ≤ x → y ≤ x →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, Salt.BV.dispDisc y q
      ≤ C * x / (Real.log x) ^ A :=
  Salt.BV.psi_BV_of_siegelWalfisz' siegelWalfisz_holds

/-- **Bombieri–Vinogradov, `π`-form: `HasLevel (1/2)`.** For every `A > 0` there are `B ≥ 0` and
`C` such that the discrepancies of `π(x; q, a)`, summed over `q ≤ x^{1/2} / (log x)^B`, are at
most `C · x / (log x)^A` for all `x ≥ 2`. No hypothesis. -/
theorem hasLevel_half : HasLevel (1 / 2) :=
  Salt.BV.hasLevel_half_of_siegelWalfisz siegelWalfisz_holds

/-- `psi_BV` USED at `A = 1`: its one condition is `0 < A`. The use shows that it can be met. -/
theorem psi_BV_at_one : type_of% (psi_BV 1 one_pos) :=
  psi_BV 1 one_pos

/-- `hasLevel_half` USED at `A = 1`, likewise. -/
theorem hasLevel_half_at_one : type_of% (hasLevel_half 1 one_pos) :=
  hasLevel_half 1 one_pos

end Salt.SW
