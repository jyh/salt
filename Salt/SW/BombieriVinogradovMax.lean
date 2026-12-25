/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.BV.DispersionMax
import Salt.BV.PrimesMax
import Salt.SW.Gate

/-!
# The Bombieri–Vinogradov theorem with the maximum inside the sum, with no hypothesis

`Salt/BV/DispersionMax.lean` proves two forms for `ψ` and `Salt/BV/PrimesMax.lean` one for `π`, each
from Siegel–Walfisz, and `siegelWalfisz_holds` (`Gate.lean`) proves Siegel–Walfisz. Each proof here
is one application.

* `psi_BV_max`: `max_{y ≤ x} max_{(a,q)=1} |ψ(y;q,a) − ψ(y,χ₀)/φ(q)|`, summed over
  `q ≤ √x / (log x)^B`.
* `psi_BV_choice`: the textbook form, with `y/φ(q)` as the main term.
* `pi_BV_choice`: the same for `π`, with `π(y)/φ(q)` as the main term. At `y_q = x` its sum is the
  one in `HasLevel (1/2)`.

⛔ What none of them says. Nothing is said of a modulus above `√x / (log x)^B`, so this is not
`EH (1/2)`. `B` is an `∃` with no value stated, and `C` rests on Siegel's theorem, so no value of it
can be read off. `y` runs over the natural numbers.
-/

namespace Salt.SW

open Finset

/-- **Bombieri–Vinogradov with `max_{y ≤ x}` inside the sum.** For every `A > 0` there are
`B, C ≥ 0` such that for all `x ≥ 2` the sum over `q ≤ √x / (log x)^B` of
`max_{y ≤ x} max_{(a,q)=1} |ψ(y;q,a) − ψ(y,χ₀)/φ(q)|` is at most `C · x / (log x)^A`.
No hypothesis. -/
theorem psi_BV_max :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, Salt.BV.dispDiscMax x q
        ≤ C * x / (Real.log x) ^ A :=
  Salt.BV.psi_BV_max_of_siegelWalfisz siegelWalfisz_holds

/-- **The Bombieri–Vinogradov theorem in its textbook form.** For every `A > 0` there are
`B, C ≥ 0` such that for all `x ≥ 2`, and for every choice of a `y_q ≤ x` and of a residue `a_q`
coprime to `q` at each modulus `q`,
`∑_{q ≤ √x/(log x)^B} |ψ(y_q; q, a_q) − y_q/φ(q)| ≤ C · x / (log x)^A`. A bound for every choice
is a bound with `max_{y ≤ x} max_{(a,q)=1}` inside the sum. No hypothesis. -/
theorem psi_BV_choice :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y a : ℕ → ℕ,
      (∀ q, y q ≤ x) → (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
        |Salt.LS.psiAP (y q) q (a q) - (y q : ℝ) / q.totient| ≤ C * x / (Real.log x) ^ A :=
  Salt.BV.psi_BV_choice_of_siegelWalfisz siegelWalfisz_holds

/-- **The Bombieri–Vinogradov theorem for `π`, with the maximum inside the sum.** For every `A > 0`
there are `B, C ≥ 0` such that for all `x ≥ 2`, and for every choice of a `y_q ≤ x` at each modulus
`q`, `∑_{q ≤ √x/(log x)^B} max_{(a,q)=1} |π(y_q; q, a) − π(y_q)/φ(q)| ≤ C · x / (log x)^A`. A bound
for every choice is a bound with `max_{y ≤ x}` inside the sum. No hypothesis. -/
theorem pi_BV_choice :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y : ℕ → ℕ,
      (∀ q, y q ≤ x) →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy (y q) q
        ≤ C * x / (Real.log x) ^ A :=
  Salt.BV.pi_BV_choice_of_siegelWalfisz siegelWalfisz_holds

/-- `psi_BV_max` USED at `A = 1`: its one condition is `0 < A`. The use shows that it can be met. -/
theorem psi_BV_max_at_one : type_of% (psi_BV_max 1 one_pos) :=
  psi_BV_max 1 one_pos

/-- `psi_BV_choice` USED at `A = 1`, with `y_q = x` and `a_q = 1` at every modulus: the two
conditions on the choice are met. -/
theorem psi_BV_choice_at_one : ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
      |Salt.LS.psiAP x q 1 - (x : ℝ) / q.totient| ≤ C * x / (Real.log x) ^ (1 : ℝ) := by
  obtain ⟨B, C, hB, hC, h⟩ := psi_BV_choice 1 one_pos
  exact ⟨B, C, hB, hC, fun x hx => h x hx (fun _ => x) (fun _ => 1) (fun _ => le_rfl)
    (fun q => Nat.coprime_one_left q)⟩

/-- `pi_BV_choice` USED at `A = 1`, with `y_q = x` at every modulus: the condition on the choice is
met. -/
theorem pi_BV_choice_at_one : ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy x q
      ≤ C * x / (Real.log x) ^ (1 : ℝ) := by
  obtain ⟨B, C, hB, hC, h⟩ := pi_BV_choice 1 one_pos
  exact ⟨B, C, hB, hC, fun x hx => h x hx (fun _ => x) (fun _ => le_rfl)⟩

end Salt.SW
