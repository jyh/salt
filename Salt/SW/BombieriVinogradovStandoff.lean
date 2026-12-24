/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.SW.BombieriVinogradov
import Salt.SW.BombieriVinogradovMax
import Salt.SW.StandoffCert

/-!
# Bombieri–Vinogradov from a Siegel standoff (O13)

`hasLevel_half` (`BombieriVinogradov.lean`), `psi_BV_choice` and `pi_BV_choice`
(`BombieriVinogradovMax.lean`) are each a theorem of `Salt/BV/` fed `siegelWalfisz_holds`, and
`siegelWalfisz_holds` reaches `siegel_theorem`. This module feeds the same three theorems
`siegelWalfisz_of_standoff` instead. That proof assumes `NoSiegelZerosAt c`: for every `q > 1`, no
primitive quadratic character `χ ≠ 1` mod `q` has a real `L`-zero `β < 1` above `1 − c / log q`. It
does not use Siegel's theorem, as `Salt.SW.StandoffCert` certifies.

## What this does and does not say

* Each conclusion is that of the landed theorem, under one hypothesis.
* The certificates below are about the PROOF TERM: the constant closure of each form contains none
  of `siegel_theorem`, `siegel_L_one_exceptional` and `L1_lower_siegel`, while that of the landed
  theorem contains `siegel_theorem` (the positive control). `#print axioms` cannot see this.
* `B` and `C` are still a Lean `∃`, as in the landed theorems. The mathematics is classical.
-/

namespace Salt.SW

/-- **`HasLevel (1/2)` from a Siegel standoff**: the conclusion of `hasLevel_half`, for one fixed
`c > 0` with `NoSiegelZerosAt c`, by a proof that does not use Siegel's theorem (certified
below). -/
theorem hasLevel_half_of_standoff {c : ℝ} (hc : 0 < c) (hS : NoSiegelZerosAt c) :
    HasLevel (1 / 2) :=
  Salt.BV.hasLevel_half_of_siegelWalfisz (siegelWalfisz_of_standoff hc hS)

/-- **The textbook form of Bombieri–Vinogradov from a Siegel standoff**: the conclusion of
`psi_BV_choice`, for one fixed `c > 0` with `NoSiegelZerosAt c`, by a proof that does not use
Siegel's theorem (certified below). -/
theorem psi_BV_choice_of_standoff {c : ℝ} (hc : 0 < c) (hS : NoSiegelZerosAt c) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y a : ℕ → ℕ,
      (∀ q, y q ≤ x) → (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
        |Salt.LS.psiAP (y q) q (a q) - (y q : ℝ) / q.totient| ≤ C * x / (Real.log x) ^ A :=
  Salt.BV.psi_BV_choice_of_siegelWalfisz (siegelWalfisz_of_standoff hc hS)

/-- **Bombieri–Vinogradov for `π` with the maximum inside the sum, from a Siegel standoff**: the
conclusion of `pi_BV_choice`, for one fixed `c > 0` with `NoSiegelZerosAt c`, by a proof that does
not use Siegel's theorem (certified below). -/
theorem pi_BV_choice_of_standoff {c : ℝ} (hc : 0 < c) (hS : NoSiegelZerosAt c) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y : ℕ → ℕ,
      (∀ q, y q ≤ x) →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy (y q) q
        ≤ C * x / (Real.log x) ^ A :=
  Salt.BV.pi_BV_choice_of_siegelWalfisz (siegelWalfisz_of_standoff hc hS)

end Salt.SW

open Salt.SW.StandoffCert

-- T: the targets must exist here, or every NOT-REACHED below is vacuous.
#assert_targets_exist

-- P+ (the instrument must see the reach it exists to see).
#assert_reaches Salt.SW.hasLevel_half Salt.SW.siegel_theorem
#assert_reaches Salt.SW.psi_BV_choice Salt.SW.siegel_theorem
#assert_reaches Salt.SW.pi_BV_choice Salt.SW.siegel_theorem

-- The interfaces reach none of the three: Siegel–Walfisz is their hypothesis.
#assert_not_reaches Salt.BV.hasLevel_half_of_siegelWalfisz Salt.SW.siegel_theorem
#assert_not_reaches Salt.BV.psi_BV_choice_of_siegelWalfisz Salt.SW.siegel_theorem
#assert_not_reaches Salt.BV.pi_BV_choice_of_siegelWalfisz Salt.SW.siegel_theorem

-- THE CERTIFICATES.
#assert_not_reaches Salt.SW.hasLevel_half_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.SW.hasLevel_half_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.SW.hasLevel_half_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.SW.psi_BV_choice_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.SW.psi_BV_choice_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.SW.psi_BV_choice_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.SW.pi_BV_choice_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.SW.pi_BV_choice_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.SW.pi_BV_choice_of_standoff Salt.SW.L1_lower_siegel

-- TOKEN CHECK: each conclusion is the landed statement.
#assert_conclusion_is Salt.SW.hasLevel_half_of_standoff 3 Salt.SW.hasLevel_half
#assert_conclusion_is Salt.SW.psi_BV_choice_of_standoff 3 Salt.SW.psi_BV_choice
#assert_conclusion_is Salt.SW.pi_BV_choice_of_standoff 3 Salt.SW.pi_BV_choice
