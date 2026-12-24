/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.TwinBar.LeastKSimplex

/-!
# COMPREHENSIBILITY CERTIFICATE — the least-k theorem, one statement about integrals

Campaign: the certificate layer (`Salt/Certs/All.lean`). It opens
`Salt.TwinBar.least_k_simplex`, which puts the two halves of `Salt.TwinBar.least_k_theorem` in one
carrier. The older certificate `cert_least_k` (`Salt/Certs/TwinBar.lean`) restates that theorem with
its two carriers.

## WHAT IT SAYS
For `k ≥ 2` let `Δ k` be the set of the `t` in `ℝ^k` with all `t i ≥ 0` and `∑ t i ≤ 1`. For a
function `F` on `Δ k` let

* `I(F)` be the integral of `F²` over `Δ k`;
* `J_m(F)`, for each of the `k` coordinates `m`, be the integral over `Δ (k - 1)` of the square of
  the integral of `F` in the coordinate `m`, the other coordinates held fixed.

**For `2 ≤ k ≤ 5`: a function `F`, continuous on `Δ k`, with `I(F) > 0` and
`2 · I(F) < J_1(F) + … + J_k(F)` exists exactly when `k = 5`.**

This is the variational problem of Maynard's sieve for prime gaps, at the threshold `2`.

## WHAT IT DOES NOT SAY
* It says nothing for `k ≥ 6`, and nothing for `k = 1`.
* It gives no upper bound for the ratio of `J_1(F) + … + J_5(F)` to `I(F)`.
* It is a statement about integrals. It says nothing about primes.
* The weights are continuous on the closed simplex. Nothing is said of a wider class of weights.

## DIRECTION (rule 3)
**The same proposition** as `Salt.TwinBar.least_k_simplex`, with the name `simplexR` opened. In the
statement `k` is `j + 1`, and `m.insertNth u s` is the point whose coordinate `m` is `u` and whose
other coordinates are those of `s`.

## WITNESS (rule 6)
The conditions `1 ≤ j` and `j ≤ 4` are met by four values of `j`.
`cert_least_k_simplex_at_five` uses the statement at `j = 4`: a weight exists.
`cert_least_k_simplex_at_four` uses it at `j = 3`: none does.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open MeasureTheory

/-- **THE LEAST-`k` THEOREM, IN PRIMITIVE VOCABULARY.** With `k = j + 1` and `2 ≤ k ≤ 5`: there is a
function, continuous on the simplex, with a positive integral of its square and with twice that
integral below the sum of its `k` marginal squares, exactly when `k = 5`. -/
theorem cert_least_k_simplex {j : ℕ} (h1 : 1 ≤ j) (h4 : j ≤ 4) :
    (∃ F : (Fin (j + 1) → ℝ) → ℝ,
      ContinuousOn F {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} ∧
      0 < ∫ t in {t : Fin (j + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}, F t ^ 2 ∧
      2 * ∫ t in {t : Fin (j + 1) → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}, F t ^ 2
        < ∑ m : Fin (j + 1), ∫ s in {s : Fin j → ℝ | (∀ i, 0 ≤ s i) ∧ ∑ i, s i ≤ 1},
            (∫ u in (0 : ℝ)..(1 - ∑ i, s i), F (m.insertNth u s)) ^ 2)
      ↔ j + 1 = 5 :=
  Salt.TwinBar.least_k_simplex h1 h4

/-- The statement at `j = 4`: for `k = 5` a weight passes the gate. -/
theorem cert_least_k_simplex_at_five :
    ∃ F : (Fin 5 → ℝ) → ℝ,
      ContinuousOn F {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} ∧
      0 < ∫ t in {t : Fin 5 → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}, F t ^ 2 ∧
      2 * ∫ t in {t : Fin 5 → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}, F t ^ 2
        < ∑ m : Fin 5, ∫ s in {s : Fin 4 → ℝ | (∀ i, 0 ≤ s i) ∧ ∑ i, s i ≤ 1},
            (∫ u in (0 : ℝ)..(1 - ∑ i, s i), F (m.insertNth u s)) ^ 2 :=
  (cert_least_k_simplex (j := 4) (by norm_num) le_rfl).mpr rfl

/-- The statement at `j = 3`: for `k = 4` no weight passes the gate. -/
theorem cert_least_k_simplex_at_four :
    ¬ ∃ F : (Fin 4 → ℝ) → ℝ,
      ContinuousOn F {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} ∧
      0 < ∫ t in {t : Fin 4 → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}, F t ^ 2 ∧
      2 * ∫ t in {t : Fin 4 → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}, F t ^ 2
        < ∑ m : Fin 4, ∫ s in {s : Fin 3 → ℝ | (∀ i, 0 ≤ s i) ∧ ∑ i, s i ≤ 1},
            (∫ u in (0 : ℝ)..(1 - ∑ i, s i), F (m.insertNth u s)) ^ 2 :=
  fun h => absurd ((cert_least_k_simplex (j := 3) (by norm_num) (by norm_num)).mp h) (by norm_num)

end Salt.Certs
