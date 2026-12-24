/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Certs.TwinCount
import Salt.HardyLittlewood.Selberg16.Crown
import Salt.Mertens.TwinDensity

/-!
# COMPREHENSIBILITY CERTIFICATE — the twin prime constant, written out

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
`Salt.HardyLittlewood.Sel.twinCounting_upper_selberg` and
`Salt.Mertens.mertens_twin_density_singularSeries`.

## WHAT IT SAYS
The twin prime constant is the product `Π₂ = ∏ (1 − 1/(p − 1)²)` over the primes `p > 2`; it
converges (`Salt.TwinBar.twinC2_multipliable`), to about `0.66`. Both theorems below have the
product itself in the statement.

* `cert_twin_count_constant`: for every `ε > 0` and every large enough `N`, at most
  `(16·Π₂ + ε) · N/(log N)²` of the primes `p ≤ N` have `p + 2` prime.
* `cert_mertens_twin`: the finite product of `1 − 2/p` over the primes `2 < p ≤ n`, times
  `(log n)²`, differs from `4·Π₂·e^{−2γ}` by at most `C/log n`, for one constant `C` and all
  `n ≥ 4`. Here `γ` is Euler's constant.

Hardy and Littlewood conjectured that the count is `2·Π₂ · N/(log N)²` with an error of smaller
order; the bound of the first theorem is eight times that, up to `ε`.

## WHAT IT DOES NOT SAY
* **Not that there are infinitely many twin primes.** The first theorem is a bound from above, and
  the second is about a product over the primes up to `n`, not about pairs of primes.
* **No value** of the `N₀` from which the first bound holds, or of `C`.

## DIRECTION (rule 3)
**The same statements** as the landed ones, with the names `twinPrimeCounting`, `Pi2` and
`twinSingularSeries` opened (`twinSingularSeries` is `2·Π₂`).

## WITNESS (rule 6)
There is no hypothesis but `ε > 0`; `cert_twin_count_constant_applied` takes `ε = 1/(k + 1)` and
has none.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

open Finset Filter

namespace Salt.Certs

/-- **An upper bound for the twin primes with the twin prime constant in it.** For every `ε > 0` and
every large enough `N`, at most `(16·Π₂ + ε) · N/(log N)²` of the primes `p ≤ N` have `p + 2` prime,
where `Π₂ = ∏ (1 − 1/(p − 1)²)` over the primes `p > 2`. -/
theorem cert_twin_count_constant {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (#{p ∈ Icc 1 N | p.Prime ∧ (p + 2).Prime} : ℝ)
        ≤ (16 * ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2) + ε)
            * N / Real.log N ^ 2 := by
  obtain ⟨N₀, h⟩ := eventually_atTop.mp (Salt.HardyLittlewood.Sel.twinCounting_upper_selberg hε)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := h N hN
  rw [cert_twin_prime_counting_eq, Salt.HardyLittlewood.Pi2, Salt.TwinBar.twinC2] at h1
  simpa only [one_div] using h1

/-- `cert_twin_count_constant` at `ε = 1/(k + 1)`: no hypothesis is left. -/
theorem cert_twin_count_constant_applied (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (#{p ∈ Icc 1 N | p.Prime ∧ (p + 2).Prime} : ℝ)
        ≤ (16 * ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2) + 1 / ((k : ℝ) + 1))
            * N / Real.log N ^ 2 :=
  cert_twin_count_constant (by positivity)

/-- **Mertens' product for pairs.** There is a constant `C` such that, for every `n ≥ 4`, the
product of `1 − 2/p` over the primes `2 < p ≤ n`, times `(log n)²`, differs from `4·Π₂·e^{−2γ}` by
at most `C/log n`, where `Π₂ = ∏ (1 − 1/(p − 1)²)` over the primes `p > 2`. -/
theorem cert_mertens_twin :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      |(∏ p ∈ Icc 3 n with p.Prime, (1 - 2 / (p : ℝ))) * Real.log n ^ 2
          - 4 * (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2))
              * Real.exp (-2 * Real.eulerMascheroniConstant)|
        ≤ C / Real.log n := by
  obtain ⟨C, hC, h⟩ := Salt.Mertens.mertens_twin_density_singularSeries
  refine ⟨C, hC, fun n hn => ?_⟩
  have h1 := h n hn
  have hs : ((range (n + 1)).filter Nat.Prime).filter (2 < ·) = (Icc 3 n).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨⟨h4, by omega⟩, h3⟩
    · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨⟨by omega, h4⟩, h2⟩
  rw [hs, Salt.HardyLittlewood.twinSingularSeries, Salt.HardyLittlewood.Pi2,
    Salt.TwinBar.twinC2] at h1
  have h4 : ∀ z : ℝ, 2 * (2 * z) = 4 * z := fun z => by ring
  rw [h4] at h1
  simpa only [one_div] using h1

end Salt.Certs
