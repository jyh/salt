/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.HardyLittlewood.Sharp

/-!
# COMPREHENSIBILITY CERTIFICATE — how many twin primes there can be

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorem certified:
`Salt.HardyLittlewood.twinCounting_upper_sharp`.

## WHAT IT SAYS, in one sentence
**Up to a large number `N` there are at most `100·N/(log N)²` primes `p` for which `p + 2` is prime
as well.**

There are about `N/log N` primes up to `N`, so most of them are not the first of a twin pair. The
order `N/(log N)²` is the one that Hardy and Littlewood expected, with the constant
`2·C₂ = 1.32…` in the place of `100`.

## WHAT IT DOES NOT SAY
* **Not that there are infinitely many twin primes.** It is a bound from above only, and it would
  hold if there were none.
* **No value of `N₀`**, from which it holds.
* `100` is not the best that the proof gives: it takes `90`.

## DIRECTION (rule 3)
`cert_twin_prime_counting_eq` is an **equality**: it opens the name `twinPrimeCounting`.
`cert_twin_count` is an **implication from the landed theorem**, which has some constant `C ≤ 100`;
here it is `100`.

## WITNESS (rule 6)
None is asked for: the theorems have no hypothesis.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Finset Filter

/-- **What `twinPrimeCounting n` counts:** the primes `p ≤ n` for which `p + 2` is prime too. -/
theorem cert_twin_prime_counting_eq (n : ℕ) :
    twinPrimeCounting n = #{p ∈ Icc 1 n | p.Prime ∧ (p + 2).Prime} := by
  rw [twinPrimeCounting, Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨h, hp, h2⟩; exact ⟨⟨hp.pos, by omega⟩, hp, h2⟩
  · rintro ⟨⟨-, h⟩, hp⟩; exact ⟨by omega, hp⟩

/-- **How many twin primes there can be.** For every large enough `N`, at most `100·N/(log N)²` of
the primes `p ≤ N` have `p + 2` prime. -/
theorem cert_twin_count :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (#{p ∈ Icc 1 N | p.Prime ∧ (p + 2).Prime} : ℝ) ≤ 100 * N / Real.log N ^ 2 := by
  obtain ⟨C, hC, -, h⟩ := Salt.HardyLittlewood.twinCounting_upper_sharp
  obtain ⟨N₀, h⟩ := eventually_atTop.mp h
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := h N hN
  rw [cert_twin_prime_counting_eq] at h1
  refine h1.trans ?_
  gcongr

end Salt.Certs
