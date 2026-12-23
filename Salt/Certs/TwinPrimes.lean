/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Parity.Z
import Salt.TwinBar.TwinDoor

/-!
# COMPREHENSIBILITY CERTIFICATE — two statements that are, or give, the twin prime conjecture

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
`Salt.Parity.Z_implies_TPC` and `Salt.Parity.TPC_implies_Z` (together `cert_Z_iff_twin_primes`), and
`Salt.TwinBar.twinB_min_implies_twins` (`cert_twins_of_asymptotic`).

## WHAT IT SAYS, in one sentence
**For `0 < θ < 1/2` and `A₀ ≥ 0` the statement `Z θ A₀` of the corpus is the twin prime conjecture
under another name, and the Hardy–Littlewood asymptotic for twin primes gives infinitely many of
them.**

`cert_Z_written_out` says what `Z` is. It asks for some property of weights that is true of the
weight `1` and that gives twin primes to every weight that has it and is evenly spread in the sense
of a sieve. `Salt/Certs/ParityGap.lean` is about such properties: for `0 < θ < 1/2` and `A₀ ≤ 2`,
one that holds for every evenly spread weight cannot give twin primes. For `A₀ > 2` the corpus does
not prove that.

## WHAT IT DOES NOT SAY
* **Nothing here is progress on the conjecture.** `cert_Z_iff_twin_primes` is an equivalence with an
  open statement. In the direction from the conjecture to `Z`, the property is the unbounded sum
  itself, so `Z` asks for nothing less than the conjecture.
* **The hypothesis of `cert_twins_of_asymptotic` is not proved**, here or anywhere. It is much more
  than the conclusion needs: a sum that is positive for arbitrarily large `x` would do.

## DIRECTION (rule 3)
`cert_twin_prime_conjecture_iff`, `cert_Z_written_out` and `cert_Z_iff_twin_primes`:
**equivalences**; `Z` needs `0 < θ < 1/2` and `A₀ ≥ 0` in the last, for the direction to twin primes
only. `cert_twins_of_asymptotic`: **the same implication**, its hypothesis written out.

## WITNESS (rule 6)
None is possible: whether `Z` holds, and whether the hypothesis of `cert_twins_of_asymptotic` does,
are open questions. The window `0 < θ < 1/2`, `A₀ ≥ 0` is not empty (`θ = 1/4`, `A₀ = 2`).

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.vonMangoldt

/-- **The twin prime conjecture**, as the corpus states it (above every `n` there is a prime `p`
with `p + 2` prime), says that the set of such primes is infinite. -/
theorem cert_twin_prime_conjecture_iff :
    TwinPrimeConjecture ↔ {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro h a
    obtain ⟨p, hp, hpp, hp2⟩ := h (a + 1)
    exact ⟨p, ⟨hpp, hp2⟩, by omega⟩
  · intro h n
    obtain ⟨p, ⟨hpp, hp2⟩, hp⟩ := h n
    exact ⟨p, hp.le, hpp, hp2⟩

/-- **What `Z θ A₀` says.** There is a property `E` of weights that the constant weight `1` has, and
that forces twin primes: whenever `a ≥ 0` has the property and is spread evenly enough (the second
condition: for `d ≤ x^θ`, the sum of `a n` over the `n ≤ x` with `d ∣ n(n+2)` is `x/d` times the
number of residues `r` mod `d` with `d ∣ r(r+2)`, up to errors that add up to at most
`C·x/(log x)^{A₀}` for some `C`), the sum of `a p` over the twin primes `p ≤ x` is unbounded. -/
theorem cert_Z_written_out (θ A₀ : ℝ) :
    Salt.Parity.Z θ A₀ ↔ ∃ E : (ℕ → ℝ) → Prop,
      (∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
        (∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
          ∑ d ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊,
              |∑ n ∈ Icc 1 x with d ∣ n * (n + 2), a n
                - (#{r ∈ range d | d ∣ r * (r + 2)} : ℝ) / d * x|
            ≤ C * x / Real.log x ^ A₀) →
        E a → ∀ C : ℝ, ∃ x : ℕ, C < ∑ p ∈ Icc 1 x with p.Prime ∧ (p + 2).Prime, a p) ∧
      E fun _ => 1 := by
  simp only [sum_filter]
  exact exists_congr fun E => and_congr
    ⟨fun h a h0 h1 hE => h a ⟨h0, h1⟩ hE, fun h a hC hE => h a hC.1 hC.2 hE⟩ Iff.rfl

/-- **`Z θ A₀` is the twin prime conjecture**, for every `θ` between `0` and `1/2` and every
`A₀ ≥ 0`. -/
theorem cert_Z_iff_twin_primes {θ A₀ : ℝ} (h0 : 0 < θ) (h : θ < 1 / 2) (hA : 0 ≤ A₀) :
    Salt.Parity.Z θ A₀ ↔ {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite :=
  (Iff.intro (Salt.Parity.Z_implies_TPC h0 h hA) Salt.Parity.TPC_implies_Z).trans
    cert_twin_prime_conjecture_iff

/-- The sum of the landed definition, over the twin primes only. -/
private theorem p1PrimeSum_one_eq (x : ℕ) :
    Salt.Chen.p1PrimeSum x 1
      = ∑ p ∈ Icc (x / 2) (x - 2) with p.Prime ∧ (p + 2).Prime, Real.log p := by
  rw [Salt.Chen.p1PrimeSum, Salt.Chen.twinWindow, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h1 : n.Prime <;> by_cases h2 : (n + 2).Prime <;>
    simp [Salt.Chen.keepR, Salt.Chen.p1Ind, h1, h2, vonMangoldt_apply_prime]

/-- **The Hardy–Littlewood asymptotic gives infinitely many twin primes.** The hypothesis is a
conjecture: as `x` grows, the sum of `log p` over the twin primes `p` between `x/2` and `x − 2` is
`C₂ · x/log x`, with an error that is small beside `x/log x`. Here
`C₂ = ∏_{p > 2} (1 − 1/(p − 1)²)`, over the primes. -/
theorem cert_twins_of_asymptotic
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      |∑ p ∈ Icc (x / 2) (x - 2) with p.Prime ∧ (p + 2).Prime, Real.log p
          - (∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - ((((p : ℕ) : ℝ) - 1) ^ 2)⁻¹))
            * x / Real.log x|
        ≤ ε * x / Real.log x) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  refine cert_twin_prime_conjecture_iff.mp (Salt.TwinBar.twinB_min_implies_twins fun ε hε => ?_)
  filter_upwards [h ε hε] with x hx
  rw [p1PrimeSum_one_eq]
  exact hx

end Salt.Certs
