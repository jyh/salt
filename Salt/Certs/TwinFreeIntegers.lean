/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Parity.Z

/-!
# COMPREHENSIBILITY CERTIFICATE — the integers with no twin prime pair, seen by a sieve

Campaign: the certificate layer (`Salt/Certs/All.lean`). It opens `Salt.Parity.twinFree_mem`, the
step that carries `Salt.Parity.sufficient_true_not_parityInv`. The certificate of that theorem,
`cert_parity_gap` (`Salt/Certs/ParityGap.lean`), keeps this library's names for its two notions.

## WHAT IT SAYS
The plain sieve for twin primes reads, for each `d` up to a level `x^θ`, how many `n ≤ x` have
`d ∣ n(n + 2)`, and compares this with the expected number `ρ(d)/d · x`, where `ρ(d)` counts the
residues `r` modulo `d` with `d ∣ r(r + 2)`. **Take away from the integers every `n` for which `n`
and `n + 2` are both prime. For `0 < θ < 1/2` and `A ≤ 2`, the errors of the integers that are
left still add up, over all `d ≤ x^θ`, to at most `C · x/(log x)^A`**, with one constant `C` for
all `x ≥ 2`.

No `n` that is left has `n` and `n + 2` both prime, by definition. So a bound of this kind for a set
of integers does not imply that the set has such an `n`.

## WHAT IT DOES NOT SAY
* Nothing for `θ ≥ 1/2`, and nothing for `A > 2`.
* It gives no lower bound for the number of twin primes. It does bound that number from above: the
  term `d = 1` of the sum is the number of `n ≤ x` for which `n` and `n + 2` are both prime.
* It says nothing about arguments that use more than these counts.

## DIRECTION (rule 3)
**The same proposition** as the second half of `twinFree_mem`, with `typeIError`, `typeISum`,
`twinRho` and `twinFree` opened, and the sum of the weights 0 and 1 written as a number of elements.

## WITNESS (rule 6)
`cert_twin_free_integers_witness` takes `θ = 1/4` and `A = 2`.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

open Finset

namespace Salt.Certs

/-- **Without the `n` for which `n` and `n + 2` are both prime, the integers look the same to
the plain sieve.** For `0 < θ < 1/2` and `A ≤ 2` there is a `C > 0` such that for every `x ≥ 2` the
sum over `d ≤ x^θ` of
`|#{n ≤ x : d ∣ n(n + 2), n and n + 2 not both prime} − ρ(d)/d · x|` is at most `C · x/(log x)^A`,
where `ρ(d) = #{r < d : d ∣ r(r + 2)}`. -/
theorem cert_twin_free_integers {θ A : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 2) (hA : A ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ∑ d ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊,
        |(#{n ∈ Icc 1 x | d ∣ n * (n + 2) ∧ ¬ (n.Prime ∧ (n + 2).Prime)} : ℝ)
          - (#{r ∈ range d | d ∣ r * (r + 2)} : ℝ) / d * x|
        ≤ C * x / Real.log x ^ A := by
  obtain ⟨-, C, hC, h⟩ := Salt.Parity.twinFree_mem h0 h1 hA
  refine ⟨C, hC, fun x hx => le_trans (le_of_eq (sum_congr rfl fun d _ => ?_)) (h x hx)⟩
  have h2 : Salt.Parity.typeISum Salt.Parity.twinFree d x
      = (#{n ∈ Icc 1 x | d ∣ n * (n + 2) ∧ ¬ (n.Prime ∧ (n + 2).Prime)} : ℝ) := by
    rw [Salt.Parity.typeISum, ← sum_boole]
    refine sum_congr rfl fun n _ => ?_
    simp only [Salt.Parity.twinFree]
    by_cases ha : d ∣ n * (n + 2) <;> by_cases hb : n.Prime ∧ (n + 2).Prime <;> simp [ha, hb]
  rw [h2]
  rfl

/-- The statement at `θ = 1/4` and `A = 2`. -/
theorem cert_twin_free_integers_witness :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ∑ d ∈ Icc 1 ⌊(x : ℝ) ^ (1 / 4 : ℝ)⌋₊,
        |(#{n ∈ Icc 1 x | d ∣ n * (n + 2) ∧ ¬ (n.Prime ∧ (n + 2).Prime)} : ℝ)
          - (#{r ∈ range d | d ∣ r * (r + 2)} : ℝ) / d * x|
        ≤ C * x / Real.log x ^ (2 : ℝ) :=
  cert_twin_free_integers (by norm_num) (by norm_num) le_rfl

end Salt.Certs
