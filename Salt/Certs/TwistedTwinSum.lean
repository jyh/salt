/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.HB.L2cMasterUncond

/-!
# COMPREHENSIBILITY CERTIFICATE — the twin sum twisted by a real character

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
* `Salt.HB.hb_l2c_master_unconditional` — the upper bound;
* `Salt.HB.S1_le_S2` — the lower bound.

## WHAT IT SAYS, in one sentence
**Twist `Λ` by a real character `χ`: over a window of size `x` the sum of `Λ'(n)Λ'(n+2)` is at
least the twin sum of `Λ(n)Λ(n+2)`, and the difference is small beside `x` if `χ(p) = −1` at most
primes and `x` is a large power of `z`.**

`Λ'(n) = ∑_{d ∣ n} μ(d)² χ(d) log(n/d)`. If `χ(p)` were `−1` at every prime, `Λ'` would be `Λ`.
The primes with `χ(p) = 1` enter through `P`, the sum of `log p / p` over them.

## WHAT IT DOES NOT SAY
* **Nothing of use for a character that is `1` at many primes.** For such a `χ`, `P` is of the
  order of `log x`, and the bound is then larger than `x`, the size that the twin sum itself is
  expected to have. A character with a Siegel zero is the case that it is for (Heath-Brown's
  argument), and nothing here says that there is one.
* **No size for either sum**, and so nothing about how many twin primes there are.
* **The constant `2^31` is not sharp.** It is one constant put in front of all four terms.

## DIRECTION (rule 3)
**The same two inequalities**, joined; the lower one is given on this window only, and the landed
one holds on every finite set. `W`, `Λ'`, `s` and `P` are the landed `l2cWindow`, `LamTilde`, `z0`
and `PretenseSum`, each described here, so that no name of ours is left. The landed window asks that
`n(n+2)` be prime to a product of primes; here no prime of that product divides it.

## WITNESS (rule 6)
Kind: **satisfiability, by hand**: `q = 1`, `χ = 1`, `z = 100^16`, `x = 100^48` meet the three size
conditions (`(log(2x+2))^8` is less than `10^19`, and `z` is `10^32`). The other hypotheses only
name `W`, `Λ'`, `s` and `P`.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open ArithmeticFunction Salt.HB
open scoped ArithmeticFunction.Moebius

/-- **The twisted twin sum is close to the twin sum, from above.** Let `χ` be a real character mod
`q` (`χ² = 1`), `z ≥ 100^16`, `z ≥ (log(2x+2))^8` and `z³ ≤ x`. Let
* `W` be the `n` in `(x, 2x]` such that `n(n+2)` is prime to `q` and has no prime factor `p < z`
  with `χ(p) ≠ −1`;
* `Λ'(n) = ∑_{d ∣ n} μ(d)² χ(d) log(n/d)`; with Liouville's `λ` in the place of `χ` this is `Λ(n)`;
* `s = log(2x+2)/log z`, and `P = ∑ log p / p` over the primes `p ≤ 2x+2` with `χ(p) = 1`.

Then `∑_W Λ'(n)Λ'(n+2)` is at least `∑_W Λ(n)Λ(n+2)`, and exceeds it by at most `2^31` times
`x/s + (x/log x)·e^{5s}·P + e^{2s}·(x/z^{1/8} + x^{9/10})·(log(2x+2))³`. -/
theorem cert_twisted_twin_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) {z x : ℕ}
    (hz : 100 ^ 16 ≤ z) (hlog : Real.log (2 * x + 2) ^ 8 ≤ z) (hzx : (z : ℝ) ^ 3 ≤ x)
    {W : Finset ℕ}
    (hW : ∀ n, n ∈ W ↔ (x < n ∧ n ≤ 2 * x) ∧ (n * (n + 2)).Coprime q ∧
      ∀ p : ℕ, p.Prime → p < z → (χ p).re ≠ -1 → ¬ p ∣ n * (n + 2))
    {Λ' : ℕ → ℝ}
    (hΛ' : ∀ n, Λ' n = ∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 * (χ d).re * Real.log ((n / d : ℕ) : ℝ))
    {s P : ℝ} (hs : s = Real.log (2 * x + 2) / Real.log z)
    (hP : P = ∑ p ∈ (Finset.Icc 1 (2 * x + 2)).filter (fun p : ℕ => p.Prime ∧ (χ p).re = 1),
      Real.log (p : ℝ) / p) :
    ∑ n ∈ W, Λ n * Λ (n + 2) ≤ ∑ n ∈ W, Λ' n * Λ' (n + 2) ∧
    ∑ n ∈ W, Λ' n * Λ' (n + 2) ≤ ∑ n ∈ W, Λ n * Λ (n + 2) +
      2 ^ 31 * (x / s + x / Real.log x * Real.exp (5 * s) * P
        + Real.exp (2 * s) * (x / (z : ℝ) ^ (1 / 8 : ℝ) + (x : ℝ) ^ (9 / 10 : ℝ))
          * Real.log (2 * x + 2) ^ 3) := by
  classical
  have hWe : W = l2cWindow χ z x := by
    ext n
    rw [hW, l2cWindow, Finset.mem_filter, Finset.mem_Ioc, Nat.coprime_mul_iff_right, excPrimorial,
      Nat.coprime_prod_right_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h p hp
      obtain ⟨hpz, hpp, hχp⟩ := Finset.mem_filter.mp hp
      exact ((Nat.Prime.coprime_iff_not_dvd hpp).mpr
        (h p hpp (Finset.mem_range.mp hpz) hχp)).symm
    · intro h p hpp hpz hχp
      exact (Nat.Prime.coprime_iff_not_dvd hpp).mp
        (h p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpz, hpp, hχp⟩)).symm
  have hΛe : ∀ n, Λ' n = LamTilde χ n := hΛ'
  have hPe : P = PretenseSum χ (2 * x + 2) := by
    rw [hP, PretenseSum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨-, h⟩, hp, h1⟩; exact ⟨by omega, hp, h1⟩
    · rintro ⟨h, hp, h1⟩; exact ⟨⟨hp.pos, by omega⟩, hp, h1⟩
  have h1 := S1_le_S2 χ hχ W
  have h2 := hb_l2c_master_unconditional χ hχ hz hlog hzx
  rw [← hWe, L2cCmain, ← hPe, show z0 z x = s from hs.symm,
    show Lwin x = Real.log (2 * x + 2) from rfl] at h2
  simp only [S1, S2, ← hΛe] at h1 h2
  refine ⟨h1, ?_⟩
  linear_combination h2

end Salt.Certs
