# Selberg's constant for twin primes

**Theorem.** Let π₂(N) be the number of primes p ≤ N for which p + 2 is also prime, and let

  Π₂ = ∏_{p > 2} (1 − 1/(p − 1)²), over all odd primes p.

For every ε > 0 there is an N₀ such that for all whole N ≥ N₀

  π₂(N) ≤ (16 Π₂ + ε) N/(log N)².

**Why this matters.** Hardy and Littlewood conjectured that π₂(N) is asymptotic to 2Π₂ N/(log N)². So the bound is about 8 times the expected number. It does not say that there are infinitely many twin primes.

## Notation

Let θ be the smaller of 1/10 and ε/1000. Let z be N^{(1−θ)/2} rounded down, and z′ = z/2 rounded down. Ω(n) is the number of prime factors of n with multiplicity, ω(n) without, and τ(n) is the number of divisors. The main sum is

  M(x) = ∑ g(ℓ) over odd squarefree ℓ < x, with g(ℓ) = ∏_{p | ℓ} 2/(p − 2).

## The proof

**1. Selberg's sieve.** Sift the numbers n(n + 2), n ≤ N, by the primes up to z, with level y = N^{1−θ}. As in steps 1 to 3 of [the last page](02-twin-count.md),

  π₂(N) ≤ N/S + E + z + 1,

where S is the sum of g(ℓ) over squarefree ℓ with all primes ≤ z and ℓ² ≤ y, and g(2) = 1. The error E is at most the sum of 6^{ω(d)} over squarefree d ≤ y.

**2. The error, at a level near N.** That sum is at most y(1 + log y)⁶. The reason: as y/d ≥ 1, the sum is at most y ∑ 6^{ω(d)}/d. For squarefree d, (k + 1)^{ω(d)} is the sum of k^{ω(e)} over the divisors e of d. Write d = ef. Then to replace k by k + 1 in ∑ k^{ω(d)}/d costs at most a factor ∑_{f ≤ y} 1/f ≤ 1 + log y. Six such steps lead from k = 0 to k = 6. So E + z + 1 is at most a constant times N^{1−θ}(1 + log N)⁶, and this is below (ε/2) N/(log N)² for large N.

**3. Even ℓ count too.** As g(2) = 1, g(2ℓ) = g(ℓ) for odd ℓ. The odd ℓ < z give M(z), and the 2ℓ with ℓ < z′ give M(z′). So S ≥ M(z) + M(z′).

**4. The main sum.** For every η > 0 and all large x,

  M(x) ≥ (1 − η)(log x)²/(8Π₂).  (∗)

- *(a) To 2^Ω.* As in step 5 there, M(x) ≥ ∑ 2^{Ω(n)}/n over odd n < x.
- *(b) Split off τ.* For odd n, 2^{Ω(n)} = ∑_{m | n} β(m) τ(n/m). Here β is multiplicative, with β(p) = 0 and β(p^k) = 2^{k−2} for k ≥ 2. So β ≥ 0. (At one prime: 1/(1 − 2u) = (1 + u²/(1 − 2u)) · 1/(1 − u)². The coefficients of uᵏ are 2ᵏ on the left, and β(pᵏ) and τ(pᵏ) = k + 1 in the two factors on the right.) *Example:* for n = 27 we get 8 = β(1)τ(27) + β(3)τ(9) + β(9)τ(3) + β(27)τ(1) = 4 + 0 + 2 + 2.
- *(c) The part with τ.* Let D(t) = ∑ 1/(ab) over odd a, b with ab ≤ t, and H(t) = ∑ 1/a over odd a ≤ t. H(t) is (log t)/2 up to a bounded error. So H(t/a) ≥ H(t) − H(a) − 3, and D(t) = ∑ H(t/a)/a is at least H(t)² − 3H(t) − ∑ H(a)/a. The last sum is half of H(t)² + ∑ 1/a². The result is D(t) ≥ (log t)²/8 − 6(log t + 1).
- *(d) The part with β.* For odd p the full series is

    ∑_k β(p^k)/p^k = 1 + 1/(p(p − 2)) = 1/(1 − 1/(p − 1)²).

  The product over odd p is 1/Π₂: this is where Π₂ comes in. Finitely many primes and powers come as close as we like, so there is an odd R with ∑_{m | R} β(m)/m ≥ (1 − η/2)/Π₂.
- *(e) Together.* All terms are ≥ 0, so keep only the m that divide R: M(x) ≥ ∑_{m | R} (β(m)/m) D(⌊(x − 1)/m⌋). As R is fixed, every D here is at least (log x)²/8 − O(log x), and (∗) follows.

**5. Put in z.** For large N, log z′ ≥ (1 − θ) · ((1 − θ)/2) log N. With (∗) for η = θ,

  S ≥ 2 · (1 − θ)(log z′)²/(8Π₂) ≥ (1 − θ)⁵ (log N)²/(16Π₂).

So N/S ≤ (1 − θ)^{−5} · 16Π₂ N/(log N)². As Π₂ < 1 and θ ≤ ε/1000, this is at most (16Π₂ + ε/2) N/(log N)². The other ε/2 is step 2. ∎

### Where the 16 comes from

For small θ, S is at least about (log N)²/(16Π₂), and 1/16 = 2 · 1/4 · 1/8.

- **1/8** is in (∗): 1/2 from the condition ab ≤ t, times 1/2 for each of a and b, as they are odd.
- **1/4** is (1/2)²: log z is about half of log N, since ℓ² ≤ y.
- **2** is step 3: odd and even ℓ. Without the even ones the same proof gives 32Π₂.

## What the hypotheses do

- **ε > 0.** The proof needs θ > 0: for θ = 0 the bound of step 2 is N(1 + log N)⁶, which is too large.
- **N large.** Used in step 2, in (∗), and in step 5.

## What is not covered

- **The threshold.** N₀ depends on ε, and the proof gives no value for it.
- **Better constants.** A comment in the Lean file names a bound with 8Π₂, due to Bombieri and Davenport. It is not proved there.
- **The conjecture**, and any lower bound for π₂(N).

## Where to find each step in Lean

In `Salt/HardyLittlewood/Selberg16/`, except (a) (`Selberg16.lean`, beside that folder) and `sum_six_pow_omega_le` (`Sharp.lean`, there too).

| Step | Name |
|---|---|
| 1 | `N5_2_sel` |
| 2 | `sum_six_pow_omega_le`, `selErrorSum_le`, `twin_le_sel` |
| 3 | `selbergBoundingSum_sel_ge` |
| 4 (a), (b), (c), (d) | `mainTermSum_ge_oddOmegaSum`, `pow2Omega_eq_sum`, `oddDivSum_ge`, `betaSum_ge` |
| 4 (e) | `oddOmegaSum_ge_conv`, `mainTermSum_lower` |
| 5 | `crown_of_mean`, `twinCounting_upper_selberg` |

## The Lean statement

```lean
def twinPrimeCounting (n : ℕ) : ℕ :=
  Nat.count (fun p => p.Prime ∧ (p + 2).Prime) (n + 1)

abbrev PrimesGt2 : Type := {p : ℕ // p.Prime ∧ 2 < p}

noncomputable def twinC2 : ℝ :=
  ∏' p : PrimesGt2, (1 - ((((p : ℕ) : ℝ) - 1) ^ 2)⁻¹)

noncomputable def Pi2 : ℝ := Salt.TwinBar.twinC2

theorem twinCounting_upper_selberg {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (twinPrimeCounting N : ℝ) ≤ (16 * Pi2 + ε) * N / (Real.log N) ^ 2
```

`∀ᶠ N in atTop` means "for all N from some N₀ on". Lean gives a value to a product even if it does not converge; that this one converges is proved (`pi2_multipliable`). The page and the Lean agree.
