# How many twin primes there can be

**Theorem.** Let π₂(x) be the number of primes p ≤ x for which p + 2 is also prime. There are constants C and x₀ with

  π₂(x) ≤ C x/(log x)²  for all real x ≥ x₀.

**Why this matters.** The number of all primes up to x is about x/log x. So the theorem says that among the primes, those with p + 2 prime have density zero. It is what [Brun's theorem](01-brun.md) needs. It does not say that there are infinitely many such p.

## Notation

N is a whole number. y = N^{1/5}, z = N^{1/10} rounded down, and P is the product of all primes ≤ z. A number is *squarefree* if no prime divides it twice. ω(n) is the number of different primes dividing n, Ω(n) the number of prime factors counted with multiplicity, and τ(n) the number of divisors.

## The proof

**1. From primes to a sifted set.** Let p be counted by π₂(N). If p > z, no prime up to z divides p(p + 2), so p(p + 2) is coprime to P. At most z + 1 of the p are ≤ z. So

  π₂(N) ≤ A + z + 1, where A is the number of n ≤ N with n(n + 2) coprime to P.

**2. Counting multiples.** Let ρ(d) be the number of classes n mod d with n(n + 2) ≡ 0. Then ρ(2) = 1, and ρ(p) = 2 for odd primes p (the classes 0 and −2). If d and e have no common factor, then ρ(de) = ρ(d)ρ(e). The reason is the Chinese remainder theorem: one class mod d and one class mod e, taken together, are exactly one class mod de. (*Example:* 0 and 1 mod 3, with 0 and 3 mod 5, give four classes mod 15: 0, 3, 10 and 13.) The number of n ≤ N with d | n(n + 2) is Nρ(d)/d + r_d, where |r_d| ≤ ρ(d) ≤ 2^{ω(d)} for squarefree d.

**3. Selberg's sieve.** Take real weights w_d for d | P, with w₁ = 1 and w_d = 0 when d² > y. The square of the sum of w_d over all d dividing both P and n(n + 2) is never negative, and it is 1 when n(n + 2) is coprime to P. So A is at most the sum of these squares over n ≤ N. Multiply out and use step 2. The main term is then N times a quadratic expression in the weights. Selberg chose the weights that make this expression small: its value becomes 1/S, with the S below. They also satisfy |w_d| ≤ 1. The result is

  A ≤ N/S + ∑_{d | P, d ≤ y} 3^{ω(d)} |r_d|, S = ∑_{ℓ | P, ℓ² ≤ y} g(ℓ).

Here g is multiplicative, with g(2) = 1 and g(p) = 2/(p − 2) for odd p. The 3^{ω(d)} counts the pairs d₁, d₂ with least common multiple d: each prime of d divides d₁ only, or d₂ only, or both. The sieve theorem is proved in salt; mathlib has the set-up.

**4. The error is small.** By step 2 it is at most the sum of 6^{ω(d)} over squarefree d ≤ y. As 6 ≤ p³ for every prime p, 6^{ω(d)} ≤ d³. And d ≤ y gives d < (z + 1)². So the error is at most (z + 1)⁸ ≤ 256 N^{4/5}.

**5. S is large.** All terms of S are positive. Keep only the odd squarefree ℓ < z. For odd p, 2/(p − 2) is the geometric series 2/p + (2/p)² + … . Multiply out over the primes p | ℓ: g(ℓ) is the sum of 2^{Ω(m)}/m over all m with exactly the same primes as ℓ. Each odd m < z occurs for some ℓ ≤ m. So

  S ≥ ∑_{m < z, m odd} 2^{Ω(m)}/m ≥ ∑_{m < z, m odd} τ(m)/m ≥ (∑_{a < s, a odd} 1/a)²,

where s is √z rounded down. The second step is τ(m) ≤ 2^{Ω(m)}. For the third, multiply out: a pair (a, b) gives an odd m = ab < z, and each m comes from at most τ(m) pairs. The last sum is about half of log √z, and at least (log z)/8 for z ≥ 100. So S ≥ (log z)²/64.

**6. Together.** For N ≥ 2¹⁰⁰, log z ≥ (log N)/20, so N/S ≤ 25600 N/(log N)². For large N the error 256 N^{4/5} and the term z + 1 are each at most N/(log N)². So π₂(N) ≤ 25700 N/(log N)² for all large N.

**7. Real x.** π₂(x) = π₂(N) with N = x rounded down. For x ≥ 4, N > x/2 and log N ≥ (log x)/2, so N/(log N)² ≤ 4x/(log x)². The theorem holds with C = 4 · 25700. ∎

## What the hypotheses do

Only one: x is large. At x = 1 the right side has no meaning, since log 1 = 0. The proof uses it in steps 6 and 7.

The square of the logarithm comes from ρ(p) = 2, that is, from asking for two primes at once: this 2 puts 2^{Ω(m)}, and then τ(m), into step 5.

## What is not covered

- **A good constant.** [The next page](03-twin-selberg.md) gets below 16 with the same sieve and more care.
- **The threshold.** The proof gives no value for x₀.
- **Any lower bound** for π₂(x).

## Where to find each step in Lean

| Step | File in `Salt/Brun/` | Name |
|---|---|---|
| 1 | `Sieve.lean` | `twin_count_le_siftedSum` |
| 2 | `M2.lean` | `rho_odd_prime`, `rho_mul_of_coprime`, `progression_count_bound` |
| 3 | `SelbergPort.lean` | `selberg_bound_simple` |
| 4 | `M5Assembly.lean` | `guardedErrorSum_le` |
| 1 to 4 together | `M5Assembly.lean` | `N5_2` |
| 5 | `M3Expansion.lean`, `M3.lean`, `M5Assembly.lean` | `nuStar_sum_le_gTwin_sum`, `N3_4`, `selbergBoundingSum_ge_log_sq` |
| 6 | `M5BigO.lean` | `nat_absorb` |
| 7 | `M5BigO.lean` | `floor_ratio_isBigO`, `N5_3` |

`SelbergPort.lean` is adapted from Arend Mellendijk's SelbergSieve project, as its header says.

## The Lean statement

```lean
def twinPrimeCounting (n : ℕ) : ℕ :=
  Nat.count (fun p => p.Prime ∧ (p + 2).Prime) (n + 1)

def TwinCountingBigO : Prop :=
  (fun x : ℝ => (twinPrimeCounting ⌊x⌋₊ : ℝ)) =O[atTop] fun x => x / Real.log x ^ 2

theorem N5_3 : TwinCountingBigO
```

`Nat.count … (n + 1)` counts the p with 0 ≤ p ≤ n; ⌊x⌋₊ is x rounded down; `=O[atTop]` says that some C and x₀ exist as in the theorem. The page and the Lean agree. The constant is not in this statement: 25700, for whole N, is in `nat_absorb`, and 4 · 25700 can only be read off the proof.
