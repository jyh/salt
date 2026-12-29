# Bounded gaps between primes

**Theorem.** There is a natural number C such that for every natural number N there are two different primes p, q > N with |q − p| ≤ C.

So some C exists; no value is given. (Pages [27](27-gaps-600.md) and [28](28-gaps-270.md) give 600 and 270.)

**Why this matters.** The average gap between primes near x is about log x, which grows without bound. Yet infinitely many gaps stay below one fixed number. The proof is Maynard's sieve, which pages 27, 28 and [29](29-gaps-12.md) use again.

## Notation

φ is Euler's function and μ is Möbius's. π(x) counts the primes up to x, and π(x; q, a) those that are ≡ a (mod q). [d, e] is the least common multiple.

- h₁, …, h_k are the first k primes above k. This tuple is *admissible*: for each prime p, some class mod p contains no hᵢ. (For p ≤ k the class 0; for p > k there are fewer hᵢ than classes.)
- D = k³ (for k ≥ 20 this is at least every hᵢ), and W is the product of the primes up to D.
- ν is a class mod W with every ν + hᵢ prime to W. It exists: as the tuple is admissible, there is a class that will do for each prime p ≤ D, and by the Chinese remainder theorem one ν is in all these classes at once. (*Example* with small numbers: for 5, 7, 11 and the primes 2, 3, 5, take ν = 6 mod 30. Then ν + hᵢ is 11, 13, 17, and all three are prime to 30.)
- The window is the set of n in (N, 64N] with n ≡ ν (mod W).

## The proof

**1. Two sums.** Give each n in the window a weight w(n) ≥ 0. Put

  S₁ = ∑ w(n), S₂⁽ᵐ⁾ = ∑ w(n)·[n + h_m is prime].

If ∑_m S₂⁽ᵐ⁾ > S₁, some n has two primes among the n + hᵢ. They are different, above N, and at most D apart. So it is enough to fix k and prove S₁ < ∑_m S₂⁽ᵐ⁾ for arbitrarily large N. Then C = D will do.

**2. The weights.** Let 𝒟 be the set of k-tuples r = (r₁, …, r_k) of squarefree numbers, prime to each other and to W, with r₁⋯r_k < R. Take w(n) = (∑ λ_d)², summed over the d in 𝒟 with dᵢ | n + hᵢ for all i. A function y on 𝒟, ours to choose, defines the λ:

  λ_d = ∏ μ(dᵢ)dᵢ · ∑_{r : dᵢ | rᵢ} y(r)/∏φ(rᵢ).

**3. The sum S₁.** Expand the square, and for d, e in 𝒟 count the n in the window with [dᵢ, eᵢ] | n + hᵢ for all i.

- If a prime p divides dᵢ and eⱼ with i ≠ j, there is no such n: p would divide hᵢ − hⱼ, which is not 0 and is smaller than D < p.
- Otherwise all conditions together put n in one class mod W∏[dᵢ, eᵢ], and the count is 63N/(W∏[dᵢ, eᵢ]), up to a bounded error.

The quadratic form over all pairs is diagonal in y: ∑ λ_dλ_e/∏[dᵢ, eᵢ] = ∑ y(r)²/∏φ(rᵢ). Leaving out the pairs of the first kind changes it, for the y chosen below, by a proportion of at most 12k²/D, so at most doubles it. Hence

  S₁ ≤ 2·(63N/W)·∑ y(r)²/∏φ(rᵢ) + (an error of size R² times a power of log R).

**4. The sums S₂⁽ᵐ⁾.** If n + h_m is prime, then d_m = e_m = 1, as d_m < R ≤ N. The other conditions put n + h_m in one class mod q = W∏[dᵢ, eᵢ]. So the count is Δ_m/φ(q) plus an error, where Δ_m = π(64N + h_m) − π(N + h_m). The new form is diagonal too:

  ∑_u y⁽ᵐ⁾(u)²/∏g(uᵢ), over u in 𝒟 with u_m = 1, where g(p) = p − 2.

Here y⁽ᵐ⁾(u) is close to ∑_a y(u with a in place m)/φ(a). One coordinate is summed *before* squaring. That is where the sieve gains.

**5. The error: primes in progressions.** The moduli q are at most WR². Each comes from at most (3k)^{ω(q)} pairs, where ω(q) counts the primes dividing q. The [Bombieri–Vinogradov theorem](25-bombieri-vinogradov.md), at both ends of the window, bounds the sum of the errors over q ≤ N^{1/2}/(log N)^B by N over any chosen power of log N. The factor (3k)^{ω(q)} can be large. The Cauchy–Schwarz inequality splits the sum into two: one has the square of the factor, the other has no factor. In the first, a trivial bound for each error is enough, and it costs only a power of log N. In the second, Bombieri–Vinogradov saves any power of log N, and so it wins. We take R = ⌊N^{1/5}⌋, so WR² is within the range for large N.

**6. The choice of y.** Take a product, y(r) = ∏ f(rᵢ) on 𝒟, with

  f(r) = 1/(1 + k log k · log r/log R) for r < ⌊R^{T/k}⌋, else 0, where T = k^{1/8}/log k.

Let A = ∑ f(r)²/φ(r) and B = ∑ f(r)/φ(r), over squarefree r prime to W. The sum in step 3 is at most Aᵏ. For log k ≥ 300 and N large, the form in step 4, without the impossible pairs, is at least B²Aᵏ⁻¹/16. (The condition r₁⋯r_k < R costs little: the sum of the log rᵢ has its mean well below log R. Its variance is small, and by Chebyshev's inequality a quantity with small variance is rarely far from its mean.) And

  kB²/A ≥ (φ(W)/W)·log R·log k/2916.

Why log k: up to a common factor, A is like ∫₀ᵀ du/(1 + u log k)² ≤ 1/log k, and B like ∫₀ᵀ du/(1 + u log k) = log(1 + k^{1/8})/log k ≥ 1/8.

**7. The balance.** Chebyshev's bounds (in mathlib) give a c > 0 with π(64N) − π(N) ≥ cN/log N for large N. So Δ_m ≥ cN/(2 log N), and log R ≥ (log N)/6. So the main part of ∑_m S₂⁽ᵐ⁾ is at least (c log k/559872)·(N/W)Aᵏ, and that of S₁ is at most 126(N/W)Aᵏ. Choose k with log k ≥ 300 and c log k ≥ 282175488 = 4 · 126 · 559872. Then the first is at least four times the second. For large N the errors on each side are at most 126N/W, and A ≥ 1. So S₁ ≤ 252(N/W)Aᵏ < 378(N/W)Aᵏ ≤ ∑_m S₂⁽ᵐ⁾. ∎

**What pages 27 to 29 change.** The plan of steps 1 to 5 stays. Now k is fixed, the tuple is narrow, R is larger, no constant factor is given away, and y(r) = F(log r₁/log R, …, log r_k/log R) with a polynomial F.

## What the hypotheses do

The theorem has none. C comes before N; and without "p, q > N" the primes 2 and 3 would do. Bombieri–Vinogradov is used in step 5 only; salt proves it from the [Siegel–Walfisz theorem](16-siegel-walfisz.md).

## What is not covered

- **A value of C.** The proof's C is k³, with k at least e^{282175488/c}.
- **How far to look.** Nothing bounds p in terms of N.
- **More than two primes** in a short interval.

## Where to find each step in Lean

In `Salt/Maynard/`, unless a path is given.

- Step 1: `sum_S2m_eq`, `exists_window_two_primes`, `bounded_gaps_reduces` (`Endgame`)
- Step 2: `weightSq` (`S1Bound`), `lam` (`Diagonal`)
- Step 3: `s1_diagonalisation` (`Diagonal`), `S1_le` (`S1Bound`)
- Step 4: `S2m_eq_sum_dd` (`S2Eh`), `lemma53_K` (`Complete`)
- Step 5: `compat_pair_fiber_le` (`S2FiberCount`), `lod_error_pow` (`LevelConsume`)
- Step 6: `yTensor` (`TensorA1`), `compatFrontier_holds` (`Complete`), `ratio_core_lower` (`RatioCore`)
- Step 7: `primes_in_interval_ge` (`ChebyshevInterval`), `win_core` (`Final`)
- All: `bounded_gaps_from_level` (`LevelConsume`), `bounded_gaps_unconditional` (`Salt/SW/Gate.lean`)

## The Lean statement

```lean
theorem bounded_gaps_unconditional :
    ∃ C : ℕ, ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧
      (q : ℤ) - (p : ℤ) ∈ Set.Icc (-(C : ℤ)) (C : ℤ)
```

`Set.Icc (-C) C` is the closed interval from −C to C, so the last condition is |q − p| ≤ C. The page's theorem and the Lean statement agree.
