# Vinogradov's three-primes theorem

**Theorem.** There is an N₀ such that every odd N > N₀ is a sum of three primes. (The primes may be equal.)

**Why this matters.** Goldbach's problem for odd numbers asks for this for every odd N > 5. The theorem gives it for all but finitely many.

The proof is the circle method. It gives no value for N₀: several constants in it are only shown to exist.

## Notation

e(x) = exp(2πix); L = log N; Λ is the von Mangoldt function (log p at the powers of a prime p, else 0); μ is Möbius's and φ Euler's function.

- S(α) = ∑_{n ≤ N} Λ(n) e(nα), and v(β) = ∑_{n ≤ N} e(nβ), the same without the primes. Both sums begin at n = 1.
- R(N) = ∑ Λ(n₁)Λ(n₂)Λ(n₃) over all n₁ + n₂ + n₃ = N: the number of representations, with weights.
- P = L¹⁰, rounded down.

**The plan:** show R(N) ≥ cN² for large odd N, with some c > 0. Then conclude that N is a sum of three primes.

## The proof

**1. The count is an integral.** R(N) = ∫ S(α)³ e(−Nα) dα over any interval of length 1. To see this, multiply out S³. The integral of e((n₁ + n₂ + n₃ − N)α) is 1 if n₁ + n₂ + n₃ = N, and 0 if not. We take (P/N, 1 + P/N].

**2. Major and minor arcs.** The major arcs are the intervals of radius P/N about the fractions a/q with 1 ≤ a ≤ q ≤ P in lowest terms. The minor arcs are the rest. Two different fractions are at least 1/P² apart, so the arcs are disjoint when 2P/N < 1/P², that is 2P³ < N. They lie in the interval chosen in step 1, with none cut at an end; for that 2P² < N is enough. (In [0, 1] the arc about 1 would be cut.)

**3. The minor arcs are small.** There |S(α)| ≤ K(2N/√P + N^{7/8})L³: this is Vinogradov's estimate, taken from elsewhere. In words: if α is not near a fraction with a small denominator, the numbers e(pα) point in many directions and largely cancel. And ∫|S|² = ∑ Λ(n)² ≤ C·N·L, by multiplying out as in step 1 (Parseval). So

  |∫_minor S³ e(−Nα)| ≤ sup_minor |S| · ∫|S|² ≤ KC(2N²L⁴/√P + N^{15/8}L⁴).

As √P is about L⁵, this is small against N².

*This is why three primes and not two.* Of the three factors S, one gives the supremum and two give Parseval. With two factors none is left for the supremum, and ∫|S|², about N·L, is already larger than the main term, which would be about N.

**4. One major arc.** Near a/q the primes are spread evenly over the classes prime to q (the Siegel–Walfisz theorem, taken from elsewhere). So S(a/q + β) = (μ(q)/φ(q)) v(β) + O(N/L³⁴). The factor comes about like this: each of the φ(q) classes r prime to q has the share 1/φ(q), and the numbers e(ar/q) over these r add up to μ(q). (*Example:* for q = 3, e(1/3) + e(2/3) = −1 = μ(3). For q = 4, i + (−i) = 0 = μ(4).) Cube this. The integral over the arc is

  (μ(q)/φ(q))³ e(−Na/q) · J + O(PN²/L³²), J = ∫_{|β| ≤ P/N} v(β)³ e(−Nβ) dβ.

There are at most P² arcs, so the errors add up to O(P³N²/L³²) = O(N²/L²).

**5. Add up the arcs.** For fixed q the phases e(−Na/q), over a prime to q, add up to the Ramanujan sum c_q(N) (replace a by q − a). And μ³ = μ. So the main terms give

  J · ∑_{q ≤ P} μ(q) c_q(N)/φ(q)³.

**6. Complete the sum and the integral.** If β ran over a whole period, J would count the ways to write N = n₁ + n₂ + n₃ with positive whole numbers, which is C(N − 1, 2), about N²/2. Cutting at P/N costs O(N²/P²). The sum over all q is the *singular series* 𝔖(N). Its term at q is at most μ(q)²/φ(q)² in size, whatever N is, and the sum of these converges. So the part with q > P tends to 0 as P grows, uniformly in N. No rate is needed, since we only want large N.

**7. The balance.** If q₁ and q₂ have no common factor, the term of the singular series at q₁q₂ is the product of the terms at q₁ and q₂. So 𝔖(N) is a product over the primes p. The factor is 1 − 1/(p − 1)² if p divides N, and 1 + 1/(p − 1)³ if not. For even N the factor at 2 is 0. **For odd N** it is 2, and the whole product is at least a constant c₀ > 0. This is the only place where N odd is used. Now measure everything by c₀N²:

- the main term 𝔖(N)·C(N − 1, 2) is at least 1/2 − 1/16 = 7/16;
- five errors are each at most 1/16 for large N: the major arcs (step 4), the two parts of the minor arcs (step 3), the cut integral and the cut series (step 6).

So R(N) ≥ (7/16 − 5/16) c₀N² = (c₀/8)N².

**From R(N) to primes.** R(N) counts prime powers too. The triples with a proper prime power (p², p³, …) in them weigh at most CN^{3/2}L³ together, since there are few such powers. For large N this is less than (c₀/8)N². So some triple consists of primes. ∎

## Why P is a power of log N, and which one

P must be large for the minor arcs: 2N²L⁴/√P is small against N² only if P is more than L⁸.

For the major arcs, the error P³N²/L³² must be small too. With the exponent 34 of step 4 this holds for P below L^{32/3}, and L¹⁰ is below it. But that is no limit of the method: the Siegel–Walfisz theorem gives step 4 with any exponent in place of 34, so any fixed power of L above the 8th would do, with 34 raised to match. What the method does need is that P is at most *some* fixed power of L, because the Siegel–Walfisz theorem speaks only of such q.

## What the hypotheses do, and what is not covered

- **N odd**: only in step 7. For even N the main term is 0 and the proof says nothing. (An even N that is a sum of three primes is 2 plus a sum of two, which is Goldbach's problem for two primes.)
- **N > N₀**: to keep the major arcs apart (step 2), to make the errors small (steps 3, 4, 6 and 7), and at the end, for the prime powers. Steps 1 and 5 hold for every N.
- **Not covered:** a value for N₀; the small odd N; the asymptotic formula for the number of representations (the proof gives only a lower bound); three different primes.

## Where to find each step in Lean

`Salt/ThreePrimes/Assembly.lean`, in the same order:

| Step | Name |
|---|---|
| 1 | `weightedCount_eq_window` |
| 2 | `integral_window_split` |
| 3 | `norm_integral_minorArcs_le` |
| 4 | `norm_majorArc_integral_sub_le` |
| 5 | `sum_phases_eq_ramanujanSum`, `sum_arcIndex_main` |
| 6 | `tendsto_singular_tail`, `norm_singularTail_le` |
| 1 to 6 together | `weightedCount_ge_main_sub_errors` |
| 7 | `count_lower_of_bounds` (the five errors), `weightedCount_lower` |
| the end | `three_primes` |

Some names have a twin that ends in `_of_SW`. The twin has the Siegel–Walfisz theorem as a hypothesis, so that one can see where it is used (in step 4 only). The names without the ending put in its proof. `three_primes` has no hypothesis that is not proved.

## The Lean statement

```lean
theorem three_primes :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → Odd N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N
```

The page's theorem and the Lean agree.
