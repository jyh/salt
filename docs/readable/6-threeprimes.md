# Vinogradov's three-primes theorem

**Theorem.** There is an N₀ such that every odd N > N₀ is a sum of three primes. (The primes may be equal.)

The proof is the circle method. It gives no value for N₀: several constants in it are only shown to exist.

## Notation

e(x) = exp(2πix); L = log N; Λ is the von Mangoldt function (log p at the powers of a prime p, else 0); μ is Möbius's and φ Euler's function.

- S(α) = ∑_{n ≤ N} Λ(n) e(nα), and v(β) = ∑_{n ≤ N} e(nβ), the same without the primes.
- R(N) = ∑ Λ(n₁)Λ(n₂)Λ(n₃) over all n₁ + n₂ + n₃ = N: the number of representations, with weights.
- P = L¹⁰, rounded down.

**The plan:** show R(N) ≥ cN² for large odd N, with some c > 0. Then conclude that N is a sum of three primes.

## The proof

**1. The count is an integral.** R(N) = ∫ S(α)³ e(−Nα) dα over any interval of length 1. We take (P/N, 1 + P/N].

**2. Major and minor arcs.** The major arcs are the intervals of radius P/N about the fractions a/q with 1 ≤ a ≤ q ≤ P in lowest terms. The minor arcs are the rest. Two different fractions are at least 1/P² apart, so the arcs are disjoint when 2P/N < 1/P², that is 2P³ < N. They lie in the interval chosen in step 1, with none cut at an end; for that 2P² < N is enough. (In [0, 1] the arc about 1 would be cut.)

**3. The minor arcs are small.** There |S(α)| ≤ K(2N/√P + N^{7/8})L³: this is Vinogradov's estimate, taken from elsewhere. And ∫|S|² = ∑ Λ(n)² ≤ C·N·L, by Parseval. So

  |∫_minor S³ e(−Nα)| ≤ sup_minor |S| · ∫|S|² ≤ KC(2N²L⁴/√P + N^{15/8}L⁴).

As √P is about L⁵, this is small against N².

*This is why three primes and not two.* Of the three factors S, one gives the supremum and two give Parseval. With two factors none is left for the supremum, and ∫|S|², about N·L, is already larger than the main term, which would be about N.

**4. One major arc.** Near a/q the primes are spread evenly over the classes prime to q (the Siegel–Walfisz theorem, taken from elsewhere). So S(a/q + β) = (μ(q)/φ(q)) v(β) + O(N/L³⁴). Cube this. The integral over the arc is

  (μ(q)/φ(q))³ e(−Na/q) · J + O(PN²/L³²), J = ∫_{|β| ≤ P/N} v(β)³ e(−Nβ) dβ.

There are at most P² arcs, so the errors add up to O(P³N²/L³²) = O(N²/L²).

**5. Add up the arcs.** For fixed q the phases e(−Na/q), over a prime to q, add up to the Ramanujan sum c_q(N) (replace a by q − a). And μ³ = μ. So the main terms give

  J · ∑_{q ≤ P} μ(q) c_q(N)/φ(q)³.

**6. Complete the sum and the integral.** If β ran over a whole period, J would count the ways to write N = n₁ + n₂ + n₃, which is C(N − 1, 2), about N²/2. Cutting at P/N costs O(N²/P²). The sum over all q is the *singular series* 𝔖(N). Its term at q is at most μ(q)²/φ(q)² in size, whatever N is, and the sum of these converges. So the part with q > P tends to 0 as P grows, uniformly in N. No rate is needed, since we only want large N.

**7. The balance.** 𝔖(N) is a product over the primes p: the factor is 1 − 1/(p − 1)² if p divides N, and 1 + 1/(p − 1)³ if not. For even N the factor at 2 is 0. **For odd N** it is 2, and the whole product is at least a constant c₀ > 0. This is the only place where N odd is used. Now measure everything by c₀N²:

- the main term 𝔖(N)·C(N − 1, 2) is at least 1/2 − 1/16 = 7/16;
- five errors are each at most 1/16 for large N: the major arcs (step 4), the two parts of the minor arcs (step 3), the cut integral and the cut series (step 6).

So R(N) ≥ (7/16 − 5/16) c₀N² = (c₀/8)N².

**From R(N) to primes.** R(N) counts prime powers too. The triples with a proper prime power (p², p³, …) in them weigh at most CN^{3/2}L³ together, since there are few such powers. For large N this is less than (c₀/8)N². So some triple consists of primes. ∎

## Why P is a power of log N, and which one

P must be large for the minor arcs: 2N²L⁴/√P is small against N² only if P is more than L⁸.

For the major arcs, the error P³N²/L³² must be small too. With the exponent 34 of step 4 this holds for P below L^{32/3}, and L¹⁰ is below it. But that is no limit of the method: the Siegel–Walfisz theorem gives step 4 with any exponent in place of 34, so any fixed power of L above the 8th would do, with 34 raised to match. What the method does need is that P is at most *some* fixed power of L, because the Siegel–Walfisz theorem speaks only of such q.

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
