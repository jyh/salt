# Infinitely many n for which n(n + 2) has at most 20 prime factors

**Theorem.** There are infinitely many natural numbers n for which n(n + 2) has at most 20 prime factors, counted with multiplicity.

**Why this matters.** For n ≥ 2, the product n(n + 2) has at least two prime factors, and exactly two when n and n + 2 are both prime. So the twin prime conjecture is this statement with 2 in place of 20. [Chen's theorem](06-chen.md) is much stronger than the page's: there n is prime and n + 2 has at most two prime factors, so 20 becomes 3.

## Notation

Ω counts prime factors with multiplicity, and μ is Möbius's function. Take a real z ≥ exp(exp 50000). Let L = log z, let P be the product of all primes below z, and let N be z^{10.3} rounded up.

ω(d) is the number of residue classes n mod d with d | n(n + 2). It is multiplicative; ω(2) = 1, and ω(p) = 2 for odd primes p (the classes 0 and −2). Let W be the product of 1 − ω(p)/p over the primes p < z.

S is the number of n with 1 ≤ n ≤ N for which n(n + 2) has no prime factor below z.

## The proof

**1. It is enough that S > 0.** Take an n counted by S. All prime factors of n(n + 2) are at least z, so

  z^{Ω(n(n+2))} ≤ n(n + 2) ≤ N(N + 2) ≤ z^{20.95} < z^{21},

and Ω(n(n + 2)) ≤ 20. Also n(n + 2) ≥ 3 has some prime factor q ≥ z, and q divides n or n + 2, so n ≥ z − 2. Since z can be as large as we like, there are infinitely many such n.

**2. Counting multiples.** For d ≥ 1, the number of n ≤ N with d | n(n + 2) is Nω(d)/d + r(d), with |r(d)| ≤ ω(d).

**3. Brun's truncation.** The sum of μ(d) over all d dividing both P and n(n + 2) is 1 if n is counted by S, and 0 if not. But P has too many divisors for the errors r(d), so keep only some d. Put

  z_k = z^{exp(−kΛ)}, with Λ = ¼(1 − 120/log L),

and let r ≥ 1 be the first k with z_k ≤ 2. Call d | P *admissible* if for every k ≥ 1 it has at most 2k + 1 prime factors p ≥ z_k. The sum over admissible d is still at most the full sum. To see this when P and n(n + 2) have a common prime factor, let p be the smallest one, and pair each t not divisible by p with pt. As μ(pt) = −μ(t), a pair matters only if t is admissible and pt is not. But then pt has exactly 2k + 2 prime factors for some k. So t has an odd number of them, and the pair adds μ(t) = −1. (This is the argument of step 1 of [the linear sieve](05-linear-sieve.md).) Hence

  S ≥ N · ∑ μ(d)ω(d)/d − ∑ ω(d), both sums over admissible d.

**4. The main term is at least (9/10)NW.** Over all d | P the first sum would be exactly W. The loss is exactly a sum of nonnegative terms, one for each prime p < z and each admissible t with all its primes above p for which pt is not admissible. If z_k ≤ p < z_{k−1}, then pt has exactly 2k + 2 prime factors, all in [z_k, z). For numbers x_p ≥ 0, the sum of all products of j different x_p is at most (∑ x_p)^j/j!, because if we multiply out the power, each such product occurs j! times. With x_p = ω(p)/p, the loss is at most

  W · ∑_{k ≤ r} (W_k/W) · (∑_{z_k ≤ p < z} ω(p)/p)^{2k+2}/(2k + 2)!,

where W_k is the product W over the primes below z_k only. The input about primes is an estimate of Mertens' kind, also proved in salt:

  ∑_{w ≤ p < z} 1/p ≤ log(log z/log w) + 19/log w, for 2 ≤ w ≤ z.

It gives W_k/W ≤ e^{k/2}, and so the inner sum over p is at most k/2. (Λ is a little below ¼ to make room for the error 19/log w.) Comparison with a geometric series shows that the whole sum over k is less than 1/10.

**5. W is not too small.** The same estimate from w = 2 gives W ≥ e^{−70}/L².

**6. The error is smaller.** An admissible d has at most three prime factors from [z₁, z), then at most two more for each further step down. This gives

  ∑ ω(d) ≤ (1 + 2π(z))³ · ∏_{1 ≤ k < r} (1 + 2π(z_k))².

Here π(x) ≤ x + 1 is enough. The exponents of the z_k form a geometric series, so the bound is at most 125 · 25^{r−1} · z^{3 + 2/(e^Λ − 1)}. The last exponent is at most 10.2, and 25^{r−1} is at most a constant times a fixed power of L.

**7. Compare.** The main term is at least (9/10)e^{−70} z^{10.3}/L², which for z ≥ exp(exp 50000) is larger than the error, so S > 0. ∎

*Where 20 comes from.* N must exceed the error bound, about z^{10.2}. So n(n + 2) can be larger than z^{20}, but it stays below z^{21}.

## What the hypotheses do

There are none. The proof uses two facts about n(n + 2):

- **ω(p) < p for every prime p.** Otherwise W = 0 and the sieve gives nothing. For n(n + 1) this happens at p = 2.
- **ω(p) ≤ 2.** Steps 4, 5 and 6 use it.

## What is not covered

- No count of such n up to x.
- Nothing about n or n + 2 being prime.
- The best number: Chen's theorem gives 3 in place of 20.

## Where to find each step in Lean

All in `Salt/BrunLower/`, except step 2.

| Step | File | Name |
|---|---|---|
| 1, 7 | `TwinInstance.lean` | `twin_survivor`, `crux_numeric` |
| 2 | `Salt/Brun/M2.lean` | `progression_count_bound` |
| 3 | `Defs.lean`, `Pointwise.lean` | `chi`, `isLowerMoebius_moebius_chiTwo` |
| 4 | `Lemma3.lean`, `BlockDecomp.lean`, `MainTerm.lean` | `master_signed`, `forcing`, `esymm_le`, `blockTail_le` |
| 4, the primes | `MertensWindow.lean`, `MertensDischarge.lean` | `sum_inv_le_of_prime_window`, `hMert_twin` |
| 5 | `TwinInstance.lean` | `W_twin_ge` |
| 6 | `Remainder.lean`, `TwinInstance.lean` | `remainder_prod_bound`, `remainder_upper` |
| 3, 4, 6 together | `Pair.lean` | `brun_lower` |

`brun_lower` is a general lower-bound sieve, used here with b = 2, λ = ¼ and A = 2. The files follow Halberstam and Richert, *A new look at Brun's sieve* (1971).

## The Lean statement

```lean
theorem twin_almost_prime :
    {n : ℕ | ArithmeticFunction.cardFactors (n * (n + 2)) ≤ 20}.Infinite
```

`cardFactors` is mathlib's Ω, with multiplicity. In Lean, Ω(0) = 0, so n = 0 is in the set too; for infinitely many n this does not matter. The page's claim and the Lean agree.
