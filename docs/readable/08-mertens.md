# Mertens' second theorem

**Theorem.** There are real numbers M and C ≥ 0 such that for every integer n ≥ 2

  |∑_{p ≤ n} 1/p − (log log n + M)| ≤ C / log n.

The sum runs over the primes p ≤ n, and log is the natural logarithm. M and C do not depend on n. The theorem does not say what M is.

**Why this matters.** The sum of 1/p over the primes diverges, and this says how fast: like log log n plus a constant, with an error that tends to 0. Sieve methods use such sums, because the sum of 1/p governs the product of the factors 1 − 1/p. The page on [the twin density](09-mertens-twin.md) rests on the same estimate.

## Notation

p is always a prime. Λ is the von Mangoldt function: log p at the powers p, p², p³, … of a prime p, else 0. For real t put S(t) = ∑_{p ≤ t} (log p)/p, and for t ≥ 2 put E(t) = S(t) − log t.

## The proof

**1. A formula for log N!.** We have log n = ∑_{d | n} Λ(d): if pᵏ is the exact power of p in n, the divisors p, p², …, pᵏ give k log p together. Summing over n ≤ N and exchanging the sums gives

  log N! = ∑_{d ≤ N} Λ(d) ⌊N/d⌋.

*Example.* For N = 4 the terms d = 2, 3, 4 give 2 log 2 + log 3 + log 2 = log 24, and 4! = 24.

**2. E is bounded below.** In step 1 use ⌊N/d⌋ ≤ N/d on the right and log N! ≥ N log N − N on the left (from Stirling's bound in mathlib). Divide by N:

  ∑_{d ≤ N} Λ(d)/d ≥ log N − 1.

This sum also contains the prime powers pᵏ with k ≥ 2. For one p they give at most ∑_{k ≥ 2} (log p)/pᵏ ≤ 2(log p)/p². And ∑_{2 ≤ m ≤ N} (log m)/m² ≤ 5/4, by comparison with an integral. So they give at most 5/2 in all, and S(N) ≥ log N − 7/2.

**3. E is bounded above.** Now use ⌊N/d⌋ ≥ N/d − 1 and log N! ≤ N log N. The −1 costs ∑_{d ≤ N} Λ(d), which is at most (log 4 + 4)N: this is Chebyshev's bound, taken from mathlib. So

  S(N) ≤ ∑_{d ≤ N} Λ(d)/d ≤ log N + log 4 + 4.

For real t ≥ 2 take N = ⌊t⌋. Then log N ≤ log t ≤ log N + 1/2. With steps 2 and 3 this gives −4 ≤ E(t) ≤ log 4 + 4, and so **|E(t)| ≤ 6 for all t ≥ 2**.

**4. Partial summation.** Write 1/p = (1/log p) · (log p)/p. The derivative of 1/log t is −1/(t log² t), and S(t) = 0 for t < 2. So for x ≥ 2

  ∑_{p ≤ x} 1/p = S(x)/log x + ∫₂ˣ S(t)/(t log² t) dt.

To see this, look at one prime p ≤ x. Its (log p)/p is counted in S(x), and in S(t) for t from p to x. So on the right it is multiplied by 1/log x + ∫ₚˣ dt/(t log² t) = 1/log p, and this makes it 1/p. Mathlib has this formula. Put S = log + E. The part with log can be integrated, because log log t has the derivative 1/(t log t):

  ∑_{p ≤ x} 1/p = 1 + E(x)/log x + log log x − log log 2 + ∫₂ˣ E(t)/(t log² t) dt.  (1)

**5. The constant.** For a ≥ 2 we have ∫_a^∞ dt/(t log² t) = 1/log a, since −1/log t is an antiderivative and tends to 0. As |E| ≤ 6, the integral in (1) converges absolutely when x → ∞. Define

  M = 1 − log log 2 + ∫₂^∞ E(t)/(t log² t) dt.

**6. The error.** Subtract log log n + M from (1) at x = n. What is left is

  E(n)/log n − ∫_n^∞ E(t)/(t log² t) dt.

The first term is at most 6/log n in size, since |E| ≤ 6. So is the second, by step 5 with a = n. So C = 12 will do. ∎

## What the hypotheses do

- **n ≥ 2.** At n = 1 we have log n = 0. Then log log n has no value, and the right side divides by 0.
- **M and C come before n.** One M and one C serve all n. If M could depend on n, the statement would be empty.
- **C ≥ 0** is no restriction. As log n > 0, the inequality itself forces it.

The theorem determines M. If M and M′ both satisfy it, with C and C′, then |M − M′| ≤ (C + C′)/log n for every n ≥ 2, so M = M′. This is the Lean lemma `mertens_M_unique`.

## What is not covered

- **The value of M.** The formula of step 5 is in the proof only. A later theorem, `mertens_second_sharp'`, says that M = γ − B, where γ is Euler's constant and B = ∑_p ∑_{k ≥ 2} 1/(k pᵏ).
- **The value of C.** The statement says only that some C exists. The theorem `mertens_second_sharp_real` states the 12, for all real t ≥ 2 in place of n.
- **A better error.** C/log n is not the true size of the error. The prime number theorem with an error term gives a smaller one (not in the Lean proof described here, which uses only Chebyshev's bound).

## Where to find each step in Lean

| Step | File | Name |
|---|---|---|
| 1 | `Salt/Maynard/Mertens.lean` | `sum_log_eq_sum_vonMangoldt_mul_div` |
| 2 | `Salt/BrunLower/MertensWindow.lean` | `sum_vonMangoldt_div_ge`, `sum_vonMangoldt_div_le_prime` |
| 3 | `Salt/Maynard/Mertens.lean` | `sum_log_div_prime_le` |
| 2 and 3 together | `Salt/BrunLower/MertensWindow.lean` | `abs_Sfun_sub_log_le` |
| 4 | `Salt/Mertens/Second.lean` | `sum_inv_eq` |
| 5 | the same | `integral_invtlogsq_Ioi`, `integrableOn_hInt_Ioi` |
| 6 | the same | `abs_tail_le`, `mertens_second_sharp` |

In Lean, S is `Sfun`, and E(t)/(t log² t) is `hInt`. The theorems about M = γ − B, about real t, and about uniqueness are in `Salt/Mertens/Third.lean`.

## The Lean statement

```lean
theorem mertens_second_sharp :
    ∃ M : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      |(∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (1:ℝ)/p)
        - (Real.log (Real.log n) + M)| ≤ C / Real.log n
```

`Finset.range (n+1)` is the set {0, 1, …, n}, so the sum is over the primes p ≤ n. The theorem at the top of the page and the Lean statement agree.
