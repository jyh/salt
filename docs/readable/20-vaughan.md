# Vaughan's identity

Λ is the von Mangoldt function: Λ(n) = log p if n is a power of the prime p (p, p², …), and 0 if not. μ is the Möbius function.

**Theorem.** Let U, V ≥ 1 and n > V. Then

  Λ(n) = ∑_{d | n, d ≤ U} μ(d) log(n/d)  (S₁)
    − ∑_{d | n, d ≤ U} ∑_{c | n/d, c ≤ V} μ(d) Λ(c)  (S₂)
    + ∑_{d | n, d > U} ∑_{c | n/d, c > V} μ(d) Λ(c)  (S₃)

**Why this matters.** One wants to bound sums ∑ Λ(n) f(n), for example over primes with f(n) = e(nα). Λ itself has no structure that helps. In S₁ and S₂ one variable is short (d ≤ U, or dc ≤ UV) and the rest runs over a long interval on which f can be summed: "Type I". In S₃ both d and c are large, and the sum is bilinear: "Type II". There the Cauchy–Schwarz inequality removes one of the two factors μ(d) and Λ(c), of which we know little. If we then multiply out the square, the other factor stands outside, and the inner sums contain only values of f.

## Two facts

- log m = ∑_{c | m} Λ(c). (Write m as a product of prime powers.)
- Turned round by Möbius inversion: Λ(n) = ∑_{d | n} μ(d) log(n/d).

Nothing else about Λ is used, and nothing about primes.

## The proof

Put the first fact into the second:

  Λ(n) = ∑_{d | n} μ(d) ∑_{c | n/d} Λ(c).  (1)

So Λ(n) is the sum of μ(d)Λ(c) over all pairs (d, c) with dc | n. Cut the pairs by the size of c.

**The pairs with c ≤ V give 0.** Let Λ_V(c) be Λ(c) for c ≤ V and 0 for c > V. The pairs with c ≤ V give

  ∑_{d | n} μ(d) ∑_{c | n/d} Λ_V(c),

Here each Λ_V(c) is multiplied by the sum of μ(d) over all d dividing n/c. That sum is 1 if n/c = 1, and 0 if not. So only c = n is left, and the value is Λ_V(n). (This is Möbius inversion for the function Λ_V.) As n > V, this is 0. (In the language of Dirichlet convolution: μ ∗ (Λ_V ∗ 1) = Λ_V ∗ (μ ∗ 1) = Λ_V, since μ ∗ 1 is the unit.)

**So only the pairs with c > V are left.** Cut them by the size of d:

|  | c ≤ V | c > V |
|---|---|---|
| d ≤ U | S₂ | S₁ − S₂ |
| d > U | −S₂ | S₃ |

- For d > U, c > V we have S₃.
- For d ≤ U, all c together give S₁, by the first fact. Take away those with c ≤ V, which is S₂.

The right column is Λ(n) = S₁ − S₂ + S₃. (The left column adds up to 0, as we saw; the block with d > U, c ≤ V is never needed alone.) ∎

## What the hypotheses do

- **n > V** is used once, for Λ_V(n) = 0. For n ≤ V the same proof gives S₁ − S₂ + S₃ = Λ(n) − Λ_V(n) = 0.
- **U ≥ 1 and V ≥ 1** are not used. They are in the statement because that is how the identity is applied.

*A check.* n = p prime, 1 ≤ U < p, 1 ≤ V < p. S₁ has only d = 1: log p. S₂ has only d = 1, c = 1, and Λ(1) = 0. S₃ has only d = p, c = 1, but 1 is not greater than V. Total: log p.

*Another, where S₂ is not 0.* n = 6, U = V = 2. S₁ = log 6 − log 3 = log 2. In S₂ the only term that is not 0 is d = 1, c = 2: log 2. S₃ has no terms, because for d = 3 and d = 6 every c is at most 2. Total: 0 = Λ(6).

## What is not covered

The theorem is the identity alone. That S₁, S₂ and S₃ are small for a given f is a separate matter, and depends on f. Vaughan's identity is often written with a fourth term, for the n ≤ V; here n > V.

## Where to find each step in Lean

`Salt/LS/Vaughan.lean`. Λ_V is `cutΛ`; that the left column gives 0 is `sum_small_eq_zero`. The theorem is `vaughan`. In its proof (1) is `over_all`; `over_large` says that only the c > V are left; `first_sub_second` shows that S₁ − S₂ is the sum over d ≤ U, c > V; and `third` does the same for S₃ and d > U. `vaughan_sum` is the identity multiplied by any weight f(n) and summed over V < n ≤ x.

## The Lean statement

```lean
theorem vaughan {U V : ℕ} (_hU : 1 ≤ U) (_hV : 1 ≤ V) {n : ℕ} (hn : V < n) :
    Λ n
      = (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      - (∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
            (μ d : ℝ) * Λ c)
      + (∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
            (μ d : ℝ) * Λ c)
```

`n.divisors.filter (· ≤ U)` is the set of divisors of n up to U. The page's theorem and the Lean agree.
