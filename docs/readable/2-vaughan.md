# Vaughan's identity

Λ is the von Mangoldt function: Λ(n) = log p if n is a power of the prime p (p, p², …), and 0 if not. μ is the Möbius function.

**Theorem.** Let U, V ≥ 1 and n > V. Then

  Λ(n) = ∑_{d | n, d ≤ U} μ(d) log(n/d)  (S₁)
    − ∑_{d | n, d ≤ U} ∑_{c | n/d, c ≤ V} μ(d) Λ(c)  (S₂)
    + ∑_{d | n, d > U} ∑_{c | n/d, c > V} μ(d) Λ(c)  (S₃)

**What it is for.** One wants to bound sums ∑ Λ(n) f(n), for example over primes with f(n) = e(nα). Λ itself has no structure that helps. In S₁ and S₂ one variable is short (d ≤ U, or dc ≤ UV) and the rest runs over a long interval on which f can be summed: "Type I". In S₃ both d and c are large, and the sum is bilinear, so that the Cauchy–Schwarz inequality applies: "Type II".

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

which is Möbius inversion applied to the function Λ_V: the value is Λ_V(n). As n > V, this is 0. (In the language of Dirichlet convolution: μ ∗ (Λ_V ∗ 1) = Λ_V ∗ (μ ∗ 1) = Λ_V, since μ ∗ 1 is the unit.)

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

*A check.* n = p prime, U < p, 1 ≤ V < p. S₁ has only d = 1: log p. S₂ has only d = 1, c = 1, and Λ(1) = 0. S₃ has only d = p, c = 1, but 1 is not greater than V. Total: log p.

## Where to find each step in Lean

`Salt/LS/Vaughan.lean`. Λ_V is `cutΛ`; the left column is `sum_small_eq_zero`. The theorem is `vaughan`; in its proof, (1) is `over_all`, "only c > V is left" is `over_large`, and the two entries of the right column are `first_sub_second` and `third`. `vaughan_sum` is the identity multiplied by any weight f(n) and summed over V < n ≤ x.
