# Brun's theorem

**Theorem.** The sum of 1/p over all primes p for which p + 2 is also prime converges.

(Each pair gives its smaller member only: 1/3 + 1/5 + 1/11 + 1/17 + … . With 1/(p + 2) added the sum converges too, since 1/(p + 2) < 1/p.)

**Why this matters.** The sum of 1/p over all primes diverges, so twin primes are much rarer than primes. The theorem does not say whether there are infinitely many: if there were only finitely many, it would be trivial.

## The one input from number theory

Let π₂(x) be the number of primes p ≤ x with p + 2 prime. The Selberg sieve gives a constant C with

  π₂(x) ≤ C x / (log x)²  for all large x.  (1)

This is proved elsewhere in the repository ([How many twin primes there can be](02-twin-count.md), `N5_3`). What remains is calculus.

## The proof

Let c(n) = 1 if n and n + 2 are prime, and c(n) = 0 if not. We want ∑ c(n)/n to converge, and we know the partial sums of c: they are π₂. Partial summation moves the sum from c to π₂:

  ∑_{n ≤ x} c(n)/n = π₂(x)/x + ∫₁ˣ π₂(t)/t² dt.  (2)

The 1/t² is minus the derivative of 1/t. To see (2), take one n ≤ x with c(n) = 1. On the left it adds 1/n. On the right it is counted in π₂(x), and in π₂(t) for every t from n to x. So it adds 1/x + ∫ₙˣ dt/t² = 1/x + (1/n − 1/x) = 1/n.

*Example.* Let x = 5. The left side is 1/3 + 1/5 = 8/15. On the right, π₂(5) = 2, and π₂(t) = 1 for 3 ≤ t < 5. This gives 2/5 + (1/3 − 1/5) = 8/15.

The terms on the left are not negative, so it is enough that the right side stays bounded.

1. **The boundary term.** By (1), π₂(x)/x ≤ C/(log x)² ≤ C once log x ≥ 1. (It even tends to 0; we do not need that.)
2. **The integral.** By (1), π₂(t)/t² ≤ C/(t (log t)²) for large t. An antiderivative of 1/(t (log t)²) is −1/log t, which tends to 0. So the integral to infinity is finite. ∎

## Where the strength of (1) counts

∫ dt/(t (log t)ᶜ) converges at infinity exactly when c > 1.

- With c = 2, as here, there is room to spare. A sieve bound x/(log x)^{3/2} would do as well.
- With only π₂(x) ≤ π(x) = O(x/log x), so c = 1, the boundary term is still bounded, but the integral grows like log log x and the proof fails. It must fail, for the same bound holds for all primes, and there the sum diverges.

## What is not covered

- No value and no numerical bound for the sum.
- Nothing about whether there are infinitely many twin primes.
- No other distance than 2.

## Where to find each step in Lean

mathlib has the passage from (2) to convergence as one lemma, `summable_mul_of_bigO_atTop'`. It asks for five facts, and the file `Salt/Brun/N6.lean` proves them one by one, with f(t) = 1/t and g(t) = 1/(t (log t)²):

| Fact | In words | Name |
|---|---|---|
| 1 | \|f\| is differentiable on [1, ∞) | `hf_diff` |
| 2 | its derivative −1/t² is locally integrable there | `hf_int` |
| 3 | the boundary term π₂(n)/n is bounded | `h_bdd` |
| 4 | the integrand is O(g) | `hg₁` |
| 5 | g is integrable at infinity | `hg₂` |

Facts 3 and 4 use the sieve bound (1); facts 1, 2 and 5 are about 1/t and the logarithm only. Facts 1 and 2 speak of |f|, since the lemma allows f of either sign; near any t ≥ 1, |1/x| and 1/x are the same function. The theorem is `N6_2`.

The end of the file gives the value of the sum the name `brunConstant` and shows that it is positive. (What is usually called Brun's constant adds 1/(p + 2) too, and is larger.) That needs the theorem, and not only the pair 3, 5: Lean gives a divergent series the value 0.

## The Lean statement

```lean
theorem N6_2 : BrunStatement

def BrunStatement : Prop :=
  Summable (Set.indicator {p : ℕ | p.Prime ∧ (p + 2).Prime} fun n => (1 : ℝ) / n)
```

`Set.indicator` is the function that is 1/n on the set and 0 off it. `Summable` says that the sum converges in every order, which for terms ≥ 0 is the same as convergence. The page claims the same as the Lean. The sentence about adding 1/(p + 2) is made here in words only.
