# The size of zeta in the right half of the critical strip

**Theorem.** There are constants C and t₀ > 0 such that, for all real σ and t with 1/2 ≤ σ ≤ 1 and t ≥ t₀,

  |ζ(σ + it)| ≤ C · t^{1−σ} · (1 + log t).

Here ζ is the Riemann zeta function, continued to all s ≠ 1. The constants do not depend on σ. On the line σ = 1 the bound reads |ζ(1 + it)| ≤ C(1 + log t).

This is an elementary bound; stronger ones are known (see "What is not covered").

**Why this matters.** For σ ≤ 1 the series ∑ n^{−s} does not converge, so the size of ζ there needs another argument. Upper bounds for ζ near the line σ = 1 are what a zero-free region is made from: [Littlewood's zero-free region](12-littlewood.md) turns a finer bound of this kind into one. That page does not use the theorem here, but it does use the formula of steps 1 to 3.

## Notation

s = σ + it; N ≥ 1 is a whole number; {u} = u − ⌊u⌋ is the fractional part of u.

## The proof

**1. One interval.** For a whole number k ≥ 1 and s ≠ 0,

  (k+1)^{−s} = ∫_k^{k+1} u^{−s} du − s ∫_k^{k+1} {u} u^{−s−1} du.

To see this, differentiate (u − k)u^{−s} and integrate from k to k + 1. Inside the interval, u − k = {u}.

**2. The formula for σ > 1.** Add up step 1 over N ≤ k < M and let M → ∞. For σ > 1 everything converges, and

  ζ(s) = ∑_{n ≤ N} n^{−s} + N^{1−s}/(s − 1) − s ∫_N^∞ {u} u^{−s−1} du.

**3. The formula for σ > 0.** The last integral converges for every σ > 0, because its integrand is at most u^{−σ−1} in size. It is an analytic function of s there (differentiate under the integral sign). So both sides of the formula are analytic in the quarter plane σ > 0, t > 0. This set is convex, so it is connected, and it does not contain the pole s = 1. The two sides agree where σ > 1, so they agree in the whole quarter plane. This is the identity theorem (from mathlib): two analytic functions on a connected open set that are equal on an open part of it are equal everywhere on it. The integral is at most ∫_N^∞ u^{−σ−1} du = N^{−σ}/σ in size. Hence, for σ > 0 and t > 0,

  |ζ(s) − ∑_{n ≤ N} n^{−s} − N^{1−s}/(s − 1)| ≤ |s| N^{−σ}/σ.

**4. Choose N = ⌊t⌋.** Let t ≥ 2 and 1/2 ≤ σ ≤ 1. Then t/2 < N ≤ t. There are three terms to bound.

- *The error.* We have |s| ≤ 1 + t ≤ 2t, and N^{−σ} ≤ (t/2)^{−σ} ≤ 2t^{−σ}, and 1/σ ≤ 2. So the error is at most 8t^{1−σ}.
- *The sum.* For n ≤ N write n^{−σ} = n^{1−σ}/n ≤ N^{1−σ}/n. The harmonic sum up to N is at most 1 + log N (from mathlib). So the sum is at most N^{1−σ}(1 + log N) ≤ t^{1−σ}(1 + log t) in size.
- *The explicit term.* Since |s − 1| ≥ t, it is at most N^{1−σ}/t ≤ t^{1−σ} in size.

**5. Add.** |ζ(s)| ≤ 8t^{1−σ} + t^{1−σ}(1 + log t) + t^{1−σ} ≤ 10 t^{1−σ}(1 + log t). ∎

*What limits the method.* The sum was bounded term by term, with no use of the cancellation among the numbers n^{−it}. But with N = ⌊t⌋ a better bound for the sum would not improve the exponent, because the bound for the error is itself of size t^{1−σ}. One must also make the bound for the error smaller, for example by taking N larger. The page on Littlewood's region does both, with N = ⌊t²⌋.

## What the hypotheses do

- **σ ≤ 1.** This is used, above all, for n^{1−σ} ≤ N^{1−σ} and N^{1−σ} ≤ t^{1−σ}. For any fixed σ > 1 the bound fails: its right side tends to 0 as t → ∞, while |ζ(σ + it)| ≥ 1/ζ(σ) > 0, because 1/ζ(s) = ∑ μ(n)n^{−s}, with μ the Möbius function. (This remark is not in the Lean file.)
- **σ ≥ 1/2.** The proof uses this only for σ > 0 and 1/σ ≤ 2. With σ ≥ δ > 0 instead, the same steps give a constant that depends on δ. We do not claim that the theorem fails below 1/2.
- **t ≥ t₀.** Some such condition is needed: at σ = 1 and t < 1/e the right side is negative (for C > 0). The proof takes t₀ = 2, though its steps need only t ≥ 1.

## What is not covered

- **The constants.** The theorem says only that C and t₀ exist. The proof takes C = 10 and t₀ = 2.
- **Negative t.** The theorem speaks of t > 0. Since ζ takes conjugate values at conjugate points, the same bound holds with |t|, but the theorem does not state it.
- **Stronger bounds.** For 1/2 ≤ σ < 1 the exponent 1 − σ is not the best known. The classical convexity bound has any exponent above (1 − σ)/2 (not in this Lean file).

## Where to find each step in Lean

`Salt/ExpSum/ZetaApprox.lean`:

| Step | Name |
|---|---|
| 1 | `zeta_per_interval` |
| 2 | `finite_EM`, `zetaApprox_gt_one` |
| 3 | `zetaFracInt_differentiableAt`, `zetaApprox`, `zetaFracInt_bound`, `norm_zeta_sub_approx_le` |
| 4, the sum | `sum_Icc_rpow_neg_le` |
| 4 and 5 | `zeta_growth_strip` |

## The Lean statement

```lean
theorem zeta_growth_strip : ∃ C t₀ : ℝ, 0 < t₀ ∧
    ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → t₀ ≤ t →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * t ^ (1 - σ) * (1 + Real.log t)
```

`riemannZeta` is mathlib's zeta function, and `Real.log` is the natural logarithm. The theorem at the top of this page and the Lean statement agree.
