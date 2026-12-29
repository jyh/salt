# The density of the twin sieve

**Theorem.** There is a C ≥ 0 such that for every integer n ≥ 4

  |∏_{2 < p ≤ n} (1 − 2/p) · (log n)² − 2𝔖 e^{−2γ}| ≤ C / log n.

Here p runs over primes, γ is Euler's constant, and

  𝔖 = 2 ∏_{p > 2} (1 − 1/(p − 1)²),

over all primes p > 2, is the singular series for twin primes. So the first product is asymptotically 2𝔖 e^{−2γ}/(log n)².

The theorem does not count twin primes, or say that there are infinitely many.

**Why this matters.** For a prime p > 2, the integers m for which p divides neither m nor m + 2 avoid two different classes mod p. Their density is 1 − 2/p. By the Chinese remainder theorem, the conditions for different primes are independent, so their densities multiply: the product is the density of the m for which m(m + 2) has no prime factor p with 2 < p ≤ n. *Example:* for n = 5 the primes are 3 and 5. The good m are those in the classes 2, 11 and 14 mod 15, and 3/15 = 1/3 · 3/5. So the theorem says how much a sieve for twin primes leaves. (This reading is not in the Lean.)

## Notation

- Π = ∏_{p > 2} (1 − 1/(p − 1)²), so 𝔖 = 2Π; it converges, and 0 < Π ≤ 1;
- P_n is the same product over 2 < p ≤ n only;
- A_n = ∏_{p ≤ n} (1 − 1/p), with p = 2 included.

## The proof

**1. Split each factor.** For p > 2,

  1 − 2/p = (1 − 1/p)² · (1 − 1/(p − 1)²).

The right side is (p − 1)²/p² times p(p − 2)/(p − 1)², which is (p − 2)/p.

**2. Multiply over 2 < p ≤ n.** The factor of A_n at p = 2 is 1/2. So the product of 1 − 1/p over 2 < p ≤ n is 2A_n, and

  ∏_{2 < p ≤ n} (1 − 2/p) = (2A_n)² P_n.

**3. The first factor: Mertens' third theorem.** Proved elsewhere in salt: there is a C₃ ≥ 0 with

  |A_n log n − e^{−γ}| ≤ C₃/log n for all n ≥ 3.

In outline, expand the logarithm:

  −log A_n = ∑_{p ≤ n} 1/p + ∑_{p ≤ n} ∑_{k ≥ 2} 1/(k pᵏ).

By [Mertens' second theorem](08-mertens.md) the first sum is log log n + M, up to 12/log n. The second is a constant B, up to 2/n. That M + B = γ comes from two computations of ∑_p p^{−s} + log(s − 1) as s → 1 from above.

- *From the Euler product:* log ζ(s) = ∑_p p^{−s} + ∑_p ∑_{k ≥ 2} 1/(k p^{ks}). As s → 1 the double sum tends to B. And (s − 1)ζ(s) tends to 1, so log ζ(s) + log(s − 1) tends to 0. This gives the limit −B.
- *From the second theorem:* let S(t) be the sum of 1/p over p ≤ t. Then ∑_p p^{−s} = (s − 1) ∫₂^∞ S(t) t^{−s} dt. Put log log t + M for S(t), and t = e^{v/(s−1)}. Up to terms that tend to 0, the result is M − log(s − 1) + ∫₀^∞ e^{−v} log v dv. The last integral is −γ. This gives the limit M − γ.

So −log A_n is log log n + γ, up to 14/log n. Then take exponentials.

**4. The second factor.** Write P_n = Π e^δ, where δ is the sum of −log(1 − 1/(p − 1)²) over all p > n. For p ≥ 3 the number y = 1/(p − 1)² is at most 1/4, and then −log(1 − y) ≤ (4/3)y. So

  0 ≤ δ ≤ (4/3) ∑_{k ≥ n} 1/k² ≤ (4/3)/(n − 1).

As n ≥ 4, this is at most 1, so e^δ − 1 ≤ 2δ. With Π ≤ 1,

  |P_n − Π| ≤ (8/3)/(n − 1).

**5. Put them together.** Let α = 2A_n log n and β = 2e^{−γ}. By step 2 the product times (log n)² is α²P_n. And 2𝔖 e^{−2γ} = 4Π e^{−2γ} = β²Π. So the difference is

  α²P_n − β²Π = α²(P_n − Π) + (α² − β²)Π.

By step 3, |α − β| ≤ 2C₃/log n. So α ≤ K, where K = β + 2C₃/log 4.

- The first term is at most (8/3)K²/(n − 1) ≤ (8/3)K²/log n, because log n ≤ n − 1.
- The second is |α − β|(α + β)Π, which is at most 2C₃(K + β)/log n.

So we can take C = (8/3)K² + 2C₃(K + β). ∎

## What the hypotheses do

- **p > 2 in the product.** With p = 2 there would be a factor 1 − 2/2 = 0. The product would be 0, and the statement false for large n, because 𝔖 > 0.
- **n ≥ 4.** The proof uses it in step 4, for δ ≤ 1, and in step 5, for the bound K. It is not essential: at n = 2 and n = 3 we have log n > 0, so a larger C covers them too. At n = 1, C/log n has no value.
- **C comes before n.** If C could depend on n, the statement would be empty.

## What is not covered

- **The value of C.** The statement says only that some C exists.
- **A better error.** The prime number theorem with an error term gives a smaller one (not in the Lean proof described here).
- **Twin primes.** That their number up to x is asymptotically 𝔖x/(log x)² is the Hardy–Littlewood conjecture, which is open. [Another page](03-twin-selberg.md) has an upper bound with a larger constant.

## Where to find each step in Lean

| Step | File | Name |
|---|---|---|
| 1 | `Salt/Mertens/TwinDensity.lean` | `one_sub_two_div_eq` |
| 2 | the same | `prod_one_sub_two_div`, `prod_gt2_one_sub_inv` |
| 3 | `Salt/Mertens/Third.lean` | `mertensM_eq_sub` (M + B = γ), `mertens_third_log`, `mertens_third` |
| 4 | `Salt/Mertens/TwinDensity.lean` | `neg_log_one_sub_le`, `tail_finset_bound`, `abs_prodFactor_sub_twinC2_le` |
| 5 | the same | `mertens_twin_density` |

`mertens_twin_density` has the constant in the form 4Π e^{−2γ}. `mertens_twin_density_singularSeries` rewrites 4Π as 2𝔖. The infinite product converges by `twinC2_multipliable`.

## The Lean statement

```lean
theorem mertens_twin_density_singularSeries :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 4 ≤ n →
      |(∏ p ∈ ((Finset.range (n + 1)).filter Nat.Prime).filter (2 < ·), (1 - 2 / (p : ℝ)))
            * (Real.log n) ^ 2
          - 2 * Salt.HardyLittlewood.twinSingularSeries
              * Real.exp (-2 * Real.eulerMascheroniConstant)|
        ≤ C / Real.log n
```

The definitions it uses, from `Salt/HardyLittlewood/Frame.lean` and `Salt/TwinBar/TwinDoor.lean`:

```lean
noncomputable def twinSingularSeries : ℝ := 2 * Pi2

noncomputable def Pi2 : ℝ := Salt.TwinBar.twinC2

noncomputable def twinC2 : ℝ :=
  ∏' p : PrimesGt2, (1 - ((((p : ℕ) : ℝ) - 1) ^ 2)⁻¹)

abbrev PrimesGt2 : Type := {p : ℕ // p.Prime ∧ 2 < p}
```

`Finset.range (n + 1)` is {0, 1, …, n}, so the product is over the primes p with 2 < p ≤ n. The theorem at the top of the page and the Lean statement agree.
