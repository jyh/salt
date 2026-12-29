# A zero-free region for Dirichlet L-functions

**Theorem.** There is a constant c > 0 such that for every q ≥ 1, every primitive Dirichlet character χ ≠ 1 mod q, and every zero ρ = β + iγ of L(s, χ) with β ≥ 1/2: if χ² ≠ 1 or γ ≠ 0, then

  β ≤ 1 − c / log(q(|γ| + 2)).

Here 1 is the trivial character mod q. The theorem gives no value for c.

**What is left out.** The condition fails only when χ² = 1 *and* γ = 0. So the exception is exactly **the real zeros of real characters.** (χ² = 1 means that χ takes only the values 0 and ±1.) About these the theorem says nothing: not that one exists, nor that there is at most one, nor that it is near 1. Every other zero with β ≥ 1/2 is covered, also a real zero when χ² ≠ 1.

**Why this matters.** Zeros near the line Re s = 1 disturb the count of primes in the classes mod q. The theorem keeps the covered ones away. It is used for [the Siegel–Walfisz theorem](16-siegel-walfisz.md).

## Notation

L = log(q(|γ| + 2)), 1 < σ < 2, and χ₀ is the trivial character mod q. As χ ≠ 1, q ≥ 2 and L ≥ log 4 > 1.

## The proof

**1. Positivity.** For Re s > 1, −L′/L(s, χ) = ∑ Λ(n)χ(n) n^{−s}, where Λ is the von Mangoldt function. As 3 + 4 cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0 (θ the argument of χ(n)n^{−iγ}),

  3 Re(−L′/L(σ, χ₀)) + 4 Re(−L′/L(σ + iγ, χ)) + Re(−L′/L(σ + 2iγ, χ²)) ≥ 0.  (1)

**2. The first term** is at most 3/(σ − 1) + 3.

**3. The middle term.** For a primitive character, [the Pólya–Vinogradov inequality](19-polya-vinogradov.md) says that the sums of χ(n) over n ≤ N are at most √q (1 + log q) in size, for every N. By partial summation, the series ∑ χ(n)n^{−s} then converges for Re s > 0, with a bound for |L(s, χ)|. From such a bound we get, as in step 3 for [ζ](10-zeta-zero-free.md), that L′/L(s, χ) is the sum of 1/(s − ρ′) over the zeros ρ′ nearby, up to an error of order L. For s = σ + iγ this gives

  Re(−L′/L(s, χ)) ≤ 720 L − ∑ m(ρ′) Re 1/(s − ρ′),

over the zeros ρ′ at distance less than 3/2 from 2 + iγ, with multiplicity m(ρ′). As Re ρ′ < 1 < σ, all terms are positive, and we may drop any. If β > 1/2, ρ is one of them, and keeping only ρ′ = ρ leaves 720 L − 1/(σ − β). (If β = 1/2, the claim is trivial, as c/L < 1/4.)

**4. The case χ² ≠ 1.** The third term has no pole. But χ² may come from a character of smaller modulus, and step 3 is for primitive ones. The two L-functions differ only by factors at the primes p that divide q. In L′/L such a factor costs at most log p, so together they cost at most log q. Dropping all zeros leaves 720 L + log q. So (1) gives

  4/(σ − β) ≤ 3/(σ − 1) + 3604 L.

For σ = 1 + 1/(7208 L) the right side is (7/2)/(σ − 1), so 1 − β ≥ (σ − 1)/7 = 1/(50456 L). Here γ may be 0.

**5. The case χ² = 1, γ ≠ 0: a pole appears.** Now χ² = χ₀, and L(s, χ₀) is ζ(s) times a finite product. The third term is at most

  Re 1/(σ + 2iγ − 1) + 1080 log(|γ| + 2) + log q,

by the bound used for [ζ itself](10-zeta-zero-free.md). Choose σ = 1 + 1/(15856 L). Then the error terms add up to at most 3964 L = (1/4)/(σ − 1). For β ≤ 3/4 the claim is trivial; let β > 3/4.

- **If |γ| ≥ σ − 1**, the pole term is at most (1/4)/(σ − 1). So 4/(σ − β) ≤ (7/2)/(σ − 1), and 1 − β ≥ (σ − 1)/7.
- **If 0 < |γ| < σ − 1**, the pole term is only known to be at most 1/(σ − 1), and ρ alone is not enough: 4 against 3 + 1. But χ has real values, so ρ̄ is a zero too. It differs from ρ *because γ ≠ 0*, and is also within 3/2 of 2 + iγ, as β > 3/4 and |γ| is tiny. It adds

  (σ − β)/((σ − β)² + 4γ²) ≥ 1/(5(σ − β)), since |γ| < σ − 1 < σ − β.

  So (24/5)/(σ − β) ≤ (17/4)/(σ − 1), and 1 − β ≥ (11/85)(σ − 1).

Both bounds are at least (σ − 1)/8 = 1/(126848 L).

**6. Together.** Let c be the smaller constant of steps 4 and 5. ∎

## What the hypotheses do

- **χ² ≠ 1 or γ ≠ 0.** If χ² = 1 and γ = 0, then ρ̄ = ρ: no second zero to keep, and (1) gives nothing.
- **χ ≠ 1.** The only primitive trivial character is the one mod 1. Its L-function is ζ, treated on [its own page](10-zeta-zero-free.md).
- **Primitive** is used in step 3. `zero_free_region_all'` drops it, with χ² ≠ 1 read at the primitive character that induces χ.
- **β ≥ 1/2** is not used: for smaller β the claim is trivial, as c/L < 1/4.

## What is not covered

Other theorems in salt treat the real zeros of real primitive χ ≠ 1. For some c₁ > 0, each χ has at most one such zero ≥ 1 − c₁/log(4q) (`landau_one_exceptional`, in `LandauPage.lean`). [Siegel's theorem](15-siegel.md) bounds them by 1 − C(ε)/q^ε for every ε > 0.

Lean also states steps 4 and 5 with their numbers, 1/50456 and 1/126848.

## Where to find each step in Lean

All in `Salt/SW/`; `ZeroFreeReal.lean` unless another file is named.

- Step 1: `three_four_one_logDeriv` (`ThreeFourOne.lean`)
- Step 2: `neg_logDeriv_LFunction_trivChar_le` (`ZetaPole.lean`)
- Step 3: `LFunction_norm_logDeriv_sub_sum'` (`MaxModulus.lean`), `neg_reLogDeriv_le_keep` (`ZeroFree.lean`)
- Step 4: `zero_free_region_primitive_at` (`ZeroFree.lean`)
- Step 5: `LFunction_conj_zero`, `neg_reLogDeriv_le_keep_two`, `zero_free_region_real_at`
- Step 6: `zero_free_region_all`

From mathlib: L(s, χ) ≠ 0 for Re s ≥ 1, χ ≠ 1.

## The Lean statement

```lean
theorem zero_free_region_all :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      χ ≠ 1 → ∀ {ρ : ℂ}, LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → (χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0) →
        ρ.re ≤ 1 - c₀ / Real.log ((q : ℝ) * (|ρ.im| + 2))
```

`[NeZero q]` says q ≠ 0; `χ.IsPrimitive`, that χ has conductor q. `LFunction χ` is mathlib's L-function on all of ℂ. The Lean names no exceptional zero; it has only the condition `χ ^ 2 ≠ 1 ∨ ρ.im ≠ 0`. The word "real" is ours. The page's theorem and the Lean statement agree.
