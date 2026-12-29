# The classical zero-free region of the zeta function

**Theorem.** There is a constant c > 0 such that every zero ρ = β + iγ of ζ(s) with β ≥ 1/2 satisfies

  β ≤ 1 − c / log(|γ| + 2).

The theorem gives no value for c.

**Why this matters.** That ζ has no zero with β ≥ 1 is taken here from mathlib. The theorem adds a margin to the left of the line Re s = 1, which shrinks only like 1/log|γ|. In salt it is used in the proofs of [the Siegel–Walfisz theorem](16-siegel-walfisz.md) and of [a rate for sums of the Möbius function](17-mobius-rate.md).

## Notation

ρ = β + iγ is the zero in question, L = log(|γ| + 2), and σ is a real number with 1 < σ < 2, chosen in step 4. Λ is the von Mangoldt function (log p at the powers of a prime p, else 0).

## The proof

Steps 1 to 4 treat |γ| ≥ 1, step 5 treats |γ| < 1.

**1. Positivity.** For Re s > 1, −ζ′/ζ(s) = ∑ Λ(n) n^{−s}. For every real θ, 3 + 4 cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0. Put θ = γ log n, multiply by Λ(n) n^{−σ} and add over n:

  3 Re(−ζ′/ζ(σ)) + 4 Re(−ζ′/ζ(σ + iγ)) + Re(−ζ′/ζ(σ + 2iγ)) ≥ 0.  (1)

We bound the three terms from above. If β is too near to 1, the middle one makes (1) false.

**2. The first term.** For 1 < σ ≤ 2, comparing sums with integrals gives −ζ′/ζ(σ) ≤ 1/(σ − 1) + 1.

**3. The other two terms.** The function G(s) = (s − 1)ζ(s), with G(1) = 1, is entire, and −ζ′/ζ(s) = 1/(s − 1) − G′/G(s). Summation by parts gives |G(s)| ≤ 1 + |s − 1| |s| (1 + 1/Re s) for Re s > 0. So on circles of radius 3/2 and 7/4 about 2 + it, G is at most a constant times (|t| + 2)².

We now use a general fact. For a polynomial such as G(s) = (s − ρ₁)(s − ρ₂), G′/G(s) is exactly 1/(s − ρ₁) + 1/(s − ρ₂). For an entire function that is not much larger on a disc than at its centre, the same holds near the centre, with the zeros in a somewhat smaller disc, up to an error. The error is at most a constant times the logarithm of how much larger the function gets. From the bound for G, together with |G(2 + it)| ≥ 1/4, a general lemma, proved in salt, gives

  |G′/G(s) − ∑ m(ρ′)/(s − ρ′)| ≤ 1080 L

at s = σ + iγ (with t = γ) and at s = σ + 2iγ (with t = 2γ). The sum is over the zeros ρ′ of G at distance less than 3/2 from 2 + it, and m(ρ′) is the multiplicity. These ρ′ are zeros of ζ, so Re ρ′ < 1 < σ, and every Re 1/(s − ρ′) is positive. So we may drop any of them.

- At σ + 2iγ drop them all: Re(−ζ′/ζ) ≤ Re 1/(σ + 2iγ − 1) + 1080 L.
- At σ + iγ keep the zero ρ itself, for which s − ρ = σ − β: Re(−ζ′/ζ) ≤ Re 1/(σ + iγ − 1) + 1080 L − 1/(σ − β). (This needs β > 1/2, so that ρ is within 3/2 of 2 + iγ. If β ≤ 1/2, the theorem is clear for a small c.)

**4. The balance, for |γ| ≥ 1.** The two pole terms are at most 1/|γ| ≤ 1 and 1/(2|γ|) ≤ 1, and L ≥ log 3 > 1. So (1) becomes

  4/(σ − β) ≤ 3/(σ − 1) + 8 + 5400 L ≤ 3/(σ − 1) + 5408 L.

Choose σ = 1 + δ/L with δ = 1/10816. Then 5408 L = (1/2)/(σ − 1), so

  4/(σ − β) ≤ (7/2)/(σ − 1), that is, σ − β ≥ (8/7)(σ − 1).

Hence 1 − β ≥ (σ − 1)/7 = 1/(75712 L). The point is that 4 > 3: the zero counts four times and the pole at 1 only three times, which leaves room for the error.

**5. Low zeros, |γ| < 1.** Step 4 breaks down near γ = 0: the pole also enters the middle term of (1), with weight 4. Instead, let S be the segment {1 + it : |t| ≤ 1}. The set of zeros of ζ is closed, and no zero lies on S. The distance to the set of zeros is continuous, and positive on the compact set S, so it has a minimum ε₀ > 0 there. A zero ρ with |γ| ≤ 1 has distance 1 − β from the point 1 + iγ of S. So β ≤ 1 − ε₀.

**Together.** Take c = min(1/75712, ε₀ log 2). For |γ| ≥ 1 use step 4. For |γ| < 1 use step 5: as L ≥ log 2, c/L ≤ ε₀. ∎

## What the hypotheses do

**β ≥ 1/2** is never used in the proof: when β < 1/2 the claim is trivial for this c, because c/L ≤ (1/75712)/log 2 < 1/2.

## What is not covered

- **A value of c.** The proof does not compute ε₀. Another theorem in salt, `zeta_zero_free_region_sharp`, avoids compactness and has c = 1/75712.
- **Wider regions.** For large |γ|, [Littlewood's region](12-littlewood.md) has the width c · log log|γ| / log|γ|.
- **L-functions:** see [their page](14-l-zero-free.md).

## Where to find each step in Lean

`Salt/SW/ZetaZeroFree.lean`, unless another file is named (all in `Salt/SW/`):

| Step | Name |
|---|---|
| 1 | `three_four_one_logDeriv` (`ThreeFourOne.lean`), at the trivial character mod 1 |
| 2 | `neg_logDeriv_zeta_le` (`ZetaPole.lean`) |
| 3 | `Zc` (the function G), `Zc_growth`, `entire_norm_logDeriv_sub_sum'`, `zeta_neg_re_logDeriv_le` (`ZetaPartialFractions.lean`); `zeta_neg_re_logDeriv_le_keep` |
| 4 | `zero_free_extraction` (`ZeroFree.lean`) |
| 5 | `zeta_zero_free_strip` |
| the end | `zeta_zero_free_region` |

The version with c = 1/75712 is in `EpsilonZero.lean`. From mathlib: `riemannZeta_ne_zero_of_one_le_re` (ζ(s) ≠ 0 for Re s ≥ 1) and `isClosed_riemannZetaZeros`.

## The Lean statement

```lean
theorem zeta_zero_free_region :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ {ρ : ℂ}, riemannZeta ρ = 0 → 1 / 2 ≤ ρ.re →
      ρ.re ≤ 1 - c₃ / Real.log (|ρ.im| + 2)
```

`riemannZeta` is mathlib's zeta function on all of ℂ. At the pole s = 1 it has some value by convention, which is not 0, so this adds no zero. `ρ.re` and `ρ.im` are β and γ. The page's theorem and the Lean statement agree.
