# A lower bound for ζ on and to the right of the line Re s = 1

**Theorem.** There is a constant c > 0 such that for all real d and t with 0 ≤ d ≤ 1, except d = t = 0,

  |ζ(1 + d + it)| ≥ c / ( (log(|t| + 3))^{3/4} · (log log(|t| + 16))⁴ ).

The constant depends on neither d nor t. The proof shows that c exists and gives no value for it.

**Why this matters.** ζ has no zero with real part 1 or more (a classical fact, in mathlib). The theorem says how small |ζ| can be there at height t. [The page on the Liouville function](18-liouville-twists.md) needs an exponent of the logarithm below 1. The exponent 3/4 is not the best known: 2/3 is known (not in the Lean).

## Notation

- For |t| > e, D(t) = (log|t|)^{3/4} (log log|t|)⁴.
- F(s) = (s − 1)ζ(s), with F(1) = 1. The pole is gone, and F is entire.

## What is taken from elsewhere

Both facts are proved elsewhere in salt, the second from the first. K, b, t₀ and T₀ are positive constants.

- **Growth.** |ζ(σ + it)| ≤ K log t for t ≥ t₀ and 1 − θ(t) ≤ σ ≤ 3, where θ(t) = 1/(1000 (log t)^{3/4} (log log t)²). Its proof uses Vinogradov's mean value theorem.
- **Zero-free region.** Every zero ρ of ζ with |Im ρ| ≥ T₀ has Re ρ ≤ 1 − b/((log|Im ρ|)^{3/4} (log log|Im ρ|)³).

## The proof

**1. Bounded heights.** Since log 3 > 1 and log 16 > e, the denominator in the theorem is at least 1. So on a bounded range of t any positive constant will do as a lower bound.

- *For |t| ≤ 3:* F is continuous and has no zero on the rectangle 1 ≤ Re s ≤ 2, |Im s| ≤ 3, so |F| has a minimum m > 0 there. As |s − 1| ≤ 4, we get |ζ(s)| ≥ m/4 for s ≠ 1.
- *For 3 ≤ |t| ≤ T₁,* with any constant T₁, the same argument works for ζ itself, since the pole is not in the range.

It remains to find a T₁ and a bound c′/D(t) for |t| ≥ T₁. That is enough, since D(t) is smaller than the denominator in the theorem.

**2. An elementary bound, useful when d is not too small.** For |t| ≥ 2 and 0 < d ≤ 1,

  |ζ(1 + d + it)| ≥ d/32.

For real v > 1 let φ(v) = log|ζ(v + it)| + log ζ(v). The derivative of log|ζ(v + it)| in v is Re (ζ′/ζ)(v + it). Now −ζ′/ζ(s) = ∑ Λ(n) n^{−s} with Λ(n) ≥ 0 (Λ is the von Mangoldt function), so Re (ζ′/ζ)(v + it) ≤ −(ζ′/ζ)(v). Hence φ′ ≤ 0, and φ(1 + d) ≥ φ(2). That is,

  |ζ(1 + d + it)| · ζ(1 + d) ≥ |ζ(2 + it)| · ζ(2) ≥ 1/4 · 1/4.

As ζ(1 + d) ≤ 1 + 1/d ≤ 2/d, the claim follows.

**3. The cut.** Put w = a/D(t), with a = 10⁻⁹. If d ≥ w, step 2 gives at least w/32, which has the shape we want. If d < w, step 2 is too weak. Then we compare ζ(1 + d + it) with ζ(1 + w + it).

**4. The logarithmic derivative near the line.** For |t| ≥ T₁ and 1 ≤ v ≤ 1 + w,

  |(ζ′/ζ)(v + it)| ≤ 400 D(t)/a = 400/w.

Take t > 0; complex conjugation gives the case t < 0. Consider F on a disc about 1 + Θ/2 + it with radius of the order of Θ, where Θ = θ(3t). By the growth bound, and by a lower bound for ζ at the centre, |F| on the disc is at most M₀ times its value at the centre, with log(4M₀) = O(log log t). Two facts, proved in salt, now apply.

- Zeros cost growth: each zero near the centre forces |F| to be larger, by a fixed factor, somewhere on a larger circle. So a function that grows little has few zeros. This is what Jensen's formula gives: the number of zeros of F in a slightly smaller disc, counted with multiplicity, is O(log log t).
- Near the centre, F behaves like a polynomial with these zeros: F′/F(s) differs from the sum of 1/(s − ρ) over them by O((log log t)/Θ), which is of the order (log t)^{3/4} (log log t)³.

By the zero-free region, each zero is at a distance of at least a constant over (log t)^{3/4} (log log t)³ from v + it, because v ≥ 1. So the sum over the zeros is O(D(t)): of the four powers of log log t, three come from the region and one from the number of zeros. Finally ζ′/ζ(s) = F′/F(s) − 1/(s − 1), and the last term is at most 1 in size.

**5. The last step to the line.** Integrate step 4 from 1 + d to 1 + w, a length of at most w:

  log|ζ(1 + w + it)| − log|ζ(1 + d + it)| ≤ w · 400/w = 400.

With step 2 at w, this gives |ζ(1 + d + it)| ≥ e^{−400} w/32. So c′ = e^{−400} a/32 serves for both cases of step 3. The constant c is the least of c′ and the two constants of step 1. ∎

## What the hypotheses do

- **d ≥ 0.** Without it the theorem fails: d = −3, t = 0 is the point s = −2, where ζ is 0. The proof uses it in step 1, where F has no zero on the rectangle, and in step 4, where v ≥ 1.
- **d ≤ 1.** This is only the range stated. For Re s ≥ 2 salt has the stronger |ζ(s)| ≥ 1/4.
- **Not d = t = 0.** That is the pole s = 1. (Lean gives ζ(1) a value by convention; the theorem says nothing about it.)

## What is not covered

- A value for c. The constants in step 1 come from compactness only.
- Points to the left of Re s = 1.
- The exponent 2/3.

## Where to find each step in Lean

| Step | Name | File |
|---|---|---|
| 1 | `zeta_lower_small_t`, `zeta_lower_compact_mid` | `Salt/MR/ZetaLowerAllT.lean` |
| 2 | `zeta_dirichlet_re_le`, `zeta_horiz_lower`, `zeta_pow_lower_far` | `Salt/MR/ZetaPowLower.lean` |
| 4 | `near_norm_logDeriv_Zc_le`, `zeta_near_logDeriv_bound` | the same |
| 5 | `zeta_near_bridge`, `zeta_pow_lower` | the same |
| all | `zeta_lower_all_t_of_pow`, `zeta_lower_all_t` | `Salt/MR/ZetaLowerAllT.lean` |

F is `Zc` in `Salt/SW/ZetaPartialFractions.lean`. The two facts from elsewhere are `zeta_growth_pow` and `zeta_zero_free_region_pow` in `Salt/Vk/GrowthPow.lean`.

## The Lean statement

```lean
theorem zeta_lower_all_t : ∃ c'' : ℝ, 0 < c'' ∧ ∀ d' t : ℝ, 0 ≤ d' → d' ≤ 1 →
    ¬(d' = 0 ∧ t = 0) →
    c'' / ((Real.log (|t| + 3)) ^ ((3 : ℝ) / 4)
        * (Real.log (Real.log (|t| + 16))) ^ (4 : ℕ))
      ≤ ‖riemannZeta ((1 + d' : ℝ) + (t : ℝ) * Complex.I)‖
```

`riemannZeta` is mathlib's zeta function. The page's theorem and the Lean statement agree; c and d are `c''` and `d'` there.
