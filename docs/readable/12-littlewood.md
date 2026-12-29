# Littlewood's zero-free region

**Theorem.** There are constants c > 0 and T₀ ≥ 3 such that every zero ρ = β + iγ of the Riemann zeta function with |γ| ≥ T₀ satisfies

  β ≤ 1 − c · log log|γ| / log|γ|.

The theorem gives no values for c and T₀. The T₀ of the proof is astronomically large.

**Why this matters.** The [classical region](10-zeta-zero-free.md) keeps the zeros at a distance c/log(|γ| + 2) from the line of real part 1. Here, apart from the constants, the distance is larger by a factor log log|γ|. The gain comes from cancellation in the sums ∑ n^{−it}.

## Notation

By symmetry (step 6) take γ > 0. Write L = log γ, ℓ = log L and Θ = 2^{−(k+2)}, where k ≥ 4 is a whole number chosen in step 5.

## The proof

**1. A family of bounds for ζ.** There is one constant C, the same for all k ≥ 4, with

  |ζ(σ + it)| ≤ C · t^{Θ/(k−1)} · (1 + log t)  for 1 − Θ ≤ σ ≤ 2 and t ≥ 4(k!)⁶.

As k grows the strip narrows, but the exponent shrinks faster, by the factor 1/(k − 1). That factor is the source of the theorem.

**2. Where the family comes from.** Start from the formula of [the page on the growth of zeta](11-zeta-growth.md), with N = ⌊t²⌋. It gives ζ(s) as ∑_{n ≤ N} n^{−s} with an error of at most 17. Cut the sum at M₀ = (k!)⁶⌈t^{1/(k−1)}⌉.

- For n ≤ M₀, bound term by term. This gives the power of t in step 1.
- The rest falls into at most 3(1 + log t) blocks M < n ≤ x with x ≤ 2M. In each block the numbers n^{−it} cancel. They lie on the unit circle, and from n to n + 1 the point turns by about t/(2πn) of a full turn.
  - *For t ≤ M* each step is less than a sixth of a turn, and the steps change slowly, in one direction. So the points run round the circle, and their sum is at most a constant times M/t in size. This is the Kusmin–Landau inequality. *Example:* for t = M = 1000 and x = 2000, a thousand numbers of size 1 have a sum of size about 2.4.
  - *For t > M* a step can be many full turns. Then one looks not at the steps, but at how they change, and at how these changes change: at differences taken j times. If the j-th differences all have about the same size, and this size is neither too large nor too small, the numbers cancel again. This is van der Corput's j-th derivative test. Which j between 2 and k is used depends on t and M.

  Both are proved in salt. After partial summation with the weights n^{−σ}, each block is at most 1348 in size, whatever k is.

**3. From the size of ζ to ζ′/ζ.** Let M_ζ ≥ 1 be a bound for |ζ| in the box 1 − Θ ≤ Re z ≤ 2, γ − 1 ≤ Im z ≤ 3γ. The discs of radius 3Θ/2 about 1 + Θ/2 + iγ and 1 + Θ/2 + 2iγ lie in the box. At the centres |1/ζ| ≤ 1 + 2/Θ, from the series ∑ μ(n)n^{−s}. So (s − 1)ζ(s), divided by its value at the centre, is at most 5M_ζ/Θ on the discs. Then, as in step 3 of [the classical region](10-zeta-zero-free.md), for s near the centre the logarithmic derivative of (s − 1)ζ(s) is the sum of 1/(s − ρ′) over the zeros ρ′ in a slightly smaller disc, of radius 9Θ/7, up to an error of at most the A below (proved in salt). This gives, for σ slightly above 1,

- −Re ζ′/ζ(σ + iγ) ≤ 1 + A − 1/(σ − β),
- −Re ζ′/ζ(σ + 2iγ) ≤ 1 + A,

with A = (140/Θ) log(20M_ζ/Θ). The other zeros in the discs contribute with the right sign and are dropped. (The first line needs β > 1 − (11/14)Θ. If not, the claim of step 4 holds already.)

**4. The 3-4-1 inequality.** For σ > 1,

  0 ≤ −3 Re ζ′/ζ(σ) − 4 Re ζ′/ζ(σ + iγ) − Re ζ′/ζ(σ + 2iγ).

It comes from 3 + 4 cos x + cos 2x ≥ 0. And −ζ′/ζ(σ) ≤ 1/(σ − 1) + 1 for 1 < σ ≤ 2. Together with step 3,

  4/(σ − β) ≤ 3/(σ − 1) + Q, Q = 8 + 5A.

Take σ = 1 + 1/(2Q). The right side is 7Q, so σ − β ≥ 4/(7Q), and

  1 − β ≥ 4/(7Q) − 1/(2Q) = 1/(14Q).

**5. Choose k = ⌊ℓ⌋.** By step 1 we may take M_ζ = C(3γ)^{Θ/(k−1)}(1 + log 3γ). Then (1/Θ) log(20M_ζ/Θ) is the sum of

- (1/Θ)(log 20 + log C), at most L/ℓ,
- (1/Θ)(k + 2) log 2, at most 2L/ℓ,
- log(3γ)/(k − 1), at most 4L/ℓ,
- (1/Θ) log(1 + log 3γ), at most 2L/ℓ.

The third uses k − 1 ≥ ℓ/2. The others use 1/Θ = 2^{k+2} ≤ L/ℓ². This holds for large γ because 2^ℓ = L^{log 2} and log 2 < 1. So Q ≤ 8 + 700 · 9L/ℓ ≤ 6301 L/ℓ, and

  1 − β ≥ 1/(14Q) ≥ (1/88214) · ℓ/L.

The box needs 4(k!)⁶ ≤ γ − 1 in step 1. This holds for large γ, since log(k!) ≤ ℓ².

**6. Zeros with γ < 0.** ζ takes conjugate values at conjugate points, so the conjugate of ρ is a zero too, with the same β. ∎

## What the hypotheses do

- **|γ| ≥ T₀.** The proof uses it in step 5, where γ must be large. Since T₀ ≥ 3, log log|γ| is positive.
- **ρ is a zero.** Nothing is assumed about β. That β < 1 comes from mathlib: ζ has no zero with real part 1 or more.

## What is not covered

- **The constants.** The proof takes c = 1/88214 and T₀ = exp(exp(400 + log C)), and step 1 takes C = 4096. The statement gives none of this.
- **Zeros below T₀.** The theorem says nothing about them. The classical region covers the zeros of every height with β ≥ 1/2.
- **Stronger regions.** The region of Vinogradov and Korobov is wider: its distance is c/((log|γ|)^{2/3}(log log|γ|)^{1/3}) for large |γ| (not in this Lean file).

## Where to find each step in Lean

- `Salt/ExpSum/Strip.lean`, steps 1 and 2: `zeta_strip_family`, from `zeta_head_bound`, `zeta_block_dispatch` and `zeta_ladder_bound`.
- `Salt/Vk/Region.lean`, steps 3, 4 and 6: `Zc_ratio_sphere_bound`, `zeta_keep_one_disc`, `zeta_drop_all_disc`, `zeta_zero_free_of_disc`, `riemannZeta_conj_zero`.
- `Salt/Vk/RegionGrowth.lean` joins steps 3 and 4: `region_of_uniform_growth`.
- `Salt/Vk/Littlewood.lean`, step 5 and the end: `littlewood_bracket`, `zeta_zero_free_littlewood_core`, `zeta_zero_free_region_littlewood`.

## The Lean statement

```lean
theorem zeta_zero_free_region_littlewood :
    ∃ c T₀ : ℝ, 0 < c ∧ 3 ≤ T₀ ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → T₀ ≤ |ρ.im| →
      ρ.re ≤ 1 - c * (Real.log (Real.log |ρ.im|) / Real.log |ρ.im|)
```

`riemannZeta` is mathlib's zeta function, `Real.log` is the natural logarithm, and `ρ.re`, `ρ.im` are β and γ. The theorem at the top of this page and the Lean statement agree.
