# The analytic large sieve

Let S(α) = ∑_{0 ≤ n < N} aₙ e(nα), with any complex numbers aₙ and e(x) = exp(2πix). Let P = ∑ |aₙ|².

**Theorem.** Let 0 < δ ≤ ½, and let α₁, …, α_R be real numbers whose distances from each other, *measured on the circle ℝ/ℤ*, are at least δ. Then

  ∑_r |S(α_r)|² ≤ (1/δ + 13N) · P.

**Why this matters.** A single value can be as large as |S(α)|² = N·P (take all aₙ = 1 and α = 0). So estimating the values one by one gives only R·N·P. The theorem says that S cannot be large at many separated points: all R values together cost about as much as one value, 13N·P, plus P/δ. In sieve theory the α_r are the reduced fractions a/q with 0 ≤ a < q ≤ Q, where Q ≥ 2. Two of them are at least 1/Q² apart, so the factor is Q² + 13N ([the large sieve for characters](23-character-sieve.md) goes on from there).

"On the circle" is needed: S has period 1, so α and α + 1 give the same value and must not be counted as two points.

## The proof

Let I_r be the interval of length δ about α_r.

**1. From a point to an interval (Gallagher).** For a continuously differentiable f, the value |f|² at a point is at most its mean over an interval about the point plus what |f|² can vary there. The derivative of |f|² is at most 2|f||f′| in size. So

  |S(α_r)|² ≤ (1/δ) ∫_{I_r} |S|² + 2 ∫_{I_r} |S||S′|.

**2. From the intervals to one period.** The points are δ apart on the circle and each I_r has length δ, so the I_r do not overlap modulo 1. The functions |S|² and |S||S′| have period 1 and are not negative. So, summed over r, the integrals over the I_r are at most the integral over one period:

  ∑_r |S(α_r)|² ≤ (1/δ) ∫₀¹ |S|² + 2 ∫₀¹ |S||S′|.

**3. The first integral.** The functions e(nα), n an integer, are orthogonal on [0, 1]. So ∫₀¹ |S|² = P (Parseval). This gives the term P/δ.

**4. The second integral.** S′ is a sum of the same kind, with coefficients 2πi·n·aₙ. By Parseval again, and n < N, ∫₀¹ |S′|² ≤ (2πN)²P. Now for all real x, y

  10N·xy ≤ 25N²x² + y²,

since the difference is (5Nx − y)². Put x = |S|, y = |S′| and integrate:

  10N ∫₀¹ |S||S′| ≤ 25N²P + 4π²N²P ≤ 65N²P, as π² ≤ 10.

Divide by 5N: 2∫₀¹ |S||S′| ≤ 13N·P. This is the second term. ∎

## Remarks

- **What the two terms are.** 1/δ is the cost of the mean over a short interval. N is the cost of the derivative: S has frequencies below N, so it can change much over a length of about 1/N, and not faster.
- **The number 13.** The Cauchy–Schwarz inequality in step 4 would give 2·√P·2πN√P = 4πN·P, and 4π is about 12.57. The elementary inequality gives nearly the same and is easier in Lean. The best constant (Montgomery and Vaughan, Selberg) is 1 in place of 13; it needs another method, and is not proved here.
- **The points δ apart on the circle** and **δ ≤ ½** are used in step 2 only.
- **N = 0** is a case of its own in Lean, because step 4 divides by N. Both sides are then 0.

## Where to find each step in Lean

`Salt/LS/AnalyticLS.lean`: in the proof of the theorem `analytic_LS`, step 1 is `at_each_point`, from `gallagher_pointwise`; step 2 is `unfold_square` and `unfold_cross`, from `sum_integral_le_period`; step 3 is `mean_square`, from `parseval`; step 4 is the lemma `cross_term_le`. That S and S′ have period 1 is `expSum_add_one` and `deriv_expSum_add_one`.

## The Lean statement

```lean
theorem analytic_LS {R N : ℕ} {δ : ℝ} {α : Fin R → ℝ} (a : ℕ → ℂ)
    (hsp : Spaced δ α) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ r, ‖expSum N a (α r)‖ ^ 2 ≤ (δ⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2

def Spaced {R : ℕ} (δ : ℝ) (α : Fin R → ℝ) : Prop :=
  ∀ r s, r ≠ s → δ ≤ dist₁ (α r) (α s)

noncomputable def dist₁ (x y : ℝ) : ℝ := |x - y - round (x - y)|
```

`expSum N a α` is S(α), and `dist₁ x y` is the distance from x − y to the nearest integer. The page's theorem and the Lean agree.
