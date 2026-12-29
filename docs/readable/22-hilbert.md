# Hilbert's inequality for separated points

**Theorem.** Let δ > 0, and let λ_i (i in a finite set s) be real numbers with |λ_i − λ_j| ≥ δ whenever i ≠ j. Then for all complex numbers x_i,

  |∑_{i ≠ j} x_j x̄_i / (λ_j − λ_i)| ≤ (π/δ) ∑_i |x_i|².

The sum runs over all ordered pairs of different indices in s. The bound does not depend on the number of points. This is the inequality of Montgomery and Vaughan, in the form with one common gap δ.

**Why this matters.** Taking absolute values term by term is not enough. For λ_j = j, with N points and all x_j = 1, the absolute values add up to 2∑_{k<N} (N − k)/k, which is about 2N log N, while the theorem gives πN. In salt the theorem is used to prove, for all complex a₁, …, a_N,

  ∫_{−T}^{T} |∑_{n ≤ N} aₙ n^{it}|² dt ≤ (2T + 20N) ∑ |aₙ|²,

with no logarithm. There λ_n = log n, and the gaps are at least 1/N.

## Notation

K(r, i) = 1/(λ_r − λ_i) for r ≠ i, and K(i, i) = 0. K is real and K(t, r) = −K(r, t). Write B(x) = ∑_{i,j} x_j x̄_i K(j, i) for the sum in the theorem. For a vector u put (Au)_i = ∑_r u_r K(r, i).

## The proof

Lean proves steps 2 to 6 first and step 1 last.

**1. It is enough to bound eigenvalues.** The matrix H with entries H_{ab} = i·K(b, a) (here i is √−1) is Hermitian, because K is real and antisymmetric. Its quadratic form at x is i·B(x). By the spectral theorem (from mathlib), x is a combination of orthonormal eigenvectors of H. If c₁, c₂, … are its coefficients and μ₁, μ₂, … the eigenvalues, the form is ∑ μ_k|c_k|², and ∑|x_i|² is ∑ |c_k|². So |B(x)| ≤ (π/δ)∑|x_i|² follows if every eigenvalue of H is at most π/δ in size.

Let u ≠ 0 be an eigenvector of H. In terms of A this says Au = iμu, where μ is real and −μ is the eigenvalue. We must show |μ| ≤ π/δ.

**2. Expand the square.** On the one hand ∑_i |(Au)_i|² = μ² ∑|u_i|². On the other hand,

  ∑_i |(Au)_i|² = ∑_{r,t} u_r ū_t ∑_i K(r, i) K(t, i).

**3. Partial fractions.** Let r ≠ t. For i different from both,

  K(r, i) K(t, i) = K(t, r) (K(r, i) − K(t, i)).

At i = r and at i = t the left side is 0 and the right side is −K(t, r)². So, with σ_r = ∑_i K(r, i),

  ∑_i K(r, i) K(t, i) = K(t, r)(σ_r − σ_t) + 2K(t, r)².

**4. The terms with σ cancel.** This is the step that needs an eigenvector. Sum over t first:

  ∑_{r,t} u_r ū_t K(t, r) σ_r = ∑_r u_r σ_r · conj((Au)_r) = −iμ ∑_r σ_r |u_r|².

In the sum with σ_t, sum over r first. As ∑_r u_r K(t, r) = −(Au)_t = −iμu_t, it is −iμ ∑_t σ_t |u_t|², the same number. The difference is 0.

**5. What is left.** The terms r = t in step 2 give D = ∑_r |u_r|² ∑_{i ≠ r} K(r, i)². So

  μ² ∑|u_r|² = D + 2 ∑_{r ≠ t} u_r ū_t K(t, r)².

By 2|u_r||u_t| ≤ |u_r|² + |u_t|², and because K(t, r)² is symmetric, the last sum is at most D in size. Hence μ² ∑|u_r|² ≤ 3D.

**6. The sum of the inverse squares.** Fix r. The points to the right of λ_r have distances d ≥ δ from it, and these distances differ from each other by at least δ. So the whole numbers ⌊d/δ⌋ are positive and all different, and d ≥ δ⌊d/δ⌋. Therefore the sum of 1/d² over these points is at most (1/δ²) ∑_{m ≥ 1} 1/m² = π²/(6δ²). (The value of the series is from mathlib.) The same holds for the points to the left. Together ∑_{i ≠ r} K(r, i)² ≤ π²/(3δ²).

So 3D ≤ (π²/δ²) ∑|u_r|². With step 5, μ² ≤ π²/δ². ∎

## What the hypotheses do

- **The gap.** Without it the statement fails. Take two points at distance ε, with x = (1, i). Then |B(x)| = 2/ε, and the right side is 2π/δ. The inequality is false when ε < δ/π. The proof uses the gap in step 6, and in step 3 to know that no denominator is 0.
- **δ > 0** is needed to divide by δ.
- **Finitely many points:** step 1 is about a finite matrix.
- **The x_i are arbitrary.** For real x_i the sum is simply 0, since exchanging i and j changes its sign.

## What is not covered

- **The constant π is the best possible** (not in the Lean). Take λ_j = j, δ = 1 and x_j = e^{ijθ} for j ≤ N, with 0 < θ < 2π. Then B(x)/N = 2i ∑_{k<N} (1 − k/N) sin(kθ)/k, which tends to i(π − θ) as N → ∞. For small θ this is near π in size.
- **Separate gaps.** The theorem uses one δ for all points. It does not give a bound by a constant times ∑ |x_i|²/δ_i, where δ_i is the distance from λ_i to its nearest neighbour.
- **The form on the circle**, with 1/sin π(λ_j − λ_i) in place of 1/(λ_j − λ_i), is not covered.

## Where to find each step in Lean

`Salt/MR/MVCore2.lean`, except where noted:

| Step | Name |
|---|---|
| 1 | `mvMat_isHermitian`, `mvForm_bound`, `mv_eigenvalue_bound` |
| 2, and 2 to 4 together | `mvSqSum_eq` |
| 3 | `mvPF` |
| 4 | `mvFA_eq_FB` |
| 5 | `mvSqSum_eq` (the identity), `mvSqSum_le` |
| 6 | `inv_sq_sum_of_sep`, `sep_inv_sq_sum_le` (in `Salt/MR/MVCore.lean`) |
| 2 to 6 together | `hilbert_eigen_bound` |
| the theorem | `mvHilbertUniform_holds` |

The integral over [−T, T] is `dirichlet_poly_l2_mvt_final`.

## The Lean statement

The proposition is defined in `Salt/MR/MVHilbert.lean`:

```lean
def MVHilbertUniform : Prop :=
  ∀ (s : Finset ℕ) (lam : ℕ → ℝ) (x : ℕ → ℂ) (δ : ℝ), 0 < δ →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |lam i - lam j|) →
    ‖∑ i ∈ s, ∑ j ∈ s.erase i,
        x j * (starRingEnd ℂ) (x i) / ((lam j : ℂ) - (lam i : ℂ))‖
      ≤ Real.pi / δ * ∑ i ∈ s, ‖x i‖ ^ 2
```

and proved in `Salt/MR/MVCore2.lean`:

```lean
theorem mvHilbertUniform_holds : MVHilbertUniform
```

`starRingEnd ℂ` is complex conjugation, and `s.erase i` is s without i. The page and the Lean agree. In Lean the indices are natural numbers, but they are only labels. `lam` and `x` are defined on all of ℕ, and only their values on s matter.
