# A rate of decay for the sums of the Möbius function

**Theorem.** Let μ be the Möbius function and M(y) = ∑_{n ≤ y} μ(n). For every real A > 0 there are a constant C > 0 and an x₀ such that, for every integer y ≥ x₀,

  |M(y)| ≤ C · y/(log y)^A.

The statement lets both C and x₀ depend on A. In the proof only x₀ does. It gives no value for either.

**Why this matters.** μ(n) is 0 if n has a square factor, and otherwise it is +1 or −1 as the number of primes dividing n is even or odd. Trivially |M(y)| ≤ y. The theorem says that the signs cancel, enough to save any fixed power of log y. Salt uses it to prove the same rate for the Liouville function λ.

## Notation

L = log x, and s = σ + it is a complex number. The smoothed sum is

  M₁(x) = ∑_{n ≤ x} μ(n)(1 − n/x).

**The plan:** write M₁(x) as an integral of 1/ζ(s) on a line to the right of 1, move the line a little to the left of 1, and then recover M from M₁.

## The proof

**1. The integral.** For c > 0, (1/2π) ∫ y^s/(s(s+1)) dt over the line s = c + it is 1 − 1/y if y ≥ 1, and 0 if 0 < y < 1. For σ > 1, ∑ μ(n) n^{−s} = 1/ζ(s) (from mathlib). Put y = x/n and sum over n. For c > 1 this gives

  M₁(x) = (1/2π) ∫ x^s/(s(s+1)) · 1/ζ(s) dt, s = c + it.

The smoothing makes the integral converge absolutely. Take c = 1 + 1/L, so that |x^s| = ex on the line.

**2. A bound for 1/ζ near the line σ = 1.** There are constants c₄, C > 0 such that, with ℓ = log(|t| + 2),

  |1/ζ(s)| ≤ Cℓ⁷ whenever σ ≥ 1 − c₄/ℓ⁹ and s ≠ 1.

- *For |t| ≥ 2.* By mathlib, |ζ(σ)|³|ζ(σ+it)|⁴|ζ(σ+2it)| ≥ 1 for σ > 1. Take σ₁ = 1 + a/ℓ⁹, with a small. Then ζ(σ₁) ≤ 1 + ℓ⁹/a, and the last factor is at most a constant times ℓ. So |ζ(σ₁+it)| ≥ k·a^{3/4}/ℓ⁷ for some k > 0; the same holds to the right of σ₁. Now go left from σ₁ by at most 2a/ℓ⁹. As |ζ′| is at most a constant times ℓ² there, ζ changes by at most a constant times a/ℓ⁷. For small a this is at most half of the bound.
- *For |t| < 2.* The function (s − 1)ζ(s) is continuous and has no zero on a closed rectangle up to σ = 3, by the [zero-free region for ζ](10-zeta-zero-free.md) and, for σ ≥ 1, by mathlib. So its absolute value has a positive minimum there. For σ > 3, |ζ(s)| ≥ 1/4.

**3. Move the line.** Let T = exp(L^{1/10}) and σ₀ = 1 − b/(log(T+2))⁹, with a small constant b > 0. Take the rectangle with sides σ = σ₀, σ = 1 + 1/L and t = ±T. By the zero-free region, ζ has no zero in it. At s = 1, ζ has a pole, so 1/ζ extends there with the value 0. So the integrand is analytic on the whole rectangle: **there is no residue, and no main term.** The integral over the right side equals that over the other three. Up to constants, the parts are at most:

- the two horizontal sides: (log T)⁷ · x/T²;
- the left side: (log T)⁷ · x^{σ₀};
- the part |t| > T of the first line: L · x/T. Here |1/ζ(s)| ≤ ∑ n^{−1−1/L} ≤ 1 + L.

**4. The choice of T.** Put u = L^{1/10}, so T = e^u. Since log(T+2) ≤ 2u and L = u¹⁰,

  x^{σ₀}/x = exp(−bL/(log(T+2))⁹) ≤ exp(−bu/512).

The exponent 1/10 balances the saving L/u⁹ on the left side with the saving u from T. The exponentials absorb the powers of u and L. So, for some d > 0 and large x,

  |M₁(x)| ≤ K x exp(−d (log x)^{1/10}).

For every B, this is less than K x/(log x)^B once x is large.

**5. Remove the smoothing.** Since yM₁(y) = ∑_{n ≤ y} μ(n)(y − n), for h > 0 we have

  (y+h)M₁(y+h) − yM₁(y) = h·M(y) + ∑_{y < n ≤ y+h} μ(n)(y + h − n).

As |μ| ≤ 1, the last sum is at most (h+1)². Let C be the constant K of step 4 for B = 2A + 2, and take h = y/(log y)^{A+1}. For large y,

  h|M(y)| ≤ 5C y²/(log y)^{2A+2} + (h+1)².

Divide by h. The first term becomes 5C y/(log y)^{A+1}, and the second is h + 2 + 1/h. For large y the sum is at most (5C + 2) y/(log y)^A. ∎

## What the hypotheses do

- **A > 0** is no real restriction. For A ≤ 0 and y ≥ 3 the bound follows from |M(y)| ≤ y.
- **C and x₀ may depend on A.** They cannot both be independent of it: if one pair served every A, then letting A grow would give M(y) = 0 for all large y. But M changes at every prime.
- **y ≥ x₀** can be replaced by y ≥ 2, with a larger C: for 2 ≤ y < x₀, |M(y)| ≤ y ≤ (log x₀)^A · y/(log y)^A.

## What is not covered

- **Constants.** Some come from a minimum over a compact set (in step 2, and inside the zero-free region), with no value given.
- **Stronger bounds.** Step 4 saves more than any power of log x, but the Lean has it for M₁ only. Classically one has |M(y)| ≤ Cy exp(−c√(log y)), and under the Riemann hypothesis |M(y)| ≤ C_ε y^{1/2+ε} for every ε > 0 (neither is in the Lean read for this page).

## Where to find each step in Lean

All in `Salt/SW/`; the last three rows are in `MobiusRateClose.lean`.

| Step | Name |
|---|---|
| 1 | `kernel_identity` (`Kernel.lean`), `mmu1_eq_integral` (`MobiusRate.lean`) |
| 2 | `zeta_lower_shallow` (`ZetaLowerShallow.lean`), `zeta_inv_shallow` (`ZetaInvShallow.lean`) |
| 3 | `mmu1_contour_shift` |
| 4 | `mmu1_shift_decay`, `mmuRate_smoothed` |
| 5 | `desmooth_identity`, `remainder_bound`, `mmuRate_of_smoothed` |

## The Lean statement

```lean
noncomputable def Mmu (y : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 y, ((ArithmeticFunction.moebius n : ℤ) : ℝ)

def MmuRate : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ y : ℕ, x₀ ≤ y →
    |Mmu y| ≤ C * y / (Real.log y) ^ A

theorem mmuRate_holds : Salt.TwinBar.MmuRate
```

The two definitions are in `Salt/TwinBar/LambdaRate.lean`. The theorem at the top of this page and the Lean statement agree.
