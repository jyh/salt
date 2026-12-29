# Siegel's theorem on real zeros

**Theorem.** For every ε > 0 there is a C > 0 such that the following holds for every q ≥ 1 and every primitive real Dirichlet character χ mod q that is not principal. If β < 1 is a real number with L(β, χ) = 0, then

  β ≤ 1 − C/q^ε.

"Real" means χ² = 1. C depends on ε only, not on q or χ.

This is the form of Siegel's theorem about **zeros**. The other well-known form, L(1, χ) ≥ C/q^ε, is not what the Lean theorem states. A lower bound for L(1, χ) does occur inside the proof, in one of its two cases (step 4). The proof gives no way to compute C.

**Why this matters.** The usual [zero-free region](14-l-zero-free.md) says nothing about real zeros of real characters. Siegel's theorem keeps such zeros far enough from 1 to prove the [Siegel–Walfisz theorem](16-siegel-walfisz.md).

## The proof

Put δ = min(ε/36, 1/20).

**1. Two cases.** Either

- (A) no character of the theorem, for any q, has a real zero in [1 − δ, 1); or
- (B) some character has one. Fix such a χ₁, mod q₁, and such a zero β₁.

In case A every zero β < 1 has β < 1 − δ ≤ 1 − δ/q^ε, so C = δ will do. From here on, case B.

**2. A product with nonnegative coefficients.** Let χ mod q be a character of the theorem, different from χ₁. Read χ₁, χ and χ₁χ mod N = q₁q. None is principal, so

  f(s) = L(s, χ₁) L(s, χ) L(s, χ₁χ)

is entire. For Re s > 1, ζ(s)f(s) = ∑ r(n) n^{−s} with r(1) = 1 and all r(n) ≥ 0. To see this, write the series as a product over the primes p, with u = p^{−s}. If p does not divide N, then a = χ₁(p) and b = χ(p) are 1 or −1, and the factor at p is 1/((1 − u)(1 − au)(1 − bu)(1 − abu)). For a = b = 1 this is 1/(1 − u)⁴. In the three other cases it is 1/(1 − u²)². If p divides N, the characters are 0 at p, and the factor is 1/(1 − u). No coefficient of these series in u is negative. Also f(β₁) = 0.

**3. Estermann's lemma.** Let f be entire with ζf = ∑ r(n)n^{−s} as above, and |f| ≤ M on the disc |s − 2| < 3/2, with M ≥ 1. If f(σ) ≥ 0 for some σ in [19/20, 1), then

  f(1) ≥ ((1 − σ)/4) · M^{−3(1−σ)}.

*Proof.* The function ζ(s)f(s) − f(1)/(s − 1) is entire. Expand it in powers of 2 − s. The coefficients are a_k − f(1), where a_k = ∑ r(n)(log n)^k/(k! n²) ≥ 0 and a₀ ≥ 1. If an analytic function is at most B in size on a disc of radius 3/2, its k-th coefficient there is at most B/(3/2)^k: this is Cauchy's estimate. So |a_k − f(1)| ≤ B(2/3)^k, with B ≤ (29/2)M. At s = σ, since ζ(σ) ≤ 0,

  ∑ (a_k − f(1))(2 − σ)^k = ζ(σ)f(σ) + f(1)/(1 − σ) ≤ f(1)/(1 − σ).

Choose K of size about log M, so that the terms from K on add up to at least −1/4. The others add up to at least 1 − f(1)∑_{k<K}(2 − σ)^k. Summing the geometric series, we get 3/4 ≤ f(1)(2 − σ)^K/(1 − σ). And (2 − σ)^K ≤ 3M^{3(1−σ)} by the choice of K. ∎

**4. A lower bound for L(1, χ).** Use the lemma at σ = β₁. The [Pólya–Vinogradov inequality](19-polya-vinogradov.md) and partial summation bound the L-functions of the primitive characters that induce χ₁, χ and χ₁χ. Going to the modulus N costs a finite Euler product, at most N for each. Together M ≤ (81N²/2)³. The three factors of f(1) are positive. Divide by the two with χ₁, which are at most a constant times (1 + log N)². Going back from N to q costs one more factor 1 + log N. So, with an absolute c > 0,

  L(1, χ) ≥ c(1 − β₁) N^{−18(1−β₁)} / (1 + log N)⁵.

Since 1 − β₁ ≤ δ ≤ ε/36, the power of N is at least N^{−ε/2}.

**5. From L(1, χ) to the zero.** Let L(β, χ) = 0 with β < 1.

- If 1 − β > 1/(4(1 + log q)), we are done, since 1 + log q ≤ (1 + 1/ε)q^ε.
- If not, then |L′(s, χ)| ≤ 25e(1 + log q)² for real s between β and 1. Integrating, L(1, χ) ≤ (1 − β) · 25e(1 + log q)². With step 4, 1 − β is at least a constant times q^{−ε/2} divided by seven factors 1 + log q. Those cost at most another q^{−ε/2}, up to a constant.

**6. The character χ₁ itself.** L(1, χ₁) ≠ 0, by mathlib. So L(s, χ₁) has no zero within some distance r > 0 of 1, and C ≤ r·q₁^ε is enough here.

For C take the least of the three constants from steps 5 and 6. ∎

## Where the constant is lost

In case A, C = δ is explicit. In case B, the constant is built from ε, q₁, β₁ and r. But the proof does not decide which case holds, and in case B it bounds neither q₁ nor, from below, 1 − β₁. The loss is in step 1, where we choose a character that we cannot name.

## What the hypotheses do

- **χ² = 1** gives r(n) ≥ 0 and the positive values at 1. For χ² ≠ 1 the [zero-free region](14-l-zero-free.md) already gives more: β ≤ 1 − c/log(2q) for real zeros β ≥ 1/2.
- **χ not principal** makes f entire. Among primitive characters it excludes only q = 1, where L is ζ.
- **χ primitive** is used in step 2 (the product χ₁χ is not principal) and for the bounds in step 5.
- **β < 1** loses nothing: L(s, χ) ≠ 0 for Re s ≥ 1, by mathlib.
- **ε > 0** pays for the power of N and the logarithms.

## What is not covered

- No value of C, for any ε.
- The bound for L(1, χ).
- Zeros that are not real, and whether zeros as in case B exist.

## Where to find each step in Lean

In `Salt/SW/`:

| Step | Name | File |
|---|---|---|
| 1 | `siegel_dichotomy` | Siegel.lean |
| 2 | `fourfoldCoeff_nonneg`, `product_ne_one` | FourFold.lean, Page.lean |
| 3 | `landau_truncation`, `estermannPositivity` | Estermann.lean, EstermannInterface.lean |
| 4 | `siegel_L_one_lower_near` | SiegelClose.lean |
| 5 | `LFunction_one_re_le_mvt_sharp`, `LB_ratio_lower` | SiegelClose.lean |
| 6 and the end | `siegel_theorem` | SiegelClose.lean |

## The Lean statement

```lean
theorem siegel_theorem : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
      ∀ {β : ℝ}, LFunction χ (β : ℂ) = 0 → β < 1 → β ≤ 1 - C / (q : ℝ) ^ ε
```

The names in it are mathlib's; `LFunction` is the continued L-function, and `[NeZero q]` says q ≠ 0. The theorem at the top and the Lean statement agree.
