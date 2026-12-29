# The Liouville function stays away from the twists n^{it}

λ is the Liouville function: λ(n) = (−1)^k, where k is the number of prime factors of n, counted with multiplicity. At every prime λ(p) = −1. For real t and x, put

  𝔻(x, t)² = ∑_{p ≤ x} (1 − Re(λ(p) p^{−it}))/p = ∑_{p ≤ x} (1 + cos(t log p))/p,

where p runs over primes.

**Theorem.** For every Q ≥ 1 there are real numbers x₀ and C such that for all x ≥ x₀ and all real t with |t| ≤ Qx,

  𝔻(x, t)² ≥ (1/4) log log x − 4 log log log(|t| + 16) − C.

x₀ and C may depend on Q, but not on x or t.

**Why this matters.** Since λ(p) and p^{it} have absolute value 1, 𝔻(x, t)² is also the sum of |λ(p) − p^{it}|²/(2p). So it measures how well n^{it} imitates λ on the primes. For |t| ≤ Qx the term with three logarithms is small against log log x. So no n^{it} in this range imitates λ, and the distance grows with x at least at a rate that does not depend on t.

## The proof

Let x ≥ e, and put s = 1 + 1/log x + it.

**1. Split the sum.** 𝔻(x, t)² = ∑_{p ≤ x} 1/p + ∑_{p ≤ x} cos(t log p)/p. The second sum may be negative. We must show that it does not cancel all of the first.

**2. The first sum.** By [Mertens' second theorem](08-mertens.md), in a form for real x, ∑_{p ≤ x} 1/p differs from log log x + M by at most 12/log x, with a constant M. As log x ≥ 1, the sum is at least log log x + M − 12.

**3. The second sum is log|ζ(s)|, up to a bounded error.** There is a constant K such that for all x ≥ e and all real t

  |∑_{p ≤ x} cos(t log p)/p − log|ζ(s)|| ≤ K.

- *The Euler product* (from mathlib) gives log|ζ(s)| = ∑_p Re(−log(1 − p^{−s})). Replacing −log(1 − p^{−s}) by p^{−s} costs at most 1/p² for each p, a bounded amount in all. And Re p^{−s} = p^{−1−1/log x} cos(t log p).
- *Primes up to x.* Replacing p^{−1−1/log x} by 1/p costs at most (log p)/(p log x) for each p, because 1 − e^{−u} ≤ u. The sum of (log p)/p over p ≤ x is at most log x + log 4 + 4, so the total cost is bounded.
- *Primes beyond x.* The sum of p^{−1−1/log x} over p > x is bounded. Cut it into the ranges 2^k x < p ≤ 2^{k+1} x, for k = 0, 1, 2, …. On each, the sum of 1/p is at most (log 2 + 24)/log x, by Mertens' theorem at both ends. The factor p^{−1/log x} is at most e^{−1} r^k, with r = 2^{−1/log x}. The geometric series ∑ r^k is at most 2 log x/log 2, and the two factors log x cancel.

About t we used only |cos| ≤ 1. So K does not depend on t.

**4. ζ is not too small.** By [the lower bound for ζ](13-zeta-lower.md) with d = 1/log x ≤ 1,

  log|ζ(s)| ≥ log c − (3/4) log log(|t| + 3) − 4 log log log(|t| + 16),

with a constant c > 0.

**5. Use the range of t.** From |t| ≤ Qx and x ≥ 1 we get |t| + 3 ≤ (Q + 3)x. Hence log(|t| + 3) ≤ log(Q + 3) + log x ≤ (1 + log(Q + 3)) log x, and

  log log(|t| + 3) ≤ log log x + log(1 + log(Q + 3)).

**6. Add up.** Steps 2 to 5 give

  𝔻(x, t)² ≥ (1 − 3/4) log log x − 4 log log log(|t| + 16) − C,

with C = (3/4) log(1 + log(Q + 3)) − log c + 12 − M + K. For x₀ we may take e. ∎

**Where the 1/4 comes from.** It is 1 minus the exponent 3/4 in the lower bound for ζ. With the exponent 1 there, this proof would give the coefficient 0.

## What the hypotheses do

- **|t| ≤ Qx** is used only in step 5. Without it, steps 2 to 4 still give log log x − (3/4) log log(|t| + 3) − 4 log log log(|t| + 16) − C′ for all t, which says less as |t| grows. Some dependence on t cannot be avoided (not in the Lean): the logarithms of the primes are linearly independent over ℚ, so for fixed x Kronecker's theorem gives a t for which all t log p with p ≤ x are as near as we like to odd multiples of π. Then 𝔻(x, t)² is near 0.
- **Q ≥ 1** loses nothing. A smaller Q gives a smaller range, which the case Q = 1 covers.
- **x ≥ x₀.** The proof needs x ≥ e, so that log x ≥ 1 and 1/log x ≤ 1.

## What is not covered

- A value of C. It contains the constant c of step 4, which is only shown to exist.
- Whether 1/4 is the best coefficient.
- Twists χ(n)n^{it} by a Dirichlet character χ.
- The sums ∑ λ(n). Only the values at primes come in.

## Where to find each step in Lean

| Step | Name | File in `Salt/MR` |
|---|---|---|
| 1 | `pretDistSq_liouville_split`, `costwist_re` | `Dist.lean`, `NonPret.lean` |
| 3 | `euler_osc_bridge_unconditional`; in it `log_norm_zeta_eq_re_tsum`, `peel_sum_bound`, `sigma_shift`, `prime_tail_shift` | `PrimeTail.lean`, `NonPret.lean`, `PrimeSigmaShift.lean` |
| 4 | `zeta_lower_all_t` | `ZetaLowerAllT.lean` |
| 5 | `loglog_height_le` | `NonPret.lean` |
| 4 to 6 | `lambda_nonpret_of_bridge` | `NonPret.lean` |
| all | `lambda_nonpret` | `NonPretClose.lean` |

Step 2 is `mertens_second_sharp_real` in `Salt/Mertens/Third.lean`.

## The Lean statement

```lean
theorem lambda_nonpret :
    ∀ Q : ℝ, 1 ≤ Q → ∃ x0 C : ℝ, ∀ x t : ℝ, x0 ≤ x → |t| ≤ Q * x →
      (1 / 4) * Real.log (Real.log x)
          - 4 * Real.log (Real.log (Real.log (|t| + 16))) - C
        ≤ pretDistSq lam (costwist t) x

noncomputable def pretDistSq (f g : ℕ → ℂ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime,
    (1 - (f p * (starRingEnd ℂ) (g p)).re) / (p : ℝ)

noncomputable def lam : ℕ → ℂ := fun _ => -1

noncomputable def costwist (t : ℝ) : ℕ → ℂ :=
  fun n => Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
```

`starRingEnd ℂ` is complex conjugation, and `costwist t n` is n^{it} for n ≥ 1. `lam` is not the Liouville function: it is −1 at every n. But the two agree at the primes, and `pretDistSq` looks at no other n, so the page and the Lean say the same. `Salt/Certs/NotPretentious.lean` states the theorem again with mathlib's Liouville function and with |λ(p) − p^{it}|²/(2p) (`cert_liouville_away_from_twists`). It also proves the lower bound (1/4 − ε) log log x, for every ε > 0 and x large in terms of Q and ε.
