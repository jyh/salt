/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.LS.ArithmeticLS

/-!
# COMPREHENSIBILITY CERTIFICATE — the large sieve at the fractions `a/q`

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorem certified:
`Salt.LS.arithmetic_LS`. The forms for separated points and for characters are in
`Salt/Certs/LargeSieve.lean`.

## WHAT IT SAYS
Take any complex numbers `c_0, …, c_{N−1}` and form the sum of `c_n · e^{2πi·n·x}`. At one point `x`
the square of its absolute value can be as large as `N · ∑ |c_n|²`. **Added over all reduced
fractions `x = a/q` in `[0, 1)` with `q ≤ Q`, these squares come to at most
`(Q² + 13N) · ∑ |c_n|²`.** For `N ≥ Q²` that is at most `14N · ∑ |c_n|²`: 14 times what one point
can give for suitable `c_n`, and there are about `0.3 · Q²` fractions.

## WHAT IT DOES NOT SAY
* It does not say that `13` is the best constant.
* Nothing about one fraction by itself beyond what the total gives.

## DIRECTION (rule 3)
**Same proposition**: the exponential sum is written out with `Complex.exp`, and "`q` is prime to
`a`" is written "`a` is prime to `q`".

## WITNESS (rule 6)
The only hypothesis is `2 ≤ Q`. `cert_arithmetic_large_sieve_witness`
(`Salt/Certs/Witnesses.lean`) takes `Q = 2`.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

open Salt.LS

namespace Salt.Certs

/-- **The large sieve at the fractions `a/q`.** The points are the fractions `a/q` with `q ≤ Q`,
`0 ≤ a < q` and `a` prime to `q`:
`∑_{q ≤ Q} ∑_{a} |∑_{n < N} c_n · e^{2πi·n·a/q}|² ≤ (Q² + 13N) · ∑_{n < N} |c_n|²`. -/
theorem cert_arithmetic_large_sieve {N Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ Finset.range q with a.Coprime q,
        ‖∑ n ∈ Finset.range N, c n * Complex.exp (2 * Real.pi * Complex.I * (n * a / q))‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) (arithmetic_LS hQ c)
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr (Finset.filter_congr fun a _ => Nat.coprime_comm) fun a _ => ?_
  refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
  have h : (((n : ℝ) * ((a : ℝ) / q) : ℝ) : ℂ) = (n : ℂ) * a / q := by
    push_cast
    ring
  rw [e, h]

end Salt.Certs
