/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.SW.MobiusRateClose
import Salt.MR.PortClose

/-!
# COMPREHENSIBILITY CERTIFICATE — sums of the Möbius function

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
* `Salt.SW.mmuRate_holds` — the sum of `μ(n)` over `n ≤ y`;
* `Salt.MR.mmuChiRate_holds_gated` — the same sum with a Dirichlet character and a factor `n^{it}`.

## WHAT THEY SAY
`μ(n)` is `1` or `−1` when `n` is a product of distinct primes, by the parity of their number, and
`0` when a square divides `n`.
1. **The signs cancel.** The sum of `μ(n)` over `n ≤ y` is smaller than `y` by any power of
   `log y`. The trivial bound is `y`.
2. **They still cancel after a twist**: the same bound holds for the sum of `μ(n) χ(n) n^{it}`,
   with one constant for all moduli `q ≤ (log y)^12`, all characters `χ` mod `q` and all real `t`
   with `|t| ≤ y`.

## WHAT THEY DO NOT SAY
* **No value of `C` or `y₀`**, in either. The second rests on Siegel's theorem, whose constant can
  not be computed.
* **Not the square root of `y`**: a bound `C·y^{1/2+ε}` for the first sum is equivalent to the
  Riemann hypothesis, and nothing here bears on it.

## DIRECTION (rule 3)
* `cert_moebius_sum`: **same proposition**, with the sum written out.
* `cert_moebius_sum_twisted`: **same proposition**. The landed statement has the conjugate of
  `χ(n)`; the conjugate of a character is a character of the same modulus, so a bound for all of
  them is the same bound. The landed `exp(i·t·log n)` is written `n^{it}`.

## WITNESS (rule 6)
The only condition on the constants is `0 < A`. The conditions on `q` and `t` are met by `q = 1` and
`t = 0`.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Finset
open scoped ArithmeticFunction.Moebius

/-- **The sum of `μ(n)` over `n ≤ y` saves any power of `log y`.** For every `A > 0` there are
`C > 0` and `y₀` such that `|∑_{n ≤ y} μ(n)| ≤ C · y/(log y)^A` for all `y ≥ y₀`. -/
theorem cert_moebius_sum (A : ℝ) (hA : 0 < A) :
    ∃ (C : ℝ) (y₀ : ℕ), 0 < C ∧ ∀ y : ℕ, y₀ ≤ y →
      |∑ n ∈ Icc 1 y, (μ n : ℝ)| ≤ C * y / Real.log y ^ A :=
  Salt.SW.mmuRate_holds A hA

/-- **The same with a character and a factor `n^{it}`.** For every `A > 0` there are `C > 0` and
`y₀` such that for all `y ≥ y₀`, all `q ≤ (log y)^12`, all Dirichlet characters `χ` mod `q` and all
real `t` with `|t| ≤ y`, `|∑_{n ≤ y} μ(n) χ(n) n^{it}| ≤ C · y/(log y)^A`. -/
theorem cert_moebius_sum_twisted (A : ℝ) (hA : 0 < A) :
    ∃ (C : ℝ) (y₀ : ℕ), 0 < C ∧ ∀ y : ℕ, y₀ ≤ y →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log y ^ 12 →
        ∀ t : ℝ, |t| ≤ y →
          ‖∑ n ∈ Icc 1 y, (μ n : ℂ) * χ n * (n : ℂ) ^ (t * Complex.I)‖
            ≤ C * y / Real.log y ^ A := by
  obtain ⟨C, y₀, hC, h⟩ := Salt.MR.mmuChiRate_holds_gated A hA
  refine ⟨C, y₀, hC, fun y hy q _ χ hq t ht => ?_⟩
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl fun n hn => ?_))) (h y hy q χ⁻¹ hq t ht)
  have hn0 : (n : ℂ) ≠ 0 := by
    have := (mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  have hχ : (starRingEnd ℂ) (χ⁻¹ (n : ZMod q)) = χ n := by
    rw [starRingEnd_apply, MulChar.star_apply', inv_inv]
  have ht' : (n : ℂ) ^ (t * Complex.I)
      = Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
    push_cast
    ring_nf
  rw [Salt.MR.chiBarTwist, hχ, ht', mul_assoc]

end Salt.Certs
