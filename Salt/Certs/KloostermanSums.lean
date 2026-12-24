/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Weil.EstermannTwoAdic

/-!
# COMPREHENSIBILITY CERTIFICATE — Kloosterman sums, written out

Campaign: the certificate layer (`Salt/Certs/All.lean`). It opens
`Salt.Weil.norm_kloosterman_estermann_nat_of_v2_le`. The older certificates `cert_weil_bound_prime`
and `cert_kloosterman_estermann` (`Salt/Certs/Kloosterman.lean`) keep this library's name
`kloosterman` for the sum; here the sum itself stands in the statement.

## WHAT IT SAYS
Let `k ≥ 1`, and let `a` and `b` be natural numbers. For each residue `t` modulo `k` that has an
inverse `t⁻¹`, take the point `e^{2πi·r/k}` of the unit circle, where `r` is the remainder of
`a·t + b·t⁻¹` modulo `k`. The sum of these points is the Kloosterman sum `S(a, b; k)`. It has `φ(k)`
terms of absolute value 1.

* **For a prime `p` that does not divide both `a` and `b`: `|S(a, b; p)| ≤ 2√p`** (Weil's bound).
* **For every `k` that `512` does not divide: `|S(a, b; k)| ≤ d(k) · √k · √gcd(k, a, b)`**, where
  `d(k)` is the number of divisors of `k`.

## WHAT IT DOES NOT SAY
* Nothing here for the moduli that `512` divides. For these the library has the second bound with
  one more factor, `√(2^v)`, where `2^v` is the largest power of 2 that divides `k`
  (`cert_kloosterman_estermann`).
* It says nothing about sums over a part of the residues.

## DIRECTION (rule 3)
**The same proposition** as the landed theorem for the second bound, with the name `kloosterman`
opened; the landed theorem's condition, that the exponent of 2 in `k` is at most 8, is written "`512`
does not divide `k`". The first bound is the second one at a prime, where `d(p) = 2` and the greatest
common divisor is 1.

## WITNESS (rule 6)
`cert_weil_bound` uses `cert_kloosterman_bound`. `cert_weil_bound_witness` uses `cert_weil_bound` at
`p = 7` and `b = 1`, for every `a`: the bound is `2√7 < 5.3`, and the sum has six terms.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

/-- **Kloosterman sums, for a modulus that `512` does not divide.** The sum of `e^{2πi·r/k}` over the
invertible residues `t` modulo `k`, where `r` is the remainder of `a·t + b·t⁻¹` modulo `k`, is at
most `d(k) · √k · √gcd(k, a, b)` in absolute value. -/
theorem cert_kloosterman_bound {k : ℕ} [NeZero k] (hk : ¬ 512 ∣ k) (a b : ℕ) :
    ‖∑ t : (ZMod k)ˣ, Complex.exp (2 * Real.pi * Complex.I *
        ((a : ZMod k) * (t : ZMod k) + (b : ZMod k) * ((t⁻¹ : (ZMod k)ˣ) : ZMod k)).val / k)‖
      ≤ (k.divisors.card : ℝ) * √(k : ℝ) * √((k.gcd (a.gcd b) : ℕ) : ℝ) := by
  have h2 : k.factorization 2 ≤ 8 := by
    by_contra h
    exact hk ((Nat.prime_two.pow_dvd_iff_le_factorization (k := 9) (NeZero.ne k)).mpr (by omega))
  refine le_trans (le_of_eq ?_) (Salt.Weil.norm_kloosterman_estermann_nat_of_v2_le k h2 a b)
  refine congrArg norm (Finset.sum_congr rfl fun t _ => ?_)
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- **Weil's bound for Kloosterman sums.** Let the prime `p` not divide both `a` and `b`. The sum of
`e^{2πi·r/p}` over the residues `t ≠ 0` modulo `p`, where `r` is the remainder of `a·t + b·t⁻¹`
modulo `p`, is at most `2√p` in absolute value. -/
theorem cert_weil_bound {p : ℕ} [Fact p.Prime] {a b : ℕ} (hab : ¬ (p ∣ a ∧ p ∣ b)) :
    ‖∑ t : (ZMod p)ˣ, Complex.exp (2 * Real.pi * Complex.I *
        ((a : ZMod p) * (t : ZMod p) + (b : ZMod p) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p)).val / p)‖
      ≤ 2 * √(p : ℝ) := by
  have hp : p.Prime := Fact.out
  have h512 : ¬ 512 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h1 | h1
    · omega
    · rw [← h1] at hp
      norm_num at hp
  have hd : p.divisors.card = 2 := by
    rw [hp.divisors, Finset.card_pair hp.one_lt.ne]
  have hg : p.gcd (a.gcd b) = 1 := (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h =>
    hab ⟨h.trans (Nat.gcd_dvd_left a b), h.trans (Nat.gcd_dvd_right a b)⟩
  have h := cert_kloosterman_bound h512 a b
  rwa [hd, hg, Nat.cast_one, Real.sqrt_one, mul_one, Nat.cast_ofNat] at h

/-- Weil's bound at `p = 7` and `b = 1`: six points of the unit circle, whose sum is at most `2√7` in
absolute value for every `a`. -/
theorem cert_weil_bound_witness (a : ℕ) :
    ‖∑ t : (ZMod 7)ˣ, Complex.exp (2 * Real.pi * Complex.I *
        ((a : ZMod 7) * (t : ZMod 7) + ((1 : ℕ) : ZMod 7) * ((t⁻¹ : (ZMod 7)ˣ) : ZMod 7)).val
          / (7 : ℕ))‖
      ≤ 2 * √((7 : ℕ) : ℝ) :=
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  cert_weil_bound (p := 7) (a := a) (b := 1) (by norm_num)

end Salt.Certs
