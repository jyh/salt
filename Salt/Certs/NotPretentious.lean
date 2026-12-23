/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.NonPretClose

/-!
# COMPREHENSIBILITY CERTIFICATE — Liouville's function is far from every `n^{it}`

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorem certified:
`Salt.MR.lambda_nonpret`.

## WHAT IT SAYS, in one sentence
**Fix `Q ≥ 1`. For large `x`, `λ` does not imitate on the primes up to `x` any function `n^{it}`
with `|t| ≤ Q·x`: the sum of `|λ(p) − p^{it}|²/(2p)` over `p ≤ x` is at least about a quarter of
`log log x`.**

`λ` is Liouville's function, `−1` at every prime. The sum is the square of what is called the
pretentious distance between `λ` and `n^{it}`; the sum of `1/p` over the primes up to `x` is itself
about `log log x`, so the bound is a fixed share of the largest order that the sum can have.

## WHAT IT DOES NOT SAY
* **No value of `x₀` or `C`.** The theorem says that they exist, for each `Q`.
* **The factor `1/4` is not claimed to be the best one.**
* **Nothing about `λ` times a character**, only about `λ` itself.
* **Nothing about the sums of `λ(n)` themselves.** A bound of this kind is what theorems of
  Halász's type take in, and none of them is part of this one.

## DIRECTION (rule 3)
* `cert_liouville_away_from_twists`: **same inequality**. The landed `pretDistSq` is the sum
  of `(1 − Re(λ(p)·conj(p^{it})))/p`, which is the same number, because both values have modulus
  `1`; `cert_prime_distance` gives the numerator as `1 + cos(t·log p)`.
* `cert_liouville_away_from_twists_rate`: **an implication**. The term in `log log log` and the
  constant `C` are put into `ε·log log x`.

## WITNESS (rule 6)
Not needed: the conditions are `Q ≥ 1` and `ε > 0`, and `t = 0` is always allowed.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Finset ArithmeticFunction Salt.MR

/-- At a prime `p`, half the square of the distance between `λ(p) = −1` and `p^{it}` is
`1 + cos(t·log p)`. -/
theorem cert_prime_distance {p : ℕ} (hp : p.Prime) (t : ℝ) :
    ‖(liouville p : ℂ) - (p : ℂ) ^ (t * Complex.I)‖ ^ 2 / 2 = 1 + Real.cos (t * Real.log p) := by
  have hl : liouville p = -1 := by
    rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]
  have hz : (p : ℂ) ^ (t * Complex.I)
      = Complex.exp (((t * Real.log p : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero), ← Complex.natCast_log]
    congr 1
    push_cast
    ring
  rw [hl, hz, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h := Real.sin_sq_add_cos_sq (t * Real.log p)
  simp only [Int.cast_neg, Int.cast_one, Complex.neg_re, Complex.one_re, Complex.neg_im,
    Complex.one_im]
  linarith

/-- `pretDistSq` between `λ` and `n^{it}` up to `x`, the square of the distance, written out. -/
private theorem pretDistSq_eq (x t : ℝ) :
    pretDistSq lam (costwist t) x
      = ∑ p ∈ Icc 1 ⌊x⌋₊ with p.Prime,
          ‖(liouville p : ℂ) - (p : ℂ) ^ (t * Complex.I)‖ ^ 2 / 2 / p := by
  rw [pretDistSq_liouville_split lam (costwist t) x fun _ _ => rfl]
  refine sum_congr ?_ fun p hp => ?_
  · ext p
    simp only [mem_filter, mem_range, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos, by omega⟩, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  · rw [cert_prime_distance (mem_filter.mp hp).2, costwist_re]

/-- **Liouville's function stays away from every `n^{it}`, with the landed error terms.** For every
`Q ≥ 1` there are `x₀` and `C` such that, for `x ≥ x₀` and `|t| ≤ Q·x`,
`∑_{p ≤ x} |λ(p) − p^{it}|²/(2p) ≥ (1/4)·log log x − 4·log log log(|t| + 16) − C`. -/
theorem cert_liouville_away_from_twists (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ x₀ C : ℝ, ∀ x t : ℝ, x₀ ≤ x → |t| ≤ Q * x →
      1 / 4 * Real.log (Real.log x) - 4 * Real.log (Real.log (Real.log (|t| + 16))) - C
        ≤ ∑ p ∈ Icc 1 ⌊x⌋₊ with p.Prime,
            ‖(liouville p : ℂ) - (p : ℂ) ^ (t * Complex.I)‖ ^ 2 / 2 / p := by
  obtain ⟨x₀, C, h⟩ := lambda_nonpret Q hQ
  exact ⟨x₀, C, fun x t hx ht => pretDistSq_eq x t ▸ h x t hx ht⟩

/-- **The same with one error term.** For every `Q ≥ 1` and `ε > 0` there is `x₀` such that, for
`x ≥ x₀` and `|t| ≤ Q·x`, `∑_{p ≤ x} |λ(p) − p^{it}|²/(2p) ≥ (1/4 − ε)·log log x`. So the sum goes
to infinity with `x`, at a rate that does not depend on `t`. -/
theorem cert_liouville_away_from_twists_rate (Q ε : ℝ) (hQ : 1 ≤ Q) (hε : 0 < ε) :
    ∃ x₀ : ℝ, ∀ x t : ℝ, x₀ ≤ x → |t| ≤ Q * x →
      (1 / 4 - ε) * Real.log (Real.log x)
        ≤ ∑ p ∈ Icc 1 ⌊x⌋₊ with p.Prime,
            ‖(liouville p : ℂ) - (p : ℂ) ^ (t * Complex.I)‖ ^ 2 / 2 / p := by
  obtain ⟨x₁, C, h⟩ := cert_liouville_away_from_twists Q hQ
  have hu : ∀ᶠ u : ℝ in Filter.atTop, 4 * (Real.log 2 + Real.log u) + C ≤ ε * u := by
    filter_upwards [Real.isLittleO_log_id_atTop.def (show 0 < ε / 8 by positivity),
      Filter.eventually_ge_atTop (2 * (4 * Real.log 2 + C) / ε), Filter.eventually_ge_atTop 0]
      with u h1 h2 h3
    have h4 := (le_abs_self _).trans h1
    rw [id, Real.norm_of_nonneg h3] at h4
    rw [div_le_iff₀ hε] at h2
    linarith
  have hll : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨x₀, h₀⟩ := Filter.eventually_atTop.mp ((hll.eventually hu).and
    ((hll.eventually_ge_atTop (Real.log 2)).and
      ((Filter.eventually_ge_atTop x₁).and (Filter.eventually_ge_atTop (Q + 16)))))
  refine ⟨x₀, fun x t hx ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h₀ x hx
  refine le_trans ?_ (h x t h3 ht)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  -- `|t| + 16 ≤ x²`, and three logarithms of it
  have ha : |t| + 16 ≤ x ^ 2 := by nlinarith
  have h16 : 1 < Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
  have hb0 : Real.log 16 ≤ Real.log (|t| + 16) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hb : Real.log (|t| + 16) ≤ 2 * Real.log x := by
    have := Real.log_le_log (by positivity) ha
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hc0 : 0 < Real.log (Real.log (|t| + 16)) := Real.log_pos (h16.trans_le hb0)
  have hc : Real.log (Real.log (|t| + 16)) ≤ 2 * Real.log (Real.log x) := by
    have := Real.log_le_log (by linarith) hb
    rw [Real.log_mul two_ne_zero hlx.ne'] at this
    linarith
  have hd : Real.log (Real.log (Real.log (|t| + 16)))
      ≤ Real.log 2 + Real.log (Real.log (Real.log x)) := by
    have := Real.log_le_log hc0 hc
    rwa [Real.log_mul two_ne_zero (hl2.trans_le h2).ne'] at this
  linarith

end Salt.Certs
