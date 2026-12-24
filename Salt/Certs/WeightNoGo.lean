/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Chen.WeightNoGo

/-!
# COMPREHENSIBILITY CERTIFICATE — what Chen's weighted count cannot show about twin primes

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorem certified:
`Salt.Chen.no_readable_certificate`.

## WHAT IT SAYS
Six real numbers `a, a₂, a₃, s, p, r` satisfy twelve linear conditions, in which five bounds are
fixed first. A function `Φ` of `a, a₂, a₃, s` only (it may depend on the bounds) is at most `p`
whenever they hold. **Then `Φ` is at most `0` whenever they hold**: it never shows that `p > 0`.

The reason is one line. The conditions see `p` and `r` through their sum and through `p ≥ 0` and
`r ≥ 0` only, so `(p, r)` may be replaced by `(0, p + r)`.

## WHERE THE CONDITIONS COME FROM
In the library's proof of Chen's theorem each of the six is a weighted count of primes `n` for which
`n + 2` has no small prime factor. `a` counts all of them; `a₂`, `a₃` and `s` count them with the
three weights that are subtracted; `p` counts those with `n + 2` prime, and `r` those with `n + 2` a
product of two primes. `Salt.Chen.corpus_feasible` proves the twelve conditions for these counts,
under its own hypotheses. The theorem here is about six numbers, and uses none of this.

## WHAT IT DOES NOT SAY
* **Nothing about twin primes**: not that `p` is `0`, and not that no proof can show `p > 0`.
* Nothing about a `Φ` that uses more than the four numbers.

## DIRECTION (rule 3)
**Same proposition**: the name `Feasible` is unfolded into its twelve conditions.

## WITNESS (rule 6)
`cert_no_readable_certificate_witness` (`Salt/Certs/Witnesses.lean`): the function `0`, at a point
where the twelve conditions hold.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

/-- **Four of the six numbers never show that `p` is positive.** If `Φ a a₂ a₃ s ≤ p` for all real
numbers that satisfy the twelve conditions, then `Φ a a₂ a₃ s ≤ 0` for all of them. -/
theorem cert_no_readable_certificate {L H H₂ H₃ H₄ : ℝ} (Φ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hΦ : ∀ a a₂ a₃ s p r : ℝ, L ≤ a → a ≤ H → 0 ≤ a₂ → a₂ ≤ H₂ → 0 ≤ a₃ → a₃ ≤ H₃ →
      0 ≤ s → s ≤ H₄ → 0 ≤ p → 0 ≤ r → p + r ≤ a → a - a₂ / 2 - a₃ / 2 - s / 2 ≤ p + r →
      Φ a a₂ a₃ s ≤ p) :
    ∀ a a₂ a₃ s p r : ℝ, L ≤ a → a ≤ H → 0 ≤ a₂ → a₂ ≤ H₂ → 0 ≤ a₃ → a₃ ≤ H₃ →
      0 ≤ s → s ≤ H₄ → 0 ≤ p → 0 ≤ r → p + r ≤ a → a - a₂ / 2 - a₃ / 2 - s / 2 ≤ p + r →
      Φ a a₂ a₃ s ≤ 0 := by
  intro a a₂ a₃ s p r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine Salt.Chen.no_readable_certificate (A₁lo := L) (A₁hi := H) (A₂hi := H₂) (A₃hi := H₃)
    (Shi := H₄) Φ (fun b b₂ b₃ t q u h => ?_) a a₂ a₃ s p r ?_
  · unfold Salt.Chen.Feasible at h
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := h
    exact hΦ b b₂ b₃ t q u k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
  · unfold Salt.Chen.Feasible
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end Salt.Certs
