/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.TwinBar.Witness

/-!
# COMPREHENSIBILITY CERTIFICATE — the Maynard–Tao ratio at two forms, from both sides

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorem certified:
`Salt.TwinBar.M₂_squeeze`. Its upper half alone is `cert_twin_bar` (`Salt/Certs/TwinBar.lean`).

## WHAT IT SAYS, in one sentence
**No continuous weight in the method of Maynard and Tao has a ratio above `2·log 2 = 1.38629…` for
the pair `n`, `n + 2`, and one weight has a ratio of at least `1.383`.**

The method finds two primes among `n` and `n + 2` when some weight has a ratio above `2`, and that
is with the Elliott–Halberstam conjecture granted. So for twin primes it falls short, and the lower
bound here says that the upper one, `2·log 2`, is nearly the whole truth.

## WHAT IT DOES NOT SAY
* **No exact value of the supremum of the ratios.** The literature has one, about `1.38593`; it is
  not proved here.
* **No decimals of `2·log 2`.** The theorem has the number itself; its decimals are a gloss.
* **Nothing about twin primes themselves.** It is a statement about integrals. That the method needs
  a ratio above `2` is a remark of this header, not a part of the theorem.
* **Nothing about other weights**: `F` is continuous on the triangle `0 ≤ t₁`, `0 ≤ t₂`,
  `t₁ + t₂ ≤ 1`.

## DIRECTION (rule 3)
**The same upper bound, and a stronger lower one**: the landed theorem says that some continuous
`F` reaches `1.383`, and here that `F` is written down (it is the `Salt.TwinBar.Fw` of its proof;
`M(F) = 209/196` and `J(F) = 1084/735`). `M` and `J` are the landed `I₂` and `J₁ + J₂`.

## WITNESS (rule 6)
The two hypotheses only name `M` and `J`. The lower half is itself the witness for the upper one:
a weight with `M(F) > 0` at which the bound `2·log 2` is missed by less than `0.004`.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Salt.TwinBar

/-- **The ratio at two forms, from both sides.** For a function `F` of two variables let `M(F)` be
the integral of `F²` over the triangle `T = {0 ≤ t₁, 0 ≤ t₂, t₁ + t₂ ≤ 1}`, and let `J(F)` be the
sum of two integrals: integrate `F` over `T` in one variable, square, integrate in the other. Then
* for every `F` continuous on `T`, `J(F) ≤ 2·log 2·M(F)`, and `2·log 2 = 1.38629…`;
* for `F(t₁, t₂) = 1 + (9/7)(1 − t₁ − t₂)`, `M(F) > 0` and `J(F) ≥ 1.383·M(F)`.

So the supremum of `J/M`, over continuous `F` with `M(F) > 0`, lies between `1.383` and
`2·log 2`. The method of Maynard and Tao would need a value above `2` here. -/
theorem cert_twin_ratio_squeeze (M J : (ℝ → ℝ → ℝ) → ℝ)
    (hM : ∀ F, M F = ∫ t₂ in (0 : ℝ)..1, ∫ t₁ in (0 : ℝ)..(1 - t₂), F t₁ t₂ ^ 2)
    (hJ : ∀ F, J F = (∫ t₂ in (0 : ℝ)..1, (∫ t₁ in (0 : ℝ)..(1 - t₂), F t₁ t₂) ^ 2)
      + ∫ t₁ in (0 : ℝ)..1, (∫ t₂ in (0 : ℝ)..(1 - t₁), F t₁ t₂) ^ 2) :
    (∀ F : ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} →
        J F ≤ 2 * Real.log 2 * M F) ∧
    ∀ F : ℝ → ℝ → ℝ, (∀ t₁ t₂, F t₁ t₂ = 1 + 9 / 7 * (1 - t₁ - t₂)) →
      0 < M F ∧ 1.383 * M F ≤ J F := by
  refine ⟨fun F hF => ?_, fun F hF => ?_⟩
  · rw [hM, hJ]
    exact M₂_squeeze.2 F hF
  · obtain rfl : F = Fw := by
      funext t₁ t₂
      exact hF t₁ t₂
    have h0 : M Fw = 209 / 196 := (hM Fw).trans I₂_Fw
    have h1 : J Fw = 542 / 735 + 542 / 735 := (hJ Fw).trans (congrArg₂ (· + ·) J₁_Fw J₂_Fw)
    rw [h0, h1]
    constructor <;> norm_num

end Salt.Certs
