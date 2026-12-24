/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Certs.Standoff
import Salt.Certs.TwinPrimes
import Salt.Fulcrum.Dichotomy

/-!
# COMPREHENSIBILITY CERTIFICATE — the dichotomy: twin primes, or no Siegel zeros

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
`Salt.Fulcrum.fulcrum_dichotomy` (`cert_dichotomy`) and
`Salt.Fulcrum.not_fulcrum_implies_noSiegelZeros` (`cert_no_siegel_zeros_of_zeros_away`).
`cert_dichotomy_iff` also opens the conclusion of `Salt.HB.heathBrownDichotomy_of_N7`.

## WHAT IT SAYS, in one sentence
**If zeros very near `1` of the `L`-functions of real primitive characters, for arbitrarily large
moduli, would give infinitely many twin primes, then there are infinitely many twin primes or there
are no Siegel zeros.**

A Siegel zero is a real zero `β` of `L(s, χ)`, `χ` a real primitive character modulo `q`, with
`1 − c/log q < β < 1`. That Siegel zeros give twin primes is a theorem of Heath-Brown (1983).

## HOW THE TWO CASES GO
Fix `C > 0` and ask whether real primitive characters with a zero within `1/(C·log q)` of `1` occur
for arbitrarily large `q`. If they do, the hypothesis gives twin primes. If they do not, there are
no Siegel zeros for some `c > 0`: this step, `cert_no_siegel_zeros_of_zeros_away`, is proved with
no further assumption. It is not a formality, because the moduli up to a bound may still have real
zeros near `1`; there are finitely many such characters, and `L(1, χ) ≠ 0` for each.

## WHAT IT DOES NOT SAY
* **The hypothesis of `cert_dichotomy` is not proved here.** The corpus proves it, at one `C`, from
  a further statement that is not proved: `N7Exit`, an evaluation of the main term of Heath-Brown's
  Lemma 5 with uniform constants. `Salt/Certs/HeathBrownLemma5.lean` opens `N7Exit`.
* **Not which of the two holds**, and no value of `c`.
* **No route to twin primes.** If there are no Siegel zeros, it says nothing about twin primes.

## DIRECTION (rule 3)
**Same implications**, their words written out. `cert_fulcrum_iff` and `cert_dichotomy_iff` are
equivalences. The landed definitions also ask that `χ ≠ 1`; that follows from the rest.

## WITNESS (rule 6)
None is given. The hypothesis of `cert_dichotomy` is not proved in this library. For `C` large
enough it is Heath-Brown's theorem of 1983, and for every `C` it holds if there are infinitely many
twin primes. The hypothesis of the other half, that such zeros do not occur for arbitrarily large
`q`, is an open problem.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

/-- **What `FulcrumQualityMin C` says:** there are arbitrarily large `q` with a real primitive
character `χ` modulo `q` whose `L`-function has a zero, real or not, within `1/(C·log q)` of the
point `1`. -/
theorem cert_fulcrum_iff {C : ℝ} (hC : 0 < C) :
    Salt.Fulcrum.FulcrumQualityMin C ↔
      ∀ Q : ℕ, ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        Q < q ∧ χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ.LFunction ρ = 0 ∧
          ‖1 - ρ‖ ≤ 1 / (C * Real.log q) := by
  have hpos : ∀ {q : ℕ}, 1 < q → 0 < C * Real.log q := fun {q} hq =>
    mul_pos hC (Real.log_pos (by exact_mod_cast hq))
  constructor
  · intro h Q
    obtain ⟨q, hq0, χ, ρ, hQ, hprim, hsq, -, hz, hn⟩ := h (max Q 1)
    have h1 : 1 < q := lt_of_le_of_lt (le_max_right _ _) hQ
    exact ⟨q, hq0, χ, ρ, lt_of_le_of_lt (le_max_left _ _) hQ, hprim, hsq, hz,
      (le_div_iff₀ (hpos h1)).mpr hn⟩
  · intro h Q
    obtain ⟨q, hq0, χ, ρ, hQ, hprim, hsq, hz, hn⟩ := h (max Q 1)
    have h1 : 1 < q := lt_of_le_of_lt (le_max_right _ _) hQ
    refine ⟨q, hq0, χ, ρ, lt_of_le_of_lt (le_max_left _ _) hQ, hprim, hsq, ?_, hz,
      (le_div_iff₀ (hpos h1)).mp hn⟩
    rintro rfl
    have h2 : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
    rw [DirichletCharacter.IsPrimitive] at hprim
    omega

/-- **If the zeros stay away from `1` then there are no Siegel zeros.** Let `C > 0`, and suppose
that real primitive characters with a zero of `L(s, χ)` within `1/(C·log q)` of `1` do not occur
for arbitrarily large `q`. Then for some `c > 0` no real primitive character modulo any `q > 1` has
a real zero `β` with `1 − c/log q < β < 1`. -/
theorem cert_no_siegel_zeros_of_zeros_away {C : ℝ} (hC : 0 < C)
    (h : ¬ ∀ Q : ℕ, ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      Q < q ∧ χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ.LFunction ρ = 0 ∧
        ‖1 - ρ‖ ≤ 1 / (C * Real.log q)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ β : ℝ, 1 - c / Real.log q < β → β < 1 → χ.LFunction β ≠ 0 :=
  cert_no_siegel_zeros_iff.mp (Salt.Fulcrum.not_fulcrum_implies_noSiegelZeros hC
    fun hF => h ((cert_fulcrum_iff hC).mp hF))

/-- **What `HeathBrownDichotomy` says:** there are infinitely many twin primes, or for some `c > 0`
no real primitive character modulo any `q > 1` has a real zero `β` of its `L`-function with
`1 − c/log q < β < 1`. -/
theorem cert_dichotomy_iff :
    Salt.TwinBar.HeathBrownDichotomy ↔
      {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite ∨ ∃ c : ℝ, 0 < c ∧
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → χ ^ 2 = 1 →
          ∀ β : ℝ, 1 - c / Real.log q < β → β < 1 → χ.LFunction β ≠ 0 :=
  or_congr cert_twin_prime_conjecture_iff cert_no_siegel_zeros_iff

/-- **The dichotomy, from one implication, assumed.** Let `C > 0`. Suppose that zeros within
`1/(C·log q)` of `1`, for real primitive characters modulo arbitrarily large `q`, would give
infinitely many twin primes. Then there are infinitely many twin primes, or there are no Siegel
zeros. -/
theorem cert_dichotomy {C : ℝ} (hC : 0 < C)
    (h : (∀ Q : ℕ, ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        Q < q ∧ χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ.LFunction ρ = 0 ∧
          ‖1 - ρ‖ ≤ 1 / (C * Real.log q)) →
      {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite ∨ ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ β : ℝ, 1 - c / Real.log q < β → β < 1 → χ.LFunction β ≠ 0 :=
  cert_dichotomy_iff.mp (Salt.Fulcrum.fulcrum_dichotomy hC fun hF =>
    cert_twin_prime_conjecture_iff.mpr (h ((cert_fulcrum_iff hC).mp hF)))

end Salt.Certs
