/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.SW.StandoffGate

/-!
# COMPREHENSIBILITY CERTIFICATE — the standoff, the hypothesis of the `_of_standoff` theorems

Campaign: the certificate layer (`Salt/Certs/All.lean`). What it certifies is a hypothesis, not a
theorem: `Salt.SW.NoSiegelZerosAt c`, which the corpus calls the standoff at `c`, and
`Salt.TwinBar.NoSiegelZeros`, which says that it holds at some `c > 0`.

## WHAT IT SAYS, in one sentence
**For every real primitive character `χ` to a modulus `q > 1`, `L(s, χ)` has no zero at a real
point `β` with `1 − c/log q < β < 1`.** A zero there is called a Siegel zero.

## HOW TO READ A ROW WITH IT
A theorem of `docs/RESULTS.md` whose name ends in `_of_standoff` has a twin without the ending and
without this hypothesis. The proof of the twin uses Siegel's theorem, so some of its constants
cannot be computed. The `_of_standoff` form takes the hypothesis at one `c > 0`, and its proof does
without Siegel's theorem.

## WHAT IT DOES NOT SAY
* **Nothing here says that the hypothesis is true.** At every `c` with `0 < c ≤ log 5` it is neither
  proved nor refuted in this repository. Landau's and Page's theorems allow exceptions, and Siegel's
  theorem gives a shorter interval, with a constant that cannot be computed.
* **Nothing about zeros off the real line.**

## DIRECTION (rule 3)
**Equivalences**, both. By the definition, a zero `β < 1` of `L(s, χ)` has `β ≤ 1 − c/log q`; here
that is turned round. The definition also asks that `χ ≠ 1`; that follows, because a primitive
character to a modulus `q > 1` is not the trivial one, and the proof below shows it.

## WITNESS (rule 6)
None: the two theorems have no hypothesis. They say what a hypothesis means, not that it holds.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

/-- **What the standoff at `c` says:** no real primitive character `χ` to a modulus `q > 1` has a
zero of `L(s, χ)` at a real `β` with `1 − c/log q < β < 1`. -/
theorem cert_standoff_iff (c : ℝ) :
    Salt.SW.NoSiegelZerosAt c ↔
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ β : ℝ, 1 - c / Real.log q < β → β < 1 → χ.LFunction β ≠ 0 := by
  constructor
  · intro h q _ χ hq hprim hsq β hβ hβ1 h0
    refine absurd (h q χ hq hprim hsq ?_ β h0 hβ1) (not_le.mpr hβ)
    rintro rfl
    have h1 : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
    rw [DirichletCharacter.IsPrimitive] at hprim
    omega
  · intro h q _ χ hq hprim hsq _ β h0 hβ1
    exact not_lt.mp fun hβ => h q χ hq hprim hsq β hβ hβ1 h0

/-- **No Siegel zeros:** the standoff holds at some `c > 0`. -/
theorem cert_no_siegel_zeros_iff :
    Salt.TwinBar.NoSiegelZeros ↔ ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ β : ℝ, 1 - c / Real.log q < β → β < 1 → χ.LFunction β ≠ 0 :=
  exists_congr fun c => and_congr_right fun _ => cert_standoff_iff c

end Salt.Certs
