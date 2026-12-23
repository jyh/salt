/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.HB.CrownTheorem1

/-!
# COMPREHENSIBILITY CERTIFICATE — one real zero near `1` pushes the other zeros away

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorem certified:
`Salt.HB.dh_repulsion_tall_at`, the Deuring–Heilbronn phenomenon with its two exponents given.

## WHAT IT SAYS, in one sentence
**If the `L`-function of a real primitive character modulo `q` has a real zero `β` with
`(1 − β)·log q` very small, then its other zeros, up to a height that is a fixed power of `q`, keep
away from the line `Re s = 1`, and the smaller that product is, the wider the strip that they leave
free.**

Write `Q = q(|Im ρ| + 2)` for a zero `ρ` of `L(s, χ)`, `χ` modulo `q`. The known zero-free region
is `Re ρ ≤ 1 − c₀/log Q`. With a real zero `β`, `cert_zeros_pushed_away` puts in the place of `c₀`
the number `log(c / ((1 − β)(log Q + 2))) / 680`, which grows without bound as the product
`(1 − β)(log Q + 2)` goes to `0`; its `c` is another constant. That `β` is near to `1` is not
enough: `Q` counts as well.

## WHAT IT DOES NOT SAY
* **Nothing when `1 − β` is not small.** If `1 − β ≥ c/(log Q + 2)` the logarithm is `≤ 0` and the
  bound says no more than `Re ρ ≤ 1`. So the content is where `β` is nearer to `1` than that.
* **No value of `c`**: it is some positive number, and the landed theorem says only that it is at
  most `1/126848`. The exponent `680` is not the best: the proof has `215` in the same bound for
  the zeros with `Re ρ ≤ β` and `Re ρ ≤ 1 − c₀/log Q` (`Salt.SW.dh_repulsion_k1_of_floor`).
* **Not that such a `β` exists.** None is known.
* **Nothing about zeros of other characters**, and nothing about zeros with `Re ρ < 16/17`.

## DIRECTION (rule 3)
**An implication from the landed theorem**, with fewer conditions. That one has two cases: `ρ` not
real, or `ρ` outside the zero-free region of the corpus; and it asks for `Re ρ ≤ β` and `Re ρ < 1`.
Here `ρ` is any other zero. The rest comes from two theorems of the corpus:
`Salt.Fulcrum.zero_free_region_all_numeral`, and Landau's theorem that two real zeros cannot both be
very near `1` (`Salt.SW.landau_one_exceptional_at`). `cert_zeros_pushed_away` is
`cert_deuring_heilbronn` solved for `Re ρ`.

## WITNESS (rule 6)
None can be given: the hypothesis asks for a real zero `β > 1/2`, and none is known for any real
primitive character.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

/-- **The bound for `β`.** There is a `c > 0` such that, for every real primitive
character `χ` modulo `q > 1`, every real zero `β > 1/2` of its `L`-function and every other zero `ρ`
with `Re ρ ≥ 16/17`, the distance `1 − β` is at least `c·Q^(−680(1 − Re ρ)) / (log Q + 2)`, where
`Q = q(|Im ρ| + 2)`. -/
theorem cert_deuring_heilbronn :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ β : ℝ, 1 / 2 < β → χ.LFunction β = 0 →
          ∀ ρ : ℂ, ρ ≠ β → 16 / 17 ≤ ρ.re → χ.LFunction ρ = 0 →
            c * (q * (|ρ.im| + 2)) ^ (-(680 * (1 - ρ.re))) /
              (Real.log (q * (|ρ.im| + 2)) + 2) ≤ 1 - β := by
  obtain ⟨c, hc, hc1, -, h2⟩ := Salt.HB.dh_repulsion_tall_at
  refine ⟨c, hc, fun q _ χ hq hp hsq β hβ hzβ ρ hne hlo hz => ?_⟩
  have h1 : χ ≠ 1 := by
    rintro rfl
    have h3 : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
    rw [DirichletCharacter.IsPrimitive] at hp
    omega
  have hβ1 : β < 1 := lt_of_not_ge fun hcon =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) (by simpa using hcon) hzβ
  have hρ1 : ρ.re < 1 := lt_of_not_ge fun hcon =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h1) hcon hz
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (4 : ℝ) ≤ q * (|ρ.im| + 2) := by nlinarith [abs_nonneg ρ.im]
  have hL : 0 < Real.log (q * (|ρ.im| + 2)) := Real.log_pos (by linarith)
  -- one of the two zeros is not very near `1`: the zero-free region, or Landau for two real zeros
  have hor : ρ.re ≤ 1 - 1 / 126848 / Real.log (q * (|ρ.im| + 2)) ∨
      β ≤ 1 - 1 / 126848 / Real.log (q * (|ρ.im| + 2)) := by
    by_cases him : ρ.im = 0
    · have hw : 1 / 126848 / Real.log (q * (|ρ.im| + 2)) ≤ 1 / 5000 / Real.log (4 * q) := by
        have h4 : Real.log (4 * q) ≤ 2 * Real.log (q * (|ρ.im| + 2)) := by
          rw [← Real.log_rpow (by linarith)]
          refine Real.log_le_log (by linarith) ?_
          rw [him, abs_zero, zero_add, Real.rpow_two]
          nlinarith
        have h5 : 0 < Real.log (4 * q) := Real.log_pos (by linarith)
        rw [div_le_div_iff₀ hL h5]
        linarith
      have hρ : ((ρ.re : ℝ) : ℂ) = ρ := Complex.ext (by simp) (by simp [him])
      by_contra! hcon
      have heq := (Salt.SW.landau_one_exceptional_at hp h1 (β₁ := ρ.re) (β₂ := β)
        (by rw [hρ]; exact hz) hzβ (by linarith [hcon.1]) (by linarith [hcon.2])).1
      exact hne (by rw [← hρ, heq])
    · exact Or.inl (Salt.Fulcrum.zero_free_region_all_numeral q χ hp h1 hz (by linarith)
        (Or.inr him))
  by_cases hβ2 : β ≤ 1 - 1 / 126848 / Real.log (q * (|ρ.im| + 2))
  · -- `β` is the one that is not near `1`: the bound holds whatever `ρ` is
    have hr : ((q : ℝ) * (|ρ.im| + 2)) ^ (-(680 * (1 - ρ.re))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h6 : c * (q * (|ρ.im| + 2)) ^ (-(680 * (1 - ρ.re))) /
        (Real.log (q * (|ρ.im| + 2)) + 2) ≤ 1 / 126848 / Real.log (q * (|ρ.im| + 2)) :=
      div_le_div₀ (by norm_num) (le_trans (mul_le_of_le_one_right hc.le hr) hc1) hL (by linarith)
    linarith
  · have hρ2 := hor.resolve_right hβ2
    have h7 := h2 q χ hp h1 hsq hq β hzβ hβ hβ1 ρ hz hρ2 hlo hρ1 (by linarith)
    simpa only [Salt.HB.dhB, Salt.HB.dhK, Real.rpow_one, ge_iff_le] using h7

/-- **One real zero near `1` pushes the other zeros away.** There is a `c > 0` such that the
following holds. Let `χ` be a real primitive character modulo `q > 1` whose `L`-function has a real
zero `β > 1/2`. Then every other zero `ρ` with `Re ρ ≥ 16/17`, real or not, satisfies
`Re ρ ≤ 1 − log(c / ((1 − β)(log Q + 2))) / (680·log Q)`, where `Q = q(|Im ρ| + 2)`. -/
theorem cert_zeros_pushed_away :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive → χ ^ 2 = 1 →
        ∀ β : ℝ, 1 / 2 < β → χ.LFunction β = 0 →
          ∀ ρ : ℂ, ρ ≠ β → 16 / 17 ≤ ρ.re → χ.LFunction ρ = 0 →
            ρ.re ≤ 1 - Real.log (c / ((1 - β) * (Real.log (q * (|ρ.im| + 2)) + 2))) /
              (680 * Real.log (q * (|ρ.im| + 2))) := by
  obtain ⟨c, hc, h⟩ := cert_deuring_heilbronn
  refine ⟨c, hc, fun q _ χ hq hp hsq β hβ hzβ ρ hne hlo hz => ?_⟩
  have key := h q χ hq hp hsq β hβ hzβ ρ hne hlo hz
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : (1 : ℝ) < q * (|ρ.im| + 2) := by nlinarith [abs_nonneg ρ.im]
  generalize (q : ℝ) * (|ρ.im| + 2) = Q at key hQ ⊢
  have hL : 0 < Real.log Q := Real.log_pos hQ
  have hQ0 : 0 < Q := by linarith
  have hP : 0 < Q ^ (680 * (1 - ρ.re)) := Real.rpow_pos_of_pos hQ0 _
  rw [Real.rpow_neg hQ0.le] at key
  have hδ : 0 < 1 - β := lt_of_lt_of_le (by positivity) key
  have h1 : c / ((1 - β) * (Real.log Q + 2)) ≤ Q ^ (680 * (1 - ρ.re)) := by
    rw [div_le_iff₀ (by positivity)] at key ⊢
    rw [← div_eq_mul_inv, div_le_iff₀ hP] at key
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_rpow hQ0] at h2
  have h3 : Real.log (c / ((1 - β) * (Real.log Q + 2))) / (680 * Real.log Q) ≤ 1 - ρ.re := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

end Salt.Certs
