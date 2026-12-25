/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.SW.StandoffGate

/-!
# The range of the standoff constant: `NoSiegelZerosAt c` is false for `c > log 5`

`NoSiegelZerosAt c` (`StandoffGate.lean`) bounds every real zero `β < 1` of `L(s, χ)` by
`1 − c / log q`, and puts no lower bound on `β`. A trivial zero is a real zero. For an even
primitive quadratic character `χ ≠ 1` mod `q` the point `0` is one, so the Prop gives
`0 ≤ 1 − c / log q`, that is `c ≤ log q`. The quadratic character mod `5` is even
(`−1 = 2²`), so `c ≤ log 5`, which is about `1.609`.

## What this does and does not say

* For `c > log 5` the hypothesis `NoSiegelZerosAt c` is false, so a theorem that assumes it says
  nothing at such a `c`. The `_of_standoff` theorems take one fixed `c > 0`: they have content
  only for `c ≤ log 5`.
* It says nothing about a zero near `1`. For `0 < c ≤ log 5` the Prop is neither proved nor
  refuted in this repository.
* The zero at `0` is classical, and mathlib has the value (`ZMod.LFunction_apply_zero_of_even`).
-/

open DirichletCharacter

namespace Salt.SW

/-- **The trivial zero at `0`**: `L(0, χ) = 0` for an even character `χ` mod `q > 1`. -/
theorem LFunction_zero_of_even {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.Even) : LFunction χ 0 = 0 := by
  haveI : Fact (1 < q) := ⟨hq⟩
  have h : LFunction χ 0 = -χ 0 / 2 := ZMod.LFunction_apply_zero_of_even hχ.to_fun
  rw [h, MulChar.map_zero, neg_zero, zero_div]

/-- **An even primitive quadratic character bounds the standoff constant**: if
`NoSiegelZerosAt c` holds and `χ ≠ 1` is an even primitive quadratic character mod `q > 1`, then
`c ≤ log q`, by the zero of `L(s, χ)` at `0`. -/
theorem NoSiegelZerosAt.le_log_of_even {c : ℝ} (hS : NoSiegelZerosAt c) {q : ℕ} [NeZero q]
    (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1)
    (hne : χ ≠ 1) (heven : χ.Even) : c ≤ Real.log q := by
  have hL : LFunction χ ((0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_zero]
    exact LFunction_zero_of_even hq heven
  have h : (0 : ℝ) ≤ 1 - c / Real.log q := hS q χ hq hprim hsq hne 0 hL zero_lt_one
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  exact (div_le_one hlog).mp (by linarith)

/-- **The standoff constant is at most `log 5`**: `NoSiegelZerosAt c` is false for every
`c > log 5`. The witness is the quadratic character mod `5`, which is even, and its zero at `0`. -/
theorem not_noSiegelZerosAt_of_log_five_lt {c : ℝ} (hc : Real.log 5 < c) :
    ¬ NoSiegelZerosAt c := by
  intro hS
  have hne0 : (-1 : ZMod 5) ≠ 0 := by decide
  have h22 : (-1 : ZMod 5) = 2 * 2 := by decide
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : DirichletCharacter ℂ 5,
      χ = (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ) := ⟨_, rfl⟩
  have hne : χ ≠ 1 := by
    rw [hχ]
    refine (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).mpr (quadraticChar_ne_one ?_)
    rw [ZMod.ringChar_zmod_n]
    norm_num
  have hsq : χ ^ 2 = 1 := by
    rw [hχ]
    exact ((quadraticChar_isQuadratic (ZMod 5)).comp _).sq_eq_one
  have hprim : χ.IsPrimitive := by
    rcases Nat.Prime.eq_one_or_self_of_dvd (by norm_num) _ (conductor_dvd_level χ) with h | h
    · exact absurd (eq_one_iff_conductor_eq_one.mpr h) hne
    · exact h
  have heven : χ.Even := by
    have hsquare : quadraticChar (ZMod 5) (-1) = 1 :=
      (quadraticChar_one_iff_isSquare hne0).mpr ⟨2, h22⟩
    change χ (-1) = 1
    rw [hχ, MulChar.ringHomComp_apply, hsquare, map_one]
  have h : c ≤ Real.log (5 : ℕ) := hS.le_log_of_even (by norm_num) hprim hsq hne heven
  rw [Nat.cast_ofNat] at h
  exact absurd h (not_le.mpr hc)

/-- **At `c = 2` the standoff hypothesis is false**, since `log 5 < 2`. -/
theorem not_noSiegelZerosAt_two : ¬ NoSiegelZerosAt 2 := by
  refine not_noSiegelZerosAt_of_log_five_lt ((Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_)
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [h2]
  nlinarith

end Salt.SW
