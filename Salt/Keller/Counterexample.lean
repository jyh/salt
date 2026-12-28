/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib

/-!
# A counterexample to the Jacobian conjecture, checked by computation

**The conjecture** (in characteristic zero): a polynomial map `F : 𝔸ⁿ → 𝔸ⁿ` whose Jacobian
determinant is a nonzero constant has a polynomial inverse. A map with an inverse is injective, so
one map with a nonzero constant Jacobian determinant that sends two points to the same point
refutes it. This file checks such a map in dimension 3:

```
P = (1 + xy)³·z + y²·(1 + xy)·(4 + 3xy)
Q = y + 3x·(1 + xy)²·z + 3x·y²·(4 + 3xy)
R = 2x − 3x²·y − x³·z                          (x = X 0, y = X 1, z = X 2)
```

**The argument has two halves, and both are finite computations.**
1. `jacobian_det`: the determinant is `−2`, as an identity of polynomials over `ℚ`. So it holds over
   every field of characteristic zero, and not only at rational points.
2. `keller_not_injective`: `F(0, 0, −1/4) = F(1, −3/2, 13/2) = (−1/4, 0, 0)`.

The headline `jacobian_conjecture_counterexample` puts the two side by side. The conjecture itself,
and the step "has an inverse, so is injective", are said here in words and are not stated in Lean.

**Not checked here:** the rest of the preprint (its global geometry, Propositions 4.x and the
incidence variety; the behaviour at infinity, Theorem 2.2 and Corollary 2.3; dimensions `n > 3`).

The map was announced on 2026-07-20 by L. Alpöge (crediting A. Mathew and the Fable model), preprint
*"A counterexample to the Jacobian conjecture"*, Theorem 3.1. The page `docs/readable/1-keller.md`
explains the proof without Lean.
-/

open MvPolynomial

namespace Keller

/-! ## The map -/

/-- First coordinate `P = (1 + xy)³·z + y²·(1 + xy)·(4 + 3xy)`. -/
noncomputable def P : MvPolynomial (Fin 3) ℚ :=
  (1 + X 0 * X 1) ^ 3 * X 2 + X 1 ^ 2 * (1 + X 0 * X 1) * (4 + 3 * (X 0 * X 1))

/-- Second coordinate `Q = y + 3x·(1 + xy)²·z + 3x·y²·(4 + 3xy)`. -/
noncomputable def Q : MvPolynomial (Fin 3) ℚ :=
  X 1 + 3 * X 0 * (1 + X 0 * X 1) ^ 2 * X 2 + 3 * X 0 * X 1 ^ 2 * (4 + 3 * (X 0 * X 1))

/-- Third coordinate `R = 2x − 3x²·y − x³·z`. -/
noncomputable def R : MvPolynomial (Fin 3) ℚ :=
  2 * X 0 - 3 * X 0 ^ 2 * X 1 - X 0 ^ 3 * X 2

/-- The map `F = (P, Q, R)` as a vector of polynomials. -/
noncomputable def F : Fin 3 → MvPolynomial (Fin 3) ℚ := ![P, Q, R]

/-! ## First half: the Jacobian determinant is the constant `−2` -/

/-- The formal Jacobian matrix `J i j = ∂ F i / ∂ x_j`. The derivatives are formal derivatives of
polynomials (`pderiv`); no limit is taken. -/
noncomputable def J : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℚ) :=
  fun i j => pderiv j (F i)

/-- The derivative of a numeral `n ≥ 2` is `0`. The general fact is known for the image of a natural
number; the first line says that a numeral is such an image. -/
private theorem pderiv_ofNat (i : Fin 3) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (OfNat.ofNat n : MvPolynomial (Fin 3) ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := MvPolynomial (Fin 3) ℚ) (n := n)]
  exact (pderiv i).map_natCast _

-- The determinant expands to a large polynomial, and the default recursion depth (512) is too small
-- for carrying the derivatives through it.
set_option maxRecDepth 8000 in
/-- **First half.** The Jacobian determinant of `F` is the constant polynomial `−2`: differentiate,
write out the determinant, and see all other monomials cancel. -/
theorem jacobian_det : J.det = C (-2) := by
  -- Step 1. The derivative of one variable with respect to another is 0. We say so for each of the
  -- six pairs, so that step 3 can use it without having to prove that the two indices differ.
  have dy_dx : pderiv 0 (X 1 : MvPolynomial (Fin 3) ℚ) = 0 := pderiv_X_of_ne (by decide)
  have dz_dx : pderiv 0 (X 2 : MvPolynomial (Fin 3) ℚ) = 0 := pderiv_X_of_ne (by decide)
  have dx_dy : pderiv 1 (X 0 : MvPolynomial (Fin 3) ℚ) = 0 := pderiv_X_of_ne (by decide)
  have dz_dy : pderiv 1 (X 2 : MvPolynomial (Fin 3) ℚ) = 0 := pderiv_X_of_ne (by decide)
  have dx_dz : pderiv 2 (X 0 : MvPolynomial (Fin 3) ℚ) = 0 := pderiv_X_of_ne (by decide)
  have dy_dz : pderiv 2 (X 1 : MvPolynomial (Fin 3) ℚ) = 0 := pderiv_X_of_ne (by decide)
  -- The coefficients 2, 3 and 4 of P, Q, R are constants, so their derivatives are 0 as well.
  have d_two : ∀ i : Fin 3, pderiv i (2 : MvPolynomial (Fin 3) ℚ) = 0 := fun i => pderiv_ofNat i 2
  have d_three : ∀ i : Fin 3, pderiv i (3 : MvPolynomial (Fin 3) ℚ) = 0 := fun i => pderiv_ofNat i 3
  have d_four : ∀ i : Fin 3, pderiv i (4 : MvPolynomial (Fin 3) ℚ) = 0 := fun i => pderiv_ofNat i 4
  -- Step 2. Write the 3 × 3 determinant out as its six products, and the constant polynomial −2 as
  -- the number −2, so that both sides are ordinary expressions.
  have constant_as_number : (C (-2 : ℚ) : MvPolynomial (Fin 3) ℚ) = -2 := by
    rw [map_neg, _root_.map_ofNat]
  rw [constant_as_number, Matrix.det_fin_three]
  -- Step 3. Put in the nine entries ∂Fᵢ/∂xⱼ, and carry each derivative through sums, products and
  -- powers down to the variables, where step 1 (or ∂xⱼ/∂xⱼ = 1) removes it.
  simp only [J, F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, P, Q, R,
    map_add, map_sub, pderiv_mul, pderiv_pow, pderiv_one,
    pderiv_X_self, dy_dx, dz_dx, dx_dy, dz_dy, dx_dz, dy_dz, d_two, d_three, d_four]
  -- Step 4. No derivative is left: what remains is an identity between two polynomials in x, y, z,
  -- and multiplying out proves it. There is no idea here; the idea is the choice of P, Q, R.
  ring

/-! ## Second half: two points with one image -/

/-- The map `ℚ³ → ℚ³` that `F` defines, by evaluation. -/
noncomputable def Fmap (p : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => eval p (F i)

/-- `F(0, 0, −1/4) = (−1/4, 0, 0)`: at `x = y = 0` the map is `(z, 0, 0)`. -/
theorem eval_point0 : Fmap ![0, 0, -1/4] = ![-1/4, 0, 0] := by
  funext i
  fin_cases i <;> simp [Fmap, F, P, Q, R]

/-- `F(1, −3/2, 13/2) = (−1/4, 0, 0)`. Here `1 + xy = −1/2` and `4 + 3xy = −1/2`, so for instance
`P = −13/16 + 9/16 = −1/4`. -/
theorem eval_point1 : Fmap ![1, -3/2, 13/2] = ![-1/4, 0, 0] := by
  funext i
  fin_cases i <;> simp [Fmap, F, P, Q, R] <;> norm_num

/-- **Second half.** `F` is not injective on `ℚ³`. -/
theorem keller_not_injective : ¬ Function.Injective Fmap := by
  intro injective
  -- The two points have the same image,
  have same_image : Fmap ![0, 0, -1/4] = Fmap ![1, -3/2, 13/2] := by
    rw [eval_point0, eval_point1]
  -- so injectivity would make them equal,
  have same_point := injective same_image
  -- but their first coordinates are 0 and 1.
  have zero_eq_one := congrFun same_point 0
  norm_num at zero_eq_one

/-! ## The headline -/

/-- **The counterexample to the Jacobian conjecture (Theorem 3.1).** The Jacobian determinant of `F`
is the nonzero constant `−2`, and yet `F` is not injective, so it has no inverse of any kind. -/
theorem jacobian_conjecture_counterexample :
    J.det = C (-2) ∧ ¬ Function.Injective Fmap :=
  ⟨jacobian_det, keller_not_injective⟩

/-! ## Besides: a third point

The headline does not use this section. -/

/-- `F(−1, 3/2, 13/2) = (−1/4, 0, 0)`: a third point over the same image. -/
theorem eval_point2 : Fmap ![-1, 3/2, 13/2] = ![-1/4, 0, 0] := by
  funext i
  fin_cases i <;> simp [Fmap, F, P, Q, R] <;> norm_num

/-- The three points are pairwise distinct: their `x`-coordinates are `0`, `1`, `−1`. -/
theorem points_pairwise_distinct :
    (![0, 0, -1/4] : Fin 3 → ℚ) ≠ ![1, -3/2, 13/2] ∧
    (![0, 0, -1/4] : Fin 3 → ℚ) ≠ ![-1, 3/2, 13/2] ∧
    (![1, -3/2, 13/2] : Fin 3 → ℚ) ≠ ![-1, 3/2, 13/2] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact absurd (congrFun h 0) (by norm_num)

/-! ## Besides: the collision over `ℂ`

Only the collision is proved again here. That the determinant is `−2` over `ℂ` as well follows from
the identity over `ℚ`, but it is not stated as a theorem. -/

/-- The coordinates of `F` pushed to `ℂ` coefficients via `algebraMap ℚ ℂ` and
`MvPolynomial.map`. -/
noncomputable def Fℂ : Fin 3 → MvPolynomial (Fin 3) ℂ := fun i => map (algebraMap ℚ ℂ) (F i)

/-- The induced evaluation map `ℂ³ → ℂ³`. -/
noncomputable def FmapC (p : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => eval p (Fℂ i)

/-- `F(0, 0, -1/4) = (-1/4, 0, 0)` over `ℂ`. -/
theorem evalC_point0 : FmapC ![0, 0, -1/4] = ![-1/4, 0, 0] := by
  funext i
  fin_cases i <;> simp [FmapC, Fℂ, F, P, Q, R]

/-- `F(1, -3/2, 13/2) = (-1/4, 0, 0)` over `ℂ`. -/
theorem evalC_point1 : FmapC ![1, -3/2, 13/2] = ![-1/4, 0, 0] := by
  funext i
  fin_cases i <;> simp [FmapC, Fℂ, F, P, Q, R] <;> norm_num

/-- The map `ℂ³ → ℂ³` is not injective either: the same two points, the same argument. -/
theorem keller_not_injective_C : ¬ Function.Injective FmapC := by
  intro injective
  have same_image : FmapC ![0, 0, -1/4] = FmapC ![1, -3/2, 13/2] := by
    rw [evalC_point0, evalC_point1]
  have zero_eq_one := congrFun (injective same_image) 0
  norm_num at zero_eq_one

end Keller
