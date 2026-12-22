/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorRowCarriedSiblings
import Salt.MR.M4DoorClosePool

/-!
# Witnesses for `DoorRowCarriedPool`, `DoorRowCarriedJoin` and their `_gk` twins (O114)

Both registers are `DoorRowCarried` with three places moved (`M4DoorClosePool`'s header): the
binder block gains `π₀`; the `ε`-window drops `ε ≤ θ₂₉₃ − 1/500` (the base's conjunct 61); the
base's conjuncts 95–97 become five bounds by `π₀` and the envelope's third summand becomes
`188133·π₀`. `DoorRowCarriedJoin` is `DoorRowCarriedPool` with its row sum at `a2RowsSum'`.

| register | conjuncts | from the base | new |
|---|---|---|---|
| `DoorRowCarriedPool` | 99 | 93: base 1–60, 62–94 (`w474_c…`) | 94–99 (`wPool_c…`) |
| `DoorRowCarriedJoin` | 99 | 93: base 1–60, 62–94 (`w474_c…`) | 94–99 (`wJoin_c…`) |
| `…Pool_gk`, `…Join_gk` | 99 | at `K = 0` the register IS its untwinned one | — |

The point is the base point (`Salt/MR/DoorRowCarriedW/Point.lean`) with `ε = θ₂₉₃ − 1/500` kept.
`π₀` is the max of the four left sides it bounds, and `B` is the envelope's own left side, so
neither witness says anything about the size of `π₀` or `B`. At `K = 0` the `_gk` witnesses say
nothing the untwinned ones do not.
-/

noncomputable section

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## `DoorRowCarriedPool` at the base point -/

/-- `π₀` of the `Pool` witness: the max of the four left sides the register bounds by it. -/
def wPoolπ : ℝ :=
  max (max (max (374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ)
    : ℝ))) (5760 * (a2RowsSum w474M w474Xd + (0 : ℝ) * (2 / (w474M : ℝ)))))
    ((Real.log wX) ^ (-theta293 + wε))) (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500))

/-- The grade of the `Pool` witness: the envelope's own left side. -/
def wPoolB : ℝ := 8448 * wC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀)
    + 1787702400 * a2Level1 w474M + 188133 * wPoolπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wPool_c95 : (374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ)
    : ℝ)) ≤ wPoolπ) := by
  unfold wPoolπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem wPool_c94 : ((0 : ℝ) ≤ wPoolπ) := by
  have h0 : 374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ)
      : ℝ)) = 0 := by
    rw [mul_zero, zero_mul, zero_mul]
  exact (le_of_eq h0.symm).trans wPool_c95

theorem wPool_c96 : (5760 * (a2RowsSum w474M w474Xd + (0 : ℝ) * (2 / (w474M : ℝ))) ≤ wPoolπ) := by
  unfold wPoolπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))

theorem wPool_c97 : ((Real.log wX) ^ (-theta293 + wε) ≤ wPoolπ) := by
  unfold wPoolπ
  exact le_max_of_le_left (le_max_right _ _)

theorem wPool_c98 : (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500) ≤ wPoolπ) := by
  unfold wPoolπ
  exact le_max_right _ _

theorem wPool_c99 : (8448 * wC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀) + 1787702400 * a2Level1
    w474M + 188133 * wPoolπ + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45)
    * (1 + Real.log (Real.log wX)) ^ 2) + 6315000 / wh ≤ wPoolB) := by
  exact le_of_eq rfl

/-- **`DoorRowCarriedPool` holds** at the base point, with `π₀ = wPoolπ` and `B = wPoolB`. -/
theorem doorRowCarriedPool_witness :
    DoorRowCarriedPool 0 wcq 0 0 0 0 0 0 0 0 w474χ w474M w474Xd 0 wPoolB :=
  ⟨wP, wQ, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wVJ, wL, wCb, wkmin, wYmax, wε, wC₁, wM₀, wcq, wcg,
      wcW, wSW, wRbar0, wDmask, wPoolπ,
   w474_c01, w474_c02, w474_c03, w474_c04, w474_c05, w474_c06, w474_c07, w474_c08, w474_c09,
      w474_c10, w474_c11, w474_c12, w474_c13, w474_c14, w474_c15, w474_c16, w474_c17, w474_c18,
      w474_c19, w474_c20, w474_c21, w474_c22, w474_c23, w474_c24, w474_c25, w474_c26, w474_c27,
      w474_c28, w474_c29, w474_c30, w474_c31, w474_c32, w474_c33, w474_c34, w474_c35, w474_c36,
      w474_c37, w474_c38, w474_c39, w474_c40, w474_c41, w474_c42, w474_c43, w474_c44, w474_c45,
      w474_c46, w474_c47, w474_c48, w474_c49, w474_c50, w474_c51, w474_c52, w474_c53, w474_c54,
      w474_c55, w474_c56, w474_c57, w474_c58, w474_c59, w474_c60, w474_c62, w474_c63, w474_c64,
      w474_c65, w474_c66, w474_c67, w474_c68, w474_c69, w474_c70, w474_c71, w474_c72, w474_c73,
      w474_c74, w474_c75, w474_c76, w474_c77, w474_c78, w474_c79, w474_c80, w474_c81, w474_c82,
      w474_c83, w474_c84, w474_c85, w474_c86, w474_c87, w474_c88, w474_c89, w474_c90, w474_c91,
      w474_c92, w474_c93, w474_c94, wPool_c94, wPool_c95, wPool_c96, wPool_c97, wPool_c98,
      wPool_c99⟩

/-! ## `DoorRowCarriedJoin` at the base point -/

/-- `π₀` of the `Join` witness: the max of the four left sides the register bounds by it. -/
def wJoinπ : ℝ :=
  max (max (max (374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ)
    : ℝ))) (5760 * (a2RowsSum' w474M w474Xd + (0 : ℝ) * (2 / (w474M : ℝ)))))
    ((Real.log wX) ^ (-theta293 + wε))) (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500))

/-- The grade of the `Join` witness: the envelope's own left side. -/
def wJoinB : ℝ := 8448 * wC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀)
    + 1787702400 * a2Level1 w474M + 188133 * wJoinπ
    + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45) * (1 + Real.log (Real.log wX)) ^ 2)
    + 6315000 / wh

theorem wJoin_c95 : (374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ)
    : ℝ)) ≤ wJoinπ) := by
  unfold wJoinπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem wJoin_c94 : ((0 : ℝ) ≤ wJoinπ) := by
  have h0 : 374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (Adoor w474M) (3072 * w474M) 1 : ℕ)
      : ℝ)) = 0 := by
    rw [mul_zero, zero_mul, zero_mul]
  exact (le_of_eq h0.symm).trans wJoin_c95

theorem wJoin_c96 : (5760 * (a2RowsSum' w474M w474Xd + (0 : ℝ) * (2 / (w474M : ℝ))) ≤ wJoinπ) := by
  unfold wJoinπ
  exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))

theorem wJoin_c97 : ((Real.log wX) ^ (-theta293 + wε) ≤ wJoinπ) := by
  unfold wJoinπ
  exact le_max_of_le_left (le_max_right _ _)

theorem wJoin_c98 : (4096 * (Real.log wX) ^ (-(1 : ℝ) + 1 / 500) ≤ wJoinπ) := by
  unfold wJoinπ
  exact le_max_right _ _

theorem wJoin_c99 : (8448 * wC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀) + 1787702400 * a2Level1
    w474M + 188133 * wJoinπ + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ) / 45)
    * (1 + Real.log (Real.log wX)) ^ 2) + 6315000 / wh ≤ wJoinB) := by
  exact le_of_eq rfl

/-- **`DoorRowCarriedJoin` holds** at the base point, with `π₀ = wJoinπ` and `B = wJoinB`. -/
theorem doorRowCarriedJoin_witness :
    DoorRowCarriedJoin 0 wcq 0 0 0 0 0 0 0 0 w474χ w474M w474Xd 0 wJoinB :=
  ⟨wP, wQ, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wVJ, wL, wCb, wkmin, wYmax, wε, wC₁, wM₀, wcq, wcg,
      wcW, wSW, wRbar0, wDmask, wJoinπ,
   w474_c01, w474_c02, w474_c03, w474_c04, w474_c05, w474_c06, w474_c07, w474_c08, w474_c09,
      w474_c10, w474_c11, w474_c12, w474_c13, w474_c14, w474_c15, w474_c16, w474_c17, w474_c18,
      w474_c19, w474_c20, w474_c21, w474_c22, w474_c23, w474_c24, w474_c25, w474_c26, w474_c27,
      w474_c28, w474_c29, w474_c30, w474_c31, w474_c32, w474_c33, w474_c34, w474_c35, w474_c36,
      w474_c37, w474_c38, w474_c39, w474_c40, w474_c41, w474_c42, w474_c43, w474_c44, w474_c45,
      w474_c46, w474_c47, w474_c48, w474_c49, w474_c50, w474_c51, w474_c52, w474_c53, w474_c54,
      w474_c55, w474_c56, w474_c57, w474_c58, w474_c59, w474_c60, w474_c62, w474_c63, w474_c64,
      w474_c65, w474_c66, w474_c67, w474_c68, w474_c69, w474_c70, w474_c71, w474_c72, w474_c73,
      w474_c74, w474_c75, w474_c76, w474_c77, w474_c78, w474_c79, w474_c80, w474_c81, w474_c82,
      w474_c83, w474_c84, w474_c85, w474_c86, w474_c87, w474_c88, w474_c89, w474_c90, w474_c91,
      w474_c92, w474_c93, w474_c94, wJoin_c94, wJoin_c95, wJoin_c96, wJoin_c97, wJoin_c98,
      wJoin_c99⟩

/-! ## The `_gk` twins at `K = 0` -/

/-- At the lever `K = 0` the levered row sum is the base one. -/
theorem a2RowsSum_gk_zero (M Xd : ℕ) : a2RowsSum_gk 0 M Xd = a2RowsSum M Xd := by
  unfold a2RowsSum_gk a2RowsSum
  rw [s13GK_zero]

/-- At the lever `K = 0` the levered `X_d`-free row sum is the base one. -/
theorem a2RowsSum'_gk_zero (M Xd : ℕ) : a2RowsSum'_gk 0 M Xd = a2RowsSum' M Xd := by
  unfold a2RowsSum'_gk a2RowsSum'
  rw [s13GK_zero]

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedPool`, at every argument. -/
theorem doorRowCarriedPool_gk_zero_iff (Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedPool_gk 0 Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedPool Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedPool_gk DoorRowCarriedPool
  rw [doorChiCoeff_gk_zero, s13GK_zero, a2RowsSum_gk_zero]

/-- **`DoorRowCarriedPool_gk` holds** at `K = 0` and the base point. -/
theorem doorRowCarriedPool_gk_witness :
    DoorRowCarriedPool_gk 0 0 wcq 0 0 0 0 0 0 0 0 w474χ w474M w474Xd 0 wPoolB :=
  (doorRowCarriedPool_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr doorRowCarriedPool_witness

/-- At the lever `K = 0` the levered register IS `DoorRowCarriedJoin`, at every argument. -/
theorem doorRowCarriedJoin_gk_zero_iff (Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarriedJoin_gk 0 Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarriedJoin Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarriedJoin_gk DoorRowCarriedJoin
  rw [doorChiCoeff_gk_zero, s13GK_zero, a2RowsSum'_gk_zero]

/-- **`DoorRowCarriedJoin_gk` holds** at `K = 0` and the base point. -/
theorem doorRowCarriedJoin_gk_witness :
    DoorRowCarriedJoin_gk 0 0 wcq 0 0 0 0 0 0 0 0 w474χ w474M w474Xd 0 wJoinB :=
  (doorRowCarriedJoin_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr doorRowCarriedJoin_witness

end Salt.MR

#audit_axioms Salt.MR.doorRowCarriedPool_witness Salt.MR.doorRowCarriedJoin_witness
#audit_axioms Salt.MR.a2RowsSum_gk_zero Salt.MR.a2RowsSum'_gk_zero
#audit_axioms Salt.MR.doorRowCarriedPool_gk_zero_iff Salt.MR.doorRowCarriedJoin_gk_zero_iff
#audit_axioms Salt.MR.doorRowCarriedPool_gk_witness Salt.MR.doorRowCarriedJoin_gk_witness
