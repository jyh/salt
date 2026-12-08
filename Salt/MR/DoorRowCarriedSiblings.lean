/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorRowCarriedWitness

/-!
# Witnesses for the `DoorRowCarried` family (O114), from the base witness

`doorRowCarried_witness` (`Salt/MR/DoorRowCarriedWitness.lean`) inhabits the base register. A
sibling that differs from the base only by a lever which is the identity at one value is inhabited
at that value by the same point.

| register | point | route |
|---|---|---|
| `DoorRowCarried_gk` | `K = 0`, the base point | `s13GK_zero`: at `K = 0` it IS the base |

At `K = 0` the lever is the identity, so this witness says nothing the base witness does not: it
shows the `_gk` register's statement is satisfiable, not that any `K > 0` is.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-- At the lever `K = 0` the door's levered coefficient is the base one: `s13GK 0 M = 3072 * M`. -/
theorem doorChiCoeff_gk_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) :
    doorChiCoeff_gk 0 χ M = doorChiCoeff χ M := by
  unfold doorChiCoeff_gk doorChiCoeff
  rw [s13GK_zero]

/-- At the lever `K = 0` the levered register IS the base register, at every argument. -/
theorem doorRowCarried_gk_zero_iff (Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (M Xd j : ℕ) (B : ℝ) :
    DoorRowCarried_gk 0 Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B ↔
      DoorRowCarried Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  unfold DoorRowCarried_gk DoorRowCarried
  rw [doorChiCoeff_gk_zero, s13GK_zero]

/-- **`DoorRowCarried_gk` holds** at `K = 0` and the base witness point. -/
theorem doorRowCarried_gk_witness :
    DoorRowCarried_gk 0 0 wcq 0 0 0 0 0 0 0 0 w474χ w474M w474Xd 0 wB :=
  (doorRowCarried_gk_zero_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr doorRowCarried_witness

end Salt.MR

#audit_axioms Salt.MR.doorChiCoeff_gk_zero Salt.MR.doorRowCarried_gk_zero_iff
#audit_axioms Salt.MR.doorRowCarried_gk_witness
