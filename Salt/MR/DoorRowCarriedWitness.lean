/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorRowCarriedW.Exit
import Salt.MR.DoorRowCarriedW.Door

/-!
# A witness for `DoorRowCarried` (O114)

The point and its inner choices are the defs of `Salt/MR/DoorRowCarriedW/Point.lean`; each
conjunct is one lemma `w474_cNN` of the files beside it, numbered in the register's source order.

It shows the regime arithmetic jointly satisfiable, with the two analytic carries met by
construction: the endpoint because `X_d` is a power of 2 (no power of 2 is in `MemS` once
`calP ≥ 4`), and the `T₀`-band integral because `C₁'` is that integral's own square root and
`M₀ = 0`; `B` is the envelope's own left side. It says nothing about the size of `B`, nor about
the endpoint at an `X_d` with a prime factor in the band.
-/

noncomputable section

namespace Salt.MR

open Salt.Entropy.Chowla

/-- **`DoorRowCarried` holds** at the witness point. -/
theorem doorRowCarried_witness :
    DoorRowCarried 0 wcq 0 0 0 0 0 0 0 0 w474χ w474M w474Xd 0 wB :=
  ⟨wP, wQ, wMt, wKk, wDd, wXa, wX, wh, wδ, wV, wVJ, wL, wCb, wkmin, wYmax, wε, wC₁, wM₀, wcq, wcg,
      wcW, wSW, wRbar0, wDmask,
   w474_c01, w474_c02, w474_c03, w474_c04, w474_c05, w474_c06, w474_c07, w474_c08, w474_c09,
       w474_c10, w474_c11, w474_c12, w474_c13, w474_c14, w474_c15, w474_c16, w474_c17, w474_c18,
       w474_c19, w474_c20, w474_c21, w474_c22, w474_c23, w474_c24, w474_c25, w474_c26, w474_c27,
       w474_c28, w474_c29, w474_c30, w474_c31, w474_c32, w474_c33, w474_c34, w474_c35, w474_c36,
       w474_c37, w474_c38, w474_c39, w474_c40, w474_c41, w474_c42, w474_c43, w474_c44, w474_c45,
       w474_c46, w474_c47, w474_c48, w474_c49, w474_c50, w474_c51, w474_c52, w474_c53, w474_c54,
       w474_c55, w474_c56, w474_c57, w474_c58, w474_c59, w474_c60, w474_c61, w474_c62, w474_c63,
       w474_c64, w474_c65, w474_c66, w474_c67, w474_c68, w474_c69, w474_c70, w474_c71, w474_c72,
       w474_c73, w474_c74, w474_c75, w474_c76, w474_c77, w474_c78, w474_c79, w474_c80, w474_c81,
       w474_c82, w474_c83, w474_c84, w474_c85, w474_c86, w474_c87, w474_c88, w474_c89, w474_c90,
       w474_c91, w474_c92, w474_c93, w474_c94, w474_c95, w474_c96, w474_c97, w474_c98⟩

end Salt.MR

#audit_axioms Salt.MR.doorRowCarried_witness
