/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.M4LadderLinear
import Salt.Entropy.Chowla.Diverge

/-!
# ⟦THE LINEAR M4-7 SOCKET IS INHABITED⟧ — `M4SievedDoorSq_L` and `_L_gk` at the trivial grade

`M4Close.m4_sievedDoorSq_trivial` and `_gk` (the anti-vacuity duty for the landed socket) at the
linear door `AdoorL M`: at `Braw ≡ 1` the socket holds outright, because the window carries `H`
terms of modulus `≤ 1` (`norm_memSCoeff_le_one`) and the door's measure is a probability measure.
The proofs are the landed ones with `Adoor → AdoorL`.

What this does NOT say: the trivial grade fails every consumer's grade gate (`M4Close` :378-383
says so of the landed twin), so no consumer chain is discharged here; all of the socket's content
is its grade.  This file is an inhabitant file (`scripts/methods_catalogue.py`, `INHABITANT_FILES`):
its witnesses are not producers.  Each is used at the unconditional regime `chowlaRegime_exists`
gives (`Salt.Entropy.Chowla.Diverge`), so the regime it binds is supplied, not assumed.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace Salt.MR

open Salt.Entropy.Chowla

/-- **THE LINEAR SOCKET IS INHABITED** — `m4_sievedDoorSq_trivial` (`M4Close`) at `AdoorL M`. -/
theorem m4_sievedDoorSq_trivial_L (R : ChowlaRegime) (M : ℕ) :
    M4SievedDoorSq_L R M (fun _ => 1) := by
  intro _ H _ _ _ α _
  refine integral_logMeasure_le_of_le R.hx R.hω (fun n => ?_)
  have h := norm_absWindowSum_le
    (a := memSCoeff (calP (AdoorL M) (3072 * M)) (calQK (AdoorL M) (3072 * M) M) 2 liouvilleC)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) H n α
  have h0 := norm_nonneg (absWindowSum (memSCoeff (calP (AdoorL M) (3072 * M))
    (calQK (AdoorL M) (3072 * M) M) 2 liouvilleC) H n α)
  nlinarith

/-- **THE LINEAR LEVER'S SOCKET IS INHABITED** — `m4_sievedDoorSq_trivial_gk` (`M4Close`) at
`AdoorL M`: the 1-boundedness of `memSCoeff` is `G`-uniform. -/
theorem m4_sievedDoorSq_trivial_L_gk (K : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4SievedDoorSq_L_gk K R M (fun _ => 1) := by
  intro _ H _ _ _ α _
  refine integral_logMeasure_le_of_le R.hx R.hω (fun n => ?_)
  have h := norm_absWindowSum_le
    (a := memSCoeff (calP (AdoorL M) (s13GK K M)) (calQK (AdoorL M) (s13GK K M) M) 2 liouvilleC)
    (fun m => norm_memSCoeff_le_one liouvilleC_norm_le_one _ _ 2 m) H n α
  have h0 := norm_nonneg (absWindowSum (memSCoeff (calP (AdoorL M) (s13GK K M))
    (calQK (AdoorL M) (s13GK K M) M) 2 liouvilleC) H n α)
  nlinarith

/-- **Witness, used.** `m4_sievedDoorSq_trivial_L` at the unconditional regime
`chowlaRegime_exists` gives. -/
theorem m4_sievedDoorSq_trivial_L_witness (M : ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSq_L R M (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_sievedDoorSq_trivial_L R M⟩

/-- **Witness, used.** `m4_sievedDoorSq_trivial_L_gk` at the unconditional regime
`chowlaRegime_exists` gives. -/
theorem m4_sievedDoorSq_trivial_L_gk_witness (K M : ℕ) :
    ∃ R : ChowlaRegime, M4SievedDoorSq_L_gk K R M (fun _ => 1) := by
  obtain ⟨R, -⟩ := chowlaRegime_exists
  exact ⟨R, m4_sievedDoorSq_trivial_L_gk K R M⟩

end Salt.MR

#audit_axioms Salt.MR.m4_sievedDoorSq_trivial_L Salt.MR.m4_sievedDoorSq_trivial_L_gk
  Salt.MR.m4_sievedDoorSq_trivial_L_witness Salt.MR.m4_sievedDoorSq_trivial_L_gk_witness
