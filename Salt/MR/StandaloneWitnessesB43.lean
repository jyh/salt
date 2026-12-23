/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.VacuityWitnesses
import Salt.MR.M4RowAssemblyLinear
import Salt.MR.RamErrWS
import Salt.MR.S13FramesB
import Salt.MR.M4Band
import Salt.MR.DoorRowCarriedW.Band
import Salt.MR.DoorRowCarriedW.Floors
import Salt.MR.DoorRowCarriedW.Door
import Salt.MR.M4RowLinear
import Salt.MR.M4SocketLinear
import Salt.MR.DoorRowCarriedLW
import Salt.TwinBar.WallCorr

/-!
# ⟦O114 BATCH 43⟧ — door error bundles, the pooled fuse frame and the widened sieve agreement

An O114 INHABITANT file: each witness below is a closed witness of one hypothesis bundle whose
fields hold through a FREE SLACK slot, a budget slot (`E`, `Mtail`, `π₀`, `B`, `B₂`) set to its
own left side, the measured value.  The other fields hold at the point as stated; no witness
makes a claim on the size of a slack slot, and a consumer's gate reads exactly that size, so no
consumer chain is discharged here.

Four families, with generic cores (names ending `_b43`) and one witness per bundle:

1. the door error bundle at the w474 point (`DoorCapErrWS`, its R1 twin `DoorCapErrWS'`, and
   both at the lever `K = 0`), `E` and `Mtail` set to their own left sides, four bundles;
2. the linear door error bundle at the w474 point (`DoorCapErrWS_L`, and at the lever `K = 1`),
   `E` and `Mtail` set to their own left sides, two bundles;
3. the pooled fuse frame at the frame point (`DoorFuseFrame_pool_L`, `DoorFuseFrame_pool` and
   its form at the lever `K = 1`), `π₀` the maximum of the four gate left sides, three bundles;
4. the widened sieve agreement at the parity-wall pair (`SieveAgreeCorr`), both budgets set to
   the measured values, one bundle.
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla
open G2Scaffold

/-! ## §1 — the door error bundle at the w474 point -/

/-- `1 < log X_d` at the w474 point, from the landed floor `256 ≤ log wX` (`w474_c13`). -/
theorem w474_one_lt_log_b43 : 1 < Real.log ((w474Xd : ℕ) : ℝ) :=
  lt_of_lt_of_le (by norm_num) w474_c13

/-- `4 ≤ wP` at the w474 point, from `2 ≤ log wP` (`w474_c16`) and `log 3 < 2`. -/
theorem w474_P_four_b43 : 4 ≤ wP := by
  by_contra h
  have h3 : (wP : ℝ) ≤ 3 := by exact_mod_cast (show wP ≤ 3 by omega)
  have hpos : (0 : ℝ) < (wP : ℝ) := by
    have h0 : 0 < wP := by have := w474_c15; omega
    exact_mod_cast h0
  have hlog : Real.log (wP : ℝ) ≤ Real.log 3 := Real.log_le_log hpos h3
  have he : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    linarith
  linarith [w474_c16]

/-- The door band gate at the w474 point: every door block top lies below `wP`
(`door_band_gate_of_log` at `w474_c27` and `w474_c20`). -/
theorem w474_door_gate_b43 :
    ∀ i ∈ Finset.Icc 1 2, calQK (Adoor w474M) (3072 * w474M) w474M i < wP :=
  door_band_gate_of_log (G := 3072 * w474M) (by have := w474Door_M_pos; omega)
    w474_one_lt_log_b43 w474_c27 w474_c20

/-- The door band gate at the w474 point at the lever `K = 0` (`s13GK_zero`). -/
theorem w474_door_gate_gk_b43 :
    ∀ i ∈ Finset.Icc 1 2, calQK (Adoor w474M) (s13GK 0 w474M) w474M i < wP := by
  rw [s13GK_zero]
  exact w474_door_gate_b43

/-- `DoorCapErrWS` holds at the w474 point (`q = 1`, `T_ann = 1`); `E` and `Mtail` are set to
their own left sides: no claim on their size. -/
theorem doorCapErrWS_w474_freeSlot_witness :
    ∃ E Mtail : ℝ,
      DoorCapErrWS w474M w474Xd 1 w474Xd wP wQ (doorCoeffU w474M) liouvilleC 1 E Mtail :=
  ⟨_, _,
    { Xd_eq := rfl
      Nd_one := le_trans (by norm_num) w474Door_Xd_ge
      H83_two := w474_c25
      H83_le := w474_c24
      P_one := le_trans (by norm_num) w474_c15
      Tann_nonneg := zero_le_one
      b_one := norm_doorCoeffU_le_one w474M
      cf_one := liouvilleC_norm_le_one
      coefWS := doorCoeffU_seamCoefWS_band_H w474M w474Xd wP wQ w474_door_gate_b43
      tail := le_rfl
      E_ge := le_rfl }⟩

/-- `DoorCapErrWS'` holds at the w474 point (`q = 1`, `T_ann = 1`); `E` and `Mtail` are set to
their own left sides: no claim on their size. -/
theorem doorCapErrWS'_w474_freeSlot_witness :
    ∃ E Mtail : ℝ,
      DoorCapErrWS' w474M w474Xd 1 w474Xd wP wQ (doorCoeffU w474M) liouvilleC 1 E Mtail :=
  ⟨_, _,
    { Xd_eq := rfl
      Nd_one := le_trans (by norm_num) w474Door_Xd_ge
      H83_two := w474_c25
      H83_le := w474_c24
      P_four := w474_P_four_b43
      Tann_nonneg := zero_le_one
      b_one := norm_doorCoeffU_le_one w474M
      cf_one := liouvilleC_norm_le_one
      coefWS := doorCoeffU_seamCoefWS_band_H w474M w474Xd wP wQ w474_door_gate_b43
      tail := le_rfl
      E_ge := le_rfl }⟩

/-- `DoorCapErrWS_gk 0` holds at the w474 point (`q = 1`, `T_ann = 1`); `E` and `Mtail` are set
to their own left sides: no claim on their size. -/
theorem doorCapErrWS_gk_w474_freeSlot_witness :
    ∃ E Mtail : ℝ,
      DoorCapErrWS_gk 0 w474M w474Xd 1 w474Xd wP wQ (doorCoeffU_gk 0 w474M) liouvilleC 1
        E Mtail :=
  ⟨_, _,
    { Xd_eq := rfl
      Nd_one := le_trans (by norm_num) w474Door_Xd_ge
      H83_two := w474_c25
      H83_le := w474_c24
      P_one := le_trans (by norm_num) w474_c15
      Tann_nonneg := zero_le_one
      b_one := norm_doorCoeffU_le_one_gk 0 w474M
      cf_one := liouvilleC_norm_le_one
      coefWS := doorCoeffU_seamCoefWS_band_H_gk 0 w474M w474Xd wP wQ w474_door_gate_gk_b43
      tail := le_rfl
      E_ge := le_rfl }⟩

/-- `DoorCapErrWS'_gk 0` holds at the w474 point (`q = 1`, `T_ann = 1`); `E` and `Mtail` are set
to their own left sides: no claim on their size. -/
theorem doorCapErrWS'_gk_w474_freeSlot_witness :
    ∃ E Mtail : ℝ,
      DoorCapErrWS'_gk 0 w474M w474Xd 1 w474Xd wP wQ (doorCoeffU_gk 0 w474M) liouvilleC 1
        E Mtail :=
  ⟨_, _,
    { Xd_eq := rfl
      Nd_one := le_trans (by norm_num) w474Door_Xd_ge
      H83_two := w474_c25
      H83_le := w474_c24
      P_four := w474_P_four_b43
      Tann_nonneg := zero_le_one
      b_one := norm_doorCoeffU_le_one_gk 0 w474M
      cf_one := liouvilleC_norm_le_one
      coefWS := doorCoeffU_seamCoefWS_band_H_gk 0 w474M w474Xd wP wQ w474_door_gate_gk_b43
      tail := le_rfl
      E_ge := le_rfl }⟩

/-! ## §2 — the linear door error bundle at the w474 point -/

/-- `DoorCapErrWS_L` holds at the w474 point at the linear door's level-1 block (`q = 1`,
`T_ann = 1`); `E` and `Mtail` are set to their own left sides: no claim on their size. -/
theorem doorCapErrWS_L_w474_freeSlot_witness :
    ∃ E Mtail : ℝ,
      DoorCapErrWS_L w474LM w474Xd 1 w474Xd (calP (AdoorL w474LM) (3072 * w474LM) 1)
        (calQK (AdoorL w474LM) (3072 * w474LM) w474LM 1)
        (memSPunctCoeff (calP (AdoorL w474LM) (3072 * w474LM))
          (calQK (AdoorL w474LM) (3072 * w474LM) w474LM) 2 1 liouvilleC)
        liouvilleC 1 E Mtail :=
  ⟨_, _,
    { Xd_eq := rfl
      Nd_one := le_trans (by norm_num) w474Door_Xd_ge
      H83_two := w474_c25
      H83_le := w474_c24
      P_one := by unfold calP; exact Nat.one_le_two_pow
      Tann_nonneg := zero_le_one
      b_one := norm_memSPunctCoeff_le_one liouvilleC_norm_le_one _ _ 2 1
      cf_one := liouvilleC_norm_le_one
      coefWS := doorRowZeroBase_coefWS_witness_L w474Xd w474L_M_pos 1 (by simp)
      tail := le_rfl
      E_ge := le_rfl }⟩

/-- `DoorCapErrWS_L_gk 1` holds at the w474 point at the linear door's level-1 block (`q = 1`,
`T_ann = 1`); `E` and `Mtail` are set to their own left sides: no claim on their size. -/
theorem doorCapErrWS_L_gk_w474_freeSlot_witness :
    ∃ E Mtail : ℝ,
      DoorCapErrWS_L_gk 1 w474LM w474Xd 1 w474Xd (calP (AdoorL w474LM) (s13GK 1 w474LM) 1)
        (calQK (AdoorL w474LM) (s13GK 1 w474LM) w474LM 1)
        (memSPunctCoeff (calP (AdoorL w474LM) (s13GK 1 w474LM))
          (calQK (AdoorL w474LM) (s13GK 1 w474LM) w474LM) 2 1 liouvilleC)
        liouvilleC 1 E Mtail :=
  ⟨_, _,
    { Xd_eq := rfl
      Nd_one := le_trans (by norm_num) w474Door_Xd_ge
      H83_two := w474_c25
      H83_le := w474_c24
      P_one := by unfold calP; exact Nat.one_le_two_pow
      Tann_nonneg := zero_le_one
      b_one := norm_doorPunctCoeffU_le_one_L_gk 1 w474LM 1
      cf_one := liouvilleC_norm_le_one
      coefWS := doorRowZeroBase_coefWS_witness_L_gk 1 w474Xd w474L_M_pos 1 (by simp)
      tail := le_rfl
      E_ge := le_rfl }⟩

/-! ## §3 — the pooled fuse frame at the frame point -/

/-- A base frame gives `DoorFuseFrame_pool_L` with `π₀` the maximum of its four gate left sides
(`doorFuseFrame_pool_L_gk_of_base`'s shape, without the lever). -/
theorem doorFuseFrame_pool_L_of_base {M Xd j : ℕ} {Cs Ccc ε : ℝ} (h : DoorBaseFrame Xd j) :
    DoorFuseFrame_pool_L M Xd j Cs Ccc ε
      (max (max (374784 * Cs * Real.exp 3 * (1 / ((calP (AdoorL M) (3072 * M) 1 : ℕ) : ℝ)))
          (5760 * (a2RowsSum_L M Xd + Ccc * (2 / (M : ℝ)))))
        (max ((Real.log ((Xd : ℕ) : ℝ)) ^ (-theta293 + ε))
          (4096 * (Real.log ((Xd : ℕ) : ℝ)) ^ (-(1 : ℝ) + 1 / 500)))) :=
  ⟨h.X_exp, h.X_three, h.h_four, h.h_window, h.tann, h.ceil5,
    le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- `DoorFuseFrame_pool_L` holds at the frame point of `doorBaseFrame_witness`; `π₀` is the
maximum of the four gate left sides: no claim on its size. -/
theorem doorFuseFrame_pool_L_freeSlot_witness :
    ∃ π₀ : ℝ, DoorFuseFrame_pool_L 2 (2 * frameRegime.x + 0) (doorRowFloorL 2) 1 1 (1 / 500) π₀ :=
  ⟨_, doorFuseFrame_pool_L_of_base doorBaseFrame_witness⟩

/-- `DoorFuseFrame_pool` holds at the frame point of `doorBaseFrame_witness`; `π₀` is the maximum
of the four gate left sides: no claim on its size. At `π₀ ≤ 1`, which its consumers use, `gRows`
fails at a socket base by the argument of `doorFuseFrame_gRows_kill`; that theorem is stated for
`DoorFuseFrame`, under `loglogFloor50 ≤ R.Hlo`, `1 ≤ M` and `0 ≤ Ccc`. -/
theorem doorFuseFrame_pool_freeSlot_witness :
    ∃ π₀ : ℝ, DoorFuseFrame_pool 2 (2 * frameRegime.x + 0) (doorRowFloorL 2) 1 1 (1 / 500) π₀ :=
  have h := doorBaseFrame_witness
  ⟨max (max _ _) (max _ _), h.X_exp, h.X_three, h.h_four, h.h_window, h.tann, h.ceil5,
    le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- `DoorFuseFrame_pool_gk` holds at the lever `K = 1` and the point of
`doorFuseFrame_pool_freeSlot_witness`: no claim on the size of `π₀`. -/
theorem doorFuseFrame_pool_gk_freeSlot_witness :
    ∃ π₀ : ℝ,
      DoorFuseFrame_pool_gk 1 2 (2 * frameRegime.x + 0) (doorRowFloorL 2) 1 1 (1 / 500) π₀ :=
  have h := doorBaseFrame_witness
  ⟨max (max _ _) (max _ _), h.X_exp, h.X_three, h.h_four, h.h_window, h.tann, h.ceil5,
    le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-! ## §4 — the widened sieve agreement at the parity-wall pair -/

/-- `SieveAgreeCorr` holds at the parity-wall pair `sPlus 100`, `sMinus 100` (twin-carrying vs
twin-free), equal on `prodPrimes`, `nu`, `totalMass`; `B` and `B₂` are the measured values. -/
theorem sieveAgreeCorr_pair_freeSlot_witness :
    ∃ B B₂ : ℝ, Salt.TwinBar.SieveAgreeCorr (Salt.TwinBar.sPlus 100)
      (Salt.TwinBar.sMinus 100) 100 B B₂ :=
  ⟨max (Salt.Chen.rosserRemainder (Salt.TwinBar.sPlus 100) ((100 : ℕ) : ℝ))
      (Salt.Chen.rosserRemainder (Salt.TwinBar.sMinus 100) ((100 : ℕ) : ℝ)), _,
    Salt.TwinBar.sieveAgree_pair 100 100 _ (le_max_left _ _) (le_max_right _ _), le_rfl⟩

end Salt.MR

#audit_axioms Salt.MR.w474_one_lt_log_b43 Salt.MR.w474_P_four_b43 Salt.MR.w474_door_gate_b43
  Salt.MR.w474_door_gate_gk_b43
  Salt.MR.doorCapErrWS_w474_freeSlot_witness Salt.MR.doorCapErrWS'_w474_freeSlot_witness
  Salt.MR.doorCapErrWS_gk_w474_freeSlot_witness Salt.MR.doorCapErrWS'_gk_w474_freeSlot_witness
  Salt.MR.doorCapErrWS_L_w474_freeSlot_witness Salt.MR.doorCapErrWS_L_gk_w474_freeSlot_witness
  Salt.MR.doorFuseFrame_pool_L_of_base Salt.MR.doorFuseFrame_pool_L_freeSlot_witness
  Salt.MR.doorFuseFrame_pool_freeSlot_witness Salt.MR.doorFuseFrame_pool_gk_freeSlot_witness
  Salt.MR.sieveAgreeCorr_pair_freeSlot_witness
