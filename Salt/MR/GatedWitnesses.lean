/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.VacuityWitnesses
import Salt.MR.M4RowsChiZero
import Salt.MR.M4AssemblyFrames
import Salt.MR.S11CoefWS
import Salt.MR.M4RowLinear
import Salt.MR.S13FramesLinear
import Salt.MR.M4SocketLinear
import Salt.MR.M4RowSpineLinear
import Salt.MR.M4RowAssemblyLinear
import Salt.MR.M4ArithPrime
import Salt.MR.DoorReceipt
import Salt.MR.V7Ks
import Salt.MR.V7Rated
import Salt.MR.S16ComposeV4
import Salt.MR.XThread
import Salt.MR.FlatDoorEpsChain
import Salt.MR.FlatDoorEpsFamily
import Salt.MR.FlatDoorEpsRung2
import Salt.MR.FlatDoorAllGradesBand
import Salt.MR.FlatDoorUniform
import Salt.MR.M4DoorL2

/-!
# Witnesses for hypothesis bundles (O114, batch b29)

Each theorem named `…_witness` below is a closed declaration that inhabits one hypothesis bundle of
the corpus, in the sense of `Salt/MR/VacuityWitnesses.lean`: no hypothesis binder, the bundle at
concrete arguments (or under `∃` where an argument is produced by an existential), built from
landed declarations.

| bundle | point | producer |
|---|---|---|
| `DoorRowZeroBase` | `M = 1`, `X_d = s13BlockFloor 1` | `doorRowZeroBase_at_socket` |
| `DoorRowZeroBase_gk` | `K = 1`, `M = 1` | `doorRowZeroBase_at_socket_gk` |
| `DoorRowZeroBase_L` | `M = 1`, `X_d = s13BlockFloor_L 1` | `s13_doorRowZeroBase_five_L` |
| `DoorRowZeroBase_L_gk` | `K = 1`, `M = 1` | `s13_doorRowZeroBase_five_L_gk` |
| `DoorFuseFrame_pool'_L` | the frame regime, `M = 2` | `doorBaseFrame_witness` |
| `DoorFuseFrame_pool'_L_gk` | the frame regime, `K = 1`, `M = 2` | `doorBaseFrame_witness` |
| `DoorFuseFrame_pool_L_gk` | the frame regime, `K = 1`, `M = 2` | `doorBaseFrame_witness` |
| `FlatKswinForm` | `P = ¬ logChowla2Fails` | V7Ks's `…_csfree_kswin` |
| `FlatKswinFormEps` | `ε = 1/500`, `P = ¬ logChowla2Fails` | the `Eps` chain |
| `FlatKswinFormEpsW` | `ε = 1/500`, `c = 1`, `P = ¬ logChowla2Fails` | the `EpsW` chain |
| `FlatKswinFormEpsW_band` | `ε = 1/500`, `c = 1`, `P` = door at `1/838400` | the band chain |
| `FlatKswinFormU` | `ε = 1/500`, `c = 1`, `P` = door at `1/838400` | the `U` chain |
| `FlatDoorPayload` | a regime at `ε = 1/500` | `flat_chain_generic_eps` |
| `FlatClassW` | a flat regime at `ε = 1/500`, `A = 26` | the flat builder |
| `M4DoorL2HeadDemand` | `c₀ε = 1` | `logChowla2_v7_rated` |
| `M4DoorL2HeadDemand_gk` | `K = 1`, `c₀ε = 1` | `logChowla2_v7_rated` |

The witness of bundle `B` is named `b_witness` (`DoorRowZeroBase` ↦ `doorRowZeroBase_witness`).

The `Awin` of the five `…Kswin…` witnesses is `s16_bandLaneWinL_holdsU`'s, so those witnesses
state `∃ Awin`. The three pool frames bound four grading terms by a pool `π₀`; the witnesses take
`π₀` to be the maximum of the four left sides (`…_of_base`), so they say nothing about the size of
`π₀`. The two door-to-head demands hold at a regime where `¬ logChowla2Fails` holds outright, so
their door hypothesis is not read. A witness shows a bundle holds at ONE point; whether it holds
at the parameters a particular theorem uses is that theorem's question.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ### The row-zero bases -/

/-- `DoorRowZeroBase` holds: `doorRowZeroBase_at_socket` at the door `M = 1`, the base
`X_d = s13BlockFloor 1`, `j = doorRowFloor 1`, with the `coefWS` datum
`doorRowZeroBase_coefWS_witness` (`bU i = memSPunctCoeff 𝒫 𝒬K 2 i λ`, `cU = λ`). -/
theorem doorRowZeroBase_witness :
    DoorRowZeroBase 1 (s13BlockFloor 1) (doorRowFloor 1) liouvilleC
      (fun i => memSPunctCoeff (calP (Adoor 1) (3072 * 1)) (calQK (Adoor 1) (3072 * 1) 1) 2 i
        liouvilleC) :=
  doorRowZeroBase_at_socket le_rfl le_rfl le_rfl (doorRowZeroBase_coefWS_witness _ le_rfl)

/-- `DoorRowZeroBase_gk` holds: `doorRowZeroBase_at_socket_gk` at the lever `K = 1`, the door
`M = 1`, the base `X_d = s13BlockFloor_gk 1 1`, `j = doorRowFloor 1`, with the datum
`doorRowZeroBase_coefWS_witness_gk`. -/
theorem doorRowZeroBase_gk_witness :
    DoorRowZeroBase_gk 1 1 (s13BlockFloor_gk 1 1) (doorRowFloor 1) liouvilleC
      (fun i => memSPunctCoeff (calP (Adoor 1) (s13GK 1 1)) (calQK (Adoor 1) (s13GK 1 1) 1) 2 i
        liouvilleC) :=
  doorRowZeroBase_at_socket_gk 1 le_rfl le_rfl le_rfl
    (doorRowZeroBase_coefWS_witness_gk 1 _ le_rfl)

/-- `DoorRowZeroBase_L` holds at the linear door `M = 1`, the base `X_d = s13BlockFloor_L 1`,
`j = doorRowFloorL 1`: five fields from `s13_doorRowZeroBase_five_L`, `coefWS` from
`doorRowZeroBase_coefWS_witness_L`. -/
theorem doorRowZeroBase_L_witness :
    DoorRowZeroBase_L 1 (s13BlockFloor_L 1) (doorRowFloorL 1) liouvilleC
      (fun i => memSPunctCoeff (calP (AdoorL 1) (3072 * 1)) (calQK (AdoorL 1) (3072 * 1) 1) 2 i
        liouvilleC) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    s13_doorRowZeroBase_five_L (M := 1) (Xd := s13BlockFloor_L 1) (j := doorRowFloorL 1)
      le_rfl le_rfl le_rfl
  exact ⟨h1, doorRowZeroBase_coefWS_witness_L _ le_rfl, h2, h3, h4, h5⟩

/-- `DoorRowZeroBase_L_gk` holds at the lever `K = 1`, the linear door `M = 1`, the base
`X_d = s13BlockFloor_L_gk 1 1`, `j = doorRowFloorL 1`: five fields from
`s13_doorRowZeroBase_five_L_gk`, `coefWS` from `doorRowZeroBase_coefWS_witness_L_gk`. -/
theorem doorRowZeroBase_L_gk_witness :
    DoorRowZeroBase_L_gk 1 1 (s13BlockFloor_L_gk 1 1) (doorRowFloorL 1) liouvilleC
      (fun i => memSPunctCoeff (calP (AdoorL 1) (s13GK 1 1)) (calQK (AdoorL 1) (s13GK 1 1) 1) 2
        i liouvilleC) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    s13_doorRowZeroBase_five_L_gk 1 (M := 1) (Xd := s13BlockFloor_L_gk 1 1)
      (j := doorRowFloorL 1) le_rfl le_rfl le_rfl
  exact ⟨h1, doorRowZeroBase_coefWS_witness_L_gk 1 _ le_rfl, h2, h3, h4, h5⟩

/-! ### The pooled fuse frames

Each frame is the six base-side fields of `DoorBaseFrame` plus four grading terms bounded by the
pool `π₀`. From a base frame, the four bounds hold with `π₀` the maximum of the four left sides. -/

/-- A base frame gives `DoorFuseFrame_pool'_L` with `π₀` the maximum of its four grading terms. -/
theorem doorFuseFrame_pool'_L_of_base {M Xd j : ℕ} {Cs Ccc ε : ℝ} (h : DoorBaseFrame Xd j) :
    DoorFuseFrame_pool'_L M Xd j Cs Ccc ε
      (max (max (374784 * Cs * Real.exp 3 * (1 / ((calP (AdoorL M) (3072 * M) 1 : ℕ) : ℝ)))
          (5760 * (a2RowsSum'_L M Xd + Ccc * (2 / (M : ℝ)))))
        (max ((Real.log ((Xd : ℕ) : ℝ)) ^ (-theta293 + ε))
          (4096 * (Real.log ((Xd : ℕ) : ℝ)) ^ (-(1 : ℝ) + 1 / 500)))) :=
  ⟨h.X_exp, h.X_three, h.h_four, h.h_window, h.tann, h.ceil5,
    le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- A base frame gives `DoorFuseFrame_pool'_L_gk` with `π₀` the maximum of its four grading
terms. -/
theorem doorFuseFrame_pool'_L_gk_of_base (K : ℕ) {M Xd j : ℕ} {Cs Ccc ε : ℝ}
    (h : DoorBaseFrame Xd j) :
    DoorFuseFrame_pool'_L_gk K M Xd j Cs Ccc ε
      (max (max (374784 * Cs * Real.exp 3 * (1 / ((calP (AdoorL M) (s13GK K M) 1 : ℕ) : ℝ)))
          (5760 * (a2RowsSum'_L_gk K M Xd + Ccc * (2 / (M : ℝ)))))
        (max ((Real.log ((Xd : ℕ) : ℝ)) ^ (-theta293 + ε))
          (4096 * (Real.log ((Xd : ℕ) : ℝ)) ^ (-(1 : ℝ) + 1 / 500)))) :=
  ⟨h.X_exp, h.X_three, h.h_four, h.h_window, h.tann, h.ceil5,
    le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- A base frame gives `DoorFuseFrame_pool_L_gk` with `π₀` the maximum of its four grading
terms. -/
theorem doorFuseFrame_pool_L_gk_of_base (K : ℕ) {M Xd j : ℕ} {Cs Ccc ε : ℝ}
    (h : DoorBaseFrame Xd j) :
    DoorFuseFrame_pool_L_gk K M Xd j Cs Ccc ε
      (max (max (374784 * Cs * Real.exp 3 * (1 / ((calP (AdoorL M) (s13GK K M) 1 : ℕ) : ℝ)))
          (5760 * (a2RowsSum_L_gk K M Xd + Ccc * (2 / (M : ℝ)))))
        (max ((Real.log ((Xd : ℕ) : ℝ)) ^ (-theta293 + ε))
          (4096 * (Real.log ((Xd : ℕ) : ℝ)) ^ (-(1 : ℝ) + 1 / 500)))) :=
  ⟨h.X_exp, h.X_three, h.h_four, h.h_window, h.tann, h.ceil5,
    le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- `DoorFuseFrame_pool'_L` holds in the frame regime of `VacuityWitnesses` at `M = 2`,
`X_d = 2·x`, `j = doorRowFloorL 2`, `C_s = C_cc = 1`, `ε = 1/500`: the base frame
`doorBaseFrame_witness`, with `π₀` from `doorFuseFrame_pool'_L_of_base`. -/
theorem doorFuseFrame_pool'_L_witness :
    ∃ π₀ : ℝ, DoorFuseFrame_pool'_L 2 (2 * frameRegime.x + 0) (doorRowFloorL 2) 1 1 (1 / 500) π₀ :=
  ⟨_, doorFuseFrame_pool'_L_of_base doorBaseFrame_witness⟩

/-- `DoorFuseFrame_pool'_L_gk` holds at the lever `K = 1`, at the point of
`doorFuseFrame_pool'_L_witness`. -/
theorem doorFuseFrame_pool'_L_gk_witness :
    ∃ π₀ : ℝ,
      DoorFuseFrame_pool'_L_gk 1 2 (2 * frameRegime.x + 0) (doorRowFloorL 2) 1 1 (1 / 500) π₀ :=
  ⟨_, doorFuseFrame_pool'_L_gk_of_base 1 doorBaseFrame_witness⟩

/-- `DoorFuseFrame_pool_L_gk` holds at the lever `K = 1`, at the point of
`doorFuseFrame_pool'_L_witness`. -/
theorem doorFuseFrame_pool_L_gk_witness :
    ∃ π₀ : ℝ,
      DoorFuseFrame_pool_L_gk 1 2 (2 * frameRegime.x + 0) (doorRowFloorL 2) 1 1 (1 / 500) π₀ :=
  ⟨_, doorFuseFrame_pool_L_gk_of_base 1 doorBaseFrame_witness⟩

/-! ### The flat `Ks`-windowed forms

Each form is the statement of a flat terminal with its conclusion slot `P R`. The witnesses take
`Awin` and the band hypothesis from `s16_bandLaneWinL_holdsU`, and run the landed chain of hops
(head → socket → door → road → capstone → conditional → kswin) at the stated `ε`, charge `c` and
payload `P`. -/

/-- `FlatKswinForm` holds at `P = ¬ logChowla2Fails`: the form is the statement of
`logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree_kswin`, applied at the
`Awin` of `s16_bandLaneWinL_holdsU`. -/
theorem flatKswinForm_witness :
    ∃ Awin : ℝ, FlatKswinForm (fun R => ¬ logChowla2Fails R.eps R.x R.ω) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  exact ⟨Awin, logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist_csfree_kswin Awin
    hband⟩

/-- `FlatKswinFormEps` holds at `ε = 1/500`, `P = ¬ logChowla2Fails`: the head
`flat_head_uniform_xceil_eps` (its slot read at the mint, where the head supplies the door), then
the `…_generic_eps` hops. -/
theorem flatKswinFormEps_witness :
    ∃ Awin : ℝ, FlatKswinFormEps (1 / 500) (fun R => ¬ logChowla2Fails R.eps R.x R.ω) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  exact ⟨Awin, flat_kswin_generic_eps _ _ Awin (flat_conditional_generic_eps _ _ Awin
    (flat_capstone_generic_eps _ _ (flat_road_generic_eps _ _ (flat_doorL2_generic_eps _ _
      (flat_socket_generic_eps _ _ (flat_head_uniform_xceil_eps (1 / 500) (by norm_num) le_rfl
        (by norm_num) _ (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))))) Awin hband))⟩

/-- `FlatKswinFormEpsW` holds at `ε = 1/500`, the charge `c = 1`, `P = ¬ logChowla2Fails`: the
head `flat_head_uniform_xceil_epsW` (slot read at the mint), then the `…_generic_epsW` hops. -/
theorem flatKswinFormEpsW_witness :
    ∃ Awin : ℝ,
      FlatKswinFormEpsW (1 / 500) 1 (fun R => ¬ logChowla2Fails R.eps R.x R.ω) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  exact ⟨Awin, flat_kswin_generic_epsW _ _ _ Awin (flat_conditional_generic_epsW _ _ _ Awin
    (flat_capstone_generic_epsW _ _ _ (flat_road_generic_epsW _ _ _ (flat_doorL2_generic_epsW _ _ _
      (flat_socket_generic_epsW _ _ _ (flat_head_uniform_xceil_epsW (1 / 500) (by norm_num)
        le_rfl (c := 1) le_rfl (by norm_num) _
        (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))))) Awin hband))⟩

/-- `FlatKswinFormEpsW_band` holds at `ε = 1/500`, the charge `c = 1`, and the payload
`P R = MRTUniformityXiL2 R (1/838400)`: the band head `flat_head_uniform_xceil_epsW_band`,
shrunk to that grade by `flatHeadFormEpsW_band_at_grade`, then the `…_generic_epsW_band` hops. -/
theorem flatKswinFormEpsW_band_witness :
    ∃ Awin : ℝ,
      FlatKswinFormEpsW_band (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  have hhead := flatHeadFormEpsW_band_at_grade
    (flat_head_uniform_xceil_epsW_band (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl
      (by norm_num)) (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact ⟨Awin, flat_kswin_generic_epsW_band _ _ _ Awin (flat_conditional_generic_epsW_band _ _ _
    Awin (flat_capstone_generic_epsW_band _ _ _ (flat_road_generic_epsW_band _ _ _
      (flat_doorL2_generic_epsW_band _ _ _ (flat_socket_generic_epsW_band _ _ _ hhead))) Awin
      hband))⟩

/-- `FlatKswinFormU` holds at `ε = 1/500`, the charge `c = 1`, and the payload
`P R = MRTUniformityXiL2 R (1/838400)`: the head `flatHeadFormU_trivial`, shrunk to that grade
by `flatHeadFormU_at_grade`, then the `…_generic_U` hops. -/
theorem flatKswinFormU_witness :
    ∃ Awin : ℝ,
      FlatKswinFormU (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  have hhead := flatHeadFormU_at_grade
    (flatHeadFormU_trivial (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num))
    (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact ⟨Awin, flat_kswin_generic_U _ _ _ Awin (by norm_num) (flat_conditional_generic_U _ _ _
    Awin (flat_capstone_generic_U _ _ _ (flat_road_generic_U _ _ _ (flat_doorL2_generic_U _ _ _
      (flat_socket_generic_U _ _ _ hhead))) Awin hband))⟩

/-! ### The flat payload and the flat class -/

/-- `FlatDoorPayload` holds at a regime of `ε = 1/500`: `flat_chain_generic_eps` with the payload
`FlatDoorPayload`, the head `flat_head_uniform_xceil_eps` supplying the door at the mint and the
slot, at `A₀ = 0`. -/
theorem flatDoorPayload_witness : ∃ R : ChowlaRegime, FlatDoorPayload R := by
  have hV := flat_chain_generic_eps (1 / 500) FlatDoorPayload
    (flat_head_uniform_xceil_eps (1 / 500) (by norm_num) le_rfl (by norm_num) _
      (fun R hR hd hs => by
        unfold FlatDoorPayload
        rw [hR] at hs ⊢
        exact ⟨hd, hs⟩)) 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, R, -, -, -, -, -, hpay⟩ := hV
  exact ⟨R, hpay⟩

/-- `FlatClassW` holds at `ε = 1/500`: the flat builder `chowlaRegimeFlat_exists_param_head_xceil`
at `A = 26`, `Hlo₀ = 0`, `g = 0` exports the window's `ε`, the outer-scale ceiling and the width
law of the regime it builds. -/
theorem flatClassW_witness : ∃ R : ChowlaRegime, FlatClassW (1 / 500) R := by
  have hg : XCeilRider (1 / 500) (fun _ _ => 0) := fun Hhi _ _ => by
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  obtain ⟨R, hReps, -, -, -, -, hwid, hRx⟩ :=
    chowlaRegimeFlat_exists_param_head_xceil 26 le_rfl (1 / 500) (by norm_num) (by norm_num) 0
      (fun _ _ => 0) hg
  exact ⟨R.toChowlaRegime, hReps, hRx, fun _ => hwid⟩

/-! ### The door-to-head demands -/

/-- `M4DoorL2HeadDemand` holds at `c₀ε = 1`, at the regime of `logChowla2_v7_rated 0`, where
`¬ logChowla2Fails` holds; the demand's door hypothesis is not read. -/
theorem m4DoorL2HeadDemand_witness : ∃ R : ChowlaRegime, M4DoorL2HeadDemand R 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, R, -, -, -, -, -, hR⟩ := logChowla2_v7_rated 0
  exact ⟨R, fun _ _ _ => hR⟩

/-- `M4DoorL2HeadDemand_gk` holds at the lever `K = 1`, `c₀ε = 1`, at the regime of
`m4DoorL2HeadDemand_witness`. -/
theorem m4DoorL2HeadDemand_gk_witness : ∃ R : ChowlaRegime, M4DoorL2HeadDemand_gk 1 R 1 := by
  obtain ⟨R, hR⟩ := m4DoorL2HeadDemand_witness
  exact ⟨R, hR⟩

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.doorRowZeroBase_witness Salt.MR.doorRowZeroBase_gk_witness
#audit_axioms Salt.MR.doorRowZeroBase_L_witness Salt.MR.doorRowZeroBase_L_gk_witness
#audit_axioms Salt.MR.doorFuseFrame_pool'_L_of_base Salt.MR.doorFuseFrame_pool'_L_gk_of_base
#audit_axioms Salt.MR.doorFuseFrame_pool_L_gk_of_base
#audit_axioms Salt.MR.doorFuseFrame_pool'_L_witness Salt.MR.doorFuseFrame_pool'_L_gk_witness
#audit_axioms Salt.MR.doorFuseFrame_pool_L_gk_witness
#audit_axioms Salt.MR.flatKswinForm_witness Salt.MR.flatKswinFormEps_witness
#audit_axioms Salt.MR.flatKswinFormEpsW_witness Salt.MR.flatKswinFormEpsW_band_witness
#audit_axioms Salt.MR.flatKswinFormU_witness
#audit_axioms Salt.MR.flatDoorPayload_witness Salt.MR.flatClassW_witness
#audit_axioms Salt.MR.m4DoorL2HeadDemand_witness Salt.MR.m4DoorL2HeadDemand_gk_witness
