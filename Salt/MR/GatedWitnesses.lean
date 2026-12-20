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
import Salt.MR.M4ArithZeroLinear
import Salt.MR.USetBalance
import Salt.MR.USetGradedBalance

/-!
# Witnesses for hypothesis bundles (O114, batches b29 and b30)

Each theorem named `…_witness` below is a closed declaration that inhabits one hypothesis bundle of
the corpus, in the sense of `Salt/MR/VacuityWitnesses.lean`: no hypothesis binder, the bundle at
concrete arguments (or under `∃` where an argument is produced by an existential), built from
landed declarations.

| bundle | point | producer |
|---|---|---|
| `DoorRowZeroBase` | `M = 2`, `X_d = s13BlockFloor 2` | `doorRowZeroBase_at_socket` |
| `DoorRowZeroBase_gk` | `K = 1`, `M = 2` | `doorRowZeroBase_at_socket_gk` |
| `DoorRowZeroBase_L` | `M = 2`, `X_d = s13BlockFloor_L 2` | `s13_doorRowZeroBase_five_L` |
| `DoorRowZeroBase_L_gk` | `K = 1`, `M = 2` | `s13_doorRowZeroBase_five_L_gk` |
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
| `DoorRowEndBase_L` | `M = 2`, `X_d = s13BlockFloor_L 2` | `s13_sieveBlockGate_L` |
| `DoorRowEndBase_L_gk` | `K = 1`, `M = 2` | `s13_sieveBlockGate_L_gk` |
| `TLBlockGates34` | `H = 1`, `P = Q = 8`, `j = 2` | `tlBlockGates34_at_witness` |
| `DoorFuseFrame_L` | `M = 2^14`, `j = doorRowFloorL M`, `X_d = 2^{4j}` | `doorFuseFrame_L_pow` |
| `DoorFuseFrame_L_gk` | `K = 1`, the same point | `doorFuseFrame_L_gk_of_L` |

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

/-! ### The row-zero bases

All four sit at the door `M = 2`. At `M = 1` the level-1 band `[𝒫₁, 𝒬₁]` is the one point
`𝒫₁ = 𝒬₁` (a power of two), so `coefWS` at level 1 would range over no prime. At `M = 2` both
levels read a band with primes. -/

/-- `DoorRowZeroBase` holds: `doorRowZeroBase_at_socket` at the door `M = 2`, the base
`X_d = s13BlockFloor 2`, `j = doorRowFloor 2`, with the `coefWS` datum
`doorRowZeroBase_coefWS_witness` (`bU i = memSPunctCoeff 𝒫 𝒬K 2 i λ`, `cU = λ`). -/
theorem doorRowZeroBase_witness :
    DoorRowZeroBase 2 (s13BlockFloor 2) (doorRowFloor 2) liouvilleC
      (fun i => memSPunctCoeff (calP (Adoor 2) (3072 * 2)) (calQK (Adoor 2) (3072 * 2) 2) 2 i
        liouvilleC) :=
  doorRowZeroBase_at_socket (by norm_num) le_rfl le_rfl
    (doorRowZeroBase_coefWS_witness _ (by norm_num))

/-- `DoorRowZeroBase_gk` holds: `doorRowZeroBase_at_socket_gk` at the lever `K = 1`, the door
`M = 2`, the base `X_d = s13BlockFloor_gk 1 2`, `j = doorRowFloor 2`, with the datum
`doorRowZeroBase_coefWS_witness_gk`. -/
theorem doorRowZeroBase_gk_witness :
    DoorRowZeroBase_gk 1 2 (s13BlockFloor_gk 1 2) (doorRowFloor 2) liouvilleC
      (fun i => memSPunctCoeff (calP (Adoor 2) (s13GK 1 2)) (calQK (Adoor 2) (s13GK 1 2) 2) 2 i
        liouvilleC) :=
  doorRowZeroBase_at_socket_gk 1 (by norm_num) le_rfl le_rfl
    (doorRowZeroBase_coefWS_witness_gk 1 _ (by norm_num))

/-- `DoorRowZeroBase_L` holds at the linear door `M = 2`, the base `X_d = s13BlockFloor_L 2`,
`j = doorRowFloorL 2`: five fields from `s13_doorRowZeroBase_five_L`, `coefWS` from
`doorRowZeroBase_coefWS_witness_L`. -/
theorem doorRowZeroBase_L_witness :
    DoorRowZeroBase_L 2 (s13BlockFloor_L 2) (doorRowFloorL 2) liouvilleC
      (fun i => memSPunctCoeff (calP (AdoorL 2) (3072 * 2)) (calQK (AdoorL 2) (3072 * 2) 2) 2 i
        liouvilleC) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    s13_doorRowZeroBase_five_L (M := 2) (Xd := s13BlockFloor_L 2) (j := doorRowFloorL 2)
      (by norm_num) le_rfl le_rfl
  exact ⟨h1, doorRowZeroBase_coefWS_witness_L _ (by norm_num), h2, h3, h4, h5⟩

/-- `DoorRowZeroBase_L_gk` holds at the lever `K = 1`, the linear door `M = 2`, the base
`X_d = s13BlockFloor_L_gk 1 2`, `j = doorRowFloorL 2`: five fields from
`s13_doorRowZeroBase_five_L_gk`, `coefWS` from `doorRowZeroBase_coefWS_witness_L_gk`. -/
theorem doorRowZeroBase_L_gk_witness :
    DoorRowZeroBase_L_gk 1 2 (s13BlockFloor_L_gk 1 2) (doorRowFloorL 2) liouvilleC
      (fun i => memSPunctCoeff (calP (AdoorL 2) (s13GK 1 2)) (calQK (AdoorL 2) (s13GK 1 2) 2) 2
        i liouvilleC) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    s13_doorRowZeroBase_five_L_gk 1 (M := 2) (Xd := s13BlockFloor_L_gk 1 2)
      (j := doorRowFloorL 2) (by norm_num) le_rfl le_rfl
  exact ⟨h1, doorRowZeroBase_coefWS_witness_L_gk 1 _ (by norm_num), h2, h3, h4, h5⟩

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

/-! ### The row-end bases (batch b30)

`DoorRowEndBase_L` is `DoorRowZeroBase_L` with the error-domination field `dom` added. At a base
`s13BlockFloor_L M ≤ X_d` that field is the fourth conjunct of `s13_sieveBlockGate_L`. The
witnesses take `M = 2`: at `M = 1` the level-1 band `[𝒫₁, 𝒬₁]` is the one point `2 ^ AdoorL 1`,
which is not prime, so level 1 of `dom` would read an empty product. -/

/-- `DoorRowEndBase_L` holds at the linear door `M = 2`, the base `X_d = s13BlockFloor_L 2`,
`j = doorRowFloorL 2`: five fields from `s13_doorRowZeroBase_five_L`, `coefWS` from
`doorRowZeroBase_coefWS_witness_L`, `dom` from `s13_sieveBlockGate_L`. Both levels of `dom` read
a prime band `[𝒫ᵢ, 𝒫ᵢ ^ (2i²)]` that holds primes. -/
theorem doorRowEndBase_L_witness :
    DoorRowEndBase_L 2 (s13BlockFloor_L 2) (doorRowFloorL 2) liouvilleC
      (fun i => memSPunctCoeff (calP (AdoorL 2) (3072 * 2)) (calQK (AdoorL 2) (3072 * 2) 2) 2 i
        liouvilleC) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    s13_doorRowZeroBase_five_L (M := 2) (Xd := s13BlockFloor_L 2) (j := doorRowFloorL 2)
      (by norm_num) le_rfl le_rfl
  exact ⟨h1, doorRowZeroBase_coefWS_witness_L _ (by norm_num), h2, h3,
    (s13_sieveBlockGate_L (M := 2) (X := s13BlockFloor_L 2) (by norm_num) le_rfl).2.2.2, h4, h5⟩

/-- `DoorRowEndBase_L_gk` holds at the lever `K = 1`, the linear door `M = 2`, the base
`X_d = s13BlockFloor_L_gk 1 2`, `j = doorRowFloorL 2`: as `doorRowEndBase_L_witness`, with
`dom` from `s13_sieveBlockGate_L_gk`. -/
theorem doorRowEndBase_L_gk_witness :
    DoorRowEndBase_L_gk 1 2 (s13BlockFloor_L_gk 1 2) (doorRowFloorL 2) liouvilleC
      (fun i => memSPunctCoeff (calP (AdoorL 2) (s13GK 1 2)) (calQK (AdoorL 2) (s13GK 1 2) 2) 2
        i liouvilleC) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    s13_doorRowZeroBase_five_L_gk 1 (M := 2) (Xd := s13BlockFloor_L_gk 1 2)
      (j := doorRowFloorL 2) (by norm_num) le_rfl le_rfl
  exact ⟨h1, doorRowZeroBase_coefWS_witness_L_gk 1 _ (by norm_num), h2, h3,
    (s13_sieveBlockGate_L_gk (K := 1) (M := 2) (X := s13BlockFloor_L_gk 1 2) (by norm_num)
      le_rfl).2.2.2, h4, h5⟩

/-! ### The `𝒯_L` block gates (batch b30) -/

/-- `TLBlockGates34` holds at the one block of `ramI 1 8 8 = {2}` (block base `8`), at
`T = 8 ^ 30`, `L = log 8`, `C_b = 1`, `R_rad = 1`, the base `X_n = ⌈e² · exp (exp 200)⌉₊` (so the
window bottom `B = X_n · e⁻²` is at least `exp (exp 200)`), `N = 2 · X_n` and `X_g = 2 · B`,
through `tlBlockGates34_at_witness`. C4 holds with equality (`log T = 30 · log 8`), C7 is the
tower floor `exp (exp 165) + 1 ≤ B`, C16 is read at `loglog X_g ≥ 200`. `c_q` is the C6 gate's
own value at this `L`, so C6 holds with equality. -/
theorem tlBlockGates34_witness :
    TLBlockGates34
      (420 * Real.log 8 * Real.log 8 ^ ((3 : ℝ) / 4) * Real.log (Real.log 8) ^ 5
        / Real.log 8 ^ 2)
      1 8 (2 * ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊) ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊
      (witMt 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊)
      (witKk 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊) (8 ^ 30) (Real.log 8) (1 / Real.exp 1)
      1 (2 * ramRbot 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊ 2) theta293 1 2 := by
  set Xd : ℕ := ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have hL0 : 0 < Real.log (8 : ℝ) := by linarith
  have hL1 : 1 < Real.log (8 : ℝ) := by linarith
  have hLL : 0 < Real.log (Real.log 8) := Real.log_pos hL1
  -- ⟦the index⟧ `ramI 1 8 8 = {⌊log 8⌋₊} = {2}`
  have hj : 2 ∈ ramI 1 8 8 := by
    rw [ramI_self, h8, one_mul, Finset.mem_singleton, eq_comm, Nat.floor_eq_iff hL0.le]
    push_cast
    constructor <;> linarith
  have hbase : ramQbase 1 8 2 = 8 := ramQbase_at_pin one_pos (by norm_num) hj
  -- ⟦C3–C6⟧ the block-base gates
  have hlogP2 : (2 : ℝ) ≤ Real.log ((8 : ℕ) : ℝ) := by rw [h8]; linarith
  have hQT : ((8 : ℕ) : ℝ) ≤ (8 : ℝ) ^ 30 := by norm_num
  have h30 : 30 ≤ Real.log ((8 : ℝ) ^ 30) / Real.log ((ramQbase 1 8 2 : ℕ) : ℝ) := by
    rw [hbase, h8, Real.log_pow, mul_div_assoc, div_self hL0.ne']
    norm_num
  have hQL : Real.log ((8 : ℕ) : ℝ) ≤ Real.log 8 := le_of_eq (by rw [h8])
  have hcq0 : (0 : ℝ) ≤ 420 * Real.log 8 * Real.log 8 ^ ((3 : ℝ) / 4)
      * Real.log (Real.log 8) ^ 5 / Real.log 8 ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0.le)
      (Real.rpow_nonneg hL0.le _)) (pow_nonneg hLL.le 5)) (sq_nonneg _)
  have hcqgate : 420 * Real.log 8 * Real.log 8 ^ ((3 : ℝ) / 4) * Real.log (Real.log 8) ^ 5
      ≤ 420 * Real.log 8 * Real.log 8 ^ ((3 : ℝ) / 4) * Real.log (Real.log 8) ^ 5
          / Real.log 8 ^ 2 * Real.log ((8 : ℕ) : ℝ) ^ 2 := by
    rw [h8, div_mul_cancel₀ _ (pow_ne_zero 2 hL0.ne')]
  -- ⟦the window bottom⟧ `B = X_n · e⁻² ≥ exp (exp 200)`
  have hB : Real.exp (Real.exp 200) ≤ ramRbot 1 Xd 2 := by
    have h1 : Real.exp 2 * Real.exp (Real.exp 200) ≤ (Xd : ℝ) := Nat.le_ceil _
    have he : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
    have hr : ramRbot 1 Xd 2 = (Xd : ℝ) * Real.exp (-2) := by
      simp only [ramRbot, Nat.cast_ofNat, div_one]
    rw [hr]
    calc Real.exp (Real.exp 200)
        = Real.exp 2 * Real.exp (Real.exp 200) * Real.exp (-2) := by
          rw [mul_comm (Real.exp 2), mul_assoc, he, mul_one]
      _ ≤ (Xd : ℝ) * Real.exp (-2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  set B := ramRbot 1 Xd 2 with hBdef
  have hB0 : 0 < B := lt_of_lt_of_le (Real.exp_pos _) hB
  have h201 : (201 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
  have hW4 : 4 ≤ B := by linarith [Real.add_one_le_exp (Real.exp 200)]
  -- ⟦C7⟧ the tower floor `exp (exp 165) + 1 ≤ B`
  have hkth : ballQuarterThreshold + 1 ≤ B := by
    have h1 : Real.exp 165 + 1 ≤ Real.exp 200 := by
      have hsplit : Real.exp 200 = Real.exp 165 * Real.exp 35 := by
        rw [← Real.exp_add]; norm_num
      have h35 : (36 : ℝ) ≤ Real.exp 35 := by linarith [Real.add_one_le_exp (35 : ℝ)]
      have hpos : (1 : ℝ) ≤ Real.exp 165 := by linarith [Real.add_one_le_exp (165 : ℝ)]
      nlinarith
    have h2 : Real.exp (Real.exp 165) + 1 ≤ Real.exp (Real.exp 200) := by
      have hp : (1 : ℝ) ≤ Real.exp (Real.exp 165) := by
        linarith [Real.add_one_le_exp (Real.exp 165), Real.exp_pos 165]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.exp (Real.exp 165) + 1 ≤ Real.exp (Real.exp 165) * Real.exp 1 := by nlinarith
        _ = Real.exp (Real.exp 165 + 1) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.exp 200) := Real.exp_le_exp.mpr h1
    rw [ballQuarterThreshold]; linarith
  -- ⟦C16⟧ the loglog charge at `log log B ≥ 200`
  have hw : Real.exp 200 ≤ Real.log B := by
    have h := Real.log_le_log (Real.exp_pos _) hB; rwa [Real.log_exp] at h
  have hlw : 200 ≤ Real.log (Real.log B) := by
    have h := Real.log_le_log (Real.exp_pos _) hw; rwa [Real.log_exp] at h
  have hw1 : 2 * Real.log 2 ≤ Real.log B := by linarith
  have hw0 : 0 < Real.log B := by linarith
  have hX : Real.log (2 * B) = Real.log 2 + Real.log B := Real.log_mul (by norm_num) hB0.ne'
  have hlBm : Real.log B - Real.log 2 ≤ Real.log (B - 1) := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < B / 2) (by linarith : B / 2 ≤ B - 1)
    rwa [Real.log_div hB0.ne' (by norm_num)] at h
  have hu : Real.log (Real.log (2 * B)) ≤ Real.log 2 + Real.log (Real.log B) := by
    rw [hX]
    have h := Real.log_le_log (by linarith) (by linarith : Real.log 2 + Real.log B
      ≤ 2 * Real.log B)
    rwa [Real.log_mul (by norm_num) hw0.ne'] at h
  have hv : Real.log (Real.log B) - Real.log 2 ≤ Real.log (Real.log (B - 1)) := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < Real.log B / 2)
      (by linarith : Real.log B / 2 ≤ Real.log (B - 1))
    rwa [Real.log_div hw0.ne' (by norm_num)] at h
  have huw : Real.log (Real.log B) ≤ Real.log (Real.log (2 * B)) := by
    rw [hX]; exact Real.log_le_log hw0 (by linarith)
  have h32 : (1 : ℝ) / 10 ≤ 32 * theta293 := by
    rw [thirtytwo_theta293]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.exp_one_lt_d9])
  have hC16 : 18 + Real.log (Real.log (2 * B)) - Real.log (Real.log (B - 1))
      ≤ 32 * theta293 * Real.log (Real.log (2 * B)) := by
    have hprod := mul_le_mul_of_nonneg_right h32 (by linarith : (0 : ℝ)
      ≤ Real.log (Real.log (2 * B)))
    linarith
  -- ⟦C17⟧ `R_rad = 1 ≤ √2 · B`
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    rwa [Real.sqrt_one] at h
  have hRradW : (1 : ℝ) ≤ Real.sqrt 2 * B := by nlinarith
  exact tlBlockGates34_at_witness le_rfl (by norm_num) hlogP2 (by norm_num) le_rfl hcq0 hj hQT
    h30 hQL hcqgate hW4 hkth le_rfl le_rfl hC16 one_pos hRradW

/-! ### The fuse frames (batch b30)

`DoorFuseFrame_L` is the six base-side fields of `DoorBaseFrame`, the three grading gates against
`(log X_d)^{−1/500}`, and the exponent room `0 ≤ ε ≤ θ₂₉₃ − 1/500`. Its `gRows` gate carries
`11520 · C_cc / M` on the left, while `X_exp` forces `(log X_d)^{−1/500} ≤ 1`: at `M = 2` and
`C_cc = 1` the frame holds at no base. The frame regime of `VacuityWitnesses` bounds its base only
from below, while `gRows` reads `log X_d` from above (`log₂ (2X_d)/𝒫ⱼ` and the pool both move
the wrong way), so the witnesses take their own point: `M = 2^14`, `j = doorRowFloorL M = 2^64`,
`X_d = 2^{4j}`, `C_s = C_cc = 1`, `ε = 1/1000`. -/

/-- The six base-side fields at `X_d = 2^{4j}`, `j ≥ 2^23`, where `log X_d = 4j · log 2`:
`h_window` from `j · log 2 ≤ (4/5) · log X_d`, `tann` from `30 · √(log X_d) ≤ (3/4) · log X_d`,
`ceil5` from `e⁵ ≤ (3j + 1) · log 2 = log (2 · X_d / 2^j)`. -/
theorem doorBaseFrame_pow {j : ℕ} (hj : 8388608 ≤ j) : DoorBaseFrame (2 ^ (4 * j)) j := by
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl20 : (0 : ℝ) < Real.log 2 := by linarith
  have he := Real.exp_one_lt_d9
  have hjR : (8388608 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjl : (5814000 : ℝ) ≤ (j : ℝ) * Real.log 2 :=
    le_trans (by norm_num) (mul_le_mul hjR hl2.le (by norm_num) (Nat.cast_nonneg j))
  have hX : ((2 ^ (4 * j) : ℕ) : ℝ) = (2 : ℝ) ^ (4 * j) := by norm_num
  have h2j : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_num
  have hΛ : Real.log ((2 : ℝ) ^ (4 * j)) = 4 * (j : ℝ) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; try ring
  have hL0 : (0 : ℝ) < 4 * (j : ℝ) * Real.log 2 := by linarith
  have hexpL : Real.exp (4 * (j : ℝ) * Real.log 2) = (2 : ℝ) ^ (4 * j) := by
    rw [← hΛ, Real.exp_log (by positivity)]
  have hr : 2 * ((2 : ℝ) ^ (4 * j) / (2 : ℝ) ^ j) = (2 : ℝ) ^ (3 * j + 1) := by
    rw [show 4 * j = 3 * j + j by ring, pow_add, mul_div_assoc, div_self (by positivity),
      mul_one]
    ring
  have hrlog : Real.log ((2 : ℝ) ^ (3 * j + 1)) = (3 * (j : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; try ring
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 * j) := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX]; linarith
  · rw [hX]; linarith
  · rw [h2j]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
  · -- ⟦`h_window`⟧
    have hjexp : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [hX, h2j, hΛ, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_add, hjexp]
    refine Real.exp_le_exp.mpr ?_
    have hlog := Real.log_le_sub_one_of_pos hL0
    linarith
  · -- ⟦`tann`⟧
    rw [TannGate, hX, h2j, hΛ, hr, ← Real.exp_log (show (0 : ℝ) < 2 ^ (3 * j + 1) by positivity),
      hrlog]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (4 * (j : ℝ) * Real.log 2) ^ ((1 : ℝ) / 2) ≤ 4 * (j : ℝ) * Real.log 2 / 40 := by
      rw [← Real.sqrt_eq_rpow]
      have hnn : (0 : ℝ) ≤ 4 * (j : ℝ) * Real.log 2 / 40 := by positivity
      have hle : 4 * (j : ℝ) * Real.log 2 ≤ (4 * (j : ℝ) * Real.log 2 / 40) ^ 2 := by
        nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr (by linarith : (1600 : ℝ)
          ≤ 4 * (j : ℝ) * Real.log 2))]
      calc Real.sqrt (4 * (j : ℝ) * Real.log 2)
          ≤ Real.sqrt ((4 * (j : ℝ) * Real.log 2 / 40) ^ 2) := Real.sqrt_le_sqrt hle
        _ = 4 * (j : ℝ) * Real.log 2 / 40 := Real.sqrt_sq hnn
    linarith
  · -- ⟦`ceil5`⟧
    rw [hX, h2j, hr, hrlog]
    have he5 : Real.exp 5 ≤ 1000 := by
      exact_mod_cast Salt.Tactic.exp_nat_le_of_pow_le 5 (c := 1000) (by norm_num)
    have hle : Real.exp 5 ≤ (3 * (j : ℝ) + 1) * Real.log 2 := by linarith
    have h := Real.log_le_log (Real.exp_pos 5) hle
    rwa [Real.log_exp] at h

/-- `DoorFuseFrame_L` at `M = 2^14`, `X_d = 2^{4j}` for `2^23 ≤ j ≤ 2^64`, `C_s = C_cc = 1`,
`ε = 1/1000`. The pool `(log X_d)^{−1/500}` is at least `9/10` (`log X_d ≤ 2^66`); `gRows`
spends `5760 · 2/2^14 ≈ 0.703` of it on the density term, and the three row terms of
`a2RowsSum_door_decomp_L` are below `10⁻⁵`; `gP1` is `374784 · e³/𝒫₁ ≤ 10⁻²⁰`. -/
theorem doorFuseFrame_L_pow {j : ℕ} (hj : 8388608 ≤ j) (hj64 : j ≤ 2 ^ 64) :
    DoorFuseFrame_L 16384 (2 ^ (4 * j)) j 1 1 (1 / 1000) := by
  have hb := doorBaseFrame_pow hj
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl20 : (0 : ℝ) < Real.log 2 := by linarith
  have he := Real.exp_one_lt_d9
  have hjR : (8388608 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjR' : (j : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hj64
  have hjl : (5814000 : ℝ) ≤ (j : ℝ) * Real.log 2 :=
    le_trans (by norm_num) (mul_le_mul hjR hl2.le (by norm_num) (Nat.cast_nonneg j))
  have hX : ((2 ^ (4 * j) : ℕ) : ℝ) = (2 : ℝ) ^ (4 * j) := by norm_num
  have hΛ : Real.log ((2 : ℝ) ^ (4 * j)) = 4 * (j : ℝ) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; try ring
  have hL0 : (0 : ℝ) < 4 * (j : ℝ) * Real.log 2 := by linarith
  -- ⟦the pool⟧ `(log X_d)^{−1/500} ≥ 9/10`
  have hpool : (9 / 10 : ℝ) ≤ (Real.log (((2 ^ (4 * j) : ℕ) : ℝ))) ^ (-(1 : ℝ) / 500) := by
    rw [hX, hΛ, Real.rpow_def_of_pos hL0]
    have hLle : 4 * (j : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ 66 := by
      have h1 : (j : ℝ) * Real.log 2 ≤ (j : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg j) (by linarith)
      have h2 : (2 : ℝ) ^ 66 = 4 * 2 ^ 64 := by norm_num
      linarith
    have hlogL : Real.log (4 * (j : ℝ) * Real.log 2) ≤ 66 * Real.log 2 := by
      have h := Real.log_le_log hL0 hLle
      rw [Real.log_pow] at h
      exact_mod_cast h
    have h1 := Real.add_one_le_exp (Real.log (4 * (j : ℝ) * Real.log 2) * (-(1 : ℝ) / 500))
    linarith
  -- ⟦the level-1 prime⟧ `𝒫₁ = 2 ^ AdoorL 2^14 ≥ 2^100`, and `𝒫₁ ≤ 𝒫₂`
  have hM1 : 1 ≤ (16384 : ℕ) := by norm_num
  have hA50 : 1125899906842624 ≤ AdoorL 16384 := by norm_num [AdoorL]
  have hP1 : (2 : ℝ) ^ 100 ≤ ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ) := by
    have h : 2 ^ 100 ≤ calP (AdoorL 16384) (3072 * 16384) 1 := by
      rw [calP, calE_one]
      exact Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hA50)
    exact_mod_cast h
  have hP12 : ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ)
      ≤ ((calP (AdoorL 16384) (3072 * 16384) 2 : ℕ) : ℝ) := by
    exact_mod_cast calP_door_one_le_two_L hM1
  have hP10 : (0 : ℝ) < ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hP1
  have hP20 : (0 : ℝ) < ((calP (AdoorL 16384) (3072 * 16384) 2 : ℕ) : ℝ) :=
    lt_of_lt_of_le hP10 hP12
  -- ⟦`gP1`⟧
  have hgP1 : 374784 * 1 * Real.exp 3 * (1 / ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ))
      ≤ (Real.log (((2 ^ (4 * j) : ℕ) : ℝ))) ^ (-(1 : ℝ) / 500) := by
    refine le_trans ?_ hpool
    have he3 : Real.exp 3 ≤ 21 := by
      exact_mod_cast Salt.Tactic.exp_nat_le_of_pow_le 3 (c := 21) (by norm_num)
    have hinv : 1 / ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ) ≤ 1 / (2 : ℝ) ^ 100 :=
      one_div_le_one_div_of_le (by positivity) hP1
    calc 374784 * 1 * Real.exp 3 * (1 / ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ))
        ≤ 374784 * 1 * 21 * (1 / (2 : ℝ) ^ 100) :=
          mul_le_mul (by linarith) hinv (div_pos one_pos hP10).le (by norm_num)
      _ ≤ 9 / 10 := by norm_num
  -- ⟦`gRows`, term 1⟧ the level-1 grade `a2Level1_L 2^14 ≤ 10⁻¹²`
  have hlvl : a2Level1_L 16384 ≤ 1 / 10 ^ 12 := by
    rw [s15_a2Level1_L_exp hM1, log_calQK_doorL_one]
    have hMA : ((16384 : ℕ) : ℝ) * ((AdoorL 16384 : ℕ) : ℝ) = (2 : ℝ) ^ 64 := by
      have h : 16384 * AdoorL 16384 = 2 ^ 64 := by norm_num [AdoorL]
      exact_mod_cast h
    have hQ0 : (0 : ℝ) < ((16384 : ℕ) : ℝ) * ((AdoorL 16384 : ℕ) : ℝ) * Real.log 2 := by
      rw [hMA]; positivity
    have hQle : ((16384 : ℕ) : ℝ) * ((AdoorL 16384 : ℕ) : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ 64 := by
      rw [hMA]; exact mul_le_of_le_one_right (by positivity) (by linarith)
    have hll : Real.log (((16384 : ℕ) : ℝ) * ((AdoorL 16384 : ℕ) : ℝ) * Real.log 2)
        ≤ 64 * Real.log 2 := by
      have h := Real.log_le_log hQ0 hQle
      rw [Real.log_pow] at h
      exact_mod_cast h
    have hAR : (1125899906842624 : ℝ) ≤ ((AdoorL 16384 : ℕ) : ℝ) := by exact_mod_cast hA50
    have hAl : 1125899906842624 * Real.log 2 ≤ ((AdoorL 16384 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hAR hl20.le
    have hbound : Real.exp (-(10 ^ 12 : ℝ)) ≤ 1 / 10 ^ 12 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 12)])
    refine le_trans (Real.exp_le_exp.mpr ?_) hbound
    have h1 := mul_le_mul_of_nonneg_left hll (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h2 : 1 / 12 * 1125899906842624 * Real.log 2
        ≤ 1 / 12 * ((AdoorL 16384 : ℕ) : ℝ) * Real.log 2 := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hAl (by norm_num)
    have h3 : 1 / 3 * (64 * Real.log 2) - 1 / 12 * 1125899906842624 * Real.log 2
        ≤ -(10 ^ 12 : ℝ) := by linarith
    exact le_trans (sub_le_sub h1 h2) h3
  have ha0 : 0 ≤ a2Level1_L 16384 := a2Level1_L_nonneg hM1
  have he2 : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_pos 1]
  have hT1 : 5 / 2 * Real.exp 1 ^ 2 * a2Level1_L 16384 ≤ 1 / 10 ^ 10 := by
    have h := mul_le_mul_of_nonneg_right he2 ha0
    linarith
  -- ⟦`gRows`, term 2⟧ the endpoint
  have hT2 : (2 * Real.exp 1 + 2) / (2 : ℝ) ^ (4 * j) ≤ 8 / 2 ^ 30 := by
    have hXge : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ (4 * j) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 * Real.exp 1 + 2) / (2 : ℝ) ^ (4 * j) ≤ 8 / (2 : ℝ) ^ (4 * j) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 8 / 2 ^ 30 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hXge
  -- ⟦`gRows`, term 3⟧ the `p²` row, `log₂ (2X_d) = 4j + 1`
  have hlogb : Real.logb 2 (2 * (2 : ℝ) ^ (4 * j)) = 4 * (j : ℝ) + 1 := by
    rw [show (2 : ℝ) * 2 ^ (4 * j) = 2 ^ (4 * j + 1) by ring, Real.logb, Real.log_pow,
      mul_div_assoc, div_self hl20.ne', mul_one]
    push_cast; try ring
  have hT3 : 16 * (4 * (j : ℝ) + 1)
        * (1 / ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ)
          + 1 / ((calP (AdoorL 16384) (3072 * 16384) 2 : ℕ) : ℝ))
      ≤ 1 / 10 ^ 6 := by
    have h1 : 1 / ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ) ≤ 1 / (2 : ℝ) ^ 100 :=
      one_div_le_one_div_of_le (by positivity) hP1
    have h2 : 1 / ((calP (AdoorL 16384) (3072 * 16384) 2 : ℕ) : ℝ)
        ≤ 1 / ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hP10 hP12
    have hs : 1 / ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ)
        + 1 / ((calP (AdoorL 16384) (3072 * 16384) 2 : ℕ) : ℝ) ≤ 2 / (2 : ℝ) ^ 100 := by
      have h3 : (2 : ℝ) / 2 ^ 100 = 1 / 2 ^ 100 + 1 / 2 ^ 100 := by ring
      linarith
    have hs0 : (0 : ℝ) ≤ 1 / ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ)
        + 1 / ((calP (AdoorL 16384) (3072 * 16384) 2 : ℕ) : ℝ) :=
      add_nonneg (div_pos one_pos hP10).le (div_pos one_pos hP20).le
    have hk : 16 * (4 * (j : ℝ) + 1) ≤ 16 * (4 * 2 ^ 64 + 1) := by linarith
    calc 16 * (4 * (j : ℝ) + 1)
          * (1 / ((calP (AdoorL 16384) (3072 * 16384) 1 : ℕ) : ℝ)
            + 1 / ((calP (AdoorL 16384) (3072 * 16384) 2 : ℕ) : ℝ))
        ≤ 16 * (4 * 2 ^ 64 + 1) * (2 / (2 : ℝ) ^ 100) := mul_le_mul hk hs hs0 (by positivity)
      _ ≤ 1 / 10 ^ 6 := by norm_num
  -- ⟦`gRows`, term 4⟧ the density term at `C_cc = 1`
  have hT4 : (1 : ℝ) * (2 / ((16384 : ℕ) : ℝ)) = 1 / 8192 := by norm_num
  have hgRows : 5760 * (a2RowsSum_L 16384 (2 ^ (4 * j)) + 1 * (2 / ((16384 : ℕ) : ℝ)))
      ≤ (Real.log (((2 ^ (4 * j) : ℕ) : ℝ))) ^ (-(1 : ℝ) / 500) := by
    refine le_trans ?_ hpool
    rw [a2RowsSum_door_decomp_L hM1 Nat.one_le_two_pow, hX, hlogb]
    linarith
  -- ⟦`L4096`⟧ at `log X_d ≥ 2^24`
  have hL4096 : (4096 : ℝ) ≤ (Real.log (((2 ^ (4 * j) : ℕ) : ℝ))) ^ (1 - (1 : ℝ) / 250) := by
    rw [hX, hΛ]
    have hmono : (4 * (j : ℝ) * Real.log 2) ^ ((1 : ℝ) / 2)
        ≤ (4 * (j : ℝ) * Real.log 2) ^ (1 - (1 : ℝ) / 250) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq : (4096 : ℝ) ≤ (4 * (j : ℝ) * Real.log 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc (4096 : ℝ) = Real.sqrt (4096 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (4 * (j : ℝ) * Real.log 2) :=
          Real.sqrt_le_sqrt (by norm_num; linarith)
    linarith
  exact ⟨hb.X_exp, hb.X_three, hb.h_four, hb.h_window, hb.tann, hb.ceil5, hgP1, hgRows,
    by norm_num, by linarith [s13_theta293_margin_lo], hL4096⟩

/-- `DoorFuseFrame_L` holds at `M = 2^14`, `j = doorRowFloorL M = 2^64`, `X_d = 2^{4j}`,
`C_s = C_cc = 1`, `ε = 1/1000` (`doorFuseFrame_L_pow`). All eleven fields are read at real
values: `gRows` at about `0.703` of a pool of at least `0.9`, `ε` strictly inside its room. -/
theorem doorFuseFrame_L_witness :
    DoorFuseFrame_L 16384 (2 ^ (4 * doorRowFloorL 16384)) (doorRowFloorL 16384) 1 1
      (1 / 1000) :=
  doorFuseFrame_L_pow (by norm_num [doorRowFloorL, AdoorL]) (by norm_num [doorRowFloorL, AdoorL])

/-- A linear fuse frame is a fuse frame at every lever `K`: level 1 does not see the lever
(`calP_doorL_one_gk`), and the levered row sum is the smaller one (`a2RowsSum_L_gk_le`). -/
theorem doorFuseFrame_L_gk_of_L (K : ℕ) {M Xd j : ℕ} {Cs Ccc ε : ℝ}
    (h : DoorFuseFrame_L M Xd j Cs Ccc ε) : DoorFuseFrame_L_gk K M Xd j Cs Ccc ε where
  X_exp := h.X_exp
  X_three := h.X_three
  h_four := h.h_four
  h_window := h.h_window
  tann := h.tann
  ceil5 := h.ceil5
  gP1 := by rw [calP_doorL_one_gk]; exact h.gP1
  gRows := le_trans (by linarith [a2RowsSum_L_gk_le K M Xd]) h.gRows
  eps_lo := h.eps_lo
  eps_hi := h.eps_hi
  L4096 := h.L4096

/-- `DoorFuseFrame_L_gk` holds at the lever `K = 1`, at the point of
`doorFuseFrame_L_witness`. -/
theorem doorFuseFrame_L_gk_witness :
    DoorFuseFrame_L_gk 1 16384 (2 ^ (4 * doorRowFloorL 16384)) (doorRowFloorL 16384) 1 1
      (1 / 1000) :=
  doorFuseFrame_L_gk_of_L 1 doorFuseFrame_L_witness

/-! ### The flat and localized `𝒯_L` block gates (batch b31)

`TLBlockGates` (`USetBalance`) and `TLBlockGatesLoc` (`USetGradedBalance`) carry the seventeen
conjuncts of `TLBlockGates34` with three changes: three more floors on the descent anchor `k₀`
(`X₀ ≤ k₀`, `exp 64 ≤ k₀`, `ballMertensThreshold ≤ k₀`), the older loglog gate
`(1/32 − θ)·loglog X_g ≤ (1/16)·loglog k₀` with the case-A floor `0 ≤ cofactorMfl X_g θ k₀`, and
the endpoint charge read at `cofactorRbd` (ambient height `D_max + 1` in the flat bundle, the
localized `T*(M_j, log M_j)` in `Loc`). The witnesses take `tlBlockGates34_witness`'s point and
read its conjuncts. The three anchor floors come from C7 (`ballQuarterThreshold = exp (exp 165)`);
the older gate is C16 at `θ₂₉₃ ≤ 1/32`; the floor is `cofactorMfl_nonneg_of_descent` at
`log log X_g ≥ 165`; and the endpoint is the far arm alone, `farSupS ≥ 2√2 / R_rad`. -/

/-- The endpoint charge at `R_rad = 1` and window bottom `B ≥ 1`: `cofactorRbd / 3` is at least
its far arm `farSupS = 2√2 + farErr ≥ 2√2`, and `2 / B ≤ 2`. -/
theorem two_div_le_cofactorRbd_third {c Cb X θ W Y Rmax B : ℝ} (hB : 1 ≤ B)
    (hY : 0 ≤ Real.log Y) (hRmax : 0 ≤ Rmax) :
    2 / B ≤ cofactorRbd c Cb X θ W Y Rmax 1 / 3 := by
  have hfar : 2 * Real.sqrt 2 / 1 ≤ farSupS W Y Rmax 1 := by
    have h := farErr_nonneg (W := W) hY hRmax
    unfold farSupS
    linarith
  have hmax : farSupS W Y Rmax 1
      ≤ max (2 * caseAS c Cb (cofactorMfl X θ W) W) (farSupS W Y Rmax 1) := le_max_right _ _
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    rwa [Real.sqrt_one] at h
  have h2B : 2 / B ≤ 2 := div_le_self (by norm_num) hB
  unfold cofactorRbd
  rw [div_one] at hfar
  linarith

/-- `TLBlockGates` holds at `tlBlockGates34_witness`'s point (block `j = 2` of `ramI 1 8 8`,
`X_n = ⌈e² · exp (exp 200)⌉₊`, `X_g = 2B`), at `X₀ = 0`, `θ = θ₂₉₃`, `D_max = 0`, `R_rad = 1`. -/
theorem tlBlockGates_witness :
    TLBlockGates
      (420 * Real.log 8 * Real.log 8 ^ ((3 : ℝ) / 4) * Real.log (Real.log 8) ^ 5
        / Real.log 8 ^ 2)
      0 1 8 (2 * ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊) ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊
      (witMt 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊)
      (witKk 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊) (8 ^ 30) (Real.log 8) (1 / Real.exp 1)
      1 (2 * ramRbot 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊ 2) theta293 0 1 2 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, -⟩ :=
    tlBlockGates34_witness
  set Xd : ℕ := ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊
  set B : ℝ := ramRbot 1 Xd 2
  set k : ℝ := ((witKk 1 Xd 2 : ℕ) : ℝ)
  -- ⟦the anchor floors⟧ from C7, `exp (exp 165) ≤ k₀`
  have h166 : (166 : ℝ) ≤ Real.exp 165 := by linarith [Real.add_one_le_exp (165 : ℝ)]
  have hk : Real.exp (Real.exp 165) ≤ k := by rw [ballQuarterThreshold] at c7; exact c7
  have hkM : ballMertensThreshold ≤ k := by
    rw [ballMertensThreshold]
    refine le_trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))) hk
  have hk64 : Real.exp 64 ≤ k := le_trans (Real.exp_le_exp.mpr (by linarith)) hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  -- ⟦the logarithms⟧ `log k₀ ≥ exp 165`, `log X_g ≥ exp 165`, `log log X_g ≥ 165`
  have hlk : Real.exp 165 ≤ Real.log k := by
    have h := Real.log_le_log (Real.exp_pos _) hk; rwa [Real.log_exp] at h
  have hk2 : (2 : ℝ) ≤ k := by linarith [Real.add_one_le_exp (Real.exp 165)]
  have hB1 : 1 < B := c11
  have hkB : k < B := c9
  have hBk : B ≤ k + 1 := c10
  have hB0 : 0 < B := by linarith
  have hkX : k ≤ 2 * B := by linarith
  have hlX : Real.exp 165 ≤ Real.log (2 * B) := le_trans hlk (Real.log_le_log (by linarith) hkX)
  have hu0 : 0 < Real.log (2 * B) := by linarith [Real.exp_pos 165]
  have hllX : 165 ≤ Real.log (Real.log (2 * B)) := by
    have h := Real.log_le_log (Real.exp_pos _) hlX; rwa [Real.log_exp] at h
  -- ⟦θ₂₉₃⟧ `32 θ₂₉₃ = 1 / (3e + 1) ≤ 1/2`
  have h32 : 32 * theta293 ≤ 1 / 2 := by
    rw [thirtytwo_theta293]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hθ32 : theta293 ≤ 1 / 32 := by linarith
  have hθ64 : theta293 ≤ 1 / 64 := by linarith
  -- ⟦the older loglog gate⟧ from C16: `18 + LLX − LLk ≤ 32 θ LLX`
  have hold : (1 / 32 - theta293) * Real.log (Real.log (2 * B))
      ≤ (1 / 16) * Real.log (Real.log k) := by
    have hp := mul_le_mul_of_nonneg_right hθ32
      (by linarith : (0 : ℝ) ≤ Real.log (Real.log (2 * B)))
    nlinarith [c16, hp]
  -- ⟦the case-A floor⟧ `cofactorMfl_nonneg_of_descent` at `W = k₀`, `X = X_g = 2B`
  have hgate : (1 - 1 / Real.log (Real.log (2 * B))) * Real.log (2 * B) ≤ Real.log k := by
    set u := Real.log (2 * B) with hudef
    have hlu : 2 * Real.log u ≤ u := by
      have h4 : Real.log (u / 4) ≤ u / 4 - 1 := Real.log_le_sub_one_of_pos (by linarith)
      rw [Real.log_div hu0.ne' (by norm_num)] at h4
      have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      linarith
    have hlpos : 0 < Real.log u := by linarith
    have hdiv : 2 ≤ u / Real.log u := by rw [le_div_iff₀ hlpos]; linarith
    have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hX : u = Real.log 2 + Real.log B := by
      rw [hudef]; exact Real.log_mul (by norm_num) hB0.ne'
    have hlBm : Real.log B - Real.log 2 ≤ Real.log k := by
      have h := Real.log_le_log (by linarith : (0 : ℝ) < B / 2) (by linarith : B / 2 ≤ k)
      rwa [Real.log_div hB0.ne' (by norm_num)] at h
    have hexp : (1 - 1 / Real.log u) * u = u - u / Real.log u := by ring
    rw [hexp]
    linarith
  have hbig : 4 / Real.log (Real.log (2 * B)) + 24 / Real.log k + 24 / Real.log (2 * B)
      ≤ (1 / 64) * Real.log (Real.log (2 * B)) := by
    have e1 : 4 / Real.log (Real.log (2 * B)) ≤ 4 / 165 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hllX
    have e2 : 24 / Real.log k ≤ 24 / 166 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have e3 : 24 / Real.log (2 * B) ≤ 24 / 166 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hlX2 : Real.exp 2 ≤ Real.log (2 * B) :=
    le_trans (Real.exp_le_exp.mpr (by norm_num)) hlX
  have hMfl : 0 ≤ cofactorMfl (2 * B) theta293 k :=
    cofactorMfl_nonneg_of_descent hk2 hkX hlX2 hgate hθ64 hbig
  -- ⟦the endpoint⟧ the far arm alone
  have hend := two_div_le_cofactorRbd_third (c := 1 / Real.exp 1) (Cb := 1) (X := 2 * B)
    (θ := theta293) (W := k) (Y := ((witMt 1 Xd 2 : ℕ) : ℝ)) (Rmax := 0 + 1) hB1.le
    (log_natCast_nonneg _) (by norm_num)
  exact ⟨c1, c2, c3, c4, c5, c6, hk0, hk64, hkM, c8, c9, c10, c11, c12, c13, c14, c15, hold,
    hMfl, hend⟩

/-- `TLBlockGatesLoc` holds at the same point: the localized endpoint charge reads `farErr` at the
height `T*(M_j, log M_j) ≥ 0`, and the far arm `2√2 / R_rad` carries it as in the flat bundle. -/
theorem tlBlockGatesLoc_witness :
    TLBlockGatesLoc
      (420 * Real.log 8 * Real.log 8 ^ ((3 : ℝ) / 4) * Real.log (Real.log 8) ^ 5
        / Real.log 8 ^ 2)
      0 1 8 (2 * ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊) ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊
      (witMt 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊)
      (witKk 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊) (8 ^ 30) (Real.log 8) (1 / Real.exp 1)
      1 (2 * ramRbot 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊ 2) theta293 1 2 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    -⟩ := tlBlockGates_witness
  have hT : 0 ≤ Tstar ((witMt 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊ 2 : ℕ) : ℝ)
      (Real.log ((witMt 1 ⌈Real.exp 2 * Real.exp (Real.exp 200)⌉₊ 2 : ℕ) : ℝ)) := by
    unfold Tstar
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    two_div_le_cofactorRbd_third c13.le (log_natCast_nonneg _) hT⟩

/-! ### The flat-door intermediate forms (batch b32)

The five hops between the head and the `Ks`-windowed terminal (socket, door, road, capstone,
conditional), each in its five families (plain, `Eps`, `EpsW`, `EpsW_band`, `U`). Each witness
is the landed chain of its family's `…Kswin…` witness above, cut at the hop whose conclusion is
the bundle, at the same point: `P = ¬ logChowla2Fails` (plain, `Eps` at `ε = 1/500`, `EpsW` at
`ε = 1/500`, `c = 1`) or `P R = MRTUniformityXiL2 R (1/838400)` (`EpsW_band`, `U` at
`ε = 1/500`, `c = 1`). The plain chain starts at the landed head `flat_head_uniform_xceil`, read
as `FlatHeadForm` by unfolding. The capstone and conditional forms take `Awin` and the band
hypothesis from `s16_bandLaneWinL_holdsU`, so those witnesses state `∃ Awin`. -/

/-- `FlatSocketForm` holds at `P = ¬ logChowla2Fails`: `flat_socket_generic` on the landed head
`flat_head_uniform_xceil`. -/
theorem flatSocketForm_witness :
    FlatSocketForm (fun R => ¬ logChowla2Fails R.eps R.x R.ω) :=
  flat_socket_generic _ flat_head_uniform_xceil

/-- `FlatDoorL2Form` holds at `P = ¬ logChowla2Fails`: `flat_doorL2_generic` after the socket hop
of `flatSocketForm_witness`. -/
theorem flatDoorL2Form_witness :
    FlatDoorL2Form (fun R => ¬ logChowla2Fails R.eps R.x R.ω) :=
  flat_doorL2_generic _ (flat_socket_generic _ flat_head_uniform_xceil)

/-- `FlatRoadForm` holds at `P = ¬ logChowla2Fails`: `flat_road_generic` after the door hop of
`flatDoorL2Form_witness`. -/
theorem flatRoadForm_witness :
    FlatRoadForm (fun R => ¬ logChowla2Fails R.eps R.x R.ω) :=
  flat_road_generic _ (flat_doorL2_generic _ (flat_socket_generic _ flat_head_uniform_xceil))

/-- `FlatCapstoneForm` holds at `P = ¬ logChowla2Fails`: `flat_capstone_generic` after the road
hop, at the `Awin` of `s16_bandLaneWinL_holdsU`. -/
theorem flatCapstoneForm_witness :
    ∃ Awin : ℝ, FlatCapstoneForm (fun R => ¬ logChowla2Fails R.eps R.x R.ω) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  exact ⟨Awin, flat_capstone_generic _ (flat_road_generic _ (flat_doorL2_generic _
    (flat_socket_generic _ flat_head_uniform_xceil))) Awin hband⟩

/-- `FlatConditionalForm` holds at `P = ¬ logChowla2Fails`: `flat_conditional_generic` after the
capstone hop, at the `Awin` of `s16_bandLaneWinL_holdsU`. -/
theorem flatConditionalForm_witness :
    ∃ Awin : ℝ, FlatConditionalForm (fun R => ¬ logChowla2Fails R.eps R.x R.ω) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  exact ⟨Awin, flat_conditional_generic _ Awin (flat_capstone_generic _ (flat_road_generic _
    (flat_doorL2_generic _ (flat_socket_generic _ flat_head_uniform_xceil))) Awin hband)⟩

/-- `FlatSocketFormEps` holds at `ε = 1/500`, `P = ¬ logChowla2Fails`: `flat_socket_generic_eps`
on the head of `flatKswinFormEps_witness`. -/
theorem flatSocketFormEps_witness :
    FlatSocketFormEps (1 / 500) (fun R => ¬ logChowla2Fails R.eps R.x R.ω) :=
  flat_socket_generic_eps _ _ (flat_head_uniform_xceil_eps (1 / 500) (by norm_num) le_rfl
    (by norm_num) _ (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))

/-- `FlatDoorL2FormEps` holds at `ε = 1/500`, `P = ¬ logChowla2Fails`: `flat_doorL2_generic_eps`
after the socket hop of `flatSocketFormEps_witness`. -/
theorem flatDoorL2FormEps_witness :
    FlatDoorL2FormEps (1 / 500) (fun R => ¬ logChowla2Fails R.eps R.x R.ω) :=
  flat_doorL2_generic_eps _ _ (flat_socket_generic_eps _ _ (flat_head_uniform_xceil_eps (1 / 500)
    (by norm_num) le_rfl (by norm_num) _ (fun _ _ hd hs => hs _ (by positivity) le_rfl hd)))

/-- `FlatRoadFormEps` holds at `ε = 1/500`, `P = ¬ logChowla2Fails`: `flat_road_generic_eps`
after the door hop of `flatDoorL2FormEps_witness`. -/
theorem flatRoadFormEps_witness :
    FlatRoadFormEps (1 / 500) (fun R => ¬ logChowla2Fails R.eps R.x R.ω) :=
  flat_road_generic_eps _ _ (flat_doorL2_generic_eps _ _ (flat_socket_generic_eps _ _
    (flat_head_uniform_xceil_eps (1 / 500) (by norm_num) le_rfl (by norm_num) _
      (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))))

/-- `FlatCapstoneFormEps` holds at `ε = 1/500`, `P = ¬ logChowla2Fails`:
`flat_capstone_generic_eps` after the road hop, at the `Awin` of `s16_bandLaneWinL_holdsU`. -/
theorem flatCapstoneFormEps_witness :
    ∃ Awin : ℝ, FlatCapstoneFormEps (1 / 500) (fun R => ¬ logChowla2Fails R.eps R.x R.ω) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  exact ⟨Awin, flat_capstone_generic_eps _ _ (flat_road_generic_eps _ _ (flat_doorL2_generic_eps _ _
    (flat_socket_generic_eps _ _ (flat_head_uniform_xceil_eps (1 / 500) (by norm_num) le_rfl
      (by norm_num) _ (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))))) Awin hband⟩

/-- `FlatConditionalFormEps` holds at `ε = 1/500`, `P = ¬ logChowla2Fails`:
`flat_conditional_generic_eps` after the capstone hop, at the `Awin` of
`s16_bandLaneWinL_holdsU`. -/
theorem flatConditionalFormEps_witness :
    ∃ Awin : ℝ,
      FlatConditionalFormEps (1 / 500) (fun R => ¬ logChowla2Fails R.eps R.x R.ω) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  exact ⟨Awin, flat_conditional_generic_eps _ _ Awin
    (flat_capstone_generic_eps _ _ (flat_road_generic_eps _ _ (flat_doorL2_generic_eps _ _
      (flat_socket_generic_eps _ _ (flat_head_uniform_xceil_eps (1 / 500) (by norm_num) le_rfl
        (by norm_num) _ (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))))) Awin hband)⟩

/-- `FlatSocketFormEpsW` holds at `ε = 1/500`, `c = 1`, `P = ¬ logChowla2Fails`:
`flat_socket_generic_epsW` on the head of `flatKswinFormEpsW_witness`. -/
theorem flatSocketFormEpsW_witness :
    FlatSocketFormEpsW (1 / 500) 1 (fun R => ¬ logChowla2Fails R.eps R.x R.ω) :=
  flat_socket_generic_epsW _ _ _ (flat_head_uniform_xceil_epsW (1 / 500) (by norm_num)
    le_rfl (c := 1) le_rfl (by norm_num) _ (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))

/-- `FlatDoorL2FormEpsW` holds at `ε = 1/500`, `c = 1`, `P = ¬ logChowla2Fails`:
`flat_doorL2_generic_epsW` after the socket hop of `flatSocketFormEpsW_witness`. -/
theorem flatDoorL2FormEpsW_witness :
    FlatDoorL2FormEpsW (1 / 500) 1 (fun R => ¬ logChowla2Fails R.eps R.x R.ω) :=
  flat_doorL2_generic_epsW _ _ _ (flat_socket_generic_epsW _ _ _ (flat_head_uniform_xceil_epsW
    (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num) _
    (fun _ _ hd hs => hs _ (by positivity) le_rfl hd)))

/-- `FlatRoadFormEpsW` holds at `ε = 1/500`, `c = 1`, `P = ¬ logChowla2Fails`:
`flat_road_generic_epsW` after the door hop of `flatDoorL2FormEpsW_witness`. -/
theorem flatRoadFormEpsW_witness :
    FlatRoadFormEpsW (1 / 500) 1 (fun R => ¬ logChowla2Fails R.eps R.x R.ω) :=
  flat_road_generic_epsW _ _ _ (flat_doorL2_generic_epsW _ _ _ (flat_socket_generic_epsW _ _ _
    (flat_head_uniform_xceil_epsW (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num) _
      (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))))

/-- `FlatCapstoneFormEpsW` holds at `ε = 1/500`, `c = 1`, `P = ¬ logChowla2Fails`:
`flat_capstone_generic_epsW` after the road hop, at the `Awin` of `s16_bandLaneWinL_holdsU`. -/
theorem flatCapstoneFormEpsW_witness :
    ∃ Awin : ℝ,
      FlatCapstoneFormEpsW (1 / 500) 1 (fun R => ¬ logChowla2Fails R.eps R.x R.ω) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  exact ⟨Awin, flat_capstone_generic_epsW _ _ _ (flat_road_generic_epsW _ _ _
    (flat_doorL2_generic_epsW _ _ _ (flat_socket_generic_epsW _ _ _ (flat_head_uniform_xceil_epsW
      (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num) _
      (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))))) Awin hband⟩

/-- `FlatConditionalFormEpsW` holds at `ε = 1/500`, `c = 1`, `P = ¬ logChowla2Fails`:
`flat_conditional_generic_epsW` after the capstone hop, at the `Awin` of
`s16_bandLaneWinL_holdsU`. -/
theorem flatConditionalFormEpsW_witness :
    ∃ Awin : ℝ,
      FlatConditionalFormEpsW (1 / 500) 1 (fun R => ¬ logChowla2Fails R.eps R.x R.ω) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  exact ⟨Awin, flat_conditional_generic_epsW _ _ _ Awin (flat_capstone_generic_epsW _ _ _
    (flat_road_generic_epsW _ _ _ (flat_doorL2_generic_epsW _ _ _ (flat_socket_generic_epsW _ _ _
      (flat_head_uniform_xceil_epsW (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num) _
        (fun _ _ hd hs => hs _ (by positivity) le_rfl hd))))) Awin hband)⟩

/-- `FlatSocketFormEpsW_band` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R
(1/838400)`: `flat_socket_generic_epsW_band` on the band head shrunk to that grade by
`flatHeadFormEpsW_band_at_grade`. -/
theorem flatSocketFormEpsW_band_witness :
    FlatSocketFormEpsW_band (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) := by
  have hhead := flatHeadFormEpsW_band_at_grade
    (flat_head_uniform_xceil_epsW_band (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl
      (by norm_num)) (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact flat_socket_generic_epsW_band _ _ _ hhead

/-- `FlatDoorL2FormEpsW_band` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R
(1/838400)`: `flat_doorL2_generic_epsW_band` after the socket hop of
`flatSocketFormEpsW_band_witness`. -/
theorem flatDoorL2FormEpsW_band_witness :
    FlatDoorL2FormEpsW_band (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) := by
  have hhead := flatHeadFormEpsW_band_at_grade
    (flat_head_uniform_xceil_epsW_band (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl
      (by norm_num)) (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact flat_doorL2_generic_epsW_band _ _ _ (flat_socket_generic_epsW_band _ _ _ hhead)

/-- `FlatRoadFormEpsW_band` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R
(1/838400)`: `flat_road_generic_epsW_band` after the door hop of
`flatDoorL2FormEpsW_band_witness`. -/
theorem flatRoadFormEpsW_band_witness :
    FlatRoadFormEpsW_band (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) := by
  have hhead := flatHeadFormEpsW_band_at_grade
    (flat_head_uniform_xceil_epsW_band (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl
      (by norm_num)) (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact flat_road_generic_epsW_band _ _ _ (flat_doorL2_generic_epsW_band _ _ _
    (flat_socket_generic_epsW_band _ _ _ hhead))

/-- `FlatCapstoneFormEpsW_band` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R
(1/838400)`: `flat_capstone_generic_epsW_band` after the road hop, at the `Awin` of
`s16_bandLaneWinL_holdsU`. -/
theorem flatCapstoneFormEpsW_band_witness :
    ∃ Awin : ℝ,
      FlatCapstoneFormEpsW_band (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  have hhead := flatHeadFormEpsW_band_at_grade
    (flat_head_uniform_xceil_epsW_band (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl
      (by norm_num)) (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact ⟨Awin, flat_capstone_generic_epsW_band _ _ _ (flat_road_generic_epsW_band _ _ _
    (flat_doorL2_generic_epsW_band _ _ _ (flat_socket_generic_epsW_band _ _ _ hhead))) Awin hband⟩

/-- `FlatConditionalFormEpsW_band` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R
(1/838400)`: `flat_conditional_generic_epsW_band` after the capstone hop, at the `Awin` of
`s16_bandLaneWinL_holdsU`. -/
theorem flatConditionalFormEpsW_band_witness :
    ∃ Awin : ℝ,
      FlatConditionalFormEpsW_band (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400))
        Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  have hhead := flatHeadFormEpsW_band_at_grade
    (flat_head_uniform_xceil_epsW_band (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl
      (by norm_num)) (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact ⟨Awin, flat_conditional_generic_epsW_band _ _ _ Awin (flat_capstone_generic_epsW_band _ _ _
    (flat_road_generic_epsW_band _ _ _ (flat_doorL2_generic_epsW_band _ _ _
      (flat_socket_generic_epsW_band _ _ _ hhead))) Awin hband)⟩

/-- `FlatSocketFormU` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R (1/838400)`:
`flat_socket_generic_U` on the head `flatHeadFormU_trivial` shrunk to that grade by
`flatHeadFormU_at_grade`. -/
theorem flatSocketFormU_witness :
    FlatSocketFormU (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) := by
  have hhead := flatHeadFormU_at_grade
    (flatHeadFormU_trivial (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num))
    (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact flat_socket_generic_U _ _ _ hhead

/-- `FlatDoorL2FormU` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R (1/838400)`:
`flat_doorL2_generic_U` after the socket hop of `flatSocketFormU_witness`. -/
theorem flatDoorL2FormU_witness :
    FlatDoorL2FormU (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) := by
  have hhead := flatHeadFormU_at_grade
    (flatHeadFormU_trivial (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num))
    (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact flat_doorL2_generic_U _ _ _ (flat_socket_generic_U _ _ _ hhead)

/-- `FlatRoadFormU` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R (1/838400)`:
`flat_road_generic_U` after the door hop of `flatDoorL2FormU_witness`. -/
theorem flatRoadFormU_witness :
    FlatRoadFormU (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) := by
  have hhead := flatHeadFormU_at_grade
    (flatHeadFormU_trivial (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num))
    (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact flat_road_generic_U _ _ _ (flat_doorL2_generic_U _ _ _ (flat_socket_generic_U _ _ _ hhead))

/-- `FlatCapstoneFormU` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R (1/838400)`:
`flat_capstone_generic_U` after the road hop, at the `Awin` of `s16_bandLaneWinL_holdsU`. -/
theorem flatCapstoneFormU_witness :
    ∃ Awin : ℝ,
      FlatCapstoneFormU (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  have hhead := flatHeadFormU_at_grade
    (flatHeadFormU_trivial (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num))
    (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact ⟨Awin, flat_capstone_generic_U _ _ _ (flat_road_generic_U _ _ _ (flat_doorL2_generic_U _ _ _
    (flat_socket_generic_U _ _ _ hhead))) Awin hband⟩

/-- `FlatConditionalFormU` holds at `ε = 1/500`, `c = 1`, `P R = MRTUniformityXiL2 R
(1/838400)`: `flat_conditional_generic_U` after the capstone hop, at the `Awin` of
`s16_bandLaneWinL_holdsU`. -/
theorem flatConditionalFormU_witness :
    ∃ Awin : ℝ,
      FlatConditionalFormU (1 / 500) 1 (fun R => MRTUniformityXiL2 R (1 / 838400)) Awin := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinL_holdsU
  have hhead := flatHeadFormU_at_grade
    (flatHeadFormU_trivial (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num))
    (ρt := 1 / 838400) (by norm_num) (by norm_num)
  exact ⟨Awin, flat_conditional_generic_U _ _ _ Awin (flat_capstone_generic_U _ _ _
    (flat_road_generic_U _ _ _ (flat_doorL2_generic_U _ _ _ (flat_socket_generic_U _ _ _ hhead)))
    Awin hband)⟩

/-! ### The flat H-family forms (batch b33)

The road-exit, capstone and conditional hops of the shift-`h` lane in its flat families (`H`,
`HG`, `HG_g12b`, `HG_g12b_band`, `HG_Z`), with the band family's `Ks`-windowed form and its rated
terminal `V7RatedFormHG_g12b_band`. Each chain starts at that family's head witness in
`Salt/MR/VacuityWitnesses.lean`, at the same point: `h = 1` on `xiH1 = bigXiH 1` with the payload
`MRTDoorReceiptSet 1 xiH1` (`H`), `MRTDoorReceiptSetG 1 xiH1` (`HG`) or
`MRTDoorReceiptSetG_g12b 1 xiH1` (`HG_g12b`, `HG_g12b_band`); the charge family `HG_Z` at
`h = 1·1`, `ε = 1/500`, `c = 1`, `L = log (1·1)` on `xiAff101 = bigXiAffD 1 0 1`, its head
`flatHeadFormHG_Z_witness` shrunk by `flatHeadFormHG_Z_at_grade` to the payload
`MRTDoorReceiptSetG_Z (1·1) 1 xiAff101 (1/838400)`. The road-exit hop's arc supply is
`nearRatTight_of_bigXiArcTight_H bigXiArcTight_twelve` on `bigXiH 1` and
`nearRatTight_of_bigXiAffD bigXiArcTight_twelve` on `bigXiAffD 1 0 1`. The capstone, conditional
and `Ks`-windowed forms take `Awin` and the band hypothesis from `s16_bandLaneWinLH_holdsU`, so
those witnesses state `∃ Awin`. -/

/-- `FlatRoadExitFormH` holds at `h = 1`, `P = MRTDoorReceiptSet 1 xiH1`:
`flat_roadExit_generic_h` on the head `flatHeadFormH_witness`. -/
theorem flatRoadExitFormH_witness : FlatRoadExitFormH 1 (MRTDoorReceiptSet 1 xiH1) :=
  flat_roadExit_generic_h 1 one_pos (log_one_nat_le (by norm_num)) xiH1
    (fun _ heps => nearRatTight_of_bigXiArcTight_H bigXiArcTight_twelve heps one_pos) _
    flatHeadFormH_witness

/-- `FlatCapstoneFormH` holds at `h = 1`, `P = MRTDoorReceiptSet 1 xiH1`:
`flat_capstone_generic_h` after `flatRoadExitFormH_witness`, at the `Awin` of
`s16_bandLaneWinLH_holdsU`. -/
theorem flatCapstoneFormH_witness :
    ∃ Awin : ℝ, FlatCapstoneFormH 1 Awin (MRTDoorReceiptSet 1 xiH1) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU 1 one_pos
  exact ⟨Awin, flat_capstone_generic_h 1 one_pos (log_one_nat_le (by norm_num)) Awin hband _
    flatRoadExitFormH_witness⟩

/-- `FlatConditionalFormH` holds at `h = 1`, `P = MRTDoorReceiptSet 1 xiH1`:
`flat_conditional_generic_h` after the capstone hop, at the `Awin` of
`s16_bandLaneWinLH_holdsU`. -/
theorem flatConditionalFormH_witness :
    ∃ Awin : ℝ, FlatConditionalFormH 1 Awin (MRTDoorReceiptSet 1 xiH1) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU 1 one_pos
  exact ⟨Awin, flat_conditional_generic_h 1 one_pos (log_one_nat_le (by norm_num)) Awin hband _
    (flat_capstone_generic_h 1 one_pos (log_one_nat_le (by norm_num)) Awin hband _
      flatRoadExitFormH_witness)⟩

/-- `FlatRoadExitFormHG` holds at `h = 1`, `P = MRTDoorReceiptSetG 1 xiH1`:
`flat_roadExit_generic_h_g` on the head `flatHeadFormHG_witness`. -/
theorem flatRoadExitFormHG_witness : FlatRoadExitFormHG 1 (MRTDoorReceiptSetG 1 xiH1) :=
  flat_roadExit_generic_h_g 1 one_pos (log_one_nat_le (by norm_num)) xiH1
    (fun _ heps => nearRatTight_of_bigXiArcTight_H bigXiArcTight_twelve heps one_pos) _
    flatHeadFormHG_witness

/-- `FlatCapstoneFormHG` holds at `h = 1`, `P = MRTDoorReceiptSetG 1 xiH1`:
`flat_capstone_generic_h_g` after `flatRoadExitFormHG_witness`, at the `Awin` of
`s16_bandLaneWinLH_holdsU`. -/
theorem flatCapstoneFormHG_witness :
    ∃ Awin : ℝ, FlatCapstoneFormHG 1 Awin (MRTDoorReceiptSetG 1 xiH1) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU 1 one_pos
  exact ⟨Awin, flat_capstone_generic_h_g 1 one_pos (log_one_nat_le (by norm_num)) Awin hband _
    flatRoadExitFormHG_witness⟩

/-- `FlatConditionalFormHG` holds at `h = 1`, `P = MRTDoorReceiptSetG 1 xiH1`:
`flat_conditional_generic_h_g` after the capstone hop, at the `Awin` of
`s16_bandLaneWinLH_holdsU`. -/
theorem flatConditionalFormHG_witness :
    ∃ Awin : ℝ, FlatConditionalFormHG 1 Awin (MRTDoorReceiptSetG 1 xiH1) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU 1 one_pos
  exact ⟨Awin, flat_conditional_generic_h_g 1 one_pos (log_one_nat_le (by norm_num)) Awin hband _
    (flat_capstone_generic_h_g 1 one_pos (log_one_nat_le (by norm_num)) Awin hband _
      flatRoadExitFormHG_witness)⟩

/-- `FlatRoadExitFormHG_g12b` holds at `h = 1`, `P = MRTDoorReceiptSetG_g12b 1 xiH1`:
`flat_roadExit_generic_h_g12b` on the head `flatHeadFormHG_g12b_witness`. -/
theorem flatRoadExitFormHG_g12b_witness :
    FlatRoadExitFormHG_g12b 1 (MRTDoorReceiptSetG_g12b 1 xiH1) :=
  flat_roadExit_generic_h_g12b 1 one_pos (log_one_nat_le (by norm_num)) xiH1
    (fun _ heps => nearRatTight_of_bigXiArcTight_H bigXiArcTight_twelve heps one_pos) _
    flatHeadFormHG_g12b_witness

/-- `FlatCapstoneFormHG_g12b` holds at `h = 1`, `P = MRTDoorReceiptSetG_g12b 1 xiH1`:
`flat_capstone_generic_h_g12b` after `flatRoadExitFormHG_g12b_witness`, at the `Awin` of
`s16_bandLaneWinLH_holdsU`. -/
theorem flatCapstoneFormHG_g12b_witness :
    ∃ Awin : ℝ, FlatCapstoneFormHG_g12b 1 Awin (MRTDoorReceiptSetG_g12b 1 xiH1) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU 1 one_pos
  exact ⟨Awin, flat_capstone_generic_h_g12b 1 one_pos (log_one_nat_le (by norm_num)) Awin hband
    _ flatRoadExitFormHG_g12b_witness⟩

/-- `FlatConditionalFormHG_g12b` holds at `h = 1`, `P = MRTDoorReceiptSetG_g12b 1 xiH1`:
`flat_conditional_generic_h_g12b` after the capstone hop, at the `Awin` of
`s16_bandLaneWinLH_holdsU`. -/
theorem flatConditionalFormHG_g12b_witness :
    ∃ Awin : ℝ, FlatConditionalFormHG_g12b 1 Awin (MRTDoorReceiptSetG_g12b 1 xiH1) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU 1 one_pos
  exact ⟨Awin, flat_conditional_generic_h_g12b 1 one_pos (log_one_nat_le (by norm_num)) Awin
    hband _ (flat_capstone_generic_h_g12b 1 one_pos (log_one_nat_le (by norm_num)) Awin hband _
      flatRoadExitFormHG_g12b_witness)⟩

/-- `FlatRoadExitFormHG_g12b_band` holds at `h = 1`, `P = MRTDoorReceiptSetG_g12b 1 xiH1`:
`flat_roadExit_generic_h_g12b_band` on the head `flatHeadFormHG_g12b_band_witness`. -/
theorem flatRoadExitFormHG_g12b_band_witness :
    FlatRoadExitFormHG_g12b_band 1 (MRTDoorReceiptSetG_g12b 1 xiH1) :=
  flat_roadExit_generic_h_g12b_band 1 one_pos (log_one_nat_le (by norm_num)) xiH1
    (fun _ heps => nearRatTight_of_bigXiArcTight_H bigXiArcTight_twelve heps one_pos) _
    flatHeadFormHG_g12b_band_witness

/-- `FlatCapstoneFormHG_g12b_band` holds at `h = 1`, `P = MRTDoorReceiptSetG_g12b 1 xiH1`:
`flat_capstone_generic_h_g12b_band` after `flatRoadExitFormHG_g12b_band_witness`, at the `Awin`
of `s16_bandLaneWinLH_holdsU`. -/
theorem flatCapstoneFormHG_g12b_band_witness :
    ∃ Awin : ℝ, FlatCapstoneFormHG_g12b_band 1 Awin (MRTDoorReceiptSetG_g12b 1 xiH1) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU 1 one_pos
  exact ⟨Awin, flat_capstone_generic_h_g12b_band 1 one_pos (log_one_nat_le (by norm_num)) Awin
    hband _ flatRoadExitFormHG_g12b_band_witness⟩

/-- `FlatConditionalFormHG_g12b_band` holds at `h = 1`, `P = MRTDoorReceiptSetG_g12b 1 xiH1`:
`flat_conditional_generic_h_g12b_band` after the capstone hop, at the `Awin` of
`s16_bandLaneWinLH_holdsU`. -/
theorem flatConditionalFormHG_g12b_band_witness :
    ∃ Awin : ℝ, FlatConditionalFormHG_g12b_band 1 Awin (MRTDoorReceiptSetG_g12b 1 xiH1) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU 1 one_pos
  exact ⟨Awin, flat_conditional_generic_h_g12b_band 1 one_pos (log_one_nat_le (by norm_num)) Awin
    hband _ (flat_capstone_generic_h_g12b_band 1 one_pos (log_one_nat_le (by norm_num)) Awin
      hband _ flatRoadExitFormHG_g12b_band_witness)⟩

/-- `FlatKswinFormHG_g12b_band` holds at `h = 1`, `P = MRTDoorReceiptSetG_g12b 1 xiH1`:
`flat_kswin_generic_h_g12b_band` after the conditional hop, at the `Awin` of
`s16_bandLaneWinLH_holdsU`. -/
theorem flatKswinFormHG_g12b_band_witness :
    ∃ Awin : ℝ, FlatKswinFormHG_g12b_band 1 Awin (MRTDoorReceiptSetG_g12b 1 xiH1) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU 1 one_pos
  exact ⟨Awin, flat_kswin_generic_h_g12b_band 1 one_pos (log_one_nat_le (by norm_num)) Awin hband
    _ (flat_conditional_generic_h_g12b_band 1 one_pos (log_one_nat_le (by norm_num)) Awin hband _
      (flat_capstone_generic_h_g12b_band 1 one_pos (log_one_nat_le (by norm_num)) Awin hband _
        flatRoadExitFormHG_g12b_band_witness))⟩

/-- `V7RatedFormHG_g12b_band` holds at `h = 1`, `P = MRTDoorReceiptSetG_g12b 1 xiH1`, `A₀ = 0`:
`flat_chain_generic_h_g12b_band` on the head `flatHeadFormHG_g12b_band_witness`. -/
theorem v7RatedFormHG_g12b_band_witness :
    V7RatedFormHG_g12b_band 1 (MRTDoorReceiptSetG_g12b 1 xiH1) 0 :=
  flat_chain_generic_h_g12b_band 1 one_pos (log_one_nat_le (by norm_num)) xiH1
    (fun _ heps => nearRatTight_of_bigXiArcTight_H bigXiArcTight_twelve heps one_pos) _
    flatHeadFormHG_g12b_band_witness 0

/-- `FlatRoadExitFormHG_Z` holds at `h = 1·1`, `ε = 1/500`, `c = 1`, `L = log (1·1)`,
`P = MRTDoorReceiptSetG_Z (1·1) 1 xiAff101 (1/838400)`: `flat_roadExit_generic_h_Z` on the head
`flatHeadFormHG_Z_witness` shrunk to that grade by `flatHeadFormHG_Z_at_grade`. -/
theorem flatRoadExitFormHG_Z_witness :
    FlatRoadExitFormHG_Z (1 * 1) (1 / 500) 1 (Real.log ((1 * 1 : ℕ) : ℝ))
      (MRTDoorReceiptSetG_Z (1 * 1) 1 xiAff101 (1 / 838400)) := by
  have hhead := flatHeadFormHG_Z_at_grade flatHeadFormHG_Z_witness (ρt := 1 / 838400)
    (by norm_num) (by norm_num)
  exact flat_roadExit_generic_h_Z (1 * 1) (by norm_num) (1 / 500) 1 (Real.log ((1 * 1 : ℕ) : ℝ))
    xiAff101
    (fun _ heps => nearRatTight_of_bigXiAffD (a := 1) (b := 0) (h := 1) bigXiArcTight_twelve heps
      one_pos one_pos) _ hhead

/-- `FlatCapstoneFormHG_Z` holds at `h = 1·1`, `ε = 1/500`, `c = 1`, `L = log (1·1)`,
`P = MRTDoorReceiptSetG_Z (1·1) 1 xiAff101 (1/838400)`: `flat_capstone_generic_h_Z` after
`flatRoadExitFormHG_Z_witness`, at the `Awin` of `s16_bandLaneWinLH_holdsU`. -/
theorem flatCapstoneFormHG_Z_witness :
    ∃ Awin : ℝ, FlatCapstoneFormHG_Z (1 * 1) (1 / 500) 1 (Real.log ((1 * 1 : ℕ) : ℝ)) Awin
      (MRTDoorReceiptSetG_Z (1 * 1) 1 xiAff101 (1 / 838400)) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU (1 * 1) (by norm_num)
  exact ⟨Awin, flat_capstone_generic_h_Z (1 * 1) (by norm_num) (1 / 500) 1
    (Real.log ((1 * 1 : ℕ) : ℝ)) Awin hband _ flatRoadExitFormHG_Z_witness⟩

/-- `FlatConditionalFormHG_Z` holds at `h = 1·1`, `ε = 1/500`, `c = 1`, `L = log (1·1)`,
`P = MRTDoorReceiptSetG_Z (1·1) 1 xiAff101 (1/838400)`: `flat_conditional_generic_h_Z` after the
capstone hop, at the `Awin` of `s16_bandLaneWinLH_holdsU`. -/
theorem flatConditionalFormHG_Z_witness :
    ∃ Awin : ℝ, FlatConditionalFormHG_Z (1 * 1) (1 / 500) 1 (Real.log ((1 * 1 : ℕ) : ℝ)) Awin
      (MRTDoorReceiptSetG_Z (1 * 1) 1 xiAff101 (1 / 838400)) := by
  obtain ⟨Awin, -, hband⟩ := s16_bandLaneWinLH_holdsU (1 * 1) (by norm_num)
  exact ⟨Awin, flat_conditional_generic_h_Z (1 * 1) (by norm_num) (1 / 500) 1
    (Real.log ((1 * 1 : ℕ) : ℝ)) Awin hband _ (flat_capstone_generic_h_Z (1 * 1) (by norm_num)
      (1 / 500) 1 (Real.log ((1 * 1 : ℕ) : ℝ)) Awin hband _ flatRoadExitFormHG_Z_witness)⟩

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
#audit_axioms Salt.MR.doorRowEndBase_L_witness Salt.MR.doorRowEndBase_L_gk_witness
#audit_axioms Salt.MR.tlBlockGates34_witness
#audit_axioms Salt.MR.doorBaseFrame_pow Salt.MR.doorFuseFrame_L_pow
#audit_axioms Salt.MR.doorFuseFrame_L_witness Salt.MR.doorFuseFrame_L_gk_of_L
#audit_axioms Salt.MR.doorFuseFrame_L_gk_witness
#audit_axioms Salt.MR.two_div_le_cofactorRbd_third
#audit_axioms Salt.MR.tlBlockGates_witness Salt.MR.tlBlockGatesLoc_witness
#audit_axioms Salt.MR.flatSocketForm_witness Salt.MR.flatDoorL2Form_witness
#audit_axioms Salt.MR.flatRoadForm_witness Salt.MR.flatCapstoneForm_witness
#audit_axioms Salt.MR.flatConditionalForm_witness
#audit_axioms Salt.MR.flatSocketFormEps_witness Salt.MR.flatDoorL2FormEps_witness
#audit_axioms Salt.MR.flatRoadFormEps_witness Salt.MR.flatCapstoneFormEps_witness
#audit_axioms Salt.MR.flatConditionalFormEps_witness
#audit_axioms Salt.MR.flatSocketFormEpsW_witness Salt.MR.flatDoorL2FormEpsW_witness
#audit_axioms Salt.MR.flatRoadFormEpsW_witness Salt.MR.flatCapstoneFormEpsW_witness
#audit_axioms Salt.MR.flatConditionalFormEpsW_witness
#audit_axioms Salt.MR.flatSocketFormEpsW_band_witness Salt.MR.flatDoorL2FormEpsW_band_witness
#audit_axioms Salt.MR.flatRoadFormEpsW_band_witness Salt.MR.flatCapstoneFormEpsW_band_witness
#audit_axioms Salt.MR.flatConditionalFormEpsW_band_witness
#audit_axioms Salt.MR.flatSocketFormU_witness Salt.MR.flatDoorL2FormU_witness
#audit_axioms Salt.MR.flatRoadFormU_witness Salt.MR.flatCapstoneFormU_witness
#audit_axioms Salt.MR.flatConditionalFormU_witness
#audit_axioms Salt.MR.flatRoadExitFormH_witness Salt.MR.flatCapstoneFormH_witness
#audit_axioms Salt.MR.flatConditionalFormH_witness
#audit_axioms Salt.MR.flatRoadExitFormHG_witness Salt.MR.flatCapstoneFormHG_witness
#audit_axioms Salt.MR.flatConditionalFormHG_witness
#audit_axioms Salt.MR.flatRoadExitFormHG_g12b_witness Salt.MR.flatCapstoneFormHG_g12b_witness
#audit_axioms Salt.MR.flatConditionalFormHG_g12b_witness
#audit_axioms Salt.MR.flatRoadExitFormHG_g12b_band_witness
#audit_axioms Salt.MR.flatCapstoneFormHG_g12b_band_witness
#audit_axioms Salt.MR.flatConditionalFormHG_g12b_band_witness
#audit_axioms Salt.MR.flatKswinFormHG_g12b_band_witness Salt.MR.v7RatedFormHG_g12b_band_witness
#audit_axioms Salt.MR.flatRoadExitFormHG_Z_witness Salt.MR.flatCapstoneFormHG_Z_witness
#audit_axioms Salt.MR.flatConditionalFormHG_Z_witness
