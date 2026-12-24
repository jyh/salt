/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorFuseFrameKillL
import Salt.MR.TierSSocket
import Salt.Entropy.Chowla.TowerExport
import Salt.Entropy.Chowla.StrideFork

/-!
# ⟦THE DOOR-FUSE-FRAME KILL'S REACH⟧ — a socket base at every regime, for every `M ≤ 2^{62482}`

The `DoorFuseFrame` kills (`DoorFuseFrameKill`, `DoorFuseFrameKillL`) refute a frame antecedent
`∀ H L q j A s, SocketBase R M H L q j A s → DoorFuseFrame M (A + s) j …` exactly where a socket
base exists.  `s14_socketBase_witness` builds one from `2^{doorRowFloor M} ≤ R.Hhi`.  This file
shows that the REGIME'S OWN FIELDS supply that bound at every `C₀ ≥ 2` (the structure's own
`R.hC0`), far past any `M` the corpus uses:

* §1 the `C₀`-tower dominates the `2`-tower level by level (`chowlaTower_two_le`), so its
  telescoped decrement is the smaller one (`towerDropSum_le_two`).  `R.hJcon` then puts
  `towerJmin 2 1 (a·H₋) ≤ R.J`; `tower_loglog_ge` lifts the `2`-tower there to `(loglog (a·H₋))³`,
  and the domination, `R.hfit` and monotonicity carry it up to `R.Hhi`.  Under the floor,
  `loglog R.Hhi ≥ 50³ = 125000` (the width law "`λ₊ ≥ λ₋³`" that `S15Compose` cites in prose).
* §2 so `2^N ≤ R.Hhi` whenever `N ≤ 2^k` with `k ≤ 125000`: `N·log 2 ≤ 2^k ≤ e^k ≤ e^{125000}`.
* §3 `doorRowFloor M` and `doorRowFloorL M` are `≤ 2^{2k+36}` for `M ≤ 2^k`, so a `SocketBase` and a
  `SocketBaseL` exist at every regime under the floor, for every `1 ≤ M ≤ 2^k`, `2k + 36 ≤ 125000`.
* §4 the frame antecedents, in the `hHreg` form the socket terminals carry, are FALSE there
  (base, `_gk`, `_L`, `_L_gk`).

NOT here: any `M` past `2^{62482}`.
-/

noncomputable section

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## §1 — THE REGIME'S OWN WIDTH -/

/-- `log H · logloglog H` is positive and increasing on `[4·10⁶, ∞)`. -/
theorem tower_logprod_mono {x y : ℕ} (hx : 4000000 ≤ x) (hxy : x ≤ y) :
    0 < Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) ∧
      Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ)))
        ≤ Real.log (y : ℝ) * Real.log (Real.log (Real.log (y : ℝ))) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxyR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  obtain ⟨hlx, hmx⟩ := tower_log_bounds hx
  have hlog : Real.log (x : ℝ) ≤ Real.log (y : ℝ) := Real.log_le_log hxR hxyR
  have hlxpos : (0 : ℝ) < Real.log (x : ℝ) := by linarith
  have hllxpos : (0 : ℝ) < Real.log (Real.log (x : ℝ)) := by
    have h15 : Real.log 15 ≤ Real.log (Real.log (x : ℝ)) := Real.log_le_log (by norm_num) hlx
    linarith [Real.log_pos (show (1 : ℝ) < 15 by norm_num)]
  have hlll : Real.log (Real.log (Real.log (x : ℝ))) ≤ Real.log (Real.log (Real.log (y : ℝ))) :=
    Real.log_le_log hllxpos (Real.log_le_log hlxpos hlog)
  exact ⟨mul_pos hlxpos (by linarith), mul_le_mul hlog hlll (by linarith) (by linarith)⟩

/-- **⟦THE `C₀`-TOWER DOMINATES THE `2`-TOWER⟧** (`chowlaTower_two_le`) — at every `C₀ ≥ 2` and base
`B ≥ 4·10⁶`, level by level: `towerStep_mono` carries the `2`-step up to the larger value, and the
step factor `⌊c·log H·logloglog H⌋₊` grows with `c` because `log H·logloglog H > 0` there. -/
theorem chowlaTower_two_le {C0 B : ℕ} (hC0 : 2 ≤ C0) (hB : 4000000 ≤ B) (j : ℕ) :
    chowlaTower 2 1 B j ≤ chowlaTower C0 1 B j := by
  induction j with
  | zero => exact le_rfl
  | succ n ih =>
    have hx : 4000000 ≤ chowlaTower 2 1 B n := chowlaTower_base_floor hB n
    have hy : 4000000 ≤ chowlaTower C0 1 B n := le_trans hx ih
    have hC0R : (2 : ℝ) ≤ (C0 : ℝ) := by exact_mod_cast hC0
    have hL := (tower_logprod_mono hy le_rfl).1
    rw [chowlaTower_succ, chowlaTower_succ]
    simp only [Nat.cast_ofNat]
    refine le_trans (towerStep_mono hx ih) (Nat.mul_le_mul le_rfl (Nat.floor_mono ?_))
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC0R hL.le

/-- **⟦THE `C₀`-DECREMENT IS THE SMALLER ONE⟧** (`towerDropSum_le_two`) — each summand
`1/(2·log H_j·logloglog H_j)` decreases in `H_j`, and the `C₀`-tower sits above the `2`-tower at
every level. -/
theorem towerDropSum_le_two {C0 B : ℕ} (hC0 : 2 ≤ C0) (hB : 4000000 ≤ B) (J : ℕ) :
    towerDropSum C0 1 B J ≤ towerDropSum 2 1 B J := by
  unfold towerDropSum
  refine Finset.sum_le_sum (fun j _ => ?_)
  obtain ⟨hpos, hle⟩ :=
    tower_logprod_mono (chowlaTower_base_floor hB j) (chowlaTower_two_le hC0 hB j)
  rw [mul_assoc, mul_assoc]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **⟦THE WIDTH LAW, IN THE KERNEL⟧** (`chowlaRegime_loglog_cube_le`) — at every regime, the
regime's own `hJcon` and `hfit` force `(loglog (a·H₋))³ ≤ loglog H₊`, at every stride `a` and every
`C₀ ≥ 2`. -/
theorem chowlaRegime_loglog_cube_le {R : ChowlaRegime}
    (hu : 50 ≤ Real.log (Real.log ((R.a * R.Hlo : ℕ) : ℝ))) :
    Real.log (Real.log ((R.a * R.Hlo : ℕ) : ℝ)) ^ 3 ≤ Real.log (Real.log (R.Hhi : ℝ)) := by
  have hB4 : 4000000 ≤ R.a * R.Hlo :=
    le_trans R.hHlo_floor (Nat.le_mul_of_pos_left _ (by have := R.ha; omega))
  have hJ : towerJmin 2 1 (R.a * R.Hlo) ≤ R.J := by
    have h := R.hJcon
    rw [towerDropSum_eq_base_one] at h
    exact Nat.sInf_le (show R.J ∈ {J : ℕ | Real.log 2 < towerDropSum 2 1 (R.a * R.Hlo) J} from
      lt_of_lt_of_le h (towerDropSum_le_two R.hC0 hB4 R.J))
  have hT : chowlaTower 2 1 (R.a * R.Hlo) (towerJmin 2 1 (R.a * R.Hlo)) ≤ R.Hhi :=
    calc chowlaTower 2 1 (R.a * R.Hlo) (towerJmin 2 1 (R.a * R.Hlo))
        ≤ chowlaTower R.C0 1 (R.a * R.Hlo) (towerJmin 2 1 (R.a * R.Hlo)) :=
          chowlaTower_two_le R.hC0 hB4 _
      _ = chowlaTower R.C0 R.a R.Hlo (towerJmin 2 1 (R.a * R.Hlo)) :=
          (chowlaTower_eq_base_one R.C0 R.a R.Hlo _).symm
      _ ≤ chowlaTower R.C0 R.a R.Hlo R.J := chowlaTower_monotone R hJ
      _ ≤ R.Hhi := R.hfit
  have hT0 : 4000000 ≤ chowlaTower 2 1 (R.a * R.Hlo) (towerJmin 2 1 (R.a * R.Hlo)) :=
    chowlaTower_base_floor hB4 _
  have hcube := tower_loglog_ge hB4 hu
  set T := chowlaTower 2 1 (R.a * R.Hlo) (towerJmin 2 1 (R.a * R.Hlo)) with hTdef
  have hTR : (4000000 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT0
  have hTH : (T : ℝ) ≤ (R.Hhi : ℝ) := by exact_mod_cast hT
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  have hll : Real.log (Real.log (T : ℝ)) ≤ Real.log (Real.log (R.Hhi : ℝ)) :=
    Real.log_le_log hlogT (Real.log_le_log (by linarith) hTH)
  linarith

/-- Under the floor, `125000 ≤ loglog H₊`, at every regime. -/
theorem chowlaRegime_loglog_Hhi_ge {R : ChowlaRegime}
    (hfl : loglogFloor50 ≤ R.Hlo) : (125000 : ℝ) ≤ Real.log (Real.log (R.Hhi : ℝ)) := by
  have hHa : R.Hlo ≤ R.a * R.Hlo := Nat.le_mul_of_pos_left _ (by have := R.ha; omega)
  have hu := (regime_Hfloor_of_loglogFloor50 (le_trans hfl hHa)).2
  have h3 : (50 : ℝ) ^ 3 ≤ Real.log (Real.log ((R.a * R.Hlo : ℕ) : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hu 3
  have := chowlaRegime_loglog_cube_le hu
  have h50 : (50 : ℝ) ^ 3 = 125000 := by norm_num
  linarith

/-! ## §2 — POWERS OF TWO UNDER `H₊` -/

/-- **⟦`2^N ≤ H₊`⟧** (`chowlaRegime_two_pow_le_Hhi`) — under the floor, at every regime, for every
`N ≤ 2^k` with `k ≤ 125000`. -/
theorem chowlaRegime_two_pow_le_Hhi {R : ChowlaRegime}
    (hfl : loglogFloor50 ≤ R.Hlo) {N k : ℕ} (hNk : N ≤ 2 ^ k) (hk : k ≤ 125000) :
    2 ^ N ≤ R.Hhi := by
  have h125 := chowlaRegime_loglog_Hhi_ge hfl
  have hHhi4 : (4000000 : ℝ) ≤ (R.Hhi : ℝ) := by exact_mod_cast le_trans R.hHlo_floor R.hHlohi
  have hlogpos : 0 < Real.log (R.Hhi : ℝ) := Real.log_pos (by linarith)
  have hlogHhi : Real.exp 125000 ≤ Real.log (R.Hhi : ℝ) := by
    have h := Real.exp_le_exp.mpr h125
    rwa [Real.exp_log hlogpos] at h
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hk' : (2 : ℝ) ^ k ≤ Real.exp 125000 :=
    calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) he1 k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp 125000 := Real.exp_le_exp.mpr (by exact_mod_cast hk)
  have hNR : (N : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hNk
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hN2 : (N : ℝ) * Real.log 2 ≤ (N : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2
  have hlogpow : Real.log ((2 : ℝ) ^ N) ≤ Real.log (R.Hhi : ℝ) := by
    rw [Real.log_pow]; linarith
  have hpow : (2 : ℝ) ^ N ≤ (R.Hhi : ℝ) :=
    (Real.log_le_log_iff (by positivity) (by linarith)).mp hlogpow
  exact_mod_cast hpow

/-! ## §3 — THE DOOR ROWS, AND THE SOCKET BASES -/

/-- `doorRowFloor M ≤ 2^{2k+36}` for `M ≤ 2^k`. -/
theorem doorRowFloor_le_two_pow {M k : ℕ} (hMk : M ≤ 2 ^ k) :
    doorRowFloor M ≤ 2 ^ (2 * k + 36) := by
  have hlog : Nat.log 2 M ≤ k :=
    le_trans (Nat.log_mono_right hMk) (Nat.log_pow (by norm_num) k).le
  have hk1 : Nat.log 2 M + 1 ≤ 2 ^ k := Nat.succ_le_of_lt (lt_of_le_of_lt hlog Nat.lt_two_pow_self)
  unfold doorRowFloor Adoor
  calc M * (2 ^ 36 * (Nat.log 2 M + 1)) ≤ 2 ^ k * (2 ^ 36 * 2 ^ k) :=
        Nat.mul_le_mul hMk (Nat.mul_le_mul_left _ hk1)
    _ = 2 ^ (2 * k + 36) := by ring

/-- `doorRowFloorL M ≤ 2^{2k+36}` for `M ≤ 2^k`. -/
theorem doorRowFloorL_le_two_pow {M k : ℕ} (hMk : M ≤ 2 ^ k) :
    doorRowFloorL M ≤ 2 ^ (2 * k + 36) := by
  unfold doorRowFloorL AdoorL
  calc M * (2 ^ 36 * M) ≤ 2 ^ k * (2 ^ 36 * 2 ^ k) :=
        Nat.mul_le_mul hMk (Nat.mul_le_mul_left _ hMk)
    _ = 2 ^ (2 * k + 36) := by ring

/-- **⟦A SOCKET BASE AT EVERY REGIME⟧** (`chowlaRegime_socketBase_of_floor`) — under the
floor, for every `M ≤ 2^k` with `2k + 36 ≤ 125000`. -/
theorem chowlaRegime_socketBase_of_floor {R : ChowlaRegime} {M k : ℕ}
    (hfl : loglogFloor50 ≤ R.Hlo) (hMk : M ≤ 2 ^ k) (hk : 2 * k + 36 ≤ 125000) :
    SocketBase R M R.Hhi R.Hhi 1 (doorRowFloor M) (2 * R.x) 0 :=
  s14_socketBase_witness (chowlaRegime_two_pow_le_Hhi hfl (doorRowFloor_le_two_pow hMk) hk)

/-- **⟦THE LINEAR TWIN⟧** (`chowlaRegime_socketBaseL_of_floor`) — same floor and range, `1 ≤ M`. -/
theorem chowlaRegime_socketBaseL_of_floor {R : ChowlaRegime} {M k : ℕ}
    (hfl : loglogFloor50 ≤ R.Hlo) (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) (hk : 2 * k + 36 ≤ 125000) :
    SocketBaseL R M R.Hhi R.Hhi 1 (doorRowFloorL M) (2 * R.x) 0 := by
  have hw := chowlaRegime_two_pow_le_Hhi hfl (doorRowFloorL_le_two_pow hMk) hk
  have hHhi0 : 0 < R.Hhi := lt_of_lt_of_le (by norm_num) (le_trans R.hHlo_floor R.hHlohi)
  exact socketBaseL_inhabited_at_twice_x hM R.hHlohi le_rfl le_rfl one_pos
    (by simpa using one_le_arcDen_of_regime (R := R) R.hHlohi)
    ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hw) le_rfl (Nat.zero_le _)

/-! ## §4 — THE FRAME ANTECEDENTS, IN THE TERMINALS' OWN `hHreg` FORM -/

/-- The socket terminals' window hypothesis `hHreg` is the regime floor. -/
theorem loglogFloor50_le_of_hHreg {R : ChowlaRegime}
    (hHreg : ∀ H : ℕ, R.Hlo ≤ H → H ≤ R.Hhi →
      0 ≤ Real.log (H : ℝ) ∧ 50 ≤ Real.log (Real.log (H : ℝ))) :
    loglogFloor50 ≤ R.Hlo := by
  have h50 := (hHreg R.Hlo le_rfl R.hHlohi).2
  have hH : (4000000 : ℝ) ≤ (R.Hlo : ℝ) := by exact_mod_cast R.hHlo_floor
  have hlog0 : 0 < Real.log (R.Hlo : ℝ) := Real.log_pos (by linarith)
  have h1 : Real.exp 50 ≤ Real.log (R.Hlo : ℝ) := by
    have h := Real.exp_le_exp.mpr h50
    rwa [Real.exp_log hlog0] at h
  have h2 : Real.exp (Real.exp 50) ≤ (R.Hlo : ℝ) := by
    have h := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by linarith)] at h
  unfold loglogFloor50
  exact Nat.ceil_le.mpr h2

/-- **⟦THE FRAME ANTECEDENT, FALSE UNDER THE FLOOR⟧** (`doorFuseFrame_hframe_false_of_hHreg`) —
at every regime with the terminals' `hHreg`, for every `1 ≤ M ≤ 2^k` (`2k + 36 ≤ 125000`)
and every `Cp ≥ 0`, the `hframe` antecedent is false. -/
theorem doorFuseFrame_hframe_false_of_hHreg {R : ChowlaRegime} {M k : ℕ} {Ct Cp : ℝ}
    {epsf : ℕ → ℝ}
    (hHreg : ∀ H : ℕ, R.Hlo ≤ H → H ≤ R.Hhi →
      0 ≤ Real.log (H : ℝ) ∧ 50 ≤ Real.log (Real.log (H : ℝ)))
    (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) (hk : 2 * k + 36 ≤ 125000) (hCp : 0 ≤ Cp)
    (hframe : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
      DoorFuseFrame M (A + s) j Ct Cp (epsf (A + s))) : False := by
  have hfl := loglogFloor50_le_of_hHreg hHreg
  have hb := chowlaRegime_socketBase_of_floor hfl hMk hk
  exact doorFuseFrame_gRows_kill hM hCp hfl hb (hframe _ _ _ _ _ _ hb)

/-- `doorFuseFrame_hframe_false_of_hHreg`, at the lever (`DoorFuseFrame_gk`), for every `K`. -/
theorem doorFuseFrame_gk_hframe_false_of_hHreg {R : ChowlaRegime} {K M k : ℕ} {Ct Cp : ℝ}
    {epsf : ℕ → ℝ}
    (hHreg : ∀ H : ℕ, R.Hlo ≤ H → H ≤ R.Hhi →
      0 ≤ Real.log (H : ℝ) ∧ 50 ≤ Real.log (Real.log (H : ℝ)))
    (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) (hk : 2 * k + 36 ≤ 125000) (hCp : 0 ≤ Cp)
    (hframe : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
      DoorFuseFrame_gk K M (A + s) j Ct Cp (epsf (A + s))) : False := by
  have hfl := loglogFloor50_le_of_hHreg hHreg
  have hb := chowlaRegime_socketBase_of_floor hfl hMk hk
  exact doorFuseFrame_gk_gRows_kill hM hCp hfl hb (hframe _ _ _ _ _ _ hb)

/-- `doorFuseFrame_hframe_false_of_hHreg`, at the linear socket (`SocketBaseL`,
`DoorFuseFrame_L`). -/
theorem doorFuseFrame_L_hframe_false_of_hHreg {R : ChowlaRegime} {M k : ℕ} {Ct Cp : ℝ}
    {epsf : ℕ → ℝ}
    (hHreg : ∀ H : ℕ, R.Hlo ≤ H → H ≤ R.Hhi →
      0 ≤ Real.log (H : ℝ) ∧ 50 ≤ Real.log (Real.log (H : ℝ)))
    (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) (hk : 2 * k + 36 ≤ 125000) (hCp : 0 ≤ Cp)
    (hframe : ∀ H L q j A s : ℕ, SocketBaseL R M H L q j A s →
      DoorFuseFrame_L M (A + s) j Ct Cp (epsf (A + s))) : False := by
  have hfl := loglogFloor50_le_of_hHreg hHreg
  have hb := chowlaRegime_socketBaseL_of_floor hfl hM hMk hk
  exact doorFuseFrame_L_gRows_kill hM hCp hfl hb (hframe _ _ _ _ _ _ hb)

/-- `doorFuseFrame_L_hframe_false_of_hHreg`, at the lever (`DoorFuseFrame_L_gk`), for every `K`. -/
theorem doorFuseFrame_L_gk_hframe_false_of_hHreg {R : ChowlaRegime} {K M k : ℕ} {Ct Cp : ℝ}
    {epsf : ℕ → ℝ}
    (hHreg : ∀ H : ℕ, R.Hlo ≤ H → H ≤ R.Hhi →
      0 ≤ Real.log (H : ℝ) ∧ 50 ≤ Real.log (Real.log (H : ℝ)))
    (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) (hk : 2 * k + 36 ≤ 125000) (hCp : 0 ≤ Cp)
    (hframe : ∀ H L q j A s : ℕ, SocketBaseL R M H L q j A s →
      DoorFuseFrame_L_gk K M (A + s) j Ct Cp (epsf (A + s))) : False := by
  have hfl := loglogFloor50_le_of_hHreg hHreg
  have hb := chowlaRegime_socketBaseL_of_floor hfl hM hMk hk
  exact doorFuseFrame_L_gk_gRows_kill hM hCp hfl hb (hframe _ _ _ _ _ _ hb)

end Salt.MR

#audit_axioms Salt.MR.tower_logprod_mono Salt.MR.chowlaTower_two_le
  Salt.MR.towerDropSum_le_two Salt.MR.chowlaRegime_loglog_cube_le Salt.MR.chowlaRegime_loglog_Hhi_ge
  Salt.MR.chowlaRegime_two_pow_le_Hhi Salt.MR.doorRowFloor_le_two_pow
  Salt.MR.doorRowFloorL_le_two_pow Salt.MR.chowlaRegime_socketBase_of_floor
  Salt.MR.chowlaRegime_socketBaseL_of_floor Salt.MR.loglogFloor50_le_of_hHreg
  Salt.MR.doorFuseFrame_hframe_false_of_hHreg Salt.MR.doorFuseFrame_gk_hframe_false_of_hHreg
  Salt.MR.doorFuseFrame_L_hframe_false_of_hHreg Salt.MR.doorFuseFrame_L_gk_hframe_false_of_hHreg
