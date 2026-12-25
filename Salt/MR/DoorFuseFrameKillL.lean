/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorFuseFrameKill
import Salt.MR.M4ArithZeroLinear
import Salt.MR.S13BandCapLinear

/-!
# ⟦DOOR-FUSE-FRAME KILL, LINEAR⟧ — `DoorFuseFrame_L.gRows` is false at every linear socket base

The linear twin of `DoorFuseFrameKill`.  `DoorFuseFrame_L` and `DoorFuseFrame_L_gk` carry the same
`gRows` shape as `DoorFuseFrame`, with `AdoorL M = 2^{36}·M` in place of `Adoor M`; the linear
socket `SocketBaseL` carries the `j`-floor `doorRowFloorL M = M·AdoorL M`.

* §1 `gRows` forces `log 92160 + loglog X_d ≤ AdoorL M · log 2` (`door_p1_of_rowsum` on
  `a2RowsSum_door_decomp_L`, and on `_L_gk`: `𝒫₁` is `K`-free, `s13_band_log_calP_one_L_gk`).
* §2 a linear base is a landed base (`socketBase_of_socketBaseL`), so
  `½·log H ≤ loglog X_d` (`s14_loglogX_ge_of_socket`) under the floor, and its own `j`-floor gives
  `log 2 · M · AdoorL M ≤ log H`.  At `M ≥ 2` the three lines give `log 92160 ≤ 0`; at `M ≤ 1`,
  `AdoorL M ≤ 2^{36}` against the floor `log H ≥ 10^{21}`.
* §3 the kill and its `_gk` twin.  An antecedent `∀ … SocketBaseL → DoorFuseFrame_L …` therefore
  fails at any `(R, M)` with the floor and a linear socket base; it holds trivially where none exists.

Only `X_exp` and `gRows` are read.
-/

noncomputable section

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## §1 — `gRows` IN LOGS, AT THE LINEAR DOOR -/

/-- **⟦`gRows` IN LOGS, LINEAR⟧** (`doorFuseFrame_L_gRows_p1`) — `DoorFuseFrame_L`'s `gRows` field
(with `X_exp` for `log X_d ≥ 1`) forces `log 92160 + loglog X_d ≤ AdoorL M · log 2`. -/
theorem doorFuseFrame_L_gRows_p1 {M Xd j : ℕ} {Cs Ccc ε : ℝ} (hM : 1 ≤ M) (hCcc : 0 ≤ Ccc)
    (hf : DoorFuseFrame_L M Xd j Cs Ccc ε) :
    Real.log 92160 + Real.log (Real.log ((Xd : ℕ) : ℝ)) ≤ ((AdoorL M : ℕ) : ℝ) * Real.log 2 := by
  have hX1 : 1 ≤ Real.log ((Xd : ℕ) : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hf.X_exp
    rwa [Real.log_exp] at h
  have hXd : 1 ≤ Xd := by
    rcases Nat.eq_zero_or_pos Xd with h | h
    · subst h; norm_num at hX1
    · exact h
  have hg := hf.gRows
  rw [a2RowsSum_door_decomp_L hM hXd] at hg
  have hP1 : (0 : ℝ) < ((calP (AdoorL M) (3072 * M) 1 : ℕ) : ℝ) := by
    have h : 0 < calP (AdoorL M) (3072 * M) 1 := by rw [calP]; exact Nat.two_pow_pos _
    exact_mod_cast h
  have hd : (0 : ℝ) ≤ Ccc * (2 / (M : ℝ)) :=
    mul_nonneg hCcc (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have h := door_p1_of_rowsum hX1 hP1
    (Nat.cast_nonneg (calP (AdoorL M) (3072 * M) 2)) (a2Level1_L_nonneg hM) hd hg
  rwa [s11_log_calP_doorL_one] at h

/-- `doorFuseFrame_L_gRows_p1`, at the lever: `𝒫₁` is `K`-free (`s13_band_log_calP_one_L_gk`). -/
theorem doorFuseFrame_L_gk_gRows_p1 {K M Xd j : ℕ} {Cs Ccc ε : ℝ} (hM : 1 ≤ M) (hCcc : 0 ≤ Ccc)
    (hf : DoorFuseFrame_L_gk K M Xd j Cs Ccc ε) :
    Real.log 92160 + Real.log (Real.log ((Xd : ℕ) : ℝ)) ≤ ((AdoorL M : ℕ) : ℝ) * Real.log 2 := by
  have hX1 : 1 ≤ Real.log ((Xd : ℕ) : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hf.X_exp
    rwa [Real.log_exp] at h
  have hXd : 1 ≤ Xd := by
    rcases Nat.eq_zero_or_pos Xd with h | h
    · subst h; norm_num at hX1
    · exact h
  have hg := hf.gRows
  rw [a2RowsSum_door_decomp_L_gk K hM hXd] at hg
  have hP1 : (0 : ℝ) < ((calP (AdoorL M) (s13GK K M) 1 : ℕ) : ℝ) := by
    have h : 0 < calP (AdoorL M) (s13GK K M) 1 := by rw [calP]; exact Nat.two_pow_pos _
    exact_mod_cast h
  have hd : (0 : ℝ) ≤ Ccc * (2 / (M : ℝ)) :=
    mul_nonneg hCcc (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have h := door_p1_of_rowsum hX1 hP1
    (Nat.cast_nonneg (calP (AdoorL M) (s13GK K M) 2)) (a2Level1_L_nonneg hM) hd hg
  rwa [s13_band_log_calP_one_L_gk] at h

/-! ## §2 — THE LINEAR SOCKET'S `j`-FLOOR, AND THE ARITHMETIC -/

/-- **⟦THE LINEAR `j`-FLOOR, IN LOGS⟧** (`s14_logH_ge_of_socketL`) —
`log 2 · doorRowFloorL M ≤ log H` at a linear socket base. -/
theorem s14_logH_ge_of_socketL {R : ChowlaRegime} {M H L q j A s : ℕ} (hM : 1 ≤ M)
    (hb : SocketBaseL R M H L q j A s) :
    Real.log 2 * ((doorRowFloorL M : ℕ) : ℝ) ≤ Real.log (H : ℝ) := by
  have hjfl : doorRowFloorL M ≤ j := hb.2.2.2.2.2.2.1
  have h2j := s14_two_pow_j_le_H (socketBase_of_socketBaseL hM hb)
  have hpow : (2 : ℕ) ^ doorRowFloorL M ≤ H :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hjfl) h2j
  have hR : ((2 : ℝ)) ^ (doorRowFloorL M) ≤ (H : ℝ) := by
    have h : ((2 ^ doorRowFloorL M : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hpow
    simpa using h
  have h0 : (0 : ℝ) < ((2 : ℝ)) ^ (doorRowFloorL M) := by positivity
  have h := Real.log_le_log h0 hR
  rw [Real.log_pow] at h
  linarith

/-- **⟦THE ARITHMETIC OF THE LINEAR KILL⟧** (`doorFuseFrame_L_p1_arith_kill`) — the linear
`j`-floor `log 2 · doorRowFloorL M ≤ LH`, the x-scale `LH/2 ≤ LL`, the regime floor
`10^{21} ≤ LH` and a `p²` floor `c + LL ≤ AdoorL M · log 2` with `0 < c` are jointly false. -/
theorem doorFuseFrame_L_p1_arith_kill {M : ℕ} {LH LL c : ℝ} (hc : 0 < c)
    (hfloor : (10 : ℝ) ^ 21 ≤ LH) (hll : LH / 2 ≤ LL)
    (hj : Real.log 2 * ((doorRowFloorL M : ℕ) : ℝ) ≤ LH)
    (hp : c + LL ≤ ((AdoorL M : ℕ) : ℝ) * Real.log 2) : False := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hdr : ((doorRowFloorL M : ℕ) : ℝ) = (M : ℝ) * ((AdoorL M : ℕ) : ℝ) := by
    rw [doorRowFloorL]; push_cast; ring
  rw [hdr] at hj
  rcases Nat.lt_or_ge M 2 with hM | hM
  · -- `M ≤ 1`: `AdoorL M ≤ 2^{36}`, and the floor is the contradiction
    have hA : AdoorL M ≤ 68719476736 := by
      unfold AdoorL; interval_cases M <;> norm_num
    have hAR : ((AdoorL M : ℕ) : ℝ) ≤ 68719476736 := by exact_mod_cast hA
    have hAl : ((AdoorL M : ℕ) : ℝ) * Real.log 2 ≤ 68719476736 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hAR hlog2pos.le
    norm_num at hfloor
    linarith
  · -- `M ≥ 2`: `2·AdoorL M·log 2 ≤ log H ≤ 2·loglog X_d`, against `c > 0`
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hAd0 : (0 : ℝ) ≤ ((AdoorL M : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod : Real.log 2 * (2 * ((AdoorL M : ℕ) : ℝ))
        ≤ Real.log 2 * ((M : ℝ) * ((AdoorL M : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM2 hAd0) hlog2pos.le
    linarith

/-! ## §3 — ⟦THE LINEAR KILL⟧ -/

/-- **⟦THE LINEAR KILL⟧** (`doorFuseFrame_L_gRows_kill`) — under the regime floor
`loglogFloor50 ≤ R.Hlo`, at every linear socket base `SocketBaseL R M H L q j A s` with `1 ≤ M`,
`DoorFuseFrame_L M (A + s) j' Cs Ccc ε` is FALSE for every `j'`, `Cs`, `ε` and every `Ccc ≥ 0`.
Only the fields `X_exp` and `gRows` are read. -/
theorem doorFuseFrame_L_gRows_kill {R : ChowlaRegime} {M H L q j A s j' : ℕ} {Cs Ccc ε : ℝ}
    (hM : 1 ≤ M) (hCcc : 0 ≤ Ccc) (hfl : loglogFloor50 ≤ R.Hlo)
    (hb : SocketBaseL R M H L q j A s) (hf : DoorFuseFrame_L M (A + s) j' Cs Ccc ε) : False := by
  have hp := doorFuseFrame_L_gRows_p1 hM hCcc hf
  obtain ⟨-, -, -, -, hexp50⟩ := regime_log_floors R hfl hb.1
  exact doorFuseFrame_L_p1_arith_kill (Real.log_pos (by norm_num : (1 : ℝ) < 92160))
    (le_trans s14_exp50_ge hexp50)
    (s14_loglogX_ge_of_socket hfl (socketBase_of_socketBaseL hM hb))
    (s14_logH_ge_of_socketL hM hb) hp

/-- `doorFuseFrame_L_gRows_kill`, at the lever (`DoorFuseFrame_L_gk`), for every `K`. -/
theorem doorFuseFrame_L_gk_gRows_kill {R : ChowlaRegime} {K M H L q j A s j' : ℕ}
    {Cs Ccc ε : ℝ} (hM : 1 ≤ M) (hCcc : 0 ≤ Ccc) (hfl : loglogFloor50 ≤ R.Hlo)
    (hb : SocketBaseL R M H L q j A s) (hf : DoorFuseFrame_L_gk K M (A + s) j' Cs Ccc ε) :
    False := by
  have hp := doorFuseFrame_L_gk_gRows_p1 hM hCcc hf
  obtain ⟨-, -, -, -, hexp50⟩ := regime_log_floors R hfl hb.1
  exact doorFuseFrame_L_p1_arith_kill (Real.log_pos (by norm_num : (1 : ℝ) < 92160))
    (le_trans s14_exp50_ge hexp50)
    (s14_loglogX_ge_of_socket hfl (socketBase_of_socketBaseL hM hb))
    (s14_logH_ge_of_socketL hM hb) hp

end Salt.MR

#audit_axioms Salt.MR.doorFuseFrame_L_gRows_p1 Salt.MR.doorFuseFrame_L_gk_gRows_p1
  Salt.MR.s14_logH_ge_of_socketL Salt.MR.doorFuseFrame_L_p1_arith_kill
  Salt.MR.doorFuseFrame_L_gRows_kill Salt.MR.doorFuseFrame_L_gk_gRows_kill
