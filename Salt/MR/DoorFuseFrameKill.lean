/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.S14Compose
import Salt.MR.M4ArithZero

/-!
# ⟦DOOR-FUSE-FRAME KILL⟧ — `DoorFuseFrame.gRows` is false at every socket base under the floor

`M4Assembly.DoorFuseFrame`'s `gRows` field, read at a socket base `X_d = A + s`, is refuted by
the same `p²`-row-versus-`j`-floor collision that `S14Compose.s14_gRows_kill` uses against the
sibling gate `GRowsZeroGate'''`.

* §1 `gRows` forces `𝒫₁ ≥ 92160·log X_d` (`5760·16 = 92160`): every other summand of
  `M4ArithZero.a2RowsSum_door_decomp` is `≥ 0`, `log₂(2X_d) ≥ log X_d`, and
  `(log X_d)^{−1/500} ≤ 1` at `log X_d ≥ 1` (`X_exp`).  In logs:
  `log 92160 + loglog X_d ≤ Adoor M · log 2`.
* §2 the socket gives `log 2 · M · Adoor M ≤ log H` (`s14_logH_ge_of_socket`) and
  `½·log H ≤ loglog X_d` (`s14_loglogX_ge_of_socket`, under `loglogFloor50 ≤ R.Hlo`).
  At `M ≥ 2` the three lines give `log 92160 ≤ 0`; at `M ≤ 1`, `Adoor M = 2^{36}` and the floor
  `log H ≥ e^{50} ≥ 10^{21}` gives `5·10^{20} ≤ 2^{36}·log 2`.
* §3 the kill, its `_gk` twin (`𝒫₁` is `K`-free, `GLever.calP_gk_one_eq`), and the family
  form: at any `(R, M)` with a socket base, the S12 chain's `hframe` antecedent is false.

Only `X_exp` and `gRows` are read; every other field and argument stays free.
-/

noncomputable section

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## §1 — `gRows` IN LOGS -/

/-- **⟦THE ROW SUM'S `p²` FLOOR⟧** (`door_p1_of_rowsum`) — the decomposed `gRows` shape, with
every summand but the level-1 `p²` row dropped, forces `log 92160 + loglog X_d ≤ log 𝒫₁`. -/
theorem door_p1_of_rowsum {Xd : ℕ} {P1 P2 lvl d : ℝ}
    (hX1 : 1 ≤ Real.log ((Xd : ℕ) : ℝ)) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hlvl : 0 ≤ lvl)
    (hd : 0 ≤ d)
    (hg : 5760 * (5 / 2 * Real.exp 1 ^ 2 * lvl + (2 * Real.exp 1 + 2) / ((Xd : ℕ) : ℝ)
        + 16 * Real.logb 2 (2 * ((Xd : ℕ) : ℝ)) * (1 / P1 + 1 / P2) + d)
      ≤ (Real.log ((Xd : ℕ) : ℝ)) ^ (-(1 : ℝ) / 500)) :
    Real.log 92160 + Real.log (Real.log ((Xd : ℕ) : ℝ)) ≤ Real.log P1 := by
  have hLx0 : (0 : ℝ) < Real.log ((Xd : ℕ) : ℝ) := by linarith
  have hXpos : (0 : ℝ) < ((Xd : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos Xd with h | h
    · subst h; norm_num at hX1
    · exact_mod_cast h
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlb : Real.log ((Xd : ℕ) : ℝ) ≤ Real.logb 2 (2 * ((Xd : ℕ) : ℝ)) := by
    rw [Real.logb, le_div_iff₀ hlog2pos, Real.log_mul (by norm_num) hXpos.ne']
    have h := mul_le_mul_of_nonneg_left hlog2lt1.le hLx0.le
    linarith
  have hr1 : (Real.log ((Xd : ℕ) : ℝ)) ^ (-(1 : ℝ) / 500) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  have hu : (0 : ℝ) < 1 / P1 := one_div_pos.mpr hP1
  have hv : (0 : ℝ) ≤ 1 / P2 := one_div_nonneg.mpr hP2
  have hE : (0 : ℝ) ≤ Real.exp 1 ^ 2 * lvl := mul_nonneg (by positivity) hlvl
  have hW : (0 : ℝ) ≤ (2 * Real.exp 1 + 2) / ((Xd : ℕ) : ℝ) :=
    div_nonneg (by positivity) hXpos.le
  have h1 : (0 : ℝ) ≤ Real.logb 2 (2 * ((Xd : ℕ) : ℝ)) * (1 / P2) :=
    mul_nonneg (by linarith) hv
  have h2 : Real.log ((Xd : ℕ) : ℝ) * (1 / P1)
      ≤ Real.logb 2 (2 * ((Xd : ℕ) : ℝ)) * (1 / P1) :=
    mul_le_mul_of_nonneg_right hlb hu.le
  have hkey : 92160 * Real.log ((Xd : ℕ) : ℝ) * (1 / P1) ≤ 1 := by linarith
  have hk : 92160 * Real.log ((Xd : ℕ) : ℝ) ≤ P1 := by
    have h : 92160 * Real.log ((Xd : ℕ) : ℝ) / P1 ≤ 1 := by rwa [mul_one_div] at hkey
    exact (div_le_one hP1).mp h
  have hlog := Real.log_le_log (mul_pos (by norm_num) hLx0) hk
  rwa [Real.log_mul (by norm_num) hLx0.ne'] at hlog

/-- **⟦`gRows` IN LOGS⟧** (`doorFuseFrame_gRows_p1`) — `DoorFuseFrame`'s `gRows` field (with
`X_exp` for `log X_d ≥ 1`) forces `log 92160 + loglog X_d ≤ Adoor M · log 2`. -/
theorem doorFuseFrame_gRows_p1 {M Xd j : ℕ} {Cs Ccc ε : ℝ} (hM : 1 ≤ M) (hCcc : 0 ≤ Ccc)
    (hf : DoorFuseFrame M Xd j Cs Ccc ε) :
    Real.log 92160 + Real.log (Real.log ((Xd : ℕ) : ℝ)) ≤ ((Adoor M : ℕ) : ℝ) * Real.log 2 := by
  have hX1 : 1 ≤ Real.log ((Xd : ℕ) : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hf.X_exp
    rwa [Real.log_exp] at h
  have hXd : 1 ≤ Xd := by
    rcases Nat.eq_zero_or_pos Xd with h | h
    · subst h; norm_num at hX1
    · exact h
  have hg := hf.gRows
  rw [a2RowsSum_door_decomp hM hXd] at hg
  have hP1 : (0 : ℝ) < ((calP (Adoor M) (3072 * M) 1 : ℕ) : ℝ) := by
    have h : 0 < calP (Adoor M) (3072 * M) 1 := by rw [calP]; exact Nat.two_pow_pos _
    exact_mod_cast h
  have hd : (0 : ℝ) ≤ Ccc * (2 / (M : ℝ)) :=
    mul_nonneg hCcc (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have h := door_p1_of_rowsum hX1 hP1
    (Nat.cast_nonneg (calP (Adoor M) (3072 * M) 2)) (a2Level1_nonneg hM) hd hg
  rwa [log_calP_door_one] at h

/-- `doorFuseFrame_gRows_p1`, at the lever: `𝒫₁` is `K`-free (`calP_door_one_gk`). -/
theorem doorFuseFrame_gk_gRows_p1 {K M Xd j : ℕ} {Cs Ccc ε : ℝ} (hM : 1 ≤ M) (hCcc : 0 ≤ Ccc)
    (hf : DoorFuseFrame_gk K M Xd j Cs Ccc ε) :
    Real.log 92160 + Real.log (Real.log ((Xd : ℕ) : ℝ)) ≤ ((Adoor M : ℕ) : ℝ) * Real.log 2 := by
  have hX1 : 1 ≤ Real.log ((Xd : ℕ) : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hf.X_exp
    rwa [Real.log_exp] at h
  have hXd : 1 ≤ Xd := by
    rcases Nat.eq_zero_or_pos Xd with h | h
    · subst h; norm_num at hX1
    · exact h
  have hg := hf.gRows
  rw [a2RowsSum_door_decomp_gk K hM hXd, calP_door_one_gk K M] at hg
  have hP1 : (0 : ℝ) < ((calP (Adoor M) (3072 * M) 1 : ℕ) : ℝ) := by
    have h : 0 < calP (Adoor M) (3072 * M) 1 := by rw [calP]; exact Nat.two_pow_pos _
    exact_mod_cast h
  have hd : (0 : ℝ) ≤ Ccc * (2 / (M : ℝ)) :=
    mul_nonneg hCcc (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have h := door_p1_of_rowsum hX1 hP1
    (Nat.cast_nonneg (calP (Adoor M) (s13GK K M) 2)) (a2Level1_nonneg hM) hd hg
  rwa [log_calP_door_one] at h

/-! ## §2 — THE ARITHMETIC -/

/-- **⟦THE ARITHMETIC OF THE KILL⟧** (`doorFuseFrame_p1_arith_kill`) — in the socket's own
variables (`LH = log H`, `LL = loglog X_d`): the `j`-floor `log 2 · doorRowFloor M ≤ LH`, the
x-scale `LH/2 ≤ LL`, the regime floor `10^{21} ≤ LH` and a `p²` floor `c + LL ≤ Adoor M · log 2`
with `0 < c` are jointly false.  `M ≥ 2` uses `c > 0`; `M ≤ 1` uses the floor. -/
theorem doorFuseFrame_p1_arith_kill {M : ℕ} {LH LL c : ℝ} (hc : 0 < c)
    (hfloor : (10 : ℝ) ^ 21 ≤ LH) (hll : LH / 2 ≤ LL)
    (hj : Real.log 2 * ((doorRowFloor M : ℕ) : ℝ) ≤ LH)
    (hp : c + LL ≤ ((Adoor M : ℕ) : ℝ) * Real.log 2) : False := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hdr : ((doorRowFloor M : ℕ) : ℝ) = (M : ℝ) * ((Adoor M : ℕ) : ℝ) := by
    rw [doorRowFloor]; push_cast; ring
  rw [hdr] at hj
  rcases Nat.lt_or_ge M 2 with hM | hM
  · -- `M ≤ 1`: `Adoor M = 2^{36}`, and the floor is the contradiction
    have hA : Adoor M = 2 ^ 36 * (0 + 1) := by rw [Adoor, Nat.log_of_lt hM]
    have hAR : ((Adoor M : ℕ) : ℝ) = 68719476736 := by rw [hA]; norm_num
    rw [hAR] at hp
    norm_num at hfloor
    linarith
  · -- `M ≥ 2`: `2·Adoor M·log 2 ≤ log H ≤ 2·loglog X_d`, against `c > 0`
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hAd0 : (0 : ℝ) ≤ ((Adoor M : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod : Real.log 2 * (2 * ((Adoor M : ℕ) : ℝ))
        ≤ Real.log 2 * ((M : ℝ) * ((Adoor M : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM2 hAd0) hlog2pos.le
    linarith

/-! ## §3 — ⟦THE KILL⟧ -/

/-- **⟦THE KILL⟧** (`doorFuseFrame_gRows_kill`) — under the regime floor
`loglogFloor50 ≤ R.Hlo`, at every socket base `SocketBase R M H L q j A s` with `1 ≤ M`,
`DoorFuseFrame M (A + s) j' Cs Ccc ε` is FALSE for every `j'`, `Cs`, `ε` and every `Ccc ≥ 0`.
Only the fields `X_exp` and `gRows` are read. -/
theorem doorFuseFrame_gRows_kill {R : ChowlaRegime} {M H L q j A s j' : ℕ} {Cs Ccc ε : ℝ}
    (hM : 1 ≤ M) (hCcc : 0 ≤ Ccc) (hfl : loglogFloor50 ≤ R.Hlo)
    (hb : SocketBase R M H L q j A s) (hf : DoorFuseFrame M (A + s) j' Cs Ccc ε) : False := by
  have hp := doorFuseFrame_gRows_p1 hM hCcc hf
  obtain ⟨-, -, -, -, hexp50⟩ := regime_log_floors R hfl hb.1
  exact doorFuseFrame_p1_arith_kill (Real.log_pos (by norm_num : (1 : ℝ) < 92160))
    (le_trans s14_exp50_ge hexp50) (s14_loglogX_ge_of_socket hfl hb)
    (s14_logH_ge_of_socket hb) hp

/-- `doorFuseFrame_gRows_kill`, at the lever (`DoorFuseFrame_gk`), for every `K`. -/
theorem doorFuseFrame_gk_gRows_kill {R : ChowlaRegime} {K M H L q j A s j' : ℕ} {Cs Ccc ε : ℝ}
    (hM : 1 ≤ M) (hCcc : 0 ≤ Ccc) (hfl : loglogFloor50 ≤ R.Hlo)
    (hb : SocketBase R M H L q j A s) (hf : DoorFuseFrame_gk K M (A + s) j' Cs Ccc ε) :
    False := by
  have hp := doorFuseFrame_gk_gRows_p1 hM hCcc hf
  obtain ⟨-, -, -, -, hexp50⟩ := regime_log_floors R hfl hb.1
  exact doorFuseFrame_p1_arith_kill (Real.log_pos (by norm_num : (1 : ℝ) < 92160))
    (le_trans s14_exp50_ge hexp50) (s14_loglogX_ge_of_socket hfl hb)
    (s14_logH_ge_of_socket hb) hp

/-- **⟦THE `hframe` ANTECEDENT, REFUTED⟧** (`doorFuseFrame_hframe_false`) — the family form:
at any `(R, M)` with `1 ≤ M`, `loglogFloor50 ≤ R.Hlo` and a socket base, the `hframe`
antecedent of `logChowla2_capstone_conditional` (and of `m4_socket_discharged_capwired_ws`) is
false, for every `Ct`, every `Cp ≥ 0` and every `epsf`. -/
theorem doorFuseFrame_hframe_false {R : ChowlaRegime} {M : ℕ} {Ct Cp : ℝ} {epsf : ℕ → ℝ}
    (hM : 1 ≤ M) (hCp : 0 ≤ Cp) (hfl : loglogFloor50 ≤ R.Hlo)
    (hne : ∃ H L q j A s : ℕ, SocketBase R M H L q j A s) :
    ¬ (∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
        DoorFuseFrame M (A + s) j Ct Cp (epsf (A + s))) := by
  intro hframe
  obtain ⟨H, L, q, j, A, s, hb⟩ := hne
  exact doorFuseFrame_gRows_kill hM hCp hfl hb (hframe H L q j A s hb)

/-- `doorFuseFrame_hframe_false`, at the lever: the `hframe` antecedent of
`logChowla2_capstone_conditional_gk`, for every `K`. -/
theorem doorFuseFrame_gk_hframe_false {R : ChowlaRegime} {K M : ℕ} {Ct Cp : ℝ}
    {epsf : ℕ → ℝ} (hM : 1 ≤ M) (hCp : 0 ≤ Cp) (hfl : loglogFloor50 ≤ R.Hlo)
    (hne : ∃ H L q j A s : ℕ, SocketBase R M H L q j A s) :
    ¬ (∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
        DoorFuseFrame_gk K M (A + s) j Ct Cp (epsf (A + s))) := by
  intro hframe
  obtain ⟨H, L, q, j, A, s, hb⟩ := hne
  exact doorFuseFrame_gk_gRows_kill hM hCp hfl hb (hframe H L q j A s hb)

end Salt.MR

#audit_axioms Salt.MR.door_p1_of_rowsum Salt.MR.doorFuseFrame_gRows_p1
  Salt.MR.doorFuseFrame_gk_gRows_p1 Salt.MR.doorFuseFrame_p1_arith_kill
  Salt.MR.doorFuseFrame_gRows_kill Salt.MR.doorFuseFrame_gk_gRows_kill
  Salt.MR.doorFuseFrame_hframe_false Salt.MR.doorFuseFrame_gk_hframe_false
