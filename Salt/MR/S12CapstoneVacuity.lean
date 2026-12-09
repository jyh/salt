/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorFuseFrameKill
import Salt.MR.S12Compose

/-!
# ⟦S12 CAPSTONE VACUITY⟧ — the `logChowla2_capstone*` antecedents cannot all hold

The six S12 capstones (`logChowla2_capstone_conditional`, `_perBlock`, `_final` and their
`_gk` twins, `S12Compose`) deliver `¬ logChowla2Fails` behind a list of antecedents at a regime
`R` that their own proofs build with `loglogFloor50 ≤ R.Hlo`.  Two of those antecedents are
jointly false at every such `R`, every `M ≥ 1` and every `Cp ≥ 0`:

* **A5**, the small-grade fit `m4SmallGradeFits (doorRowFloor M) Fan Ftr H` on `[R.Hlo, R.Hhi]`
  with `Fan H = 2·RSanDoorRho ρ H` and `Ftr H = 2·rStrWitness H`;
* **hframe**, `∀ H L q j A s, SocketBase R M H L q j A s → DoorFuseFrame M (A + s) j Ct Cp _`
  (or `DoorFuseFrame_gk K …`).

The route:

* §1 the fit read at one `H ≥ 1` with `Fan H ≤ 2` and `Ftr H ≥ 48` forces
  `j₀ < Nat.log 2 H` (`m4SmallGradeFits_lt_log`).  If `j₀ ≥ n = Nat.log 2 H`, the second summand
  alone gives `9/5·4^n·48 ≤ (H:ℝ)²·(54/5)·2`, and `H < 2^{n+1}` makes the right side
  `< 9/5·4^n·48`.
* §2 at `H = R.Hlo` under the floor, `ρ ≤ 1` gives `Fan ≤ 2` and `log H ≥ e^{50}` gives
  `arcDen 12 H ≥ 2`, so `Ftr ≥ 256`; hence `2^{doorRowFloor M} ≤ R.Hlo ≤ R.Hhi`.
* §3 that is `s14_socketBase_witness`'s one hypothesis, so a socket base exists, and the
  `DoorFuseFrame` kill (`doorFuseFrame_gRows_kill`) refutes `hframe` there.
* §4 the statement of `logChowla2_capstone_conditional` again, from `m4_second_road_L2` alone:
  the inner implication is discharged by §3, never by the `A4` terminal.

At the capstones, `ρ = doorRhoOfDelta (s12DeltaSock δ₀ K)` (`Kc` for `K` in the `_gk` twins),
and `doorRhoOfDelta_le_one` is the `ρ ≤ 1`.  Nothing here reads the other antecedents.
-/

noncomputable section

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## §1 — THE FIT FORCES THE `j`-FLOOR UNDER `log₂ H` -/

/-- **⟦THE FIT'S `j`-FLOOR⟧** (`m4SmallGradeFits_lt_log`) — at one `H ≥ 1`, with `Fan H ≤ 2` and
`48 ≤ Ftr H`, the small-grade fit forces `j₀ < Nat.log 2 H`.  Only the second summand
`9/5·(3/2)^n·(8/3)^{j₀}·Ftr H` of the fit is read. -/
theorem m4SmallGradeFits_lt_log {j₀ H : ℕ} {Fan Ftr : ℕ → ℝ} (hH : 1 ≤ H)
    (hFan : Fan H ≤ 2) (hFtr : 48 ≤ Ftr H) (hfit : m4SmallGradeFits j₀ Fan Ftr H) :
    j₀ < Nat.log 2 H := by
  by_contra hj
  rw [not_lt] at hj
  unfold m4SmallGradeFits m4Cmax at hfit
  set n := Nat.log 2 H with hn
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  have hHlt : (H : ℝ) < 2 * 2 ^ n := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) H
    have h' : (H : ℝ) < ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [pow_succ] at h'
    linarith
  have h22 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsq : (H : ℝ) ^ 2 < (2 * 2 ^ n) ^ 2 := pow_lt_pow_left₀ hHlt hH0 two_ne_zero
  have h34 : (3 / 2 : ℝ) ^ n * (8 / 3) ^ n = 4 ^ n := by
    rw [← mul_pow]; norm_num
  have hpow : (8 / 3 : ℝ) ^ n ≤ (8 / 3) ^ j₀ := pow_le_pow_right₀ (by norm_num) hj
  have hFtr0 : (0 : ℝ) ≤ Ftr H := by linarith
  have hA : (0 : ℝ) ≤ 9 / 2 * (3 / 2 : ℝ) ^ n * (4 / 3 : ℝ) ^ j₀ * (H : ℝ) * Ftr H :=
    mul_nonneg (by positivity) hFtr0
  have hB0 : (8 / 3 : ℝ) ^ n * 48 ≤ (8 / 3) ^ j₀ * Ftr H :=
    mul_le_mul hpow hFtr (by norm_num) (by positivity)
  have hB : (3 / 2 : ℝ) ^ n * ((8 / 3 : ℝ) ^ n * 48) ≤ (3 / 2 : ℝ) ^ n * ((8 / 3) ^ j₀ * Ftr H) :=
    mul_le_mul_of_nonneg_left hB0 (by positivity)
  have hR : (H : ℝ) ^ 2 * (54 / 5 * Fan H) ≤ (H : ℝ) ^ 2 * (54 / 5 * 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  linarith [hfit, hA, hB, hR, hsq, h22, h34]

/-- `m4SmallGradeFits_lt_log`, as a power: `2^{j₀} ≤ H`. -/
theorem m4SmallGradeFits_pow_le {j₀ H : ℕ} {Fan Ftr : ℕ → ℝ} (hH : 1 ≤ H)
    (hFan : Fan H ≤ 2) (hFtr : 48 ≤ Ftr H) (hfit : m4SmallGradeFits j₀ Fan Ftr H) :
    2 ^ j₀ ≤ H :=
  Nat.pow_le_of_le_log (by omega) (m4SmallGradeFits_lt_log hH hFan hFtr hfit).le

/-! ## §2 — THE CAPSTONES' `Fan` AND `Ftr` AT THE FLOOR -/

/-- The capstones' `Fan`: `2·RSanDoorRho ρ H ≤ 2` for `ρ ≤ 1`, wherever `1 ≤ arcDen 12 H`. -/
theorem two_mul_RSanDoorRho_le_two {ρ : ℝ} (hρ : ρ ≤ 1) {H : ℕ} (harc : (1 : ℝ) ≤ arcDen 12 H) :
    2 * RSanDoorRho ρ H ≤ 2 := by
  have hs : 1 ≤ strataResidual H := one_le_strataResidual harc
  have hs2 : (1 : ℝ) ≤ strataResidual H ^ 2 := one_le_pow₀ hs
  have h : RSanDoorRho ρ H ≤ 1 := by
    unfold RSanDoorRho
    exact div_le_one_of_le₀ (le_trans hρ hs2) (by linarith)
  linarith

/-- The capstones' `Ftr`: `48 ≤ 2·rStrWitness H` wherever `2 ≤ arcDen 12 H`. -/
theorem forty_eight_le_two_mul_rStrWitness {H : ℕ} (harc : (2 : ℝ) ≤ arcDen 12 H) :
    48 ≤ 2 * rStrWitness H := by
  have h7 : (2 : ℝ) ^ 7 ≤ arcDen 12 H ^ 7 := pow_le_pow_left₀ (by norm_num) harc 7
  have hm : arcDen 12 H ^ 7 ≤ rStrWitness H := le_max_right _ _
  norm_num at h7
  linarith

/-- Under the floor, `2 ≤ arcDen 12 H` on `[R.Hlo, ∞)`: `log H ≥ e^{50} ≥ 2`. -/
theorem two_le_arcDen_of_loglogFloor50 {R : ChowlaRegime} (hfl : loglogFloor50 ≤ R.Hlo)
    {H : ℕ} (hlo : R.Hlo ≤ H) : (2 : ℝ) ≤ arcDen 12 H := by
  obtain ⟨-, -, -, -, hexp⟩ := regime_log_floors R hfl hlo
  have h21 : (10 : ℝ) ^ 21 ≤ Real.exp 50 := s14_exp50_ge
  have hL : (2 : ℝ) ≤ Real.log (H : ℝ) := by
    have : (2 : ℝ) ≤ 10 ^ 21 := by norm_num
    linarith
  unfold arcDen
  calc (2 : ℝ) ≤ Real.log (H : ℝ) := hL
    _ = Real.log (H : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ Real.log (H : ℝ) ^ (12 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

/-- **⟦A5 FORCES THE WINDOW FLOOR⟧** (`capstone_fit_pow_le_Hlo`) — under the floor, the capstones'
small-grade fit read at `H = R.Hlo` gives `2^{doorRowFloor M} ≤ R.Hlo`, for every `ρ ≤ 1`. -/
theorem capstone_fit_pow_le_Hlo {R : ChowlaRegime} {M : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hfl : loglogFloor50 ≤ R.Hlo)
    (hfit : m4SmallGradeFits (doorRowFloor M) (fun H => 2 * RSanDoorRho ρ H)
      (fun H => 2 * rStrWitness H) R.Hlo) :
    2 ^ doorRowFloor M ≤ R.Hlo := by
  have h2 := two_le_arcDen_of_loglogFloor50 hfl (le_refl R.Hlo)
  have hH : 1 ≤ R.Hlo := le_trans (by norm_num) (regime_log_floors R hfl (le_refl R.Hlo)).2.1
  exact m4SmallGradeFits_pow_le hH (two_mul_RSanDoorRho_le_two hρ (by linarith))
    (forty_eight_le_two_mul_rStrWitness h2) hfit

/-! ## §3 — THE TWO ANTECEDENTS ARE JOINTLY FALSE -/

/-- **⟦THE `hframe` ANTECEDENT, REFUTED⟧** (`doorFuseFrame_hframe_false`) — at any `(R, M)` with
`1 ≤ M`, `loglogFloor50 ≤ R.Hlo` and a socket base, the `hframe` antecedent of the S12 capstones
(and of `m4_socket_discharged_capwired_ws`) is false, for every `Ct`, every `Cp ≥ 0` and every
`epsf`.  Its socket base is supplied by `s14_socketBase_witness` in
`logChowla2_capstone_antecedents_false`. -/
theorem doorFuseFrame_hframe_false {R : ChowlaRegime} {M : ℕ} {Ct Cp : ℝ} {epsf : ℕ → ℝ}
    (hM : 1 ≤ M) (hCp : 0 ≤ Cp) (hfl : loglogFloor50 ≤ R.Hlo)
    (hne : ∃ H L q j A s : ℕ, SocketBase R M H L q j A s) :
    ¬ (∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
        DoorFuseFrame M (A + s) j Ct Cp (epsf (A + s))) := by
  intro hframe
  obtain ⟨H, L, q, j, A, s, hb⟩ := hne
  exact doorFuseFrame_gRows_kill hM hCp hfl hb (hframe H L q j A s hb)

/-- `doorFuseFrame_hframe_false`, at the lever: the `hframe` antecedent of the `_gk` capstones,
for every `K`. -/
theorem doorFuseFrame_gk_hframe_false {R : ChowlaRegime} {K M : ℕ} {Ct Cp : ℝ}
    {epsf : ℕ → ℝ} (hM : 1 ≤ M) (hCp : 0 ≤ Cp) (hfl : loglogFloor50 ≤ R.Hlo)
    (hne : ∃ H L q j A s : ℕ, SocketBase R M H L q j A s) :
    ¬ (∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
        DoorFuseFrame_gk K M (A + s) j Ct Cp (epsf (A + s))) := by
  intro hframe
  obtain ⟨H, L, q, j, A, s, hb⟩ := hne
  exact doorFuseFrame_gk_gRows_kill hM hCp hfl hb (hframe H L q j A s hb)

/-- **⟦THE CAPSTONE ANTECEDENTS, REFUTED⟧** (`logChowla2_capstone_antecedents_false`) — under the
floor, at every `M ≥ 1`, `Cp ≥ 0` and `ρ ≤ 1`, the capstones' A5 (the fit on `[R.Hlo, R.Hhi]`)
and `hframe` are jointly false: A5 at `R.Hlo` gives `2^{doorRowFloor M} ≤ R.Hhi`, which is
`s14_socketBase_witness`'s hypothesis, and `hframe` fails at that base. -/
theorem logChowla2_capstone_antecedents_false {R : ChowlaRegime} {M : ℕ} {ρ Ct Cp : ℝ}
    {epsf : ℕ → ℝ} (hM : 1 ≤ M) (hCp : 0 ≤ Cp) (hρ : ρ ≤ 1) (hfl : loglogFloor50 ≤ R.Hlo)
    (hfit : ∀ H : ℕ, R.Hlo ≤ H → H ≤ R.Hhi →
      m4SmallGradeFits (doorRowFloor M) (fun H => 2 * RSanDoorRho ρ H)
        (fun H => 2 * rStrWitness H) H)
    (hframe : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
      DoorFuseFrame M (A + s) j Ct Cp (epsf (A + s))) : False := by
  have hw : 2 ^ doorRowFloor M ≤ R.Hhi :=
    le_trans (capstone_fit_pow_le_Hlo hρ hfl (hfit R.Hlo (le_refl _) R.hHlohi)) R.hHlohi
  exact doorFuseFrame_hframe_false hM hCp hfl ⟨_, _, _, _, _, _, s14_socketBase_witness hw⟩
    hframe

/-- `logChowla2_capstone_antecedents_false`, at the lever (`DoorFuseFrame_gk`), for every `K`. -/
theorem logChowla2_capstone_gk_antecedents_false {R : ChowlaRegime} {K M : ℕ} {ρ Ct Cp : ℝ}
    {epsf : ℕ → ℝ} (hM : 1 ≤ M) (hCp : 0 ≤ Cp) (hρ : ρ ≤ 1) (hfl : loglogFloor50 ≤ R.Hlo)
    (hfit : ∀ H : ℕ, R.Hlo ≤ H → H ≤ R.Hhi →
      m4SmallGradeFits (doorRowFloor M) (fun H => 2 * RSanDoorRho ρ H)
        (fun H => 2 * rStrWitness H) H)
    (hframe : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
      DoorFuseFrame_gk K M (A + s) j Ct Cp (epsf (A + s))) : False := by
  have hw : 2 ^ doorRowFloor M ≤ R.Hhi :=
    le_trans (capstone_fit_pow_le_Hlo hρ hfl (hfit R.Hlo (le_refl _) R.hHlohi)) R.hHlohi
  exact doorFuseFrame_gk_hframe_false hM hCp hfl ⟨_, _, _, _, _, _, s14_socketBase_witness hw⟩
    hframe

/-! ## §4 — THE CAPSTONE'S STATEMENT, FROM THE ROAD ALONE -/

/-- **⟦THE CAPSTONE, VACUOUSLY⟧** (`logChowla2_capstone_conditional_of_road`) — the statement of
`logChowla2_capstone_conditional`, from `m4_second_road_L2` alone.  The regime is the one
the capstone's own proof takes (`hroad` at `max U1floor (max arcFloor36 loglogFloor50)`), the
constants `Ct … Ks`, `C'`, `x₀` are arbitrary, and the conclusion `¬ logChowla2Fails` is reached
only through `logChowla2_capstone_antecedents_false`: A5 and `hframe` never hold together. -/
theorem logChowla2_capstone_conditional_of_road :
    type_of% @logChowla2_capstone_conditional := by
  intro Aexp _
  obtain ⟨Cg, ε, K, δ₀, hCg, hε, hK, hδ₀, hroad⟩ := m4_second_road_L2
  refine ⟨Cg, ε, K, δ₀, 1, 1, 1, 3, 1, 1, hCg, hε, hK, hδ₀, one_pos, one_pos, one_pos,
    le_refl _, one_pos, one_pos, ?_⟩
  intro Cp hCp M hM
  refine ⟨1, 0, one_pos, ?_⟩
  intro U1floor g
  obtain ⟨R, hReps, hU1, hRg, hRtow, -⟩ := hroad (max U1floor (max arcFloor36 loglogFloor50)) g
  refine ⟨R, hReps, le_trans (le_max_left _ _) hU1, hRg, hRtow, ?_⟩
  intro C₁ M₀ epsf Kf k _ _ _ _ hfit hframe _ _ _ _
  have hllfl : loglogFloor50 ≤ R.Hlo :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hU1
  exact (logChowla2_capstone_antecedents_false hM hCp (doorRhoOfDelta_le_one _) hllfl hfit
    hframe).elim

end Salt.MR

#audit_axioms Salt.MR.m4SmallGradeFits_lt_log Salt.MR.m4SmallGradeFits_pow_le
  Salt.MR.two_mul_RSanDoorRho_le_two Salt.MR.forty_eight_le_two_mul_rStrWitness
  Salt.MR.two_le_arcDen_of_loglogFloor50 Salt.MR.capstone_fit_pow_le_Hlo
  Salt.MR.doorFuseFrame_hframe_false Salt.MR.doorFuseFrame_gk_hframe_false
  Salt.MR.logChowla2_capstone_antecedents_false Salt.MR.logChowla2_capstone_gk_antecedents_false
  Salt.MR.logChowla2_capstone_conditional_of_road
