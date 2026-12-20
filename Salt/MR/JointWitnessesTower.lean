/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.VacuityWitnesses
import Salt.MR.RegisterInhabit
import Salt.MR.HDoorSupply
import Salt.MR.TierSSocket

/-!
# Joint points for three side-hypothesis theorems that no regime on hand carried (O114 row 540)

`cofkL_bulk_false_at_socket` needs `518 ≤ log log H₋`. Neither regime `JointWitnessesSide` uses
reaches that, because each fixes its floor: the frame regime's is `H₋ = 2^{2^75}`
(`frameRegime_Hlo`, `log log H₋ ≈ 52`), and `selRegime2`'s is `H₋ = ⌈exp(2^400)⌉`
(`selRegime2_spec`, `log log H₋ ≈ 277`). `cofkL_mu_floor_h` and `cofkL_mu_floor_h_b9` need
a `SocketBaseLH` point with `H₊ ≥ 10^26·h^4`.

All three are used here at one point: the regime `socketRegime towerFloor`, whose `H`-floor is
at least `towerFloor`, at the linear door `M = 2` with `H = L = H₊`, `q = 1`,
`j = doorRowFloorL 2`, `A = 2x`, `s = 0`. `towerFloor` is a natural number above four things,
each meeting one demand:
- `frameFloor = 2^{frameExp}` fits the door's row floor under `H₊` (`frame_rowL_le`);
- `10^26` meets `H₊ ≥ 10^26` (at `h = 1`) and `H ≥ 4·10^6`;
- `exp(exp 518)` gives `log log H₋ ≥ 518`;
- `exp(1000·gradeCR2 0)` gives the threshold side `hthr` at `Cb = 0`. This needs no numeric
  bound on `G = gradeCR2 0`: `log G ≤ G − 1`, and `ρ₂₉₃ ≥ 3/293`.

A use discharges the theorem's premises only. `Cq` and `Xsk` occur only in the conclusion of
`cofkL_bulk_false_at_socket` and are set to `0`.

`towerFloor` is `Classical.choose` of an `exists_nat_ge` bound. It is never a term with
`⌈Real.exp …⌉₊` inside it: six builds that put such a ceiling in a `ℕ` sum (four as a plain
definition, two as an irreducible one) ran out of memory in the kernel or the interpreter
wherever the sum was reduced.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

theorem towerFloor_exists : ∃ F : ℕ, frameFloor ≤ F ∧ 10 ^ 26 ≤ F ∧
    Real.exp (Real.exp 518) ≤ (F : ℝ) ∧ Real.exp (1000 * gradeCR2 0) ≤ (F : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (Real.exp 518) + Real.exp (1000 * gradeCR2 0))
  have h1 : (0 : ℝ) < Real.exp (Real.exp 518) := Real.exp_pos _
  have h2 : (0 : ℝ) < Real.exp (1000 * gradeCR2 0) := Real.exp_pos _
  have h3 : (0 : ℝ) ≤ ((frameFloor + 10 ^ 26 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcast : ((frameFloor + 10 ^ 26 + n : ℕ) : ℝ)
      = ((frameFloor + 10 ^ 26 : ℕ) : ℝ) + (n : ℝ) := Nat.cast_add _ _
  refine ⟨frameFloor + 10 ^ 26 + n, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [hcast]; linarith
  · rw [hcast]; linarith

/-- The floor of the third point (the module docstring). -/
noncomputable def towerFloor : ℕ := Classical.choose towerFloor_exists

theorem towerFloor_spec : frameFloor ≤ towerFloor ∧ 10 ^ 26 ≤ towerFloor ∧
    Real.exp (Real.exp 518) ≤ (towerFloor : ℝ) ∧
    Real.exp (1000 * gradeCR2 0) ≤ (towerFloor : ℝ) :=
  Classical.choose_spec towerFloor_exists

/-- The third point's regime: `socketRegime towerFloor` (`ε = 1/2`, `H₋ ≥ towerFloor`). -/
noncomputable def towerRegime : ChowlaRegime := socketRegime towerFloor

theorem towerRegime_spec : towerRegime.eps = 1 / 2 ∧ towerFloor ≤ towerRegime.Hlo :=
  ⟨(Classical.choose_spec (chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num)
      (by norm_num) towerFloor)).1,
    (Classical.choose_spec (chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num)
      (by norm_num) towerFloor)).2.1⟩

theorem towerFloor_le_Hhi : towerFloor ≤ towerRegime.Hhi :=
  le_trans towerRegime_spec.2 towerRegime.hHlohi

theorem towerRegime_door_le : 2 ^ doorRowFloorL 2 ≤ towerRegime.Hhi :=
  le_trans (Nat.pow_le_pow_right (by norm_num) frame_rowL_le)
    (towerFloor_spec.1.trans towerFloor_le_Hhi)

theorem towerRegime_ten26_le : (10 : ℝ) ^ 26 ≤ (towerRegime.Hhi : ℝ) := by
  have h : 10 ^ 26 ≤ towerRegime.Hhi := towerFloor_spec.2.1.trans towerFloor_le_Hhi
  exact_mod_cast h

theorem towerRegime_expexp_le_Hlo : Real.exp (Real.exp 518) ≤ (towerRegime.Hlo : ℝ) :=
  le_trans towerFloor_spec.2.2.1 (by exact_mod_cast towerRegime_spec.2)

theorem towerRegime_loglog518 : (518 : ℝ) ≤ Real.log (Real.log (towerRegime.Hlo : ℝ)) := by
  have hpos : (0 : ℝ) < Real.exp (Real.exp 518) := Real.exp_pos _
  have h1 : Real.exp 518 ≤ Real.log (towerRegime.Hlo : ℝ) := by
    have h := Real.log_le_log hpos towerRegime_expexp_le_Hlo
    rwa [Real.log_exp] at h
  have h2 := Real.log_le_log (Real.exp_pos 518) h1
  rwa [Real.log_exp] at h2

theorem towerRegime_log_Hhi_ge : 1000 * gradeCR2 0 ≤ Real.log (towerRegime.Hhi : ℝ) := by
  have hle : Real.exp (1000 * gradeCR2 0) ≤ (towerRegime.Hhi : ℝ) :=
    le_trans towerFloor_spec.2.2.2 (by exact_mod_cast towerFloor_le_Hhi)
  have hl := Real.log_le_log (Real.exp_pos _) hle
  rwa [Real.log_exp] at hl

/-- The threshold side of `cofkL_bulk_false_at_socket` at `Cb = 0`. -/
theorem towerRegime_hthr :
    Real.log (gradeCR2 0)
      < Real.log (24 * cSq) + rho293 * (Real.log (towerRegime.Hhi : ℝ) - 14) := by
  have hG : 1 < gradeCR2 0 := one_lt_gradeCR2 le_rfl
  have hlogG : Real.log (gradeCR2 0) ≤ gradeCR2 0 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hc : (0 : ℝ) < Real.log (24 * cSq) := by
    rw [cSq]; exact Real.log_pos (by norm_num)
  have hrho : (3 : ℝ) / 293 ≤ rho293 := rho293_ge
  have hH := towerRegime_log_Hhi_ge
  have hgap : 0 ≤ Real.log (towerRegime.Hhi : ℝ) - 14 := by linarith
  have hmul : (3 : ℝ) / 293 * (Real.log (towerRegime.Hhi : ℝ) - 14)
      ≤ rho293 * (Real.log (towerRegime.Hhi : ℝ) - 14) :=
    mul_le_mul_of_nonneg_right hrho hgap
  linarith

/-- The linear socket of the third point, at the door `M = 2`. -/
theorem towerRegime_socketL :
    SocketBaseL towerRegime 2 towerRegime.Hhi towerRegime.Hhi 1 (doorRowFloorL 2)
      (2 * towerRegime.x) 0 :=
  socketBaseL_inhabited_at_twice_x (by norm_num) towerRegime.hHlohi le_rfl le_rfl one_pos
    (by rw [Nat.cast_one]; exact one_le_arcDen_of_regime towerRegime.hHlohi)
    (Nat.le_log_of_pow_le (by norm_num) towerRegime_door_le) le_rfl (Nat.zero_le _)

theorem towerRegime_eps_ge : (1 : ℝ) / 500 ≤ (towerRegime.eps : ℝ) := by
  rw [towerRegime_spec.1]; norm_num

theorem towerRegime_eps_ge_h : (1 : ℝ) / (500 * ((1 : ℕ) : ℝ)) ≤ (towerRegime.eps : ℝ) := by
  rw [towerRegime_spec.1]; norm_num

theorem towerRegime_Hhi_ge_h : (10 : ℝ) ^ 26 * ((1 : ℕ) : ℝ) ^ 4 ≤ (towerRegime.Hhi : ℝ) := by
  rw [Nat.cast_one, one_pow, mul_one]; exact towerRegime_ten26_le

theorem towerRegime_H_ge : (4000000 : ℝ) ≤ (towerRegime.Hhi : ℝ) :=
  le_trans (by norm_num) towerRegime_ten26_le

/-- `cofkL_bulk_false_at_socket` USED at the third point: `Cb = 0`, `Cq = Xsk = 0`. -/
theorem cofkL_bulk_false_at_socket_at :
    type_of% (cofkL_bulk_false_at_socket (Cq := 0) (Xsk := 0) towerRegime_socketL
      towerRegime_eps_ge towerRegime_loglog518 le_rfl towerRegime_hthr) :=
  cofkL_bulk_false_at_socket (Cq := 0) (Xsk := 0) towerRegime_socketL
    towerRegime_eps_ge towerRegime_loglog518 le_rfl towerRegime_hthr

/-- `cofkL_mu_floor_h` USED at the third point, `h = 1`. -/
theorem cofkL_mu_floor_h_at :
    type_of% (cofkL_mu_floor_h (h := 1) one_pos (by norm_num)
      (socketBaseLH_of_socketBaseL one_pos towerRegime_socketL)
      towerRegime_eps_ge_h towerRegime_Hhi_ge_h towerRegime_H_ge) :=
  cofkL_mu_floor_h (h := 1) one_pos (by norm_num)
    (socketBaseLH_of_socketBaseL one_pos towerRegime_socketL)
    towerRegime_eps_ge_h towerRegime_Hhi_ge_h towerRegime_H_ge

/-- `cofkL_mu_floor_h_b9` USED at the third point, `h = 1`. -/
theorem cofkL_mu_floor_h_b9_at :
    type_of% (cofkL_mu_floor_h_b9 (h := 1) one_pos (by norm_num)
      (socketBaseLH_of_socketBaseL one_pos towerRegime_socketL)
      towerRegime_eps_ge_h towerRegime_Hhi_ge_h towerRegime_H_ge) :=
  cofkL_mu_floor_h_b9 (h := 1) one_pos (by norm_num)
    (socketBaseLH_of_socketBaseL one_pos towerRegime_socketL)
    towerRegime_eps_ge_h towerRegime_Hhi_ge_h towerRegime_H_ge

end Salt.MR

#audit_axioms Salt.MR.cofkL_bulk_false_at_socket_at Salt.MR.cofkL_mu_floor_h_at
  Salt.MR.cofkL_mu_floor_h_b9_at
