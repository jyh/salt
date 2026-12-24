/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorRowCarriedW.Band
import Salt.MR.DoorRowCarriedW.Floors
import Salt.MR.DoorRowCarriedW.Door
import Salt.MR.DoorRowCarriedLW
import Salt.MR.S13FramesB
import Salt.MR.S13CapGrid
import Salt.MR.S13CapFloor
import Salt.MR.S13CapEps
import Salt.MR.S16Budget
import Salt.MR.RamErrWS
import Salt.MR.S13CapGateLinear
import Salt.MR.FrameWitness
import Salt.MR.CapFreeAssembly
import Salt.MR.CofactorSupplier
import Salt.MR.Decomp

/-!
# `DoorCapBasePerBlock` and its three twins, inhabited at the w474 points (O114)

The per-block residue bundle `DoorCapBasePerBlock` (`M4CapWire`), its lever twin
`DoorCapBasePerBlock_gk`, and the linear-door twins `DoorCapBasePerBlock_L`,
`DoorCapBasePerBlock_L_gk` (`M4CapWireLinear`), each witnessed at the door `M ≥ 1` of the
`DoorRowCarried` witness, with the ram-block window `ramI (H₈₃ X θ₂₉₃) wP wQ` NONEMPTY
(`capw_ramI_nonempty`, from `wP ≤ wQ`, `w474_c22`): the per-block fields `∀ j ∈ ramI …` are
read at real blocks, not vacuously.

| bundle | `K` | `M` | route (producer, at the gate) |
|---|---|---|---|
| `DoorCapBasePerBlock` | — | `w474M = 2^(2^115)` | `s13_doorCapBase_perBlock`, `capw_gate` |
| `…_gk` | 0 | `w474M` | `s13_doorCapBase_perBlock_gk`, `capw_gate_gk` |
| `…_L_gk` | 0 | `w474LM = 2^115` | `s13_doorCapBase_perBlock_L_gk`, `capw_gate_L_gk` |
| `…_L` | — | `w474LM` | the `_L_gk` witness at `K = 0`, re-read (`capw_L_of_L_gk`) |

Common values: `X_d = N_d = w474Xd = 2^(2^(2^150))`, `q = 1`, `P = wP`, `Q = wQ`, `T_ann = X`,
`Cq = T₀ = Kq = 0`, `cs = Ks = 1`, `εr = wε`, `Mr = s13Mr X_d` (the per-block cap), `V = μ^{106}`,
`Lr = μ^{11/10}`, `KS = s13KS`, `E = s13E` (at the pins of `S13FramesB` §2/§8), and

* `Rbd = 2X_d` (`wcapRbd`), the trivial grade: every coefficient of the door's co-factor datum
  has norm `≤ 1`, so the co-factor polynomial is bounded by the window length (`capw_socket`);
  `CR = Rbd·μ^{ρ₂₉₃}` makes the Zeno line an equality;
* `EP2 = μ^{−1/500}/12` (`wcapEP2`), so `EP2_gate` is an equality at `εr = θ₂₉₃ − 1/500`, and each
  error row is one of `S13CapEps`'s abstract cores (`capeps_row_*`) at `u = 10^21`.

Against the `DoorRowCarried` witness, `V`, `Lr` and `cs` move (`μ³ → μ^{106}`, `μ → μ^{11/10}`,
`wcq → 1`), as `V_inv`, `logV_L` and the grid's `cs`-gate force; the gate-only constant `C` is the
tail band's own (`m4_tail_mass_at_band_bounded`, `log C ≤ 40`) and never reaches a bundle.

TOWER HAZARD (`Point.lean`): `w474M`, `w474Xd`, `w474LM` and `w474_pow` are irreducible here.
The scalar bundles (`DoorCapBase`, …) are not attempted: a paper price (not checked in Lean) puts
their `KS_binder` out of reach at this point.
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

attribute [local irreducible] w474M w474Xd w474_pow w474LM

/-! ## The values of the witness -/

/-- `Rbd` of the witness: the trivial grade `2·X_d` of the door's co-factor socket. -/
def wcapRbd : ℝ := ((2 * w474Xd : ℕ) : ℝ)

/-- `CR` of the witness: the value at which the Zeno line `Rbd ≤ CR·μ^{−ρ₂₉₃}` is an equality. -/
def wcapCR : ℝ := wcapRbd * (Real.log (w474Xd : ℝ)) ^ rho293

/-- `EP2` of the witness: `μ^{−1/500}/12`, at which `EP2_gate` is an equality at `εr = wε`. -/
def wcapEP2 : ℝ := (Real.log (w474Xd : ℝ)) ^ (-(1 / 500) : ℝ) / 12

/-! ## The scale of the point, in the gate's coordinates -/

private lemma capw_wX : wX = (w474Xd : ℝ) := rfl

private lemma capw_mu : (2000 : ℝ) ≤ Real.log (w474Xd : ℝ) := w474Band_mu

private lemma capw_Lam : (9 : ℝ) * 10 ^ 44 ≤ Real.log (Real.log (w474Xd : ℝ)) := w474_Λ_lo

private lemma capw_u : (10 : ℝ) ^ (21 : ℕ) / 2 ≤ Real.log (Real.log (w474Xd : ℝ)) := by
  have h := w474Band_Lam
  have h0 : (0 : ℝ) < (10 : ℝ) ^ (21 : ℕ) := by positivity
  linarith

private lemma capw_X4 : (4 : ℝ) ≤ (w474Xd : ℝ) := w474Door_wX_ge

private lemma capw_H2 : (2 : ℝ) ≤ H83 (w474Xd : ℝ) theta293 := w474_c25

private lemma capw_Nd1 : 1 ≤ w474Xd := le_trans (by norm_num) w474Door_Xd_ge

private lemma capw_T1 : (1 : ℝ) < wX := by
  have h : (4 : ℝ) ≤ wX := w474Door_wX_ge
  linarith

private lemma capw_Tll : (5 : ℝ) ≤ Real.log (Real.log wX) := by
  have h := w474_Λ_lo
  linarith

/-- `log X ≤ log(5X + 1)` and its `log log`, at the floors' height `5T_ann + 1`. -/
private lemma capw_l5 :
    (2000 : ℝ) ≤ Real.log (5 * wX + 1) ∧ (9 : ℝ) * 10 ^ 44 ≤ Real.log (Real.log (5 * wX + 1)) := by
  have hX : (4 : ℝ) ≤ wX := w474Door_wX_ge
  have hμ : (2000 : ℝ) ≤ Real.log wX := w474Band_mu
  have hΛ := w474_Λ_lo
  have h1 : Real.log wX ≤ Real.log (5 * wX + 1) := Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (Real.log wX) ≤ Real.log (Real.log (5 * wX + 1)) :=
    Real.log_le_log (by linarith) h1
  exact ⟨by linarith, by linarith⟩

/-- `Q ≤ X` (`Q ≤ Q₈₃ X = exp(μ/Λ) ≤ exp μ`); a copy of `Floors.lean`'s private
`w474Floors_Q_le`. -/
private lemma capw_Q_le_X : (wQ : ℝ) ≤ wX := by
  have hQ : (wQ : ℝ) ≤ Q83 wX := w474_c21
  have hX0 : (0 : ℝ) < wX := by linarith [capw_T1]
  have hμ : (2000 : ℝ) ≤ Real.log wX := w474Band_mu
  have hΛ := w474_Λ_lo
  have hle : Real.log wX / Real.log (Real.log wX) ≤ Real.log wX :=
    div_le_self (by linarith) (by linarith)
  have h83 : Q83 wX ≤ wX := by
    unfold Q83
    calc Real.exp (Real.log wX / Real.log (Real.log wX)) ≤ Real.exp (Real.log wX) :=
          Real.exp_le_exp.mpr hle
      _ = wX := Real.exp_log hX0
  exact hQ.trans h83

/-! ## The ram-block window: monotone in `Q`, and nonempty at the point -/

/-- `ramI H P Q ⊆ ramI H P Q'` at `0 < Q ≤ Q'`. -/
private lemma capw_ramI_mono {H : ℝ} (hH : 0 ≤ H) {P Q Q' : ℕ} (hQ : 0 < Q) (hQQ : Q ≤ Q') :
    ramI H P Q ⊆ ramI H P Q' := by
  unfold ramI
  refine Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor ?_)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hH
  · exact_mod_cast hQ
  · exact_mod_cast hQQ

/-- A block of the witness window is a block of the `S13CapGrid` window (`wQ = s13BandQ − 1`). -/
private lemma capw_mem {j : ℕ} (hj : j ∈ ramI (H83 (w474Xd : ℝ) theta293) wP wQ) :
    j ∈ ramI (H83 (w474Xd : ℝ) theta293) (s13BandP w474Xd) (s13BandQ w474Xd) := by
  have hH : (0 : ℝ) ≤ H83 (w474Xd : ℝ) theta293 := by linarith [capw_H2]
  exact capw_ramI_mono hH w474_c23 (show wQ ≤ s13BandQ w474Xd from Nat.sub_le _ 1) hj

/-- **The window is NONEMPTY** at the point: `⌊H log wP⌋ ≤ ⌊H log wQ⌋` from `wP ≤ wQ`
(`w474_c22`). This is what makes the per-block fields non-vacuous. -/
theorem capw_ramI_nonempty : (ramI (H83 (w474Xd : ℝ) theta293) wP wQ).Nonempty := by
  have hH : (0 : ℝ) ≤ H83 (w474Xd : ℝ) theta293 := by linarith [capw_H2]
  have hP0 : (0 : ℝ) < (wP : ℝ) := by
    have h := w474_c15
    exact_mod_cast (show 0 < wP by omega)
  unfold ramI
  refine Finset.nonempty_Icc.mpr (Nat.floor_le_floor ?_)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hP0 ?_) hH
  exact_mod_cast w474_c22

/-! ## The door-free gate fields, at the point -/

private lemma capw_logX_eight : (8 : ℝ) ≤ Real.log (w474Xd : ℝ) := by
  linarith [capw_mu]

private lemma capw_q_logX : ((1 : ℕ) : ℝ) ≤ (Real.log (w474Xd : ℝ)) ^ 12 := by
  rw [Nat.cast_one]
  exact one_le_pow₀ (by linarith [capw_mu])

private lemma capw_T0 : (0 : ℝ) ≤ wX := by linarith [capw_T1]

private lemma capw_floor1 :
    8 * Real.log (40000 * vkStripConst 1) ≤ Real.log (Real.log (5 * wX + 1)) := by
  have hvk : (40000 : ℝ) * vkStripConst 1 = 200000000 := by rw [vkStripConst]; norm_num
  have hnum : Real.log 200000000 ≤ 20 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 200000000)
      (le_trans (by norm_num : (200000000 : ℝ) ≤ 300000000) capfloor_twoE8_le_exp20)
    rwa [Real.log_exp] at h
  have h5 := capw_l5.2
  rw [hvk]
  linarith

private lemma capw_floor2 :
    8 + Real.log (20000 * (vkStripConst 1 + 8104)) / 100 ≤ Real.log (Real.log (5 * wX + 1)) := by
  have hvk : (20000 : ℝ) * (vkStripConst 1 + 8104) = 262080000 := by
    rw [vkStripConst]; norm_num
  have hnum : Real.log 262080000 ≤ 20 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 262080000)
      (le_trans (by norm_num : (262080000 : ℝ) ≤ 300000000) capfloor_twoE8_le_exp20)
    rwa [Real.log_exp] at h
  have h5 := capw_l5.2
  rw [hvk]
  linarith

private lemma capw_floor3 :
    (0 : ℝ) * Real.log (((1 : ℕ) : ℝ) * (Real.exp (Real.exp 100) + 3))
      ≤ (Real.log (5 * wX + 1)) ^ ((3 : ℝ) / 4)
        * (Real.log (Real.log (5 * wX + 1))) ^ (4 : ℕ) := by
  obtain ⟨h1, h2⟩ := capw_l5
  rw [zero_mul]
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (by linarith) 4)

private lemma capw_floor4 :
    ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 16)
      ≤ 1 * ((Real.log (5 * wX + 1)) ^ ((3 : ℝ) / 4)
        * (Real.log (Real.log (5 * wX + 1))) ^ (4 : ℕ)) := by
  obtain ⟨h1, h2⟩ := capw_l5
  rw [Nat.cast_one, Real.one_rpow, one_mul]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num))
    (one_le_pow₀ (by linarith))

private lemma capw_logqT_L : Real.log (((1 : ℕ) : ℝ) * wX) ≤ s13Lr w474Xd := by
  have hμ := capw_mu
  rw [Nat.cast_one, one_mul, capw_wX, s13Lr]
  have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Real.log (w474Xd : ℝ))
    (by norm_num : (1 : ℝ) ≤ (11 : ℝ) / 10)
  rwa [Real.rpow_one] at h

/-! ### The grid fields (`S13CapGrid`, read through the window's monotonicity) -/

private lemma capw_Hj : ∀ j ∈ ramI (H83 (w474Xd : ℝ) theta293) wP wQ,
    H83 (w474Xd : ℝ) theta293 ≤ (j : ℝ) :=
  fun j hj => s13CapGrid_Hj capw_mu w474Band_Lam j (capw_mem hj)

private lemma capw_B3 : ∀ j ∈ ramI (H83 (w474Xd : ℝ) theta293) wP wQ,
    3 ≤ ramQbase (H83 (w474Xd : ℝ) theta293) wP j :=
  fun j hj => s13CapGrid_B3 capw_mu w474Band_Lam j (capw_mem hj)

private lemma capw_BT : ∀ j ∈ ramI (H83 (w474Xd : ℝ) theta293) wP wQ,
    (ramQbase (H83 (w474Xd : ℝ) theta293) wP j : ℝ) ≤ ((1 : ℕ) : ℝ) * wX := by
  intro j hj
  have hH : (0 : ℝ) < H83 (w474Xd : ℝ) theta293 := by linarith [capw_H2]
  have hQ1 : 1 ≤ wQ := by
    have h := w474_c23
    omega
  have h1 : ramQbase (H83 (w474Xd : ℝ) theta293) wP j ≤ wQ :=
    ramQbase_le_top hH hQ1 w474_c22 hj
  have h2 : ((ramQbase (H83 (w474Xd : ℝ) theta293) wP j : ℕ) : ℝ) ≤ (wQ : ℝ) := by
    exact_mod_cast h1
  rw [Nat.cast_one, one_mul]
  exact h2.trans capw_Q_le_X

private lemma capw_kappa30 : ∀ j ∈ ramI (H83 (w474Xd : ℝ) theta293) wP wQ,
    30 ≤ Real.log (((1 : ℕ) : ℝ) * wX)
      / Real.log (ramQbase (H83 (w474Xd : ℝ) theta293) wP j) := by
  intro j hj
  have hb3 : (3 : ℝ) ≤ ((ramQbase (H83 (w474Xd : ℝ) theta293) wP j : ℕ) : ℝ) := by
    exact_mod_cast capw_B3 j hj
  have hlb : Real.log ((ramQbase (H83 (w474Xd : ℝ) theta293) wP j : ℕ) : ℝ)
      ≤ Real.log (w474Xd : ℝ) / Real.log (Real.log (w474Xd : ℝ)) :=
    s13CapGrid_logBase_le capw_mu w474Band_Lam (capw_mem hj)
  have hl0 : 0 < Real.log ((ramQbase (H83 (w474Xd : ℝ) theta293) wP j : ℕ) : ℝ) :=
    Real.log_pos (by linarith)
  have hμ := capw_mu
  have hΛ := capw_Lam
  have h30 : Real.log (w474Xd : ℝ) / Real.log (Real.log (w474Xd : ℝ))
      ≤ Real.log (w474Xd : ℝ) / 30 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  rw [Nat.cast_one, one_mul, capw_wX, le_div_iff₀ hl0]
  linarith

private lemma capw_BT10 : ∀ j ∈ ramI (H83 (w474Xd : ℝ) theta293) wP wQ,
    (ramQbase (H83 (w474Xd : ℝ) theta293) wP j : ℝ) ≤ wX ^ 10 := by
  intro j hj
  have h := capw_BT j hj
  rw [Nat.cast_one, one_mul] at h
  have hX1 : (1 : ℝ) ≤ wX := by linarith [capw_T1]
  exact h.trans (le_self_pow₀ hX1 (by norm_num))

private lemma capw_WL : ∀ j ∈ ramI (H83 (w474Xd : ℝ) theta293) wP wQ,
    Real.log (ramQbase (H83 (w474Xd : ℝ) theta293) wP j) ≤ s13Lr w474Xd :=
  fun j hj => s13CapGrid_WL capw_mu w474Band_Lam j (capw_mem hj)

private lemma capw_gate_cs : ∀ j ∈ ramI (H83 (w474Xd : ℝ) theta293) wP wQ,
    420 * s13Lr w474Xd * (s13Lr w474Xd) ^ ((3 : ℝ) / 4) * (Real.log (s13Lr w474Xd)) ^ 5
      ≤ 1 * (Real.log (ramQbase (H83 (w474Xd : ℝ) theta293) wP j)) ^ 2 :=
  fun j hj => s13CapGrid_gate le_rfl capw_mu w474Band_Lam j (capw_mem hj)

/-! ### The co-factor grade -/

private lemma capw_Rbd_nonneg : 0 ≤ wcapRbd := Nat.cast_nonneg _

private lemma capw_Rbd_grade : wcapRbd ≤ wcapCR * (Real.log (w474Xd : ℝ)) ^ (-rho293) := by
  have hμ0 : (0 : ℝ) < Real.log (w474Xd : ℝ) := by linarith [capw_mu]
  rw [wcapCR, mul_assoc, ← Real.rpow_add hμ0, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma capw_Cq_gate :
    1728 * (0 : ℝ) * wcapCR ^ 2 ≤ (Real.log (w474Xd : ℝ)) ^ (2 * theta293) := by
  rw [mul_zero, zero_mul]
  exact Real.rpow_nonneg (by linarith [capw_mu]) _

/-- A copy of `VacuityWitnesses.norm_ramR_le_trivial` (that file is not imported here): the
co-factor polynomial is bounded by the `ℓ¹` mass of its datum on `[1, N]`. -/
private lemma capw_norm_ramR_le (H : ℝ) (N X P Q j : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    ‖ramR H N X P Q j b t‖ ≤ ∑ m ∈ Finset.Icc 1 N, ‖b m‖ := by
  unfold ramR ramRrange
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun m hm => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun m _ _ => norm_nonneg _)))
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hre : ((1 : ℂ) + (t : ℂ) * Complex.I).re = 1 := by simp
  rw [norm_mul, norm_div, Complex.norm_natCast_cpow_of_pos hm1, hre, Real.rpow_one]
  calc ‖b m‖ / (m : ℝ) * ‖((blockOmega P Q m : ℂ) + 1)⁻¹‖ ≤ ‖b m‖ * 1 :=
        mul_le_mul (div_le_self (norm_nonneg _) hmR) (norm_blockOmega_inv_le_one P Q m)
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖b m‖ := mul_one _

/-- **The trivial socket** for the door's un-phased co-factor datum, at every door: each
coefficient has norm `≤ 1`, so `Rbar = N` serves every block, height and centre. -/
private lemma capw_socket {q : ℕ} (χ : DirichletCharacter ℂ q) (Pseq Qseq : ℕ → ℕ) (H : ℝ)
    (N Xd P Q : ℕ) (Tann Rrad t₁ : ℝ) :
    CofactorSocket H N Xd P Q Tann Rrad t₁ ((N : ℕ) : ℝ) (doorCofactor0 χ Pseq Qseq 2 1) := by
  intro j _ t _ _
  refine (capw_norm_ramR_le H N Xd P Q j _ t).trans ?_
  have hb : ∀ m, ‖doorCofactor0 χ Pseq Qseq 2 1 m‖ ≤ 1 := by
    intro m
    unfold doorCofactor0
    split_ifs
    · rw [one_mul]; exact norm_liouChi_le_one χ m
    · rw [zero_mul, norm_zero]; exact zero_le_one
  calc ∑ m ∈ Finset.Icc 1 N, ‖doorCofactor0 χ Pseq Qseq 2 1 m‖
      ≤ ∑ _m ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum (fun m _ => hb m)
    _ = ((N : ℕ) : ℝ) := by simp

/-! ### The error rows (`S13CapEps`'s cores at `u = 10^21`) -/

private lemma capw_EP2_gate :
    12 * wcapEP2 ≤ (Real.log (w474Xd : ℝ)) ^ (-theta293 + wε) := by
  have he : -theta293 + wε = (-(1 / 500) : ℝ) := by unfold wε; ring
  rw [he, wcapEP2]
  linarith

private lemma capw_q_arcDen : ((1 : ℕ) : ℝ) ≤ arcDen 12 w474Xd := by
  rw [Nat.cast_one, arcDen]
  exact Real.one_le_rpow (by linarith [capw_mu]) (by norm_num)

private lemma capw_phi_row :
    4160 * ((Nat.totient 1 : ℕ) : ℝ) * (Real.log (w474Xd : ℝ)) ^ (-theta293) ≤ wcapEP2 := by
  have hφ : ((Nat.totient 1 : ℕ) : ℝ) ≤ ((10 : ℝ) ^ (21 : ℕ)) ^ (12 : ℕ) := by
    rw [Nat.totient_one, Nat.cast_one]
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h := capeps_row_phi le_rfl capw_mu capw_u (Nat.cast_nonneg _) hφ
  rw [wcapEP2]
  linarith

/-- The shared co-factor prefactor `W = 4(2φ(1)T_ann + 7φ(1)·2X_d/1) = 64X_d ≤ 64u¹²X_d`. -/
private lemma capw_W :
    0 ≤ 4 * (2 * ((Nat.totient 1 : ℕ) : ℝ) * wX
        + 7 * ((Nat.totient 1 : ℕ) : ℝ) * (((2 * w474Xd : ℕ)) : ℝ) / ((1 : ℕ) : ℝ))
    ∧ 4 * (2 * ((Nat.totient 1 : ℕ) : ℝ) * wX
        + 7 * ((Nat.totient 1 : ℕ) : ℝ) * (((2 * w474Xd : ℕ)) : ℝ) / ((1 : ℕ) : ℝ))
      ≤ 64 * ((10 : ℝ) ^ (21 : ℕ)) ^ (12 : ℕ) * (w474Xd : ℝ) := by
  have hval : 4 * (2 * ((Nat.totient 1 : ℕ) : ℝ) * wX
        + 7 * ((Nat.totient 1 : ℕ) : ℝ) * (((2 * w474Xd : ℕ)) : ℝ) / ((1 : ℕ) : ℝ))
      = 64 * (w474Xd : ℝ) := by
    rw [Nat.totient_one, capw_wX]
    push_cast
    ring
  have hX0 : (0 : ℝ) ≤ (w474Xd : ℝ) := Nat.cast_nonneg _
  have hu : (1 : ℝ) ≤ ((10 : ℝ) ^ (21 : ℕ)) ^ (12 : ℕ) := one_le_pow₀ (one_le_pow₀ (by norm_num))
  rw [hval]
  refine ⟨by positivity, ?_⟩
  have h := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ 64 * (w474Xd : ℝ))
  linarith

private lemma capw_p2_row :
    4 * (2 * ((Nat.totient 1 : ℕ) : ℝ) * wX
        + 7 * ((Nat.totient 1 : ℕ) : ℝ) * (((2 * w474Xd : ℕ)) : ℝ) / ((1 : ℕ) : ℝ))
      * (16 * Real.logb 2 (2 * (w474Xd : ℝ)) / ((w474Xd : ℝ) * (wP : ℝ)) + endMass w474Xd)
    ≤ wcapEP2 := by
  obtain ⟨hW0, hW⟩ := capw_W
  have hX4 := capw_X4
  have hX0 : (0 : ℝ) < (w474Xd : ℝ) := by linarith
  have hμ := capw_mu
  have hβ0 : (0 : ℝ) ≤ Real.logb 2 (2 * (w474Xd : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hβ : Real.logb 2 (2 * (w474Xd : ℝ)) ≤ 2 * Real.log (w474Xd : ℝ) := by
    have hl2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hl2hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hlog : Real.log (2 * (w474Xd : ℝ)) = Real.log 2 + Real.log (w474Xd : ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hX0)
    rw [Real.logb, hlog, div_le_iff₀ (by linarith)]
    nlinarith
  have hPr : Real.exp ((Real.log (w474Xd : ℝ)) ^ (1 - theta293)) ≤ (wP : ℝ) := by
    have h := w474_c20
    rw [P83] at h
    exact h
  have h := capeps_row_p2 le_rfl capw_mu capw_u hX0 rfl hW0 hW hβ0 hβ hPr
  rw [endMass, wcapEP2]
  linarith

private lemma capw_tail_row {C : ℝ} (hC0 : 0 < C) (hC : Real.log C ≤ 40) :
    4 * (2 * ((Nat.totient 1 : ℕ) : ℝ) * wX
        + 7 * ((Nat.totient 1 : ℕ) : ℝ) * (((2 * w474Xd : ℕ)) : ℝ) / ((1 : ℕ) : ℝ))
      * s13MtailBand C w474Xd wP wQ ≤ wcapEP2 := by
  obtain ⟨hW0, hW⟩ := capw_W
  have hX0 : (0 : ℝ) < (w474Xd : ℝ) := by linarith [capw_X4]
  have hr : Real.log (wP : ℝ) / Real.log (wQ : ℝ)
      ≤ 2 * (Real.log (Real.log (w474Xd : ℝ)) * (Real.log (w474Xd : ℝ)) ^ (-theta293)) :=
    w474_c66
  have h := capeps_row_tail le_rfl capw_mu capw_u hX0 rfl hW0 hW hC0 hC hr
  rw [s13MtailBand, wcapEP2]
  linarith

/-! ## The door fields, generic in the door's block top -/

private lemma capw_QTann {Q2 : ℕ} (h : Q2 ≤ w474Xd) : ((Q2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) * wX := by
  rw [Nat.cast_one, one_mul, capw_wX]
  exact_mod_cast h

private lemma capw_kappa30Q {Q2 : ℕ} (h1 : (1 : ℝ) < (Q2 : ℝ))
    (hreg : Real.log (Q2 : ℝ) ≤ Real.sqrt (Real.log (w474Xd : ℝ))) :
    30 ≤ Real.log (((1 : ℕ) : ℝ) * wX) / Real.log (Q2 : ℝ) := by
  have hl0 : 0 < Real.log (Q2 : ℝ) := Real.log_pos h1
  have hs : (100 : ℝ) ≤ Real.sqrt (Real.log (w474Xd : ℝ)) := w474_c28
  have hμ0 : (0 : ℝ) ≤ Real.log (w474Xd : ℝ) := by linarith [capw_mu]
  have hsq : Real.sqrt (Real.log (w474Xd : ℝ)) * Real.sqrt (Real.log (w474Xd : ℝ))
      = Real.log (w474Xd : ℝ) := Real.mul_self_sqrt hμ0
  have h30 : 30 * Real.sqrt (Real.log (w474Xd : ℝ))
      ≤ Real.sqrt (Real.log (w474Xd : ℝ)) * Real.sqrt (Real.log (w474Xd : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [Nat.cast_one, one_mul, capw_wX, le_div_iff₀ hl0]
  linarith

/-- The graded budget, per block: `thinBundleGChi = 2·thinBundleG`, the exponent
`19/24 ≤ 5/6`, the `DoorRowCarried` conjunct `thinBundleG·X^{5/6} ≤ ramRbot` (`w474_c35` and
its linear twin), and `2·ramRbot j ≤ ⌈2X_d e^{−j/H}⌉₊ = s13Mr X_d j`. -/
private lemma capw_budget {VJ H' : ℝ} {P2 Q2 : ℕ}
    (h35 : ∀ v ∈ ramI (H83 wX theta293) wP wQ, thinBundleG wX VJ H' P2 Q2
      * wX ^ (1 - 2 * (1 / 12 : ℝ)) ≤ ramRbot (H83 wX theta293) w474Xd v) :
    ∀ j ∈ ramI (H83 (w474Xd : ℝ) theta293) wP wQ,
      thinBundleGChi (((1 : ℕ) : ℝ) * wX) VJ H' P2 Q2
        * (w474Xd : ℝ) ^ (1 - 2 * s13Eta + s13EpsD 1 w474Xd) ≤ ((s13Mr w474Xd j : ℕ) : ℝ) := by
  intro j hj
  have h := h35 j hj
  have hX1 : (1 : ℝ) ≤ wX := by linarith [capw_T1]
  have hG0 := thinBundleG_nonneg wX VJ H' P2 Q2
  have hchi : thinBundleGChi (((1 : ℕ) : ℝ) * wX) VJ H' P2 Q2
      = 2 * thinBundleG wX VJ H' P2 Q2 := by
    rw [Nat.cast_one, one_mul, thinBundleGChi, thinBundleG]; ring
  have hexp : (1 : ℝ) - 2 * s13Eta + s13EpsD 1 w474Xd = 19 / 24 := by
    rw [s13Eta, s13EpsD, Nat.cast_one, Real.log_one]; ring
  have hpow : wX ^ ((19 : ℝ) / 24) ≤ wX ^ (1 - 2 * (1 / 12 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hceil : 2 * ramRbot (H83 wX theta293) w474Xd j ≤ ((s13Mr w474Xd j : ℕ) : ℝ) := by
    have e : 2 * ramRbot (H83 wX theta293) w474Xd j
        = 2 * wX * Real.exp (-(j : ℝ) / H83 wX theta293) := by
      rw [ramRbot, capw_wX]; ring
    rw [e, s13Mr]
    exact Nat.le_ceil _
  rw [hchi, hexp, ← capw_wX]
  have hstep : thinBundleG wX VJ H' P2 Q2 * wX ^ ((19 : ℝ) / 24)
      ≤ thinBundleG wX VJ H' P2 Q2 * wX ^ (1 - 2 * (1 / 12 : ℝ)) :=
    mul_le_mul_of_nonneg_left hpow hG0
  linarith

/-! ## The three gates -/

/-- The base door's gate `S13CapGatePerBlock` at the point (`C` the tail band's constant). -/
private lemma capw_gate {C : ℝ} (hC0 : 0 < C) (hC : Real.log C ≤ 40) :
    S13CapGatePerBlock 0 1 0 0 1 C w474M w474Xd 1 wP wQ w474Xd wX (seamRad wX) wcapRbd wcapCR
      wcapEP2 wε where
  logX_eight := capw_logX_eight
  H83_two := capw_H2
  QTann := capw_QTann w474_c14
  kappa30Q := capw_kappa30Q (capfloor_one_lt_QK2 w474Door_M_pos) w474_c27
  q_logX := capw_q_logX
  T0_Tann := capw_T0
  floor1 := capw_floor1
  floor2 := capw_floor2
  floor3 := capw_floor3
  floor4 := capw_floor4
  logqT_L := capw_logqT_L
  P_low := w474_c20
  Q2_reg := w474_c27
  Q_pos := w474_c23
  Q_high := w474_c21
  P_le_Q := w474_c22
  budget := capw_budget (VJ := wVJ) w474_c35
  Hj := capw_Hj
  B3 := capw_B3
  BT := capw_BT
  kappa30 := capw_kappa30
  BT10 := capw_BT10
  WL := capw_WL
  gate := capw_gate_cs
  Rbd_nonneg := capw_Rbd_nonneg
  Rbd_grade := capw_Rbd_grade
  Cq_gate := capw_Cq_gate
  Rbd_socket := fun t₁ χ => capw_socket χ _ _ _ (2 * w474Xd) w474Xd wP wQ wX (seamRad wX) t₁
  epsr_nonneg := w474_c60
  abs8640 := w474_c62
  EP2_gate := capw_EP2_gate
  q_arcDen := capw_q_arcDen
  phi_row := capw_phi_row
  p2_row := capw_p2_row
  tail_row := capw_tail_row hC0 hC
  Q_hundred := w474_c63
  band_product := w474_c64

private lemma capw_VJ_gk : s13VJ_gk 0 w474M = wVJ := by
  unfold s13VJ_gk wVJ; rw [s13GK_zero]

/-- The lever's gate `S13CapGatePerBlock_gk` at `K = 0` and the point. -/
private lemma capw_gate_gk {C : ℝ} (hC0 : 0 < C) (hC : Real.log C ≤ 40) :
    S13CapGatePerBlock_gk 0 0 1 0 0 1 C w474M w474Xd 1 wP wQ w474Xd wX (seamRad wX) wcapRbd
      wcapCR wcapEP2 wε where
  logX_eight := capw_logX_eight
  H83_two := capw_H2
  QTann := by rw [s13GK_zero]; exact capw_QTann w474_c14
  kappa30Q := by
    rw [s13GK_zero]; exact capw_kappa30Q (capfloor_one_lt_QK2 w474Door_M_pos) w474_c27
  q_logX := capw_q_logX
  T0_Tann := capw_T0
  floor1 := capw_floor1
  floor2 := capw_floor2
  floor3 := capw_floor3
  floor4 := capw_floor4
  logqT_L := capw_logqT_L
  P_low := w474_c20
  Q2_reg := by rw [s13GK_zero]; exact w474_c27
  Q_pos := w474_c23
  Q_high := w474_c21
  P_le_Q := w474_c22
  budget := by rw [capw_VJ_gk, s13GK_zero]; exact capw_budget w474_c35
  Hj := capw_Hj
  B3 := capw_B3
  BT := capw_BT
  kappa30 := capw_kappa30
  BT10 := capw_BT10
  WL := capw_WL
  gate := capw_gate_cs
  Rbd_nonneg := capw_Rbd_nonneg
  Rbd_grade := capw_Rbd_grade
  Cq_gate := capw_Cq_gate
  Rbd_socket := fun t₁ χ => capw_socket χ _ _ _ (2 * w474Xd) w474Xd wP wQ wX (seamRad wX) t₁
  epsr_nonneg := w474_c60
  abs8640 := w474_c62
  EP2_gate := capw_EP2_gate
  q_arcDen := capw_q_arcDen
  phi_row := capw_phi_row
  p2_row := capw_p2_row
  tail_row := capw_tail_row hC0 hC
  Q_hundred := w474_c63
  band_product := w474_c64

private lemma capw_VJ_L : s13VJ_L_gk 0 w474LM = wLVJ := by
  unfold s13VJ_L_gk wLVJ; rw [s13GK_zero]

/-- The linear door's gate `S13CapGatePerBlock_L_gk` at `K = 0` and the point. -/
private lemma capw_gate_L_gk {C : ℝ} (hC0 : 0 < C) (hC : Real.log C ≤ 40) :
    S13CapGatePerBlock_L_gk 0 0 1 0 0 1 C w474LM w474Xd 1 wP wQ w474Xd wX (seamRad wX) wcapRbd
      wcapCR wcapEP2 wε where
  logX_eight := capw_logX_eight
  H83_two := capw_H2
  QTann := by rw [s13GK_zero]; exact capw_QTann w474L_c14
  kappa30Q := by
    rw [s13GK_zero]; exact capw_kappa30Q (capfloor_one_lt_QK2_L w474L_M_pos) w474L_c27
  q_logX := capw_q_logX
  T0_Tann := capw_T0
  floor1 := capw_floor1
  floor2 := capw_floor2
  floor3 := capw_floor3
  floor4 := capw_floor4
  logqT_L := capw_logqT_L
  P_low := w474_c20
  Q2_reg := by rw [s13GK_zero]; exact w474L_c27
  Q_pos := w474_c23
  Q_high := w474_c21
  P_le_Q := w474_c22
  budget := by rw [capw_VJ_L, s13GK_zero]; exact capw_budget w474L_c35
  Hj := capw_Hj
  B3 := capw_B3
  BT := capw_BT
  kappa30 := capw_kappa30
  BT10 := capw_BT10
  WL := capw_WL
  gate := capw_gate_cs
  Rbd_nonneg := capw_Rbd_nonneg
  Rbd_grade := capw_Rbd_grade
  Cq_gate := capw_Cq_gate
  Rbd_socket := fun t₁ χ => capw_socket χ _ _ _ (2 * w474Xd) w474Xd wP wQ wX (seamRad wX) t₁
  epsr_nonneg := w474_c60
  abs8640 := w474_c62
  EP2_gate := capw_EP2_gate
  q_arcDen := capw_q_arcDen
  phi_row := capw_phi_row
  p2_row := capw_p2_row
  tail_row := capw_tail_row hC0 hC
  Q_hundred := w474_c63
  band_product := w474_c64

/-! ## The `_L` bundle from the `_L_gk` bundle at `K = 0` -/

/-- At `K = 0` the lever is the landed base (`s13GK_zero`), so `DoorCapBasePerBlock_L_gk 0` at the
datum `doorCoeffU_L_gk 0 M` is `DoorCapBasePerBlock_L` at `doorCoeffU_L M`, field by field. -/
private lemma capw_L_of_L_gk {Cq cs T₀ Kq Ks : ℝ} {M Nd q Xd P Q : ℕ} {Mr : ℕ → ℕ} {Jb : ℕ}
    {cf : ℕ → ℂ} {Tann VJ V Lr η εd εr Rbd CR KS E EP2 : ℝ}
    (h : DoorCapBasePerBlock_L_gk 0 Cq cs T₀ Kq Ks M Nd q Xd P Q Mr Jb (doorCoeffU_L_gk 0 M) cf
      Tann VJ V Lr η εd εr Rbd CR KS E EP2) :
    DoorCapBasePerBlock_L Cq cs T₀ Kq Ks M Nd q Xd P Q Mr Jb (doorCoeffU_L M) cf
      Tann VJ V Lr η εd εr Rbd CR KS E EP2 := by
  have hb : doorCoeffU_L_gk 0 M = doorCoeffU_L M := by
    unfold doorCoeffU_L_gk doorCoeffU_L doorSievedCoeff_L_gk doorSievedCoeff_L; rw [s13GK_zero]
  rw [hb] at h
  obtain ⟨f01, f02, f03, f04, f05, f06, f07, f08, f09, f10, f11, f12, f13, f14, f15, f16, f17,
    f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35,
    f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53,
    f54, f55, f56, f57, f58⟩ := h
  rw [s13GK_zero] at f07 f08 f09 f10 f12 f39
  rw [hb] at f58
  exact ⟨f01, f02, f03, f04, f05, f06, f07, f08, f09, f10, f11, f12, f13, f14, f15, f16, f17,
    f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33, f34, f35,
    f36, f37, f38, f39, f40, f41, f42, f43, f44, f45, f46, f47, f48, f49, f50, f51, f52, f53,
    f54, f55, f56, f57, f58⟩

/-! ## The four witnesses -/

/-- **`DoorCapBasePerBlock` holds** at the base point `M = 2^(2^115)`, `X_d = 2^(2^(2^150))`,
over the nonempty window `ramI (H₈₃ X θ₂₉₃) wP wQ`. -/
theorem doorCapBasePerBlock_witness :
    DoorCapBasePerBlock 0 1 0 0 1 w474M w474Xd 1 w474Xd wP wQ (s13Mr w474Xd) s13Jb
      (doorCoeffU w474M) liouvilleC wX (s13VJ w474M) (s13V w474Xd) (s13Lr w474Xd) s13Eta
      (s13EpsD 1 w474Xd) wε wcapRbd wcapCR (s13KS w474Xd wX) (s13E w474Xd wX wcapEP2)
      wcapEP2 := by
  obtain ⟨C, hC0, hC, hband⟩ := m4_tail_mass_at_band_bounded
  have hg := capw_gate hC0 hC
  exact s13_doorCapBase_perBlock w474Door_M_pos capw_Nd1 hg le_rfl capw_T1 le_rfl capw_Tll
    (m4_capE_at_door (s13_doorCapErrWS_perBlock hband w474Door_M_pos capw_Nd1 hg capw_T1 le_rfl))

/-- **`DoorCapBasePerBlock_gk` holds** at `K = 0` and the base point. -/
theorem doorCapBasePerBlock_gk_witness :
    DoorCapBasePerBlock_gk 0 0 1 0 0 1 w474M w474Xd 1 w474Xd wP wQ (s13Mr w474Xd) s13Jb
      (doorCoeffU_gk 0 w474M) liouvilleC wX (s13VJ_gk 0 w474M) (s13V w474Xd) (s13Lr w474Xd)
      s13Eta (s13EpsD 1 w474Xd) wε wcapRbd wcapCR (s13KS w474Xd wX) (s13E w474Xd wX wcapEP2)
      wcapEP2 := by
  obtain ⟨C, hC0, hC, hband⟩ := m4_tail_mass_at_band_bounded
  have hg := capw_gate_gk hC0 hC
  exact s13_doorCapBase_perBlock_gk 0 w474Door_M_pos capw_Nd1 hg le_rfl capw_T1 le_rfl capw_Tll
    (m4_capE_at_door_gk 0
      (s13_doorCapErrWS_perBlock_gk 0 hband w474Door_M_pos capw_Nd1 hg capw_T1 le_rfl))

/-- **`DoorCapBasePerBlock_L_gk` holds** at `K = 0` and the linear point `M = 2^115`. -/
theorem doorCapBasePerBlock_L_gk_witness :
    DoorCapBasePerBlock_L_gk 0 0 1 0 0 1 w474LM w474Xd 1 w474Xd wP wQ (s13Mr w474Xd) s13Jb
      (doorCoeffU_L_gk 0 w474LM) liouvilleC wX (s13VJ_L_gk 0 w474LM) (s13V w474Xd)
      (s13Lr w474Xd) s13Eta (s13EpsD 1 w474Xd) wε wcapRbd wcapCR (s13KS w474Xd wX)
      (s13E w474Xd wX wcapEP2) wcapEP2 := by
  obtain ⟨C, hC0, hC, hband⟩ := m4_tail_mass_at_band_bounded
  have hg := capw_gate_L_gk hC0 hC
  exact s13_doorCapBase_perBlock_L_gk 0 w474L_M_pos capw_Nd1 hg le_rfl capw_T1 le_rfl capw_Tll
    (G2Scaffold.m4_capE_at_door_L_gk 0
      (s13_doorCapErrWS_perBlock_L_gk 0 hband w474L_M_pos capw_Nd1 hg capw_T1 le_rfl))

/-- **`DoorCapBasePerBlock_L` holds** at the linear point `M = 2^115`. -/
theorem doorCapBasePerBlock_L_witness :
    DoorCapBasePerBlock_L 0 1 0 0 1 w474LM w474Xd 1 w474Xd wP wQ (s13Mr w474Xd) s13Jb
      (doorCoeffU_L w474LM) liouvilleC wX wLVJ (s13V w474Xd) (s13Lr w474Xd) s13Eta
      (s13EpsD 1 w474Xd) wε wcapRbd wcapCR (s13KS w474Xd wX) (s13E w474Xd wX wcapEP2)
      wcapEP2 := by
  have h := doorCapBasePerBlock_L_gk_witness
  rw [capw_VJ_L] at h
  exact capw_L_of_L_gk h

/-! ## The three gates at the tail band's constant `C = 1` (O114 batch 39) -/

/-- **`S13CapGatePerBlock` holds** at the point with `C = 1` (`capw_gate`). -/
theorem s13CapGatePerBlock_witness :
    S13CapGatePerBlock 0 1 0 0 1 1 w474M w474Xd 1 wP wQ w474Xd wX (seamRad wX) wcapRbd wcapCR
      wcapEP2 wε :=
  capw_gate one_pos (by rw [Real.log_one]; norm_num)

/-- **`S13CapGatePerBlock_gk` holds** at `K = 0` and the point with `C = 1` (`capw_gate_gk`). -/
theorem s13CapGatePerBlock_gk_witness :
    S13CapGatePerBlock_gk 0 0 1 0 0 1 1 w474M w474Xd 1 wP wQ w474Xd wX (seamRad wX) wcapRbd
      wcapCR wcapEP2 wε :=
  capw_gate_gk one_pos (by rw [Real.log_one]; norm_num)

/-- **`S13CapGatePerBlock_L_gk` holds** at `K = 0` and the linear point with `C = 1`
(`capw_gate_L_gk`). -/
theorem s13CapGatePerBlock_L_gk_witness :
    S13CapGatePerBlock_L_gk 0 0 1 0 0 1 1 w474LM w474Xd 1 wP wQ w474Xd wX (seamRad wX) wcapRbd
      wcapCR wcapEP2 wε :=
  capw_gate_L_gk one_pos (by rw [Real.log_one]; norm_num)

end Salt.MR

#audit_axioms Salt.MR.doorCapBasePerBlock_witness Salt.MR.doorCapBasePerBlock_gk_witness
#audit_axioms Salt.MR.doorCapBasePerBlock_L_witness Salt.MR.doorCapBasePerBlock_L_gk_witness
#audit_axioms Salt.MR.capw_ramI_nonempty
#audit_axioms Salt.MR.s13CapGatePerBlock_witness Salt.MR.s13CapGatePerBlock_gk_witness
  Salt.MR.s13CapGatePerBlock_L_gk_witness
