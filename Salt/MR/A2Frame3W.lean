/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorRowCarriedW.Window
import Salt.MR.DoorRowCarriedW.Door
import Salt.MR.M4DoorRow

/-!
# O114 witness: `A2Frame3` at the w474 scale with `h = 4`

An O114 INHABITANT file: its one public theorem is a closed witness of the bundle `A2Frame3` at
a stated point. It is a witness, not a producer.

The point is the scale of `Salt/MR/DoorRowCarriedW/Point.lean` (`X = X_d = 2^(2^(2^150))`, the
block band `P = wP`, `Q = wQ`, the door `M = 2^(2^115)`, `J = 2`, `η = 1/12`), with the height
ratio `h = 4`, so the `Tann` window is `[X/2, X]`, which the consumers' `4 ≤ h` admits. The datum
is the door's: `a = winCut X_d (doorChiCoeff χ M)`, `b = doorChiCoeff χ M`, `cf = liouChi χ` at
the trivial character. `T₀ = 0`, `cq = wcq`, and `EP2` is the producer's own budget with the
coprime-tail mass `Mtail` equal to the tail sum itself, so no opaque constant enters.

The binders of the producer `a2Frame3_witness` that do not read `h` are the public
`DoorRowCarried` conjunct lemmas `w474_cNN`. The seven that read `h` are re-derived below at
`h = 4` from the public `w474_Λ_lo`, `w474_c03`, `w474_c04` and `w474_c21`.

TOWER HAZARD (`Point.lean`): no step compares `w474Xd` or `wX` with a literal; every numeric step
goes through `log X` and `log log X`.
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The scale (re-derived; the `Floors.lean` helpers are private) -/

/-- `0 < X`. -/
private theorem a2f3w_Xpos : 0 < wX :=
  lt_of_lt_of_le (Real.exp_pos _) w474_c03

/-- `0 < ℓ`, `ℓ = log X`. -/
private theorem a2f3w_ℓpos : 0 < Real.log wX :=
  lt_of_lt_of_le (Real.exp_pos _) w474_c04

/-- `10^6 ≤ Λ`, `Λ = log log X`. -/
private theorem a2f3w_Λ_big : (1000000 : ℝ) ≤ Real.log (Real.log wX) := by
  have h := w474_Λ_lo
  have h6 : (1000000 : ℝ) ≤ 9 * 10 ^ 44 := by norm_num
  linarith

/-- `10^6 ≤ ℓ`, from `Λ + 1 ≤ exp Λ = ℓ`. -/
private theorem a2f3w_ℓ_ge : (1000000 : ℝ) ≤ Real.log wX := by
  have h := Real.add_one_le_exp (Real.log (Real.log wX))
  rw [Real.exp_log a2f3w_ℓpos] at h
  linarith [a2f3w_Λ_big]

/-- `exp b ≤ 2·(X/4)` once `b ≤ ℓ − 1`: the window's bottom `X/2` is above `X/e`. -/
private theorem a2f3w_exp_le_bot {b : ℝ} (hb : b ≤ Real.log wX - 1) :
    Real.exp b ≤ 2 * (wX / 4) := by
  have h1 : Real.exp b ≤ Real.exp (Real.log wX - 1) := Real.exp_le_exp.mpr hb
  have h2 : Real.exp (Real.log wX - 1) * Real.exp 1 = wX := by
    rw [← Real.exp_add, sub_add_cancel, Real.exp_log a2f3w_Xpos]
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 := mul_le_mul_of_nonneg_left he (Real.exp_pos (Real.log wX - 1)).le
  linarith

/-! ## The seven gates that read `h`, at `h = 4` -/

/-- `hTann` at `h = 4`: `30·ℓ^(1/2) ≤ ℓ − 1`. -/
private theorem a2f3w_tann : TannGate wX (2 * (wX / 4)) := by
  unfold TannGate
  apply a2f3w_exp_le_bot
  have hℓ := a2f3w_ℓpos
  have hy : (Real.log wX) ^ ((1 : ℝ) / 2) * (Real.log wX) ^ ((1 : ℝ) / 2) = Real.log wX := by
    rw [← Real.rpow_add hℓ]; norm_num
  have hy31 : (31 : ℝ) ≤ (Real.log wX) ^ ((1 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hℓ]
    have h1 := Real.add_one_le_exp (Real.log (Real.log wX) * ((1 : ℝ) / 2))
    linarith [a2f3w_Λ_big]
  have hmul := mul_le_mul_of_nonneg_right hy31 (Real.rpow_nonneg hℓ.le ((1 : ℝ) / 2))
  linarith

/-- `hceil5` at `h = 4`: `log(X/2) = ℓ − log 2 ≥ ℓ/2`, and `log(ℓ/2) = Λ − log 2`. -/
private theorem a2f3w_ceil5 : 5 ≤ Real.log (Real.log (2 * (wX / 4))) := by
  have hX := a2f3w_Xpos
  have hℓ := a2f3w_ℓpos
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hb : 2 * (wX / 4) = wX / 2 := by ring
  rw [hb, Real.log_div hX.ne' two_ne_zero]
  have hhalf : Real.log (Real.log wX / 2) ≤ Real.log (Real.log wX - Real.log 2) :=
    Real.log_le_log (by linarith) (by linarith [a2f3w_ℓ_ge])
  rw [Real.log_div hℓ.ne' two_ne_zero] at hhalf
  linarith [a2f3w_Λ_big]

/-- `hT₀le` at `h = 4`, `T₀ = 0`. -/
private theorem a2f3w_T0le : (0 : ℝ) ≤ 2 * (wX / 4) := by
  linarith [a2f3w_Xpos]

/-- `hTbot` at `h = 4`. -/
private theorem a2f3w_Tbot : Real.exp 1 ≤ 2 * (wX / 4) :=
  a2f3w_exp_le_bot (by linarith [a2f3w_ℓ_ge])

/-- `hhceil` at `h = 4`: `log 4 ≤ 3` and `30·ℓ/Λ ≤ ℓ/2`. -/
private theorem a2f3w_hceil :
    Real.log 4 + 30 * (Real.log wX / Real.log (Real.log wX)) ≤ Real.log wX := by
  have hℓ := a2f3w_ℓpos
  have h4 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hq : Real.log wX / Real.log (Real.log wX) ≤ Real.log wX / 60 :=
    div_le_div_of_nonneg_left hℓ.le (by norm_num) (by linarith [a2f3w_Λ_big])
  linarith [a2f3w_ℓ_ge]

/-- `hQbot` at `h = 4`: `Q ≤ Q83 X = exp(ℓ/Λ)` (`w474_c21`) and `ℓ/Λ ≤ ℓ − 1`. -/
private theorem a2f3w_Qbot : (wQ : ℝ) ≤ 2 * (wX / 4) := by
  refine w474_c21.trans ?_
  unfold Q83
  apply a2f3w_exp_le_bot
  have hℓ := a2f3w_ℓpos
  have hq : Real.log wX / Real.log (Real.log wX) ≤ Real.log wX / 2 :=
    div_le_div_of_nonneg_left hℓ.le (by norm_num) (by linarith [a2f3w_Λ_big])
  linarith [a2f3w_ℓ_ge]

/-! ## Two scale facts the producer reads beside the conjuncts -/

/-- `0 ≤ cq` at `cq = wcq`. -/
private theorem a2f3w_cq0 : 0 ≤ wcq := by
  have hL0 : 0 ≤ wL := a2f3w_ℓpos.le
  have hL1 : 1 ≤ wL := by unfold wL; linarith [a2f3w_ℓ_ge]
  unfold wcq
  refine div_nonneg ?_ (sq_nonneg _)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0) (Real.rpow_nonneg hL0 _))
    (pow_nonneg (Real.log_nonneg hL1) 5)

/-- `0 ≤ 1 + log(2X)`. -/
private theorem a2f3w_log2X : 0 ≤ 1 + Real.log (2 * wX) := by
  have h1 : (1 : ℝ) ≤ wX := le_trans (Real.one_le_exp (Real.exp_pos 1).le) w474_c03
  have h2 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * wX)
  linarith

/-- `1 < ℓ`, the door gate's scale floor. -/
private theorem a2f3w_one_lt_ℓ : 1 < Real.log wX := by
  linarith [a2f3w_ℓ_ge]

/-! ## The witness -/

/-- **Witness.** `A2Frame3` holds at the w474 scale with `h = 4` (the window `[X/2, X]`), the
door datum, `T₀ = 0` and `EP2` the producer's own budget; the producer is `a2Frame3_witness`.
The first argument is the door's `doorChiCoeff`; three of the five consumers fix
`ellLin (liouChi χ)` there. -/
theorem a2Frame3_w474_witness :
    A2Frame3 (doorChiCoeff w474χ w474M) (liouChi w474χ)
      (winCut w474Xd (doorChiCoeff w474χ w474M)) (2 * w474Xd) w474Xd wP wQ (Adoor w474M)
      (3072 * w474M) w474M 2 (witMs (H83 wX theta293) w474Xd) (witMt (H83 wX theta293) w474Xd)
      (witKk (H83 wX theta293) w474Xd) (H1door w474M) wX 4 wδ wVJ wL (1 / 12) wCb (seamRad wX)
      (witEP2 wX (2 * w474Xd) w474Xd wP + 4 / 3 * ((2 * wX + 20 * ((2 * w474Xd : ℕ) : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (2 * w474Xd)).filter (fun n => blockOmega wP wQ n = 0),
          ‖winCut w474Xd (doorChiCoeff w474χ w474M) n‖ ^ 2 / (n : ℝ) ^ 2)) wcq 0 := by
  have hXd1 : 1 ≤ w474Xd := by rw [w474_Xd_eq]; exact w474_pow_pos _
  have hN2 : ((2 * w474Xd : ℕ) : ℝ) ≤ 2 * (w474Xd : ℝ) :=
    le_of_eq (by rw [Nat.cast_mul, Nat.cast_ofNat])
  have hMtail0 : 0 ≤ ∑ n ∈ (Finset.Icc 1 (2 * w474Xd)).filter (fun n => blockOmega wP wQ n = 0),
      ‖winCut w474Xd (doorChiCoeff w474χ w474M) n‖ ^ 2 / (n : ℝ) ^ 2 :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hW4 : ∀ j ∈ ramI (H83 wX theta293) wP wQ, 4 ≤ ramRbot (H83 wX theta293) w474Xd j :=
    fun j hj => by linarith [w474_c30 j hj]
  have hcoefW := doorChiCoeff_seamCoefW_at_door w474χ (X := wX) (Xd := w474Xd) (P := wP)
    (Q := wQ) w474Door_M_pos a2f3w_one_lt_ℓ w474_c27 w474_c20
  exact a2Frame3_witness a2f3w_Xpos (by norm_num) a2f3w_ℓpos w474_c11 hXd1 w474_c01.ge
    a2f3w_tann a2f3w_ceil5 a2f3w_T0le a2f3w_Tbot a2f3w_hceil
    w474_c25 w474_c15 w474_c16 w474_c23 w474_c22 a2f3w_cq0 a2f3w_Qbot w474_c18 w474_c19
    w474_c58 hW4 w474_c31 le_rfl w474_c32 w474_c33 w474_c39 w474_c34
    w474_c26 w474_c35 w474_c48 w474_c36 w474_c43 a2f3w_log2X w474_c44 hN2 w474_c24 hcoefW
    (norm_winCut_le w474Xd (norm_doorChiCoeff_le_one w474χ w474M))
    (norm_doorChiCoeff_le_one w474χ w474M) (norm_liouChi_le_one w474χ)
    (fun n hn => winCut_supp w474Xd _ hn)
    _ hMtail0 le_rfl le_rfl

/-- The lowest block index is in the grid when `P ≤ Q`. -/
private theorem a2f3w_bottom_mem {H : ℝ} {P Q : ℕ} (hH : 0 ≤ H) (hPQ : P ≤ Q) :
    ⌊H * Real.log (P : ℝ)⌋₊ ∈ ramI H P Q := by
  rw [ramI, Finset.mem_Icc]
  refine ⟨le_rfl, Nat.floor_le_floor (mul_le_mul_of_nonneg_left ?_ hH)⟩
  rcases Nat.eq_zero_or_pos P with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg Q
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hPQ)

/-- `0 ≤ H₈₃` at the scale. -/
private theorem a2f3w_H83_nonneg : 0 ≤ H83 wX theta293 := by
  rw [H83]
  exact Real.rpow_nonneg a2f3w_ℓpos.le _

/-- `A2Frame3.box_at` USED at this witness, at the top height `Tann = X`, at the lowest block and
`t = 0`: its hypotheses hold together at the w474 point. The use shows that, and nothing more. -/
theorem a2Frame3_box_at_w474 :
    type_of% (A2Frame3.box_at a2Frame3_w474_witness (Tann := wX) le_rfl _
      (a2f3w_bottom_mem a2f3w_H83_nonneg w474_c22) 0 (by rw [abs_zero]; exact a2f3w_Xpos.le)) :=
  A2Frame3.box_at a2Frame3_w474_witness (Tann := wX) le_rfl _
    (a2f3w_bottom_mem a2f3w_H83_nonneg w474_c22) 0 (by rw [abs_zero]; exact a2f3w_Xpos.le)

end Salt.MR

#audit_axioms Salt.MR.a2Frame3_w474_witness Salt.MR.a2Frame3_box_at_w474
