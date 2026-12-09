/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.GatedWitnesses

/-!
# Joint points for twenty-six theorems, and `EH 0`, `GEH_min 0` (O114)

Each theorem named `…_at` below USES one theorem of the corpus at a point where all of its
hypotheses hold together, in the sense of `Salt/MR/VacuityWitnesses.lean`
(`cofactorSocket_trivial_at`): the use shows that the hypotheses are jointly satisfiable, and
nothing more.

| theorem used | the point |
|---|---|
| `lambdaChiSummatory_of_carve_and_principal` | `H₀` from `xiCarveWidth_of_siegel`, `A = 1` |
| `doorFuseFrame_pool'_of_gates_decay` ×4 | `M = 2`, `j = 2^64`, `X_d = 2^{4j}`, `C_s = ε = 0` |
| `GEH_min_implies_pointwise` | `θ = 0`, `ε = 1/4`, `A = 1`, `k = 0`, `α = β = 0`, `N = M = 1` |
| the 14 projections of `regimeShrinkX_stride_b9` and `_L` | `ε = 1/500`, stride `a = 1` |
| `gP1_at_socketBase` ×4 | the frame socket, `C_s = 0`, `K = 1` |
| `flat_capstone_uniform_win`, `_ceiling` | `K = 1`, the window of `s16_bandLaneWinL_holds` |

The four decay rows are the plain theorem and its `_gk`, `_L` and `_L_gk` twins (at `K = 1`),
with `j = doorRowFloorL 16384 = 16384·(2^36·16384) = 2^64`. The proofs use only `j ≤ 2^64`.

## Level zero
`EH θ` sums the prime discrepancy over the moduli `q ≤ x^θ`, and `GEH_min θ` sums a sequence
discrepancy over `q ≤ x^θ/(log x)^B`. At `θ = 0` (with `B = 0`) only `q = 1` enters. Every
integer lies in the one residue class mod `1` and `φ(1) = 1`, so the discrepancy there is `0`
(`maxDiscrepancy_one`, `seqDiscrepancy_one`). Hence `EH 0` and `GEH_min 0` hold with constant `0`
(`EH_zero`, `GEH_min_zero`). They are degenerate on purpose: each shows only that its family is
not empty, and says nothing about any positive level.

The levels the corpus uses stay open; the two bullets below carry what the deleted
DECLARED-OPEN rows said:
- `EH`: every closed use is at `θ = 1/2`, which is open. Bombieri-Vinogradov reaches moduli up to
  `x^{1/2}(log x)^{−B}`, not `x^{1/2}`. Below `1/2` it is that theorem in the literature, not
  stated as `EH θ` here.
- `GEH_min`: every numeric use is at `θ = 3999/4000` (`Salt/Maynard/GehClose.lean`), which is
  open. Below `1/2` the literature proves it (Motohashi; Polymath8b Theorem 2.8); this
  repository does not state it there.

## The decaying pool
At `X_d = 2^{4j}` with `2^40 ≤ j ≤ 2^64`, `log X_d = 4j·log 2` lies in `[10^10, 2^66]`. So:
- `decayPool X_d = e^{−θ₂₉₃·log log X_d} ≥ 1 − θ₂₉₃·66·log 2 ≥ 1/2` (`θ₂₉₃ ≤ 1/100`);
- the endpoint slot holds (`endpt_at_decayPool`);
- `(log X_d)^{1 − 1/500 − θ₂₉₃} ≥ (2^24)^{1/2} = 4096`.

The level-1 and `p²` slots of the three-slot gate do not read `X_d`. At `M = 2` they hold for
the constant pool `constPool 1 frameRegime.Hhi ≤ 1/2` (`gRowsZeroGate''_witness` and its
twins), and so for any pool of at least `1/2`.
-/

namespace Salt.MR

/-! ## Level zero -/

/-- At `q = 1` the prime-counting discrepancy is `0`: every prime is `≡ 0 (mod 1)`, and
`φ(1) = 1`. -/
theorem maxDiscrepancy_one (x : ℕ) : maxDiscrepancy x 1 = 0 := by
  refine le_antisymm ?_ (maxDiscrepancy_nonneg x 1)
  unfold maxDiscrepancy
  rw [dif_neg one_ne_zero]
  refine Finset.sup'_le _ _ (fun a ha => ?_)
  have ha0 : a = 0 := by
    have h := (Finset.mem_filter.mp ha).1
    rw [Finset.mem_range] at h
    omega
  subst ha0
  simp

/-- **`EH 0`**: the level-zero instance, with constant `0`. -/
theorem EH_zero : EH 0 := by
  intro A _hA
  refine ⟨0, fun x _hx => ?_⟩
  have hfl : ⌊(x : ℝ) ^ (0 : ℝ)⌋₊ = 1 := by
    rw [Real.rpow_zero, Nat.floor_one]
  rw [hfl, Finset.Icc_self, Finset.sum_singleton, maxDiscrepancy_one]
  simp

/-- At `q = 1` the sequence discrepancy is `0`, for every weight. -/
theorem seqDiscrepancy_one (f : ℕ → ℝ) (y : ℕ) : seqDiscrepancy f y 1 = 0 := by
  refine le_antisymm ?_ (seqDiscrepancy_nonneg f y 1)
  unfold seqDiscrepancy
  rw [dif_neg one_ne_zero]
  refine Finset.sup'_le _ _ (fun a ha => ?_)
  have ha0 : a = 0 := by
    have h := (Finset.mem_filter.mp ha).1
    rw [Finset.mem_range] at h
    omega
  subst ha0
  simp [Nat.mod_one]

/-- **`GEH_min 0`**: the level-zero instance, with haircut `B = 0` and constant `0`. -/
theorem GEH_min_zero : GEH_min 0 := by
  intro ε A _hε _hA k j KF
  refine ⟨0, 0, le_refl 0, fun α β N M _ _ _ x y _hx _ _ _ _ _ _ _ => ?_⟩
  have hfl : ⌊(x : ℝ) ^ (0 : ℝ) / Real.log x ^ (0 : ℝ)⌋₊ = 1 := by
    rw [Real.rpow_zero, Real.rpow_zero, div_one, Nat.floor_one]
  rw [hfl, Finset.Icc_self, Finset.sum_singleton, seqDiscrepancy_one]
  simp

/-- The zero weight family is in every coefficient class at `k = 0`. -/
theorem coeffAt_zero (N : ℕ → ℕ) : CoeffAt (fun _ _ => 0) N 0 :=
  fun _ _ => ⟨fun h => absurd rfl h, by simp⟩

/-- `GEH_min_implies_pointwise` USED where its hypotheses hold together: `θ = 0`
(`GEH_min_zero`), `ε = 1/4`, `A = 1`, `k = 0`, `α = β = 0`, `N = M = 1`. -/
theorem GEH_min_implies_pointwise_at :
    ∃ B C : ℝ, 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
      (x : ℝ) ^ (1 / 4 : ℝ) ≤ ((1 : ℕ) : ℝ) → ((1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 4 : ℝ) →
      (x : ℝ) ^ (1 / 4 : ℝ) ≤ ((1 : ℕ) : ℝ) → ((1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (1 - 1 / 4 : ℝ) →
      1 * 1 ≤ x → x ≤ 4 * 1 * 1 →
      (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (0 : ℝ) / Real.log x ^ B⌋₊,
          seqDiscrepancy (_root_.dconv (fun _ => 0) (fun _ => 0)) (4 * 1 * 1) q)
        ≤ C * x / Real.log x ^ (1 : ℝ) :=
  GEH_min_implies_pointwise GEH_min_zero (1 / 4) 1 (by norm_num) one_pos 0
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) (fun _ => 1)
    (coeffAt_zero _) (coeffAt_zero _) (swat_zero_family _)

/-! ## The carve-and-principal composition -/

/-- `lambdaChiSummatory_of_carve_and_principal` USED where its hypotheses hold together: the
threshold of `xiCarveWidth_of_siegel`, the principal row `mmuChiRatePrincipal_holds`, `A = 1`. -/
theorem lambdaChiSummatory_of_carve_and_principal_at : LambdaChiSummatory 1 := by
  obtain ⟨H₀, hH₀, hxi⟩ := xiCarveWidth_of_siegel
  exact lambdaChiSummatory_of_carve_and_principal hH₀ hxi mmuChiRatePrincipal_holds 1 one_pos

/-! ## The decaying pool at `X_d = 2^{4j}` -/

/-- `log 2^{4j} = 4j·log 2`, and for `2^40 ≤ j ≤ 2^64` it lies in `[10^10, 2^66]`. -/
theorem log_two_pow_four_mul {j : ℕ} (hj : 1099511627776 ≤ j) (hj64 : j ≤ 2 ^ 64) :
    Real.log (((2 ^ (4 * j) : ℕ) : ℝ)) = 4 * (j : ℝ) * Real.log 2 ∧
      (10000000000 : ℝ) ≤ 4 * (j : ℝ) * Real.log 2 ∧
      4 * (j : ℝ) * Real.log 2 ≤ 2 ^ 66 := by
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hjR : (1099511627776 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjR' : (j : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hj64
  have hX : ((2 ^ (4 * j) : ℕ) : ℝ) = (2 : ℝ) ^ (4 * j) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hX, Real.log_pow]; push_cast; ring
  · have h := mul_le_mul hjR hl2.le (by norm_num) (Nat.cast_nonneg j)
    linarith
  · have h1 : (j : ℝ) * Real.log 2 ≤ (j : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg j) (by linarith)
    have h2 : (2 : ℝ) ^ 66 = 4 * 2 ^ 64 := by norm_num
    linarith

/-- The decaying pool at `X_d = 2^{4j}`, `2^40 ≤ j ≤ 2^64`, is at least `1/2`:
`e^{−θ₂₉₃·log log X_d} ≥ 1 − θ₂₉₃·66·log 2` and `θ₂₉₃ ≤ 1/100`. -/
theorem decayPool_two_pow_ge_half {j : ℕ} (hj : 1099511627776 ≤ j) (hj64 : j ≤ 2 ^ 64) :
    (1 / 2 : ℝ) ≤ decayPool (2 ^ (4 * j)) := by
  obtain ⟨hΛ, hlo, hhi⟩ := log_two_pow_four_mul hj hj64
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hL0 : (0 : ℝ) < 4 * (j : ℝ) * Real.log 2 := by linarith
  have hlogL : Real.log (4 * (j : ℝ) * Real.log 2) ≤ 66 * Real.log 2 := by
    have h := Real.log_le_log hL0 hhi
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hlogL0 : 0 ≤ Real.log (4 * (j : ℝ) * Real.log 2) := Real.log_nonneg (by linarith)
  have hθ0 := frames_theta293_nonneg
  have hθ := frames_theta293_le
  rw [decayPool_def, hΛ, Real.rpow_def_of_pos hL0]
  have h1 := Real.add_one_le_exp (Real.log (4 * (j : ℝ) * Real.log 2) * -theta293)
  have h2 : Real.log (4 * (j : ℝ) * Real.log 2) * theta293 ≤ 66 * Real.log 2 * (1 / 100) :=
    mul_le_mul hlogL hθ hθ0 (by positivity)
  have h3 : Real.log (4 * (j : ℝ) * Real.log 2) * -theta293
      = -(Real.log (4 * (j : ℝ) * Real.log 2) * theta293) := mul_neg _ _
  linarith

/-- The band threshold at `X_d = 2^{4j}`, `2^40 ≤ j ≤ 2^64`:
`(log X_d)^{1 − 1/500 − θ₂₉₃} ≥ (2^24)^{1/2} = 4096`. -/
theorem band4096_two_pow {j : ℕ} (hj : 1099511627776 ≤ j) (hj64 : j ≤ 2 ^ 64) :
    (4096 : ℝ) ≤ (Real.log (((2 ^ (4 * j) : ℕ) : ℝ))) ^ (1 - (1 : ℝ) / 500 - theta293) := by
  obtain ⟨hΛ, hlo, -⟩ := log_two_pow_four_mul hj hj64
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hL0 : (0 : ℝ) < 4 * (j : ℝ) * Real.log 2 := by linarith
  have hL24 : (2 : ℝ) ^ 24 ≤ 4 * (j : ℝ) * Real.log 2 := by
    have h : (2 : ℝ) ^ 24 = 16777216 := by norm_num
    linarith
  have hlogL : 24 * Real.log 2 ≤ Real.log (4 * (j : ℝ) * Real.log 2) := by
    have h := Real.log_le_log (by positivity) hL24
    rw [Real.log_pow] at h
    exact_mod_cast h
  have hexp : (1 : ℝ) / 2 ≤ 1 - 1 / 500 - theta293 := by linarith [frames_theta293_le]
  have h12 : Real.log ((2 : ℝ) ^ 12) = 12 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have h4096 : Real.exp (12 * Real.log 2) = 4096 := by
    rw [← h12, Real.exp_log (by norm_num)]; norm_num
  rw [hΛ, Real.rpow_def_of_pos hL0, ← h4096]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul hlogL hexp (by norm_num) (by linarith)
  linarith

/-- The constant pool of the frame regime is at most `1/2`: `log log H₊ ≥ 50`. -/
theorem constPool_frame_le_half : constPool 1 frameRegime.Hhi ≤ 1 / 2 := by
  rw [constPool_def]
  have h50 := frame_hHreg.2
  have hexp : 1 ≤ Real.exp (14 * Real.log (Real.log (frameRegime.Hhi : ℝ))) :=
    Real.one_le_exp (by linarith)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The endpoint slot at `X_d = 2^{4j}`, `2^40 ≤ j ≤ 2^64`, at a third of the decaying pool. -/
theorem endpt_two_pow {j : ℕ} (hj : 1099511627776 ≤ j) (hj64 : j ≤ 2 ^ 64) :
    5760 * ((2 * Real.exp 1 + 2) / ((2 ^ (4 * j) : ℕ) : ℝ))
      ≤ 1 / 3 * decayPool (2 ^ (4 * j)) := by
  obtain ⟨hΛ, hlo, -⟩ := log_two_pow_four_mul hj hj64
  have h := endpt_at_decayPool (Xd := 2 ^ (4 * j)) (Nat.two_pow_pos _) (by rw [hΛ]; exact hlo)
  have h0 := decayPool_nonneg (2 ^ (4 * j))
  linarith

/-! ## The four decay rows -/

/-- `doorFuseFrame_pool'_of_gates_decay` USED where its hypotheses hold together: `M = 2`,
`j = doorRowFloorL 16384`, `X_d = 2^{4j}`, `C_s = ε = 0`. -/
theorem doorFuseFrame_pool'_of_gates_decay_at :
    DoorFuseFrame_pool' 2 (2 ^ (4 * doorRowFloorL 16384)) (doorRowFloorL 16384) 0 0 0
      (decayPool (2 ^ (4 * doorRowFloorL 16384))) := by
  have hj : 1099511627776 ≤ doorRowFloorL 16384 := by norm_num [doorRowFloorL, AdoorL]
  have hj64 : doorRowFloorL 16384 ≤ 2 ^ 64 := by norm_num [doorRowFloorL, AdoorL]
  have hpool := decayPool_two_pow_ge_half hj hj64
  have hc := constPool_frame_le_half
  have hw := gRowsZeroGate''_witness
  refine doorFuseFrame_pool'_of_gates_decay (doorBaseFrame_pow (le_trans (by norm_num) hj))
    (by simp only [mul_zero, zero_mul]; exact decayPool_nonneg _)
    ⟨by linarith [hw.level1], endpt_two_pow hj hj64, by linarith [hw.p2]⟩
    le_rfl (by norm_num) Nat.one_le_two_pow (band4096_two_pow hj hj64)

/-- `doorFuseFrame_pool'_of_gates_decay_gk` USED at the same point, `K = 1`. -/
theorem doorFuseFrame_pool'_of_gates_decay_gk_at :
    DoorFuseFrame_pool'_gk 1 2 (2 ^ (4 * doorRowFloorL 16384)) (doorRowFloorL 16384) 0 0 0
      (decayPool (2 ^ (4 * doorRowFloorL 16384))) := by
  have hj : 1099511627776 ≤ doorRowFloorL 16384 := by norm_num [doorRowFloorL, AdoorL]
  have hj64 : doorRowFloorL 16384 ≤ 2 ^ 64 := by norm_num [doorRowFloorL, AdoorL]
  have hpool := decayPool_two_pow_ge_half hj hj64
  have hc := constPool_frame_le_half
  have hw := gRowsZeroGate''_gk_witness 1
  refine doorFuseFrame_pool'_of_gates_decay_gk 1
    (doorBaseFrame_pow (le_trans (by norm_num) hj))
    (by simp only [mul_zero, zero_mul]; exact decayPool_nonneg _)
    ⟨by linarith [hw.level1], endpt_two_pow hj hj64, by linarith [hw.p2]⟩
    le_rfl (by norm_num) Nat.one_le_two_pow (band4096_two_pow hj hj64)

/-- `doorFuseFrame_pool'_of_gates_decay_L` USED at the same point. -/
theorem doorFuseFrame_pool'_of_gates_decay_L_at :
    DoorFuseFrame_pool'_L 2 (2 ^ (4 * doorRowFloorL 16384)) (doorRowFloorL 16384) 0 0 0
      (decayPool (2 ^ (4 * doorRowFloorL 16384))) := by
  have hj : 1099511627776 ≤ doorRowFloorL 16384 := by norm_num [doorRowFloorL, AdoorL]
  have hj64 : doorRowFloorL 16384 ≤ 2 ^ 64 := by norm_num [doorRowFloorL, AdoorL]
  have hpool := decayPool_two_pow_ge_half hj hj64
  have hc := constPool_frame_le_half
  have hw := gRowsZeroGate''_L_witness
  refine doorFuseFrame_pool'_of_gates_decay_L (doorBaseFrame_pow (le_trans (by norm_num) hj))
    (by simp only [mul_zero, zero_mul]; exact decayPool_nonneg _)
    ⟨by linarith [hw.level1], endpt_two_pow hj hj64, by linarith [hw.p2]⟩
    le_rfl (by norm_num) Nat.one_le_two_pow (band4096_two_pow hj hj64)

/-- `doorFuseFrame_pool'_of_gates_decay_L_gk` USED at the same point, `K = 1`. -/
theorem doorFuseFrame_pool'_of_gates_decay_L_gk_at :
    DoorFuseFrame_pool'_L_gk 1 2 (2 ^ (4 * doorRowFloorL 16384)) (doorRowFloorL 16384) 0 0 0
      (decayPool (2 ^ (4 * doorRowFloorL 16384))) := by
  have hj : 1099511627776 ≤ doorRowFloorL 16384 := by norm_num [doorRowFloorL, AdoorL]
  have hj64 : doorRowFloorL 16384 ≤ 2 ^ 64 := by norm_num [doorRowFloorL, AdoorL]
  have hpool := decayPool_two_pow_ge_half hj hj64
  have hc := constPool_frame_le_half
  have hw := gRowsZeroGate''_L_gk_witness 1
  refine doorFuseFrame_pool'_of_gates_decay_L_gk 1
    (doorBaseFrame_pow (le_trans (by norm_num) hj))
    (by simp only [mul_zero, zero_mul]; exact decayPool_nonneg _)
    ⟨by linarith [hw.level1], endpt_two_pow hj hj64, by linarith [hw.p2]⟩
    le_rfl (by norm_num) Nat.one_le_two_pow (band4096_two_pow hj hj64)

/-! ## The stride shrink at `ε = 1/500`, `a = 1`

`regimeShrinkX_stride_b9` and `regimeShrinkX_stride_L` shrink a regime by a stride `a`; their
projection lemmas take the shrink's hypotheses. At stride `a = 1` (`strideScale_one`) over a regime
with `ε = 1/500` and `H₋ ≥ 4·500^4` (`chowlaRegime_exists_param_head_tower45'_hloCap`), every one
of them holds: `H₋ ≥ 4·500^4` covers `hlo4`, `hloM`, the linear twin's `hcop`
(`1 ≤ ε²·a·H₋/2`) and `hHlo`. -/

section StrideAtOne

open Salt.Entropy.Chowla

/-- A regime with `ε = 1/500` and `H₋` above both stride floors. -/
theorem strideRegime_exists : ∃ R : ChowlaRegime, R.eps = 1 / 500 ∧
    4 * ⌈(1 / (1 / 500) : ℚ)⌉₊ ^ 4 ≤ R.Hlo ∧ 4000000 ≤ R.Hlo := by
  obtain ⟨R, he, -, -, -, hH⟩ := chowlaRegime_exists_param_head_tower45'_hloCap (1 / 500)
    (by norm_num) (by norm_num) 0 (fun _ _ => 0)
  exact ⟨R, he, hH ▸ le_trans (le_max_right _ _) (le_max_right _ _), hH ▸ le_max_left _ _⟩

/-- The regime of the stride witnesses. -/
noncomputable def strideRegime : ChowlaRegime := Classical.choose strideRegime_exists

theorem strideRegime_eps : strideRegime.eps = 1 / 500 :=
  (Classical.choose_spec strideRegime_exists).1

theorem strideRegime_eps_le : strideRegime.eps ≤ 1 / 500 := le_of_eq strideRegime_eps

/-- `R.a·H₋ ≥ H₋`, since `R.a ≥ 1`. -/
theorem strideRegime_Hlo_le : strideRegime.Hlo ≤ strideRegime.a * strideRegime.Hlo / 1 := by
  rw [Nat.div_one]
  exact le_mul_of_one_le_left (Nat.zero_le _) strideRegime.ha

theorem strideRegime_hlo4 :
    4 * ⌈(1 / strideRegime.eps : ℚ)⌉₊ ^ 4 ≤ strideRegime.a * strideRegime.Hlo / 1 := by
  rw [strideRegime_eps]
  exact le_trans (Classical.choose_spec strideRegime_exists).2.1 strideRegime_Hlo_le

theorem strideRegime_hloM : 4000000 ≤ strideRegime.a * strideRegime.Hlo / 1 :=
  le_trans (Classical.choose_spec strideRegime_exists).2.2 strideRegime_Hlo_le

theorem strideRegime_hcop :
    ((1 : ℕ) : ℚ)
      ≤ strideRegime.eps ^ 2 * ((strideRegime.a * strideRegime.Hlo / 1 : ℕ) : ℚ) / 2 := by
  rw [strideRegime_eps]
  have h : (4000000 : ℚ) ≤ ((strideRegime.a * strideRegime.Hlo / 1 : ℕ) : ℚ) := by
    exact_mod_cast strideRegime_hloM
  have h2 : (500000 : ℚ) ≤ ((strideRegime.a * strideRegime.Hlo / 1 : ℕ) : ℚ) := by linarith
  push_cast
  nlinarith

theorem strideRegime_hHlo : 1 ≤ strideRegime.a * strideRegime.Hlo / 1 :=
  le_trans (by norm_num) strideRegime_hloM

/-- The cap-9 shrink at stride `1` over `strideRegime`. -/
noncomputable def strideShrunk_b9 : ChowlaRegime :=
  regimeShrinkX_stride_b9 strideRegime 1 le_rfl (by norm_num) strideRegime_eps_le
    (strideScale_one _) (one_dvd _) strideRegime_hlo4 strideRegime_hloM

/-- The linear shrink at stride `1` over `strideRegime`. -/
noncomputable def strideShrunk_L : ChowlaRegime :=
  regimeShrinkX_stride_L strideRegime 1 le_rfl strideRegime_eps_le (strideScale_one _)
    (one_dvd _) strideRegime_hlo4 strideRegime_hloM strideRegime_hcop strideRegime_hHlo

/-- The seven cap-9 projection lemmas USED where their hypotheses hold together. -/
theorem regimeShrinkX_stride_b9_at :
    strideShrunk_b9.ω = strideRegime.ω ∧ strideShrunk_b9.a = 1 ∧
      strideShrunk_b9.eps = strideRegime.eps ∧ strideShrunk_b9.Hhi = strideRegime.Hhi ∧
      strideShrunk_b9.C0 = strideRegime.C0 ∧ strideShrunk_b9.J = strideRegime.J ∧
      strideShrunk_b9.x * 1 = strideRegime.x :=
  ⟨regimeShrinkX_stride_omega_b9 _ _ _ _ _ _ _ _ _, regimeShrinkX_stride_a_b9 _ _ _ _ _ _ _ _ _,
    regimeShrinkX_stride_eps_b9 _ _ _ _ _ _ _ _ _, regimeShrinkX_stride_Hhi_b9 _ _ _ _ _ _ _ _ _,
    regimeShrinkX_stride_C0_b9 _ _ _ _ _ _ _ _ _, regimeShrinkX_stride_J_b9 _ _ _ _ _ _ _ _ _,
    regimeShrinkX_stride_x_mul_b9 _ _ _ _ _ _ _ _ _⟩

/-- The seven linear projection lemmas USED where their hypotheses hold together. -/
theorem regimeShrinkX_stride_L_at :
    strideShrunk_L.ω = strideRegime.ω ∧ strideShrunk_L.a = 1 ∧
      strideShrunk_L.eps = strideRegime.eps ∧ strideShrunk_L.Hhi = strideRegime.Hhi ∧
      strideShrunk_L.C0 = strideRegime.C0 ∧ strideShrunk_L.J = strideRegime.J ∧
      strideShrunk_L.x * 1 = strideRegime.x :=
  ⟨regimeShrinkX_stride_omega_L _ _ _ _ _ _ _ _ _ _,
    regimeShrinkX_stride_a_L _ _ _ _ _ _ _ _ _ _,
    regimeShrinkX_stride_eps_L _ _ _ _ _ _ _ _ _ _,
    regimeShrinkX_stride_Hhi_L _ _ _ _ _ _ _ _ _ _,
    regimeShrinkX_stride_C0_L _ _ _ _ _ _ _ _ _ _, regimeShrinkX_stride_J_L _ _ _ _ _ _ _ _ _ _,
    regimeShrinkX_stride_x_mul_L _ _ _ _ _ _ _ _ _ _⟩

end StrideAtOne

/-! ## The `gP1` slot at the frame socket, `C_s = 0`

`gP1_at_socketBase` and its `_gk`, `_L`, `_L_gk` twins take a socket base, `1 ≤ log(A + s)` and
the slot's demand at the top of the window. At the frame socket (`frame_socket`, `frame_socketL`:
`M = 2`, `A = 2·x`, `s = 0`) with `C_s = 0`, the demand's left side is `0`, and
`log(2x) ≥ 26 + 14·log log H₊ ≥ 726` (`frame_hend`, `frame_hHreg`). -/

section GP1AtFrame

/-- `log(2x) ≥ 1` at the frame regime. -/
theorem frame_log_two_x_ge_one : (1 : ℝ) ≤ Real.log (((2 * frameRegime.x + 0 : ℕ)) : ℝ) := by
  have h := frame_hend
  have h50 := frame_hHreg.2
  rw [Real.log_one, neg_zero, add_zero] at h
  linarith

/-- The top demand at `C_s = 0`: `0 ≤ (log 3x)^{−1/500}`. -/
theorem frame_top_nonneg : (0 : ℝ) ≤ Real.log (3 * (frameRegime.x : ℝ)) ^ (-(1 : ℝ) / 500) := by
  have hx : (2 : ℝ) ≤ (frameRegime.x : ℝ) := by exact_mod_cast frameRegime.hx
  exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _

/-- `gP1_at_socketBase` USED at the frame socket, `C_s = 0`. -/
theorem gP1_at_socketBase_at :
    374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (Adoor 2) (3072 * 2) 1 : ℕ) : ℝ))
      ≤ Real.log (((2 * frameRegime.x + 0 : ℕ)) : ℝ) ^ (-(1 : ℝ) / 500) :=
  gP1_at_socketBase frame_socket frame_log_two_x_ge_one
    (by simp only [mul_zero, zero_mul]; exact frame_top_nonneg)

/-- `gP1_at_socketBase_gk` USED at the frame socket, `C_s = 0`, `K = 1`. -/
theorem gP1_at_socketBase_gk_at :
    374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (Adoor 2) (s13GK 1 2) 1 : ℕ) : ℝ))
      ≤ Real.log (((2 * frameRegime.x + 0 : ℕ)) : ℝ) ^ (-(1 : ℝ) / 500) :=
  gP1_at_socketBase_gk 1 frame_socket frame_log_two_x_ge_one
    (by simp only [mul_zero, zero_mul]; exact frame_top_nonneg)

/-- `gP1_at_socketBase_L` USED at the linear frame socket, `C_s = 0`. -/
theorem gP1_at_socketBase_L_at :
    374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (AdoorL 2) (3072 * 2) 1 : ℕ) : ℝ))
      ≤ Real.log (((2 * frameRegime.x + 0 : ℕ)) : ℝ) ^ (-(1 : ℝ) / 500) :=
  gP1_at_socketBase_L (by norm_num) frame_socketL frame_log_two_x_ge_one
    (by simp only [mul_zero, zero_mul]; exact frame_top_nonneg)

/-- `gP1_at_socketBase_L_gk` USED at the linear frame socket, `C_s = 0`, `K = 1`. -/
theorem gP1_at_socketBase_L_gk_at :
    374784 * (0 : ℝ) * Real.exp 3 * (1 / ((calP (AdoorL 2) (s13GK 1 2) 1 : ℕ) : ℝ))
      ≤ Real.log (((2 * frameRegime.x + 0 : ℕ)) : ℝ) ^ (-(1 : ℝ) / 500) :=
  gP1_at_socketBase_L_gk 1 (by norm_num) frame_socketL frame_log_two_x_ge_one
    (by simp only [mul_zero, zero_mul]; exact frame_top_nonneg)

end GP1AtFrame

/-! ## The windowed flat capstones at `K = 1`

`flat_capstone_uniform_win` and `flat_capstone_uniform_win_ceiling` take `K ≤ 170000000` and the
windowed band bundle `S16BandLaneCBoundedL_win Awin K`. At `K = 1` the window `Awin` of
`s16_bandLaneWinL_holds` meets the bundle. The statements below are the two conclusions there,
taken by `type_of%`. -/

section CapstoneWin

/-- The band window at `K = 1`, from `s16_bandLaneWinL_holds`. -/
noncomputable def capWinAwin : ℝ := Classical.choose (s16_bandLaneWinL_holds 1)

theorem capWinAwin_spec : 162 ≤ capWinAwin ∧ S16BandLaneCBoundedL_win capWinAwin 1 :=
  Classical.choose_spec (s16_bandLaneWinL_holds 1)

/-- `flat_capstone_uniform_win` USED where its hypotheses hold together: `K = 1`, the window of
`s16_bandLaneWinL_holds`. -/
theorem flat_capstone_uniform_win_at :
    type_of% (flat_capstone_uniform_win 1 (by norm_num) capWinAwin capWinAwin_spec.2) :=
  flat_capstone_uniform_win 1 (by norm_num) capWinAwin capWinAwin_spec.2

/-- `flat_capstone_uniform_win_ceiling` USED at the same point. -/
theorem flat_capstone_uniform_win_ceiling_at :
    type_of% (flat_capstone_uniform_win_ceiling 1 (by norm_num) capWinAwin capWinAwin_spec.2) :=
  flat_capstone_uniform_win_ceiling 1 (by norm_num) capWinAwin capWinAwin_spec.2

end CapstoneWin

end Salt.MR

#audit_axioms Salt.MR.EH_zero Salt.MR.GEH_min_zero Salt.MR.GEH_min_implies_pointwise_at
  Salt.MR.lambdaChiSummatory_of_carve_and_principal_at Salt.MR.doorFuseFrame_pool'_of_gates_decay_at
  Salt.MR.doorFuseFrame_pool'_of_gates_decay_gk_at Salt.MR.doorFuseFrame_pool'_of_gates_decay_L_at
  Salt.MR.doorFuseFrame_pool'_of_gates_decay_L_gk_at Salt.MR.regimeShrinkX_stride_b9_at
  Salt.MR.regimeShrinkX_stride_L_at Salt.MR.gP1_at_socketBase_at Salt.MR.gP1_at_socketBase_gk_at
  Salt.MR.gP1_at_socketBase_L_at Salt.MR.gP1_at_socketBase_L_gk_at
  Salt.MR.flat_capstone_uniform_win_at Salt.MR.flat_capstone_uniform_win_ceiling_at
