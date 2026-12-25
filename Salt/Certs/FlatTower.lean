/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Entropy.Chowla.TowerShape

/-!
# COMPREHENSIBILITY CERTIFICATE — how far the flat tower has to climb

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified, all in
`Salt.Entropy.Chowla`: `towerDropSumFlat_ge_log_ratio`, `towerDropSumFlat_le_log_ratio_mul`,
`towerFlat_crossing_exists`, `towerFlat_width_ge`, `towerFlat_width_le`, `towerShape_width_ge`.

## WHAT IT SAYS, in one sentence
**Start at `H_0`, large against `A ≥ 1`, multiply `H` at every step by about `m = 2A·log H`, and
collect `1/m` for the step: to collect `log 2` in all, `log m` has to grow by a factor of about
`4^A`.**

This is the price of the entropy decrement argument in this library: a scale `H` is given up at
every step, a step of size `m` brings `1/m`, and the argument ends when more than `log 2` has been
collected. Since `log m = log(2A) + log log H` and `log(2A) > 0`, `log log H` grows by at least the
same factor as `log m`, and by much more when `log(2A)` is large against `log log H_0`.

`cert_tower_any_schedule` says that larger steps do not help: with `m_j = 2·φ_j·log H_j` and any
`φ_j ≥ A`, `log(2A·log H_j)` has to grow by a factor of at least `4^{(20/21)A}`.

## WHAT IT DOES NOT SAY
* **Nothing about `λ` or about entropy.** It is a statement about one sequence of integers.
* **The two sides do not meet.** The factor is at least `4^{(20/21)A}` and at most `(21/20)·4^A`,
  and the ratio of the two grows with `A`.
* **No number of steps.** The theorem says that `log 2` is reached, not when.

## DIRECTION (rule 3)
**The same inequalities**, in one statement. The landed theorems write `c + λ_j` with `c = log(2A)`
and `λ_j = log log H_j`; that is `log m_j`. Their potential `w_j = log(c + λ_j)` is `log log m_j`,
and the difference of two of its values is written as the logarithm of a quotient. The first `J` is
the landed `towerFlatJmin`. The starting scale of the tower is `H_0`, with no factor in front.
`cert_tower_any_schedule` is `towerShape_width_ge` in the same words.

## WITNESS (rule 6)
Kind: **satisfiability**, `cert_flat_tower_witness`: `A = 1` and `H_0 = 2^k`, for any `k ≥ 2048`,
meet the conditions on the start. The rest of the hypotheses define `H`, `m` and `S` step by step.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Finset Salt.Entropy.Chowla

/-- **The tower with step `⌊2A·log H⌋`.** Let `A ≥ 1`, let `H_0 ≥ 4·10⁶`, and let
`H_{j+1} = H_j·⌊m_j⌋` with `m_j = 2A·log H_j`. Put `S_J = ∑_{j < J} 1/m_j`, and suppose that
`100·log m_0 ≤ log H_0`. Then
1. for every `J`, `S_J` lies between `R_J` and `(21/20)·R_J`, where
   `R_J = log(log m_J / log m_0)/(2A)`;
2. `S_J` is above `log 2` for some `J`;
3. for every such `J`, `log m_J ≥ 4^{(20/21)A}·log m_0`;
4. at the first such `J`, `log m_J ≤ (21/20)·4^A·log m_0`. -/
theorem cert_flat_tower {A : ℝ} (hA : 1 ≤ A) {H : ℕ → ℕ} {m S : ℕ → ℝ}
    (h0 : 4000000 ≤ H 0) (hstep : ∀ j, H (j + 1) = H j * ⌊m j⌋₊)
    (hm : ∀ j, m j = 2 * A * Real.log (H j)) (hS : ∀ J, S J = ∑ j ∈ range J, 1 / m j)
    (hfloor : 100 * Real.log (m 0) ≤ Real.log (H 0)) :
    (∀ J, Real.log (Real.log (m J) / Real.log (m 0)) / (2 * A) ≤ S J ∧
      S J ≤ 21 / 20 * (Real.log (Real.log (m J) / Real.log (m 0)) / (2 * A))) ∧
    (∃ J, Real.log 2 < S J) ∧
    (∀ J, Real.log 2 < S J → 4 ^ (20 / 21 * A) * Real.log (m 0) ≤ Real.log (m J)) ∧
    ∀ J, Real.log 2 < S J → (∀ i < J, S i ≤ Real.log 2) →
      Real.log (m J) ≤ 21 / 20 * 4 ^ A * Real.log (m 0) := by
  have hH : ∀ j, H j = chowlaTowerFlat A 1 (H 0) j := by
    intro j
    induction j with
    | zero => rw [chowlaTowerFlat_zero, one_mul]
    | succ j ih => rw [hstep, hm, chowlaTowerFlat_succ, ← ih]
  have hL : ∀ j, towerLF A (H 0) j = Real.log (H j) := fun j => by rw [towerLF, ← hH]
  have hlog : ∀ j, Real.log (m j) = flatC A + towerLamF A (H 0) j := fun j => by
    have hp := towerLF_pos hA h0 j
    rw [hm, flatC, towerLamF, hL, Real.log_mul (by positivity) (by rw [← hL]; exact hp.ne')]
  have hpos : ∀ j, 0 < Real.log (m j) := fun j => by
    rw [hlog]
    linarith [flatC_pos hA, towerLamF_ge_two hA h0 j]
  have hSe : ∀ J, S J = towerDropSumFlat A 1 (H 0) J := fun J => by
    rw [hS, towerDropSumFlat]
    exact sum_congr rfl fun j _ => by rw [hm, ← hH]
  have hfl : 100 * (flatC A + Real.log (Real.log (H 0 : ℝ))) ≤ Real.log (H 0 : ℝ) := by
    rw [← towerLamF_zero A (H 0), ← hlog]
    exact hfloor
  have hW : ∀ J, 1 / (2 * A) * (towerWF A (H 0) J - towerWF A (H 0) 0)
      = Real.log (Real.log (m J) / Real.log (m 0)) / (2 * A) := fun J => by
    rw [towerWF, towerWF, ← hlog, ← hlog, Real.log_div (hpos J).ne' (hpos 0).ne',
      one_div_mul_eq_div]
  refine ⟨fun J => ?_, ?_, fun J hJ => ?_, fun J hJ hmin => ?_⟩
  · rw [hSe, ← hW]
    exact ⟨towerDropSumFlat_ge_log_ratio hA h0 hfl J,
      towerDropSumFlat_le_log_ratio_mul hA h0 hfl J⟩
  · obtain ⟨J, hJ⟩ := towerFlat_crossing_exists hA h0 hfl
    exact ⟨J, hSe J ▸ hJ⟩
  · rw [hSe] at hJ
    rw [hlog, hlog, mul_comm]
    exact towerFlat_width_ge hA h0 hfl hJ
  · have hJc : Real.log 2 < towerDropSumFlat A 1 (H 0) J := hSe J ▸ hJ
    have hJ' : towerFlatJmin A 1 (H 0) = J := by
      refine le_antisymm (Nat.sInf_le hJc) (not_lt.mp fun hlt => ?_)
      exact absurd (towerFlatJmin_spec hA h0 hfl) (not_lt.mpr (hSe _ ▸ hmin _ hlt))
    have h := towerFlat_width_le hA h0 hfl
    rw [hJ', ← hlog, ← hlog] at h
    rw [mul_assoc]
    exact h

/-- **No schedule of steps pays less.** Let the step be `⌊m_j⌋` with `m_j = 2·φ_j·log H_j`, where
the `φ_j ≥ A ≥ 1` may be chosen in any way, one for each step. Let `H_0 ≥ 4·10⁶` with
`100·log(2A·log H_0) ≤ log H_0`. If `S_J = ∑_{j < J} 1/m_j` is above `log 2`, then
`log(2A·log H_J) ≥ 4^{(20/21)A}·log(2A·log H_0)`. For `φ_j = A` this is part 3 of
`cert_flat_tower`. -/
theorem cert_tower_any_schedule {A : ℝ} (hA : 1 ≤ A) {φ : ℕ → ℝ} (hφ : ∀ j, A ≤ φ j)
    {H : ℕ → ℕ} {m S : ℕ → ℝ} (h0 : 4000000 ≤ H 0) (hstep : ∀ j, H (j + 1) = H j * ⌊m j⌋₊)
    (hm : ∀ j, m j = 2 * φ j * Real.log (H j)) (hS : ∀ J, S J = ∑ j ∈ range J, 1 / m j)
    (hfloor : 100 * Real.log (2 * A * Real.log (H 0)) ≤ Real.log (H 0)) {J : ℕ}
    (hJ : Real.log 2 < S J) :
    4 ^ (20 / 21 * A) * Real.log (2 * A * Real.log (H 0)) ≤ Real.log (2 * A * Real.log (H J)) := by
  have hH : ∀ j, H j = chowlaTowerShape φ (H 0) j := by
    intro j
    induction j with
    | zero => rw [chowlaTowerShape_zero]
    | succ j ih => rw [hstep, hm, chowlaTowerShape_succ_raw, ← ih]
  have hL : ∀ j, towerLS φ (H 0) j = Real.log (H j) := fun j => by rw [towerLS, ← hH]
  have hmono : ∀ j, H 0 ≤ H j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have h1 : (1 : ℝ) ≤ Real.log (H j) := by
        have h4 : (4000000 : ℝ) ≤ H j := by exact_mod_cast h0.trans ih
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      have hm1 : 1 ≤ ⌊m j⌋₊ := by
        rw [Nat.one_le_floor_iff, hm]
        nlinarith [hφ j]
      rw [hstep]
      exact ih.trans (Nat.le_mul_of_pos_right _ hm1)
  have hlog : ∀ j, Real.log (2 * A * Real.log (H j)) = flatC A + towerLamS φ (H 0) j := fun j => by
    have h4 : (4000000 : ℝ) ≤ H j := by exact_mod_cast h0.trans (hmono j)
    rw [flatC, towerLamS, hL, Real.log_mul (by positivity) (Real.log_pos (by linarith)).ne']
  have hSe : S J = towerDropSumShape φ (H 0) J := by
    rw [hS, towerDropSumShape]
    exact sum_congr rfl fun j _ => by rw [hm, hL]
  have hfl : 100 * (flatC A + Real.log (Real.log (H 0 : ℝ))) ≤ Real.log (H 0 : ℝ) := by
    have h := hlog 0
    rw [towerLamS, hL] at h
    rw [← h]
    exact hfloor
  rw [hSe] at hJ
  rw [hlog, hlog, mul_comm]
  exact towerShape_width_ge hA hφ h0 hfl hJ

/-- **The condition on `H_0` can be met**: for `A = 1`, `H_0 = 2^k` is large enough for every
`k ≥ 2048`. -/
theorem cert_flat_tower_witness (k : ℕ) (hk : 2048 ≤ k) :
    4000000 ≤ 2 ^ k ∧
      100 * Real.log (2 * 1 * Real.log ((2 ^ k : ℕ) : ℝ)) ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have hk' : (2048 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 22 ≤ k by omega)), ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  -- `log y ≤ y/2048 + 11·log 2 − 1` at `y = 2k·log 2`
  have h11 : Real.log 2048 = 11 * Real.log 2 := by
    rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hkl : 2048 * Real.log 2 ≤ k * Real.log 2 := mul_le_mul_of_nonneg_right hk' (by linarith)
  have hy : 0 < 2 * 1 * (k * Real.log 2) := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hy (show (0 : ℝ) < 2048 by norm_num))
  rw [Real.log_div hy.ne' (by norm_num), h11] at h
  generalize Real.log (2 * 1 * (k * Real.log 2)) = l at h ⊢
  linarith

end Salt.Certs
