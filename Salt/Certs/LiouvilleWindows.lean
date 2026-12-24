/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.DoorOrderWitnesses
import Salt.MR.DoorReceipt
import Salt.MR.FlatDoorAllGrades

/-!
# COMPREHENSIBILITY CERTIFICATE — Liouville's function in short windows

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
`Salt.MR.flatDoorAllGradesW_holds` (`Salt/MR/FlatDoorAllGrades.lean`) and
`Salt.MR.mrtUniformityXi_holds_flat` (`Salt/MR/DoorReceipt.lean`).

## WHAT IT SAYS
Liouville's function is `λ(n) = (−1)^{Ω(n)}`. The sum of its values at the `H` numbers after `n`
is at most `H` in absolute value. **For every `ρ > 0` and every `N` there are an `H₀ ≥ N` and a
range `y < n ≤ x` such that, for every length `H` from `H₀` to `H₀²`, the mean of
`(λ(n+1) + … + λ(n+H))²`, with the weights `1/n`, is at most `ρH²`**
(`cert_liouville_short_windows_mean_square`). The windows are short beside `n`: `H₀ ≥ 4·10⁶` and
`y ≥ 8 · 16^⌊H₀²/250000⌋`, so `H < 100000 · log n`. The range is long: `x ≥ 2y`.

`cert_liouville_twisted_windows` twists the sum by a frequency `k/H`. For every `N` there are, on
a range of its own, lengths `H₀ ≥ N` and `H₁ ≥ H₀²` such that, for `H₀ ≤ H ≤ H₁`, the mean of
`|∑_{j=1}^{H} λ(n + j) e^{−2πijk/H}|` is at most `H/915` at each frequency `k/H` at which the
primes `p` of `(ε²H/2, ε²H]` have a large sum: `|∑ 1/p · e^{−2πipk/H}|` is at least `ε²/log H`.
The number `ε` lies between `1/500` and `1/2`.
In the proof the frequency `k = 0` is one of these; the statement does not say so. It gives
`cert_liouville_short_windows`, which has no condition on the frequency.

## WHAT IT DOES NOT SAY
* **Not every `x`.** For each `ρ` and `N` there is one range of `n` and one interval of lengths.
  The range may depend on `ρ`, and nothing bounds `H₀`, `y` or `x` from above.
* **`1/915` is one number.** Only the first theorem has every `ρ > 0`, and it has no twist.
* **Nothing at the other frequencies**, and nothing about the largest value over the frequencies
  inside the mean.

## DIRECTION (rule 3)
**Less** than the landed theorems. Both give a regime `R` (`ChowlaRegime`) with more
conditions than the ones named here. Left out, among others: `8 · H₁ · (log H₁)² ≤ x/ω`, a lower
bound for `log ω`, a tower of lengths between `H₀` and `H₁` (of which `H₁ ≥ H₀²` is kept), and
that `H₀` is a given function of a real number `A`. The first landed theorem bounds the sum of the
mean squares over all the frequencies with a large sum over primes, for every rational `ε` in
`(0, 1/500]`; the certificate keeps the frequency 0 and `ε = 1/500`. The second has
`√(1/837782) < 1/915`. The frequency 0 has a large sum by `Salt.MR.crownNV_zero_mem_bigXi`.

## WITNESS (rule 6)
There is no hypothesis but `ρ > 0`; `cert_liouville_short_windows_mean_square_applied` takes
`ρ = 1/(k + 1)` and has none. The condition on the frequency in the twisted theorem is met
at `k = 0` in the regime of the proof, which is what `cert_liouville_short_windows` uses.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

open Finset

namespace Salt.Certs

open Salt.Entropy.Chowla Salt.MR

/-- The mean over the window measure, written as a weighted sum. -/
private theorem sum_of_integral_le {x ω : ℕ} (hω : 2 ≤ ω) (hx : 2 ≤ x) {f : ℕ → ℝ} {B : ℝ}
    (h : ∫ n, f n ∂(logMeasure x ω) ≤ B) :
    ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ) * f n ≤ B * ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ) := by
  have hlt : x / ω < x := Nat.div_lt_self (by omega) (by omega)
  have hpos : 0 < ∑ n ∈ Ioc (x / ω) x, (n : ℝ)⁻¹ :=
    sum_pos (fun n hn =>
      inv_pos.mpr (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)))
      ⟨x, mem_Ioc.mpr ⟨hlt, le_rfl⟩⟩
  rw [integral_logMeasure_eq, inv_mul_le_iff₀ hpos] at h
  simp only [one_div]
  calc ∑ n ∈ Ioc (x / ω) x, (n : ℝ)⁻¹ * f n
      = ∑ n ∈ Ioc (x / ω) x, f n * (n : ℝ)⁻¹ := sum_congr rfl fun n _ => mul_comm _ _
    _ ≤ (∑ n ∈ Ioc (x / ω) x, (n : ℝ)⁻¹) * B := h
    _ = B * ∑ n ∈ Ioc (x / ω) x, (n : ℝ)⁻¹ := mul_comm _ _

/-- The window sum at the frequency `−k/H`, with `j` from `1` to `H`. -/
private theorem windowExpSum_eq (H n k : ℕ) :
    windowExpSum H n (-(k : ℝ) / (H : ℝ))
      = ∑ j ∈ Icc 1 H, (ArithmeticFunction.liouville (n + j) : ℂ)
          * Complex.exp (-(2 * Real.pi * Complex.I * j * k / H)) := by
  refine (Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    ((ArithmeticFunction.liouville (n + i + 1) : ℤ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ)
      * Complex.I * ((-(k : ℝ) / (H : ℝ) : ℝ) : ℂ) * ((i : ℂ) + 1))) H).trans ?_
  rw [show Icc 1 H = Ico 1 (H + 1) from by ext; simp [Nat.lt_succ_iff], sum_Ico_eq_sum_range]
  refine sum_congr (by simp) fun i _ => ?_
  rw [show n + (1 + i) = n + i + 1 from by ring]
  congr 2
  push_cast
  ring

/-- The sum over the primes of the window, at the frequency `−k/H`. -/
private theorem expSum_eq (ε : ℚ) (H k : ℕ) :
    expSum ε H (-(k : ℝ) / (H : ℝ))
      = ∑ p ∈ Iic ⌊ε ^ 2 * (H : ℚ)⌋₊ with Nat.Prime p ∧ ε ^ 2 * (H : ℚ) / 2 < (p : ℚ),
          1 / (p : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * p * k / H)) := by
  refine (Finset.sum_coe_sort (primeWindow ε H) (fun p : ℕ => 1 / (p : ℂ)
    * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(k : ℝ) / (H : ℝ) : ℝ) : ℂ)
      * (p : ℂ)))).trans ?_
  refine sum_congr rfl fun p _ => ?_
  congr 2
  push_cast
  ring

/-- The untwisted sum is the window sum at the frequency `0`. -/
private theorem abs_sum_eq (H n : ℕ) :
    |∑ j ∈ Icc 1 H, (ArithmeticFunction.liouville (n + j) : ℝ)|
      = ‖windowExpSum H n (-((0 : ℕ) : ℝ) / (H : ℝ))‖ := by
  rw [windowExpSum_eq, ← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  exact sum_congr rfl fun j _ => by simp

/-- The lengths of a regime reach from `H₋` to its square: each of the `J` steps of the tower
multiplies by `8` at least, and there are more than `log 2 · log H₋` steps. -/
private theorem sq_Hlo_le_Hhi (R : ChowlaRegime) : R.Hlo ^ 2 ≤ R.Hhi := by
  have hB : (4000000 : ℝ) ≤ (R.Hlo : ℝ) := by exact_mod_cast R.hHlo_floor
  have hBpos : (0 : ℝ) < (R.Hlo : ℝ) := by linarith
  have hfl : ∀ j, 4000000 ≤ chowlaTower R.C0 R.a R.Hlo j := fun j =>
    R.hHlo_floor.trans (chowlaTower_ge R j)
  have hstep : ∀ j, 8 * chowlaTower R.C0 R.a R.Hlo j ≤ chowlaTower R.C0 R.a R.Hlo (j + 1) := by
    intro j
    obtain ⟨h1, h2⟩ := tower_log_bounds (hfl j)
    have hC : (2 : ℝ) ≤ (R.C0 : ℝ) := by exact_mod_cast R.hC0
    have h3 : (30 : ℝ) ≤ (R.C0 : ℝ) * Real.log (chowlaTower R.C0 R.a R.Hlo j : ℝ) := by
      nlinarith
    have h4 := mul_le_mul h3 h2 (by norm_num) (by linarith)
    rw [chowlaTower_succ, mul_comm 8]
    refine Nat.mul_le_mul_left _ (Nat.le_floor ?_)
    push_cast
    linarith
  have hpow : ∀ j, 8 ^ j * R.Hlo ≤ chowlaTower R.C0 R.a R.Hlo j := by
    intro j
    induction j with
    | zero => simpa using chowlaTower_ge R 0
    | succ j ih =>
      calc 8 ^ (j + 1) * R.Hlo = 8 * (8 ^ j * R.Hlo) := by ring
        _ ≤ 8 * chowlaTower R.C0 R.a R.Hlo j := Nat.mul_le_mul_left _ ih
        _ ≤ _ := hstep j
  have hL : 15 ≤ Real.log (R.Hlo : ℝ) := (tower_log_bounds R.hHlo_floor).1
  have hterm : ∀ j ∈ Finset.range R.J, 1 / (2 * Real.log (chowlaTower R.C0 R.a R.Hlo j : ℝ)
      * Real.log (Real.log (Real.log (chowlaTower R.C0 R.a R.Hlo j : ℝ))))
        ≤ 1 / Real.log (R.Hlo : ℝ) := by
    intro j _
    obtain ⟨h1, h2⟩ := tower_log_bounds (hfl j)
    have h3 : Real.log (R.Hlo : ℝ) ≤ Real.log (chowlaTower R.C0 R.a R.Hlo j : ℝ) :=
      Real.log_le_log hBpos (by exact_mod_cast chowlaTower_ge R j)
    have h4 := mul_le_mul_of_nonneg_left h2
      (by linarith : 0 ≤ 2 * Real.log (chowlaTower R.C0 R.a R.Hlo j : ℝ))
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hdrop : towerDropSum R.C0 R.a R.Hlo R.J ≤ R.J * (1 / Real.log (R.Hlo : ℝ)) := by
    unfold towerDropSum
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hJ : Real.log 2 * Real.log (R.Hlo : ℝ) < R.J := by
    have h := R.hJcon.trans_le hdrop
    rwa [mul_one_div, lt_div_iff₀ (by linarith)] at h
  have h2 := Real.log_two_gt_d9
  have h8 : R.Hlo ≤ 8 ^ R.J := by
    have h3 : Real.log (R.Hlo : ℝ) ≤ Real.log ((8 : ℝ) ^ R.J) := by
      have h4 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      have h5 : 1 ≤ 3 * (Real.log 2 * Real.log 2) := by nlinarith
      rw [Real.log_pow, h4]
      calc Real.log (R.Hlo : ℝ)
          ≤ 3 * (Real.log 2 * Real.log 2) * Real.log (R.Hlo : ℝ) :=
            le_mul_of_one_le_left (by linarith) h5
        _ = Real.log 2 * Real.log (R.Hlo : ℝ) * (3 * Real.log 2) := by ring
        _ ≤ R.J * (3 * Real.log 2) := mul_le_mul_of_nonneg_right hJ.le (by linarith)
    exact_mod_cast (Real.log_le_log_iff hBpos (by positivity)).mp h3
  calc R.Hlo ^ 2 = R.Hlo * R.Hlo := sq _
    _ ≤ 8 ^ R.J * R.Hlo := Nat.mul_le_mul_right _ h8
    _ ≤ chowlaTower R.C0 R.a R.Hlo R.J := hpow _
    _ ≤ R.Hhi := R.hfit

/-- A floor under the design number `A` is a floor under `H₋`. -/
private theorem floor_le {N F : ℕ} {A : ℝ} {R : ChowlaRegime} (hA : max (N : ℝ) (F : ℝ) ≤ A)
    (hlog : 3.2 * A ≤ Real.log (Real.log (R.Hlo : ℝ))) : N ≤ R.Hlo ∧ F ≤ R.Hlo := by
  have hfl : max (N : ℝ) (F : ℝ) ≤ (R.Hlo : ℝ) := by
    have h0 : (0 : ℝ) ≤ (R.Hlo : ℝ) := Nat.cast_nonneg _
    have h4 : (1 : ℝ) < (R.Hlo : ℝ) := by
      have := R.hHlo_floor
      exact_mod_cast (by omega : 1 < R.Hlo)
    have h1 : Real.log (Real.log (R.Hlo : ℝ)) ≤ Real.log (R.Hlo : ℝ) :=
      Real.log_le_self (Real.log_pos h4).le
    have h2 : Real.log (R.Hlo : ℝ) ≤ (R.Hlo : ℝ) := Real.log_le_self h0
    have h5 : (0 : ℝ) ≤ A := (Nat.cast_nonneg N).trans ((le_max_left _ _).trans hA)
    linarith
  exact ⟨by exact_mod_cast (le_max_left _ _).trans hfl,
    by exact_mod_cast (le_max_right _ _).trans hfl⟩

/-- The landed theorem with its names opened, and with `0 ∈ Ξ_H`. -/
private theorem windows_core (N : ℕ) :
    ∃ (ε : ℚ) (H₀ H₁ x ω : ℕ), 1 / 500 ≤ ε ∧ ε ≤ 1 / 2 ∧ N ≤ H₀ ∧ 4000000 ≤ H₀ ∧
      H₀ ^ 2 ≤ H₁ ∧ 2 ≤ ω ∧ 8 * (4 ^ ⌊ε ^ 2 * (H₁ : ℚ)⌋₊) ^ 2 * ω ≤ x ∧
      ∀ H ∈ Icc H₀ H₁, ∀ k < H,
        ((ε : ℝ) ^ 2 / Real.log H ≤ ‖expSum ε H (-(k : ℝ) / (H : ℝ))‖ →
          ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ) * ‖windowExpSum H n (-(k : ℝ) / (H : ℝ))‖
            ≤ H / 915 * ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ)) ∧
        (ε : ℝ) ^ 2 / Real.log H ≤ ‖expSum ε H (-((0 : ℕ) : ℝ) / (H : ℝ))‖ := by
  obtain ⟨F, hF⟩ := crownNV_zero_mem_bigXi
  obtain ⟨ε, A, -, hε, -, hNA, R, rfl, -, hlog, δ, -, hδ, hdoor⟩ :=
    mrtUniformityXi_holds_flat (max (N : ℝ) (F : ℝ))
  obtain ⟨hN, hF'⟩ := floor_le hNA hlog
  have h915 : δ ≤ 1 / 915 := hδ.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hfloor := R.hHlo_floor
  refine ⟨R.eps, R.Hlo, R.Hhi, R.x, R.ω, hε, R.heps1, hN, hfloor, sq_Hlo_le_Hhi R, R.hω, ?_, ?_⟩
  · have := R.hPHheadroom
    exact_mod_cast this
  intro H hH k hk
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hH
  haveI : NeZero H := ⟨by omega⟩
  constructor
  · intro hbig
    have hval : ((k : ZMod H)).val = k := ZMod.val_cast_of_lt hk
    have hmem : (k : ZMod H) ∈ bigXi R.eps H := by rw [mem_bigXi, hval]; exact hbig
    have h := hdoor H hlo hhi _ hmem
    rw [hval] at h
    refine sum_of_integral_le R.hω R.hx (h.trans ?_)
    calc δ * (H : ℝ) ≤ 1 / 915 * (H : ℝ) := mul_le_mul_of_nonneg_right h915 (Nat.cast_nonneg _)
      _ = H / 915 := by ring
  · have h0 := hF R.eps H (hF'.trans hlo) (sqrt_le_window_at R hlo hhi) (by
      have h1 : (R.eps : ℝ) ≤ 1 / 2 := by
        have h3 : (R.eps : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr R.heps1
        simpa using h3
      have h2 : (0 : ℝ) < (R.eps : ℝ) := by exact_mod_cast R.heps
      nlinarith)
    rw [mem_bigXi, ZMod.val_zero] at h0
    exact h0

/-- **The mean square of Liouville's function in short windows is at most any given `ρ > 0` times
`H²`, on ranges that may depend on `ρ`.** For every `ρ > 0` and every `N` there are
`H₀ ≥ max(N, 4·10⁶)`, `y ≥ 8 · 16^⌊H₀²/250000⌋` and `x ≥ 2y` such
that, for every `H` with `H₀ ≤ H ≤ H₀²`, the mean over `y < n ≤ x`, with the weights `1/n`, of
`(∑_{j=1}^{H} λ(n + j))²` is at most `ρH²`. -/
theorem cert_liouville_short_windows_mean_square (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) :
    ∃ H₀ y x : ℕ, N ≤ H₀ ∧ 4000000 ≤ H₀ ∧ 8 * 16 ^ (H₀ ^ 2 / 250000) ≤ y ∧ 2 * y ≤ x ∧
      ∀ H ∈ Icc H₀ (H₀ ^ 2),
        ∑ n ∈ Ioc y x, 1 / (n : ℝ)
            * (∑ j ∈ Icc 1 H, (ArithmeticFunction.liouville (n + j) : ℝ)) ^ 2
          ≤ ρ * H ^ 2 * ∑ n ∈ Ioc y x, 1 / (n : ℝ) := by
  obtain ⟨F, hF⟩ := crownNV_zero_mem_bigXi
  obtain ⟨A, -, hA, R, heps, -, hlog, hdoor⟩ :=
    flatDoorAllGradesW_holds (1 / 500) (by norm_num) le_rfl ρ hρ (max (N : ℝ) (F : ℝ))
  obtain ⟨hN, hF'⟩ := floor_le hA hlog
  have hsq := sq_Hlo_le_Hhi R
  have hω := R.hω
  refine ⟨R.Hlo, R.x / R.ω, R.x, hN, R.hHlo_floor, ?_,
    (Nat.mul_le_mul_right _ hω).trans (Nat.mul_div_le _ _), fun H hH => ?_⟩
  · have hfl : R.Hlo ^ 2 / 250000 ≤ ⌊R.eps ^ 2 * (R.Hhi : ℚ)⌋₊ := by
      refine Nat.le_floor ?_
      calc ((R.Hlo ^ 2 / 250000 : ℕ) : ℚ) ≤ ((R.Hlo ^ 2 : ℕ) : ℚ) / ((250000 : ℕ) : ℚ) :=
            Nat.cast_div_le
        _ ≤ (R.Hhi : ℚ) / ((250000 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hsq) (Nat.cast_nonneg _)
        _ = R.eps ^ 2 * (R.Hhi : ℚ) := by rw [heps]; push_cast; ring
    have hPH : 8 * (4 ^ ⌊R.eps ^ 2 * (R.Hhi : ℚ)⌋₊) ^ 2 * R.ω ≤ R.x := by
      have := R.hPHheadroom
      exact_mod_cast this
    have h16 : ∀ k : ℕ, 16 ^ k = (4 ^ k) ^ 2 := fun k => by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [Nat.le_div_iff_mul_le (by omega), h16]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hfl) 2))).trans hPH
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hH
  have hfloor := R.hHlo_floor
  have hH0 : 0 < H := by omega
  haveI : NeZero H := ⟨hH0.ne'⟩
  have h0 : (0 : ZMod H) ∈ bigXi R.eps H :=
    hF R.eps H (hF'.trans hlo) (sqrt_le_window_at R hlo (hhi.trans hsq)) (by rw [heps]; norm_num)
  have h1 := (single_le_sum (f := fun ξ : ZMod H => (1 / (H : ℝ) ^ 2)
      * ∫ n, ‖windowExpSum H n (-(ξ.val : ℝ) / (H : ℝ))‖ ^ 2 ∂(logMeasure R.x R.ω))
    (fun ξ _ => mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun n => by positivity))
    h0).trans (hdoor H hlo (hhi.trans hsq))
  simp only [ZMod.val_zero] at h1
  have hHpos : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
  rw [one_div, inv_mul_le_iff₀ hHpos, mul_comm] at h1
  have h3 := sum_of_integral_le hω R.hx h1
  simp only [← abs_sum_eq, sq_abs] at h3
  exact h3

/-- `cert_liouville_short_windows_mean_square` at `ρ = 1/(k + 1)`: no hypothesis is left. -/
theorem cert_liouville_short_windows_mean_square_applied (k N : ℕ) :
    ∃ H₀ y x : ℕ, N ≤ H₀ ∧ 4000000 ≤ H₀ ∧ 8 * 16 ^ (H₀ ^ 2 / 250000) ≤ y ∧ 2 * y ≤ x ∧
      ∀ H ∈ Icc H₀ (H₀ ^ 2),
        ∑ n ∈ Ioc y x, 1 / (n : ℝ)
            * (∑ j ∈ Icc 1 H, (ArithmeticFunction.liouville (n + j) : ℝ)) ^ 2
          ≤ 1 / ((k : ℝ) + 1) * H ^ 2 * ∑ n ∈ Ioc y x, 1 / (n : ℝ) :=
  cert_liouville_short_windows_mean_square (1 / ((k : ℝ) + 1)) (by positivity) N

/-- **Liouville's function in short windows, twisted.** For every `N` there are `ε` in
`[1/500, 1/2]`, lengths `H₀ ≥ max(N, 4·10⁶)` and `H₁ ≥ H₀²`, and a range `x/ω < n ≤ x` with
`ω ≥ 2` and `8 · (4^⌊ε²H₁⌋)² · ω ≤ x` such that, for every `H` with `H₀ ≤ H ≤ H₁` and every
`k < H` with `|∑_{ε²H/2 < p ≤ ε²H} e^{−2πipk/H}/p| ≥ ε²/log H`, the mean over `n`, with the
weights `1/n`, of `|∑_{j=1}^{H} λ(n + j) e^{−2πijk/H}|` is at most `H/915`. -/
theorem cert_liouville_twisted_windows (N : ℕ) :
    ∃ (ε : ℚ) (H₀ H₁ x ω : ℕ), 1 / 500 ≤ ε ∧ ε ≤ 1 / 2 ∧ N ≤ H₀ ∧ 4000000 ≤ H₀ ∧
      H₀ ^ 2 ≤ H₁ ∧ 2 ≤ ω ∧ 8 * (4 ^ ⌊ε ^ 2 * (H₁ : ℚ)⌋₊) ^ 2 * ω ≤ x ∧
      ∀ H ∈ Icc H₀ H₁, ∀ k < H,
        (ε : ℝ) ^ 2 / Real.log H
            ≤ ‖∑ p ∈ Iic ⌊ε ^ 2 * (H : ℚ)⌋₊ with Nat.Prime p ∧ ε ^ 2 * (H : ℚ) / 2 < (p : ℚ),
                1 / (p : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * p * k / H))‖ →
          ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ)
              * ‖∑ j ∈ Icc 1 H, (ArithmeticFunction.liouville (n + j) : ℂ)
                  * Complex.exp (-(2 * Real.pi * Complex.I * j * k / H))‖
            ≤ H / 915 * ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ) := by
  obtain ⟨ε, H₀, H₁, x, ω, h1, h2, h3, h7, h4, h5, h6, h⟩ := windows_core N
  refine ⟨ε, H₀, H₁, x, ω, h1, h2, h3, h7, h4, h5, h6, fun H hH k hk hb => ?_⟩
  have := (h H hH k hk).1 (by rw [expSum_eq]; exact hb)
  simpa only [windowExpSum_eq] using this

/-- **Liouville's function in short windows.** For every `N` there are `ε` in `[1/500, 1/2]`,
lengths `H₀ ≥ max(N, 4·10⁶)` and `H₁ ≥ H₀²`, and a range `x/ω < n ≤ x` with `ω ≥ 2` and
`8 · (4^⌊ε²H₁⌋)² · ω ≤ x` such that, for every `H` with `H₀ ≤ H ≤ H₁`,
the mean over `n`, with the weights `1/n`, of `|∑_{j=1}^{H} λ(n + j)|` is at most `H/915`. -/
theorem cert_liouville_short_windows (N : ℕ) :
    ∃ (ε : ℚ) (H₀ H₁ x ω : ℕ), 1 / 500 ≤ ε ∧ ε ≤ 1 / 2 ∧ N ≤ H₀ ∧ 4000000 ≤ H₀ ∧
      H₀ ^ 2 ≤ H₁ ∧ 2 ≤ ω ∧ 8 * (4 ^ ⌊ε ^ 2 * (H₁ : ℚ)⌋₊) ^ 2 * ω ≤ x ∧
      ∀ H ∈ Icc H₀ H₁,
        ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ)
            * |∑ j ∈ Icc 1 H, (ArithmeticFunction.liouville (n + j) : ℝ)|
          ≤ H / 915 * ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ) := by
  obtain ⟨ε, H₀, H₁, x, ω, h1, h2, h3, h7, h4, h5, h6, h⟩ := windows_core N
  refine ⟨ε, H₀, H₁, x, ω, h1, h2, h3, h7, h4, h5, h6, fun H hH => ?_⟩
  have hH0 : 0 < H := by have := (mem_Icc.mp hH).1; omega
  obtain ⟨ha, hb⟩ := h H hH 0 hH0
  have h8 := ha hb
  simp only [← abs_sum_eq] at h8
  exact h8

end Salt.Certs
