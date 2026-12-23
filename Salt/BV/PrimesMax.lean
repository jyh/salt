/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.BV.DispersionMax
import Salt.BV.PsiToPiCoreHolds

/-!
# Bombieri–Vinogradov for `π` with the maximum over `y ≤ x` inside the sum, from Siegel–Walfisz

`hasLevel_half_of_siegelWalfisz` bounds `∑_{q ≤ Q} max_a |π(x;q,a) − π(x)/φ(q)|`, at the one cutoff
`x`. `DispersionMax.lean` has the maximum over `y ≤ x` inside the sum for `ψ`. The step to `π` is
partial summation at each modulus: `maxDiscrepancy_le_split` bounds the discrepancy of `π` at `y` by
a weighted sum of the discrepancies of `ψ` at the cutoffs up to `y`. The weights add up to at most
`2`, and each of these discrepancies is at most the maximum over all cutoffs up to `x`.

* `maxDiscrepancy_le_dispDiscMax`: the bound at one modulus.
* `pi_BV_choice_of_siegelWalfisz`: the sum over `q`, for every choice of a `y_q ≤ x`.

`Salt/SW/BombieriVinogradovMax.lean` discharges the hypothesis.
-/

namespace Salt.BV

open Finset Salt.LS Salt.Maynard

/-- `0 ≤ dispDiscMax x q`: it is at least the value at the cutoff `0`. -/
lemma dispDiscMax_nonneg (x q : ℕ) : 0 ≤ dispDiscMax x q :=
  le_trans (dispDisc_nonneg 0 q)
    (Finset.le_sup' (fun y => dispDisc y q) (Finset.mem_range.mpr (Nat.succ_pos x)))

/-- **One modulus.** For `y ≤ x` the discrepancy of `π` at `y` is at most twice the maximum over the
cutoffs up to `x` of the discrepancy of `ψ`, plus the `ω(q)/φ(q)` conversion and `2√x` for the prime
powers. -/
lemma maxDiscrepancy_le_dispDiscMax {x y q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) (hy : y ≤ x) :
    maxDiscrepancy y q ≤ 2 * dispDiscMax x q
      + (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2)
      + 2 * Real.sqrt x := by
  have hD0 := dispDiscMax_nonneg x q
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hωφ : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) / (q.totient : ℝ) := by positivity
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  rcases Nat.lt_or_ge y 2 with hy2 | hy2
  · -- there is no prime up to `1`
    have h1 : primesCount 1 1 0 = 0 := by
      rw [primesCount_one_zero, show (1 + 1 : ℕ) = 0 + 1 + 1 from rfl, Nat.count_succ,
        Nat.count_succ, Nat.count_zero]
      simp [Nat.not_prime_zero, Nat.not_prime_one]
    have h2 : primesCount y 1 0 ≤ primesCount 1 1 0 :=
      primesCount_monotone 1 0 (show y ≤ 1 by omega)
    have h3 : primesCount y 1 0 = 0 := by omega
    have h4 := maxDiscrepancy_le_primesCount y q
    rw [h3, Nat.cast_zero] at h4
    have h5 := mul_nonneg hωφ (div_nonneg hLx hlog2.le)
    linarith
  · refine (maxDiscrepancy_le_split hy2 hq).trans ?_
    have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
    have hyx : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hy
    have hLy : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy2)
    have hLyx : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
    have hdi : ∀ i : ℕ, i ≤ x → dispDisc i q ≤ dispDiscMax x q := fun i hi =>
      Finset.le_sup' (fun y => dispDisc y q) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hw : ∀ i ∈ Finset.Ioc 1 (y - 1),
        0 ≤ (Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ := by
      intro i hi
      rw [Finset.mem_Ioc] at hi
      have h1 : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi.1)
      have hmono : Real.log i ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < i))
          (by exact_mod_cast (by omega : i ≤ i + 1))
      have hinv : (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log i)⁻¹ := by gcongr
      linarith
    have h1 : (Real.log y)⁻¹ * dispDisc y q
          + ∑ i ∈ Finset.Ioc 1 (y - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q
        ≤ 2 * dispDiscMax x q := by
      have ha : (Real.log y)⁻¹ * dispDisc y q ≤ (Real.log y)⁻¹ * dispDiscMax x q :=
        mul_le_mul_of_nonneg_left (hdi y hy) (inv_nonneg.mpr hLy.le)
      have hb : ∑ i ∈ Finset.Ioc 1 (y - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q
          ≤ (∑ i ∈ Finset.Ioc 1 (y - 1), ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹))
              * dispDiscMax x q := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hix : i ≤ x := by
          have := (Finset.mem_Ioc.mp hi).2
          omega
        exact mul_le_mul_of_nonneg_left (hdi i hix) (hw i hi)
      rw [sum_w_telescope hy2] at hb
      have hle2 : (Real.log 2)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ hlog2]; linarith only [hlog2, Real.log_two_gt_d9]
      have hc : (Real.log y)⁻¹ * dispDiscMax x q
            + ((Real.log 2)⁻¹ - (Real.log y)⁻¹) * dispDiscMax x q
          = (Real.log 2)⁻¹ * dispDiscMax x q := by ring
      have hd := mul_le_mul_of_nonneg_right hle2 hD0
      linarith
    have h2 : (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log y / Real.log 2)
        ≤ (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLyx hlog2.le) hωφ
    have h3 : ∑ n ∈ Finset.Ioc 1 y, ppTerm n ≤ Real.sqrt x :=
      (sum_ppTerm_le_sqrt y).trans (Real.sqrt_le_sqrt hyx)
    linarith

/-- **Bombieri–Vinogradov for `π` with the maximum inside the sum, from Siegel–Walfisz.** For every
`A > 0` there are `B, C ≥ 0` such that for all `x ≥ 2`, and for every choice of a `y_q ≤ x` at each
modulus `q`, `∑_{q ≤ √x/(log x)^B} max_{(a,q)=1} |π(y_q; q, a) − π(y_q)/φ(q)| ≤ C · x / (log x)^A`.
A bound for every choice is a bound with `max_{y ≤ x}` inside the sum. -/
theorem pi_BV_choice_of_siegelWalfisz (hSW : SiegelWalfisz) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y : ℕ → ℕ,
      (∀ q, y q ≤ x) →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy (y q) q
        ≤ C * x / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨B₁, C₁, hB₁, hC₁, hBV⟩ := psi_BV_max_of_siegelWalfisz hSW A hA
  have hl2 : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
  set c : ℝ := (2 * (A + 2)) ^ (A + 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set E : ℝ := (Real.log (2 : ℕ)) ^ B₁ with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos hl2 B₁
  refine ⟨B₁ + A, 2 * C₁ + 4 * c + 2 + 1 / E, by linarith, by positivity, ?_⟩
  intro x hx y hy
  rcases Nat.lt_or_ge x 3 with hx3 | hx3
  · -- `x = 2`: each term is at most `π(2) = 1`
    obtain rfl : x = 2 := by omega
    have hterm : ∀ q ∈ Finset.Icc 1 ⌊Real.sqrt (2 : ℕ) / (Real.log (2 : ℕ)) ^ (B₁ + A)⌋₊,
        maxDiscrepancy (y q) q ≤ 1 := by
      intro q _
      have h1 : primesCount (y q) 1 0 ≤ primesCount 2 1 0 := primesCount_monotone 1 0 (hy q)
      rw [primesCount_two_one_zero] at h1
      exact (maxDiscrepancy_le_primesCount (y q) q).trans (by exact_mod_cast h1)
    have hs := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one] at hs
    have hP2 : 0 < (Real.log (2 : ℕ)) ^ A := Real.rpow_pos_of_pos hl2 A
    refine hs.trans ((Nat.floor_le (by positivity)).trans ?_)
    rw [Real.rpow_add hl2, ← hE, ← div_div]
    refine div_le_div_of_nonneg_right ?_ hP2.le
    have hs2 : Real.sqrt ((2 : ℕ) : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have h1 : Real.sqrt ((2 : ℕ) : ℝ) / E ≤ 2 / E := div_le_div_of_nonneg_right hs2 hE0.le
    have h2 : 2 / E = 2 * (1 / E) := by ring
    have h3 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have h4 : 0 ≤ 1 / E := by positivity
    rw [h3] at h1 ⊢
    linarith
  · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hBVx := hBV x hx
    have hpol := log_rpow_mul_sq_le_sqrt hA hx1
    rw [← hc] at hpol
    set L : ℝ := Real.log (x : ℝ) with hLdef
    have hL1 : 1 ≤ L :=
      (Real.le_log_iff_exp_le hx0).mpr
        (le_trans Real.exp_one_lt_three.le (by exact_mod_cast hx3))
    have hL0 : 0 < L := by linarith
    set P : ℝ := L ^ A with hPdef
    have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 A
    have hBA : L ^ B₁ ≤ L ^ (B₁ + A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hPA : P ≤ L ^ (B₁ + A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hBA0 : 0 < L ^ (B₁ + A) := Real.rpow_pos_of_pos hL0 _
    set Q : ℕ := ⌊Real.sqrt (x : ℝ) / L ^ (B₁ + A)⌋₊ with hQdef
    have hsub : Finset.Icc 1 Q ⊆ Finset.Icc 1 ⌊Real.sqrt (x : ℝ) / L ^ B₁⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_le_floor
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hL0 B₁) hBA))
    have hD : ∑ q ∈ Finset.Icc 1 Q, dispDiscMax x q ≤ C₁ * x / P :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => dispDiscMax_nonneg x q)).trans hBVx
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQ1
    · rw [hQ0]
      simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
      positivity
    have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = x := Real.mul_self_sqrt hx0.le
    have hs0 : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
    have hs1 : 1 ≤ Real.sqrt (x : ℝ) := Real.one_le_sqrt.mpr hx1
    have hQv : (Q : ℝ) ≤ Real.sqrt (x : ℝ) / L ^ (B₁ + A) := Nat.floor_le (by positivity)
    have hQs : (Q : ℝ) ≤ Real.sqrt (x : ℝ) :=
      hQv.trans (div_le_self hs0 (Real.one_le_rpow hL1 (by linarith)))
    have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    have hlogQ : Real.log Q ≤ L := Real.log_le_log (by linarith) (by nlinarith)
    have hlogb : Real.logb 2 Q ≤ 2 * L := by
      have h2 := Real.log_two_gt_d9
      rw [Real.logb, div_le_iff₀ hlog2]
      nlinarith
    have hlogb0 : 0 ≤ Real.logb 2 Q := Real.logb_nonneg (by norm_num) hQ1'
    have hLL : L / Real.log 2 ≤ 2 * L := by
      have h2 := Real.log_two_gt_d9
      rw [div_le_iff₀ hlog2]
      nlinarith
    have hstep : ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy (y q) q
        ≤ ∑ q ∈ Finset.Icc 1 Q, (2 * dispDiscMax x q
            + (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (L / Real.log 2)
            + 2 * Real.sqrt x) :=
      Finset.sum_le_sum (fun q hq =>
        maxDiscrepancy_le_dispDiscMax hx (Finset.mem_Icc.mp hq).1 (hy q))
    have hsum : ∑ q ∈ Finset.Icc 1 Q, (2 * dispDiscMax x q
            + (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (L / Real.log 2)
            + 2 * Real.sqrt x)
        = 2 * ∑ q ∈ Finset.Icc 1 Q, dispDiscMax x q
          + (∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) / (q.totient : ℝ))
              * (L / Real.log 2)
          + Q * (2 * Real.sqrt x) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hω : (∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) / (q.totient : ℝ))
          * (L / Real.log 2) ≤ 4 * (Real.sqrt x * L ^ 2) := by
      have hLL0 : 0 ≤ L / Real.log 2 := div_nonneg hL0.le hlog2.le
      calc _ ≤ (Q * Real.logb 2 Q) * (L / Real.log 2) :=
            mul_le_mul_of_nonneg_right (sum_omega_div_totient_le Q) hLL0
        _ ≤ (Real.sqrt x * (2 * L)) * (2 * L) :=
            mul_le_mul (mul_le_mul hQs hlogb hlogb0 hs0) hLL hLL0 (by positivity)
        _ = 4 * (Real.sqrt x * L ^ 2) := by ring
    have hpoly : Real.sqrt x * L ^ 2 ≤ c * x / P := by
      rw [le_div_iff₀ hP0]
      calc Real.sqrt x * L ^ 2 * P = Real.sqrt x * (P * L ^ 2) := by ring
        _ ≤ Real.sqrt x * (c * Real.sqrt x) := mul_le_mul_of_nonneg_left hpol hs0
        _ = c * (Real.sqrt x * Real.sqrt x) := by ring
        _ = c * x := by rw [hsq]
    have hpp : (Q : ℝ) * (2 * Real.sqrt x) ≤ 2 * x / P := by
      calc (Q : ℝ) * (2 * Real.sqrt x)
          ≤ Real.sqrt x / L ^ (B₁ + A) * (2 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_right hQv (by positivity)
        _ = 2 * (Real.sqrt x * Real.sqrt x) / L ^ (B₁ + A) := by ring
        _ = 2 * x / L ^ (B₁ + A) := by rw [hsq]
        _ ≤ 2 * x / P := div_le_div_of_nonneg_left (by positivity) hP0 hPA
    have hfin : (2 * C₁ + 4 * c + 2 + 1 / E) * x / P
        = 2 * (C₁ * x / P) + 4 * (c * x / P) + 2 * x / P + 1 / E * x / P := by ring
    have hlast : 0 ≤ 1 / E * x / P := by positivity
    rw [hsum] at hstep
    rw [hfin]
    linarith

end Salt.BV
