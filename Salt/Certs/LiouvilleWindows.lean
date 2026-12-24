/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.DoorOrderWitnesses
import Salt.MR.DoorReceipt

/-!
# COMPREHENSIBILITY CERTIFICATE — Liouville's function in short windows

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorem certified:
`Salt.MR.mrtUniformityXi_holds_flat` (`Salt/MR/DoorReceipt.lean`).

## WHAT IT SAYS
Liouville's function is `λ(n) = (−1)^{Ω(n)}`. Take `H` neighbours of `n`, twist them by a frequency
`k/H`, and add: `|∑_{j=1}^{H} λ(n + j) e^{−2πijk/H}|` is at most `H`. **For every `N` there are an
interval of lengths `H₀ ≤ H ≤ H₁` with `H₀ ≥ N` and a range `x/ω < n ≤ x`, far beyond `H₁`, on which
the mean of this sum, with the weights `1/n`, is at most `H/915`.** It holds at each frequency
`k/H` at which the primes `p` of `(ε²H/2, ε²H]` have a large sum: `|∑ 1/p · e^{−2πipk/H}|` is at
least `ε²/log H`. The number `ε` lies between `1/500` and `1/2`.

The frequency `k = 0` is one of these. It gives `cert_liouville_short_windows`, which has no
condition on the frequency: the mean of `|∑_{j=1}^{H} λ(n + j)|` is at most `H/915`.

"Far beyond" is the condition `8 · (4^⌊ε²H₁⌋)² · ω ≤ x`: each `n` of the range is larger than
`8 · 16^⌊ε²H₁⌋`, so `H` is at most a constant times `log n`.

## WHAT IT DOES NOT SAY
* **Not every `x`.** For each `N` it gives one range of `n` and one interval of lengths `H`. The
  interval may be a single number as far as this statement says.
* **No limit.** `1/915` is one number; the statement does not make it small.
* **Nothing at the other frequencies**, and nothing about the largest value over the frequencies
  inside the mean.

## DIRECTION (rule 3)
**A little less** than the landed theorem: its regime `R` has more conditions than the ones named
here, its lower end `H₀` is a given function of a real number `A`, and its number is
`√(1/837782) < 1/915`. `cert_liouville_short_windows` is a consequence, by
`Salt.MR.crownNV_zero_mem_bigXi`.

## WITNESS (rule 6)
There is no hypothesis. The condition on the frequency is met at `k = 0`, which is what the second
theorem uses.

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

/-- The landed theorem with its names opened, and with `0 ∈ Ξ_H`. -/
private theorem windows_core (N : ℕ) :
    ∃ (ε : ℚ) (H₀ H₁ x ω : ℕ), 1 / 500 ≤ ε ∧ ε ≤ 1 / 2 ∧ N ≤ H₀ ∧ 2 ≤ H₀ ∧ H₀ ≤ H₁ ∧ 2 ≤ ω ∧
      8 * (4 ^ ⌊ε ^ 2 * (H₁ : ℚ)⌋₊) ^ 2 * ω ≤ x ∧
      ∀ H ∈ Icc H₀ H₁, ∀ k < H,
        ((ε : ℝ) ^ 2 / Real.log H ≤ ‖expSum ε H (-(k : ℝ) / (H : ℝ))‖ →
          ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ) * ‖windowExpSum H n (-(k : ℝ) / (H : ℝ))‖
            ≤ H / 915 * ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ)) ∧
        (ε : ℝ) ^ 2 / Real.log H ≤ ‖expSum ε H (-((0 : ℕ) : ℝ) / (H : ℝ))‖ := by
  obtain ⟨F, hF⟩ := crownNV_zero_mem_bigXi
  obtain ⟨ε, A, -, hε, hA, hNA, R, rfl, -, hlog, δ, -, hδ, hdoor⟩ :=
    mrtUniformityXi_holds_flat (max (N : ℝ) (F : ℝ))
  have hfl : max (N : ℝ) (F : ℝ) ≤ (R.Hlo : ℝ) := by
    have h0 : (0 : ℝ) ≤ (R.Hlo : ℝ) := Nat.cast_nonneg _
    have h4 : (1 : ℝ) < (R.Hlo : ℝ) := by
      have := R.hHlo_floor
      exact_mod_cast (by omega : 1 < R.Hlo)
    have h1 : Real.log (Real.log (R.Hlo : ℝ)) ≤ Real.log (R.Hlo : ℝ) :=
      Real.log_le_self (Real.log_pos h4).le
    have h2 : Real.log (R.Hlo : ℝ) ≤ (R.Hlo : ℝ) := Real.log_le_self h0
    linarith
  have hN : N ≤ R.Hlo := by exact_mod_cast (le_max_left _ _).trans hfl
  have hF' : F ≤ R.Hlo := by exact_mod_cast (le_max_right _ _).trans hfl
  have h915 : δ ≤ 1 / 915 := hδ.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hfloor := R.hHlo_floor
  refine ⟨R.eps, R.Hlo, R.Hhi, R.x, R.ω, hε, R.heps1, hN, by omega, R.hHlohi, R.hω, ?_, ?_⟩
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

/-- **Liouville's function in short windows, twisted.** For every `N` there are `ε` in
`[1/500, 1/2]`, lengths `N ≤ H₀ ≤ H₁` and a range `x/ω < n ≤ x` with
`8 · (4^⌊ε²H₁⌋)² · ω ≤ x` such that, for every `H` with `H₀ ≤ H ≤ H₁` and every `k < H` with
`|∑_{ε²H/2 < p ≤ ε²H} e^{−2πipk/H}/p| ≥ ε²/log H`, the mean over `n`, with the weights `1/n`, of
`|∑_{j=1}^{H} λ(n + j) e^{−2πijk/H}|` is at most `H/915`. -/
theorem cert_liouville_twisted_windows (N : ℕ) :
    ∃ (ε : ℚ) (H₀ H₁ x ω : ℕ), 1 / 500 ≤ ε ∧ ε ≤ 1 / 2 ∧ N ≤ H₀ ∧ H₀ ≤ H₁ ∧ 2 ≤ ω ∧
      8 * (4 ^ ⌊ε ^ 2 * (H₁ : ℚ)⌋₊) ^ 2 * ω ≤ x ∧
      ∀ H ∈ Icc H₀ H₁, ∀ k < H,
        (ε : ℝ) ^ 2 / Real.log H
            ≤ ‖∑ p ∈ Iic ⌊ε ^ 2 * (H : ℚ)⌋₊ with Nat.Prime p ∧ ε ^ 2 * (H : ℚ) / 2 < (p : ℚ),
                1 / (p : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * p * k / H))‖ →
          ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ)
              * ‖∑ j ∈ Icc 1 H, (ArithmeticFunction.liouville (n + j) : ℂ)
                  * Complex.exp (-(2 * Real.pi * Complex.I * j * k / H))‖
            ≤ H / 915 * ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ) := by
  obtain ⟨ε, H₀, H₁, x, ω, h1, h2, h3, -, h4, h5, h6, h⟩ := windows_core N
  refine ⟨ε, H₀, H₁, x, ω, h1, h2, h3, h4, h5, h6, fun H hH k hk hb => ?_⟩
  have := (h H hH k hk).1 (by rw [expSum_eq]; exact hb)
  simpa only [windowExpSum_eq] using this

/-- **Liouville's function in short windows.** For every `N` there are `ε` in `[1/500, 1/2]`,
lengths `N ≤ H₀ ≤ H₁` and a range `x/ω < n ≤ x` with `8 · (4^⌊ε²H₁⌋)² · ω ≤ x` such that, for every
`H` with `H₀ ≤ H ≤ H₁`, the mean over `n`, with the weights `1/n`, of `|∑_{j=1}^{H} λ(n + j)|` is at
most `H/915`. -/
theorem cert_liouville_short_windows (N : ℕ) :
    ∃ (ε : ℚ) (H₀ H₁ x ω : ℕ), 1 / 500 ≤ ε ∧ ε ≤ 1 / 2 ∧ N ≤ H₀ ∧ H₀ ≤ H₁ ∧ 2 ≤ ω ∧
      8 * (4 ^ ⌊ε ^ 2 * (H₁ : ℚ)⌋₊) ^ 2 * ω ≤ x ∧
      ∀ H ∈ Icc H₀ H₁,
        ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ)
            * |∑ j ∈ Icc 1 H, (ArithmeticFunction.liouville (n + j) : ℝ)|
          ≤ H / 915 * ∑ n ∈ Ioc (x / ω) x, 1 / (n : ℝ) := by
  obtain ⟨ε, H₀, H₁, x, ω, h1, h2, h3, h7, h4, h5, h6, h⟩ := windows_core N
  refine ⟨ε, H₀, H₁, x, ω, h1, h2, h3, h4, h5, h6, fun H hH => ?_⟩
  have hH0 : 0 < H := by have := (mem_Icc.mp hH).1; omega
  obtain ⟨ha, hb⟩ := h H hH 0 hH0
  have h8 := ha hb
  simp only [windowExpSum_eq] at h8
  refine le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) h8
  congr 1
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  exact sum_congr rfl fun j _ => by simp

end Salt.Certs
