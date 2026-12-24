/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.LS.AnalyticLS

/-!
# COMPREHENSIBILITY CERTIFICATE — the large sieve at separated points

Campaign: the certificate layer (`Salt/Certs/All.lean`). It opens `Salt.LS.analytic_LS`. The older
certificate `cert_analytic_large_sieve` (`Salt/Certs/LargeSieve.lean`) keeps two short names of this
library, for the distance on the circle and for `e^{2πix}`; here both are written out. The form at
the fractions `a/q` is in `Salt/Certs/ArithmeticLargeSieve.lean`.

## WHAT IT SAYS
Take any complex numbers `a_0, …, a_{N−1}` and form the sum of `a_n · e^{2πi·n·x}`. It has the same
value at `x` and at `x + 1`. At one point `x` the square of its absolute value can be as large as
`N · ∑ |a_n|²`. **Now take finitely many points `x` such that the difference of two of them is never
closer than `δ > 0` to an integer. Added over these points, the squares come to at most
`(1/δ + 13N) · ∑ |a_n|²`.** For `N ≥ 1/δ` that is at most `14N · ∑ |a_n|²`: 14 times what one point
alone can give for suitable `a_n`, however many the points are.

## WHAT IT DOES NOT SAY
* It does not say that `13` is the best constant.
* Nothing about one point by itself beyond what the total gives.

## DIRECTION (rule 3)
**A little more than the landed theorem.** `Salt.LS.analytic_LS` asks for `δ ≤ 1/2` as well. That is
no loss with two points or more, since every real number is within `1/2` of an integer; with one
point the bound follows from the Cauchy–Schwarz inequality. The points are a finite set of real
numbers here and a finite sequence there. "At least `δ` from the nearest integer" is written "at
least `δ` from every integer `m`".

## WITNESS (rule 6)
`cert_large_sieve_equally_spaced` uses the statement at the `K + 1` points `k/(K + 1)`, with
`δ = 1/(K + 1)`, and has no hypothesis. For `K = 0` that is one point and `δ = 1`.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

open Salt.LS

namespace Salt.Certs

/-- **The large sieve at separated points.** If no difference of two points of the finite set `A` is
closer than `δ > 0` to an integer, then
`∑_{x ∈ A} |∑_{n < N} a_n · e^{2πi·n·x}|² ≤ (1/δ + 13N) · ∑_{n < N} |a_n|²`. -/
theorem cert_large_sieve_separated_points (A : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ m : ℤ, δ ≤ |x - y - m|) (N : ℕ) (a : ℕ → ℂ) :
    ∑ x ∈ A, ‖∑ n ∈ Finset.range N, a n * Complex.exp (2 * Real.pi * Complex.I * (n * x))‖ ^ 2
      ≤ (1 / δ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have he : ∀ (n : ℕ) (x : ℝ),
      Complex.exp (2 * Real.pi * Complex.I * (n * x)) = e (n * x) := fun n x => by
    rw [e]
    push_cast
    rfl
  simp only [he, one_div]
  rcases le_or_gt δ (1 / 2) with h2 | h2
  · -- the landed theorem, at an enumeration of `A`
    have hsp : Spaced δ (fun r => (A.equivFin.symm r : ℝ)) := fun r s hrs =>
      hA _ (A.equivFin.symm r).2 _ (A.equivFin.symm s).2
        (fun h => hrs (A.equivFin.symm.injective (Subtype.ext h))) _
    refine le_trans (le_of_eq ?_) (analytic_LS (N := N) a hsp hδ h2)
    exact (Finset.sum_coe_sort A (fun x => ‖expSum N a x‖ ^ 2)).symm.trans
      (Equiv.sum_comp A.equivFin.symm (fun x : A => ‖expSum N a (x : ℝ)‖ ^ 2)).symm
  · -- `δ > 1/2`: at most one point, and Cauchy–Schwarz
    have hone : ∀ x ∈ A, ∀ y ∈ A, x = y := fun x hx y hy => by
      by_contra hne
      have h3 := hA x hx y hy hne (round (x - y))
      have h4 := abs_sub_round (x - y)
      linarith
    obtain ⟨x₀, hx₀⟩ := Finset.card_le_one_iff_subset_singleton.mp (Finset.card_le_one.mpr hone)
    calc ∑ x ∈ A, ‖∑ n ∈ Finset.range N, a n * e (n * x)‖ ^ 2
        ≤ ∑ x ∈ ({x₀} : Finset ℝ), ‖∑ n ∈ Finset.range N, a n * e (n * x)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hx₀ fun _ _ _ => by positivity
      _ = ‖∑ n ∈ Finset.range N, a n * e (n * x₀)‖ ^ 2 := Finset.sum_singleton _ _
      _ ≤ (∑ n ∈ Finset.range N, ‖a n‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
          rw [norm_mul, norm_e, mul_one]
      _ ≤ N * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
          have h := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun n => ‖a n‖)
          rwa [Finset.card_range] at h
      _ ≤ (δ⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity)
          have h3 : 0 < δ⁻¹ := inv_pos.mpr hδ
          have h4 : (0 : ℝ) ≤ N := N.cast_nonneg
          linarith

/-- The statement at the `K + 1` equally spaced points `k/(K + 1)`, `0 ≤ k ≤ K`:
`∑_{k ≤ K} |∑_{n < N} a_n · e^{2πi·n·k/(K + 1)}|² ≤ (K + 1 + 13N) · ∑_{n < N} |a_n|²`. -/
theorem cert_large_sieve_equally_spaced (K N : ℕ) (a : ℕ → ℂ) :
    ∑ k ∈ Finset.range (K + 1), ‖∑ n ∈ Finset.range N,
        a n * Complex.exp (2 * Real.pi * Complex.I * (n * k / (K + 1)))‖ ^ 2
      ≤ (K + 1 + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hinj : Set.InjOn (fun k : ℕ => (k : ℝ) / (K + 1)) (Finset.range (K + 1)) :=
    fun j _ k _ h => by exact_mod_cast (div_left_inj' hK.ne').mp h
  have hsp : ∀ x ∈ (Finset.range (K + 1)).image (fun k : ℕ => (k : ℝ) / (K + 1)),
      ∀ y ∈ (Finset.range (K + 1)).image (fun k : ℕ => (k : ℝ) / (K + 1)),
      x ≠ y → ∀ m : ℤ, ((K : ℝ) + 1)⁻¹ ≤ |x - y - m| := by
    intro x hx y hy hxy m
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have hjk : j ≠ k := fun h => hxy (by rw [h])
    have hne : (j : ℤ) - k - m * (K + 1) ≠ 0 := fun h => by
      have hdvd : ((K : ℤ) + 1) ∣ (j : ℤ) - k := ⟨m, by linarith⟩
      have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
      omega
    have h1 : (1 : ℝ) ≤ |(((j : ℤ) - k - m * (K + 1) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have h2 : (j : ℝ) / (K + 1) - k / (K + 1) - m
        = (((j : ℤ) - k - m * (K + 1) : ℤ) : ℝ) / (K + 1) := by
      push_cast
      field_simp
    show ((K : ℝ) + 1)⁻¹ ≤ |(j : ℝ) / (K + 1) - k / (K + 1) - m|
    rw [h2, abs_div, abs_of_pos hK, inv_eq_one_div]
    exact div_le_div_of_nonneg_right h1 hK.le
  have h := cert_large_sieve_separated_points _ (inv_pos.mpr hK) hsp N a
  rw [Finset.sum_image hinj, one_div, inv_inv] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h
  refine congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
  have h3 : (n : ℂ) * k / (K + 1) = n * (((k : ℝ) / (K + 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h3]

end Salt.Certs
