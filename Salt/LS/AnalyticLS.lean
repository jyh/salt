/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.LS.Deriv
import Salt.LS.Spacing
import Salt.LS.Gallagher

/-!
# Large sieve track, node L3.1: the analytic large sieve

Blueprint: `docs/blueprints/largesieve.md`. A page for readers who do not know Lean:
`docs/readable/5-largesieve.md`.

Let `S(α) = ∑_{n<N} aₙ e(nα)` (`expSum N a`) and `P = ∑_{n<N} |aₙ|²`. If the points `α_r` are at
least `δ` apart on the circle `ℝ/ℤ`, with `0 < δ ≤ 1/2`, then (`analytic_LS`)

  `∑_r |S(α_r)|² ≤ (δ⁻¹ + 13·N) · P`.

## The argument

Write `I_r` for the interval of length `δ` about `α_r`.

1. **From a point to an interval** (`gallagher_pointwise`, L4.1). For every `r`,
   `|S(α_r)|² ≤ δ⁻¹ ∫_{I_r} |S|² + 2 ∫_{I_r} |S||S'|`: the mean value over `I_r`, and what `|S|²`
   can vary on `I_r`.
2. **From the intervals to one period** (`sum_integral_le_period`, L5). `|S|²` and `|S||S'|` have
   period `1` and are not negative, and the `I_r` do not overlap modulo `1`. So the sum over `r` of
   the integrals is at most the integral over `[0, 1]`.
3. **The integrals over the period.** `∫₀¹ |S|² = P` (`parseval`, L1.2), which gives the term
   `δ⁻¹·P`. And `2 ∫₀¹ |S||S'| ≤ 13·N·P` (`cross_term_le`), because `∫₀¹ |S'|² ≤ (2πN)²P`
   (`integral_norm_deriv_sq_le`, L2.2).

Step 3 uses the elementary `10N·xy ≤ 25N²x² + y²` in place of the Cauchy–Schwarz inequality for
integrals. Cauchy–Schwarz would give `4π < 12.6` where we get `13`.
-/

namespace Salt.LS

open scoped BigOperators
open MeasureTheory intervalIntegral Complex

/-! ### `S` and `S'` have period `1`

Because the frequencies `n` are integers. -/

/-- `e(n) = 1` for a natural number `n`. -/
lemma e_natCast (n : ℕ) : e (n : ℝ) = 1 := by
  have h : e ((n : ℝ)) = Complex.exp (((n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    unfold e; push_cast; ring_nf
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- `expSum N a` is 1-periodic. -/
lemma expSum_add_one (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    expSum N a (α + 1) = expSum N a α := by
  unfold expSum
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + (n : ℝ) from by ring, e_add, e_natCast, mul_one]

/-- `deriv (expSum N a)` is 1-periodic: it is the exponential sum with the coefficients `2πi·n·aₙ`.
-/
lemma deriv_expSum_add_one (N : ℕ) (a : ℕ → ℂ) (α : ℝ) :
    deriv (expSum N a) (α + 1) = deriv (expSum N a) α := by
  rw [deriv_expSum, deriv_expSum]
  exact expSum_add_one N (twist a) α

/-! ### Step 3: the cross term -/

/-- **The cross term:** `2 ∫₀¹ |S||S'| ≤ 13·N·P`. At each point `10N·|S||S'| ≤ 25N²|S|² + |S'|²`,
since the difference is the square `(5N|S| − |S'|)²`. Integrate: the right side becomes at most
`25N²P + (2πN)²P ≤ 65N²P`, as `π² ≤ 10`. Then divide by `5N`. -/
private lemma cross_term_le {N : ℕ} (hN : 0 < N) (a : ℕ → ℂ) :
    2 * ∫ t in (0:ℝ)..1, ‖expSum N a t‖ * ‖deriv (expSum N a) t‖
      ≤ 13 * (N : ℝ) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set P : ℝ := ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 with hP
  have P_nonneg : 0 ≤ P := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  set S : ℝ → ℂ := expSum N a with hS
  set G : ℝ := ∫ t in (0:ℝ)..1, ‖S t‖ * ‖deriv S t‖ with hG
  -- The two mean squares.
  have mean_square_S : (∫ t in (0:ℝ)..1, ‖S t‖ ^ 2) = P := parseval N a
  have mean_square_S' : (∫ t in (0:ℝ)..1, ‖deriv S t‖ ^ 2) ≤ (2 * Real.pi * N) ^ 2 * P :=
    integral_norm_deriv_sq_le N a
  -- The inequality at each point,
  have pointwise : ∀ t ∈ Set.Icc (0:ℝ) 1,
      10 * (N : ℝ) * (‖S t‖ * ‖deriv S t‖) ≤ 25 * (N : ℝ) ^ 2 * ‖S t‖ ^ 2 + ‖deriv S t‖ ^ 2 := by
    intro t _
    linarith only [sq_nonneg (5 * ↑N * ‖S t‖ - ‖deriv S t‖)]
  -- and integrated over the period (all three functions are continuous).
  have cont_S : Continuous (fun t => ‖S t‖) := (continuous_expSum N a).norm
  have cont_S' : Continuous (fun t => ‖deriv S t‖) := (continuous_deriv_expSum N a).norm
  have integrated : 10 * (N : ℝ) * G
      ≤ 25 * (N : ℝ) ^ 2 * (∫ t in (0:ℝ)..1, ‖S t‖ ^ 2) + ∫ t in (0:ℝ)..1, ‖deriv S t‖ ^ 2 := by
    have int_left : IntervalIntegrable
        (fun t => 10 * (N : ℝ) * (‖S t‖ * ‖deriv S t‖)) volume 0 1 :=
      (continuous_const.mul (cont_S.mul cont_S')).intervalIntegrable 0 1
    have int_S : IntervalIntegrable (fun t => 25 * (N : ℝ) ^ 2 * ‖S t‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (cont_S.pow 2)).intervalIntegrable 0 1
    have int_S' : IntervalIntegrable (fun t => ‖deriv S t‖ ^ 2) volume 0 1 :=
      (cont_S'.pow 2).intervalIntegrable 0 1
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) int_left
      (int_S.add int_S') pointwise
    rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add int_S int_S',
      intervalIntegral.integral_const_mul] at h
  -- The numbers: `25 + 4π² ≤ 65`.
  have pi_sq_le : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have ten_N_G_le : 10 * (N : ℝ) * G ≤ 65 * (N : ℝ) ^ 2 * P := by
    have slack : (0 : ℝ) ≤ ((N : ℝ) ^ 2 * P) * (10 - Real.pi ^ 2) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) P_nonneg) (by linarith)
    rw [mean_square_S] at integrated
    linarith only [integrated, mean_square_S', slack]
  nlinarith only [hNpos, ten_N_G_le]

/-! ### The theorem -/

/-- **L3.1 — analytic large sieve (FROZEN).** For `δ`-spaced points on the circle, `0 < δ ≤ 1/2`:
`∑_r |S(α_r)|² ≤ (δ⁻¹ + 13·N) · ∑_{n<N} |aₙ|²`. -/
theorem analytic_LS {R N : ℕ} {δ : ℝ} {α : Fin R → ℝ} (a : ℕ → ℂ)
    (hsp : Spaced δ α) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∑ r, ‖expSum N a (α r)‖ ^ 2 ≤ (δ⁻¹ + 13 * N) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  -- For `N = 0` both sides are `0`. (The bound for the cross term divides by `N`.)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [expSum]
  set P : ℝ := ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 with hP
  set S : ℝ → ℂ := expSum N a with hS
  have cont_S : Continuous S := continuous_expSum N a
  have cont_S' : Continuous (deriv S) := continuous_deriv_expSum N a
  -- Step 1. Each value is bounded by integrals over the interval of length `δ` about the point.
  have at_each_point : ∀ r, ‖S (α r)‖ ^ 2 ≤
      δ⁻¹ * (∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
        + 2 * ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖ :=
    fun r => gallagher_pointwise (contDiff_expSum N a) hδ (α r)
  -- Step 2. The intervals do not overlap modulo 1, so over all `r` the integrals add up to at most
  -- the integral over one period. This is where the spacing and `δ ≤ 1/2` are used.
  have unfold_square : (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
      ≤ ∫ t in (0:ℝ)..1, ‖S t‖ ^ 2 :=
    sum_integral_le_period (fun t => ‖S t‖ ^ 2) (fun x => by simp only [hS, expSum_add_one])
      (fun x => sq_nonneg _) (cont_S.norm.pow 2) hsp hδ hδ2
  have unfold_cross : (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖)
      ≤ ∫ t in (0:ℝ)..1, ‖S t‖ * ‖deriv S t‖ :=
    sum_integral_le_period (fun t => ‖S t‖ * ‖deriv S t‖)
      (fun x => by simp only [hS, expSum_add_one, deriv_expSum_add_one])
      (fun x => by positivity) (cont_S.norm.mul cont_S'.norm) hsp hδ hδ2
  -- Step 3. The integrals over the period.
  have mean_square : (∫ t in (0:ℝ)..1, ‖S t‖ ^ 2) = P := parseval N a
  have cross_term : 2 * (∫ t in (0:ℝ)..1, ‖S t‖ * ‖deriv S t‖) ≤ 13 * (N : ℝ) * P :=
    cross_term_le hN a
  -- Together.
  calc ∑ r, ‖S (α r)‖ ^ 2
      ≤ δ⁻¹ * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ ^ 2)
          + 2 * (∑ r, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖S t‖ * ‖deriv S t‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun r _ => at_each_point r)
    _ ≤ δ⁻¹ * (∫ t in (0:ℝ)..1, ‖S t‖ ^ 2) + 2 * ∫ t in (0:ℝ)..1, ‖S t‖ * ‖deriv S t‖ := by
        gcongr
    _ ≤ δ⁻¹ * P + 13 * (N : ℝ) * P := by rw [mean_square]; linarith [cross_term]
    _ = (δ⁻¹ + 13 * N) * P := by ring

end Salt.LS
