/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib
import Salt.Brun
import Salt.Brun.M5BigO
import Salt.Brun.M6

/-!
# Brun's theorem: the reciprocals of the twin primes have a finite sum

Write `π₂(x)` for the number of primes `p ≤ x` with `p + 2` prime (`twinPrimeCounting`).

**All the number theory is one bound from the Selberg sieve:** `π₂(x) = O(x / (log x)²)`
(`Salt.M5BigO.N5_3`). This file turns it into the convergence of `∑ 1/p`, by partial summation.

**The idea.** Write the sum as `∑ f(n) c(n)`, where `f(t) = 1/t` and `c(n)` is `1` if `n` starts a
twin prime pair and `0` if not. The partial sums of `c` are `π₂`. Partial summation gives

  `∑_{n ≤ x} f(n) c(n) = f(x) π₂(x) − ∫₁ˣ f'(t) π₂(t) dt`,

and `f'(t) = −1/t²`. So two things are enough:
* the boundary term `π₂(x)/x` stays bounded (`h_bdd`), and
* the integrand `π₂(t)/t²` is `O(1/(t (log t)²))` (`hg₁`), whose integral to infinity is finite
  (`hg₂`), since `−1/log t` is an antiderivative.

**Where the exponent 2 counts.** `1/(t (log t)ᶜ)` has a finite integral to infinity exactly when
`c > 1`. The trivial bound `π₂(x) ≤ π(x) = O(x / log x)` has `c = 1` and just fails.

mathlib's `summable_mul_of_bigO_atTop'` does the partial summation. It asks for five facts, which
are the five sections below: `hf_diff`, `hf_int`, `h_bdd`, `hg₁`, `hg₂`.
The page `docs/readable/3-brun.md` explains the proof without Lean.
-/

open Filter Asymptotics MeasureTheory Set Finset

namespace Salt.N6

/-! ## The three functions of the partial summation -/

/-- The smooth factor `f(t) = 1/t`. -/
noncomputable def f6 : ℝ → ℝ := fun t => t⁻¹

/-- The coefficients: `c(n) = 1` if `n` and `n + 2` are prime, else `0`. -/
def c6 : ℕ → ℝ := fun n => if n.Prime ∧ (n + 2).Prime then (1 : ℝ) else 0

/-- The dominating function `g(t) = 1/(t (log t)²)`. -/
noncomputable def g6 : ℝ → ℝ := fun t => 1 / (t * Real.log t ^ 2)

/-! ## Facts 1 and 2: `|f|` is differentiable on `[1, ∞)`, and its derivative is integrable there

The lemma speaks of `|f|`, and `|f(x)| = |1/x|` is `1/x` only for `x > 0`. Near a point `t ≥ 1` all
`x` are positive, and a derivative at `t` sees only the points near `t`. -/

/-- Near every `t ≥ 1`, `|f(x)| = 1/x`. -/
private theorem normf_eq_inv_near {t : ℝ} (ht : 1 ≤ t) :
    (fun x : ℝ => ‖f6 x‖) =ᶠ[nhds t] (fun x => x⁻¹) := by
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < t by linarith)] with x x_pos
  rw [f6, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr x_pos)]

/-- **Fact 1.** `|f|` is differentiable at every `t ≥ 1`. -/
theorem hf_diff : ∀ t ∈ Set.Ici (1 : ℝ), DifferentiableAt ℝ (fun x : ℝ => ‖f6 x‖) t := by
  intro t ht
  have ht1 : (1 : ℝ) ≤ t := ht
  exact (differentiableAt_inv (by linarith : t ≠ 0)).congr_of_eventuallyEq (normf_eq_inv_near ht1)

/-- The derivative of `|f|` at `t ≥ 1` is `−1/t²`. -/
theorem deriv_normf (t : ℝ) (ht : (1 : ℝ) ≤ t) :
    deriv (fun x : ℝ => ‖f6 x‖) t = -(t ^ 2)⁻¹ := by
  rw [Filter.EventuallyEq.deriv_eq (normf_eq_inv_near ht)]
  exact (hasDerivAt_inv (by linarith : t ≠ 0)).deriv

/-- `−1/t²` is continuous on `[1, ∞)`, so it is integrable near each point. -/
theorem locallyIntegrableOn_negInvSq :
    LocallyIntegrableOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Ici 1) := by
  have continuous_there : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Ici 1) := by
    refine ((continuous_pow 2).continuousOn.inv₀ fun t ht => ?_).neg
    have ht1 : (1 : ℝ) ≤ t := ht
    positivity
  exact continuous_there.locallyIntegrableOn measurableSet_Ici

/-- **Fact 2.** So the derivative of `|f|` is locally integrable on `[1, ∞)`. -/
theorem hf_int : LocallyIntegrableOn (deriv (fun t : ℝ => ‖f6 t‖)) (Set.Ici 1) :=
  locallyIntegrableOn_negInvSq.congr
    ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun t ht => (deriv_normf t ht).symm))

/-! ## The bridge to number theory: partial sums of `c`, and the sieve bound -/

/-- **The partial sums of `c` count twin primes:** `∑_{1 ≤ k ≤ n} c(k) = π₂(n)`. The definition of
`π₂` also looks at `k = 0`, which is not a prime. -/
theorem sum_c_eq_twinPrimeCounting (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, c6 k = (twinPrimeCounting n : ℝ) := by
  classical
  have same_numbers : (Finset.Icc 1 n).filter (fun k => k.Prime ∧ (k + 2).Prime)
      = (Finset.range (n + 1)).filter (fun k => k.Prime ∧ (k + 2).Prime) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, k_le_n⟩, twin⟩
      exact ⟨by omega, twin⟩
    · rintro ⟨k_lt, twin⟩
      exact ⟨⟨twin.1.pos, by omega⟩, twin⟩
  unfold c6 twinPrimeCounting
  rw [Nat.count_eq_card_filter_range, ← same_numbers]
  exact (Finset.natCast_card_filter (R := ℝ) (fun k => k.Prime ∧ (k + 2).Prime) _).symm

/-- The same with `|c|`, which the lemma asks for; `c ≥ 0`, so nothing changes. -/
private theorem sum_norm_c (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ‖c6 k‖ = (twinPrimeCounting n : ℝ) := by
  have c_nonneg : ∀ k, ‖c6 k‖ = c6 k := by intro k; unfold c6; split <;> simp
  simp only [c_nonneg, sum_c_eq_twinPrimeCounting]

/-- **The sieve bound, in the form used below:** for some `C ≥ 0` and all large `x`,
`π₂(x) ≤ C x / (log x)²`. This is the one place where number theory enters. -/
private theorem twin_count_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      (twinPrimeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x ^ 2) := by
  have sieve := Salt.M5BigO.N5_3
  unfold TwinCountingBigO at sieve
  obtain ⟨C, C_nonneg, bound⟩ := sieve.exists_nonneg
  refine ⟨C, C_nonneg, ?_⟩
  filter_upwards [bound.bound, eventually_gt_atTop (0 : ℝ)] with x hx x_pos
  rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hx

/-! ## Fact 3: the boundary term is bounded -/

/-- **Fact 3.** `|f(n)| ∑_{k ≤ n} |c(k)| = π₂(n)/n` is bounded. By the sieve bound it is at most
`C/(log n)²`; it even tends to `0`, but the lemma asks only for a bound, and `C` is one. -/
theorem h_bdd :
    (fun n : ℕ => ‖f6 n‖ * ∑ k ∈ Finset.Icc 1 n, ‖c6 k‖) =O[atTop] fun _ : ℕ => (1 : ℝ) := by
  obtain ⟨C, C_nonneg, bound⟩ := twin_count_le
  have log_large : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine IsBigO.of_bound C ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound, log_large, eventually_ge_atTop 1]
    with n count_le one_le_log one_le_n
  rw [Nat.floor_natCast] at count_le
  have n_pos : (0 : ℝ) < n := by exact_mod_cast one_le_n
  have one_le_log_sq : 1 ≤ Real.log n ^ 2 := one_le_pow₀ one_le_log
  rw [sum_norm_c, f6, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    norm_one, mul_one]
  calc (n : ℝ)⁻¹ * (twinPrimeCounting n : ℝ)
      ≤ (n : ℝ)⁻¹ * (C * (n / Real.log n ^ 2)) := by gcongr
    _ = C / Real.log n ^ 2 := by field_simp
    _ ≤ C := div_le_self C_nonneg one_le_log_sq

/-! ## Facts 4 and 5: the integrand is dominated by an integrable function -/

/-- **Fact 4.** `|f|'(t) ∑_{k ≤ t} |c(k)| = −π₂(t)/t²` is `O(g(t))`: by the sieve bound its size is
at most `(1/t²) · C t/(log t)² = C/(t (log t)²)`. -/
theorem hg₁ :
    (fun t : ℝ => deriv (fun t : ℝ => ‖f6 t‖) t * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ‖c6 k‖)
      =O[atTop] g6 := by
  obtain ⟨C, -, bound⟩ := twin_count_le
  refine IsBigO.of_bound C ?_
  filter_upwards [bound, eventually_gt_atTop (1 : ℝ)] with t count_le one_lt_t
  have t_pos : 0 < t := by linarith
  have log_pos : 0 < Real.log t := Real.log_pos one_lt_t
  rw [deriv_normf t one_lt_t.le, sum_norm_c, neg_mul, norm_neg, g6,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (t ^ 2)⁻¹ * (twinPrimeCounting ⌊t⌋₊ : ℝ)
      ≤ (t ^ 2)⁻¹ * (C * (t / Real.log t ^ 2)) := by gcongr
    _ = C * (1 / (t * Real.log t ^ 2)) := by field_simp

/-- **Fact 5.** `g(t) = 1/(t (log t)²)` is integrable near infinity. This is where the exponent of
the logarithm must be larger than `1`. -/
theorem hg₂ : IntegrableAtFilter g6 atTop := integrableAtFilter_inv_id_mul_log_sq

/-! ## The theorem -/

/-- The terms `f(n) c(n)` are the terms of the series in `BrunStatement`: `1/n` if `n` starts a twin
prime pair, else `0`. -/
theorem indicator_eq (n : ℕ) :
    f6 n * c6 n = Set.indicator {p : ℕ | p.Prime ∧ (p + 2).Prime} (fun n => (1 : ℝ) / n) n := by
  simp [f6, c6, Set.indicator_apply]

/-- **Brun's theorem.** The sum of `1/p` over the primes `p` with `p + 2` prime converges. -/
theorem N6_2 : BrunStatement := by
  -- Partial summation, with its five conditions met, makes ∑ f(n) c(n) converge;
  have converges : Summable (fun n : ℕ => f6 n * c6 n) :=
    summable_mul_of_bigO_atTop' c6 hf_diff hf_int h_bdd hg₁ hg₂
  -- and that is the series in question, term by term.
  exact converges.congr indicator_eq

/-! ## N6.3 — the value of the sum -/

/-- The value of the sum in `N6_2`: `1/3 + 1/5 + 1/11 + 1/17 + …`, with `1/p` for the smaller member
`p` of each pair only. Beware of the name: what is usually called Brun's constant adds `1/(p + 2)`
too, and is larger. -/
noncomputable def brunConstant : ℝ :=
  ∑' n, Set.indicator {p : ℕ | p.Prime ∧ (p + 2).Prime} (fun n => (1 : ℝ) / n) n

/-- **N6.3.** The value is positive: no term is negative, and the pair `3, 5` gives the term
`1/3`. Convergence (`N6_2`) is needed: Lean gives a series that does not converge the sum `0`. -/
theorem brunConstant_pos : 0 < brunConstant := by
  unfold brunConstant
  apply Summable.tsum_pos N6_2
  · intro i
    apply Set.indicator_nonneg
    intro a _
    positivity
  · have h3 : (3 : ℕ) ∈ {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
      constructor <;> norm_num
    rw [Set.indicator_of_mem h3]
    norm_num

end Salt.N6
