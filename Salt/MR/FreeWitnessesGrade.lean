/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.HeadGrade
import Salt.MR.WidthGrade

/-!
# Four grade lines of `Salt/MR`: the `free` class driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, so the WITNESS ALONE satisfies the statement.

* `crossKer_width_sigma_bound`, `crossKer_width_sigma_pin`: `Cb` enters the right side through
  `8 Cb / A` (`A ≥ 4`, or `A = (y/2)^(1/8)`), multiplied by factors that the statement's own
  hypotheses make positive (`c₀ − α − β > 0`, `X + h > 0`, `σ = β + 1/L > 0`). The right side
  tends to `+∞` with `Cb`, so a large `Cb` closes each.
* `offdiag_widthA_final`, `offdiag_widthA_final_low`: `Cb` multiplies
  `S = ∑_{n ∈ F} ‖b n‖ / n^c ≥ 0`. When `S > 0` the witness `max 0 (v D / (4 S))` closes it.
  When `S = 0`, every `‖b n‖` on `F` is `0` (`n ≥ 1`, so `n^c > 0`). Every term of the left side
  carries the factor `‖b m‖`, so the left side is `0`, and so is the right side at `Cb = 0`.
  This second case reads the left side's SHAPE (a sum of products with a factor `‖b m‖`),
  never a bound on it.

Each theorem `<name>_isFree` has EXACTLY the landed statement's type (`type_of% @<name>`) and a
proof that never names the landed theorem. The helpers state no `∃`.
-/

open Filter

namespace Salt.MR

/-- `v ≤ 4 · max 0 (v D / (4 S)) / D · S` when `D, S > 0`. -/
theorem le_four_max_div_mul_free {v D S : ℝ} (hD : 0 < D) (hS : 0 < S) :
    v ≤ 4 * max 0 (v * D / (4 * S)) / D * S := by
  have hM : v * D / (4 * S) ≤ max 0 (v * D / (4 * S)) := le_max_right _ _
  have heq : 4 * (v * D / (4 * S)) / D * S = v := by field_simp
  calc v = 4 * (v * D / (4 * S)) / D * S := heq.symm
    _ ≤ 4 * max 0 (v * D / (4 * S)) / D * S := by gcongr

/-- If `∑_{n ∈ F} ‖b n‖ / n^c = 0` and every `n ∈ F` is `≥ 1`, then `‖b n‖ = 0` on `F`. -/
theorem norm_eq_zero_of_sum_div_rpow_eq_zero_free {F : Finset ℕ} {b : ℕ → ℂ} {c : ℝ}
    (hF : ∀ n ∈ F, 1 ≤ n) (h0 : ∑ n ∈ F, ‖b n‖ / (n : ℝ) ^ c = 0) : ∀ n ∈ F, ‖b n‖ = 0 := by
  intro n hn
  have hnn : ∀ i ∈ F, 0 ≤ ‖b i‖ / (i : ℝ) ^ c := fun i _ =>
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 n hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ c :=
    Real.rpow_pos_of_pos (by exact_mod_cast (hF n hn)) c
  exact (div_eq_zero_iff.1 h).resolve_right hpos.ne'

/-- The off-diagonal double sum vanishes when every `‖b m‖` on `F` is `0`. -/
theorem offdiag_sum_eq_zero_free {F : Finset ℕ} {b : ℕ → ℂ} {c a : ℝ}
    (hz : ∀ n ∈ F, ‖b n‖ = 0) :
    (∑ m ∈ F, ∑ n ∈ F, if m ≠ n then ‖b m‖ * ‖b n‖ / ((m * n : ℕ) : ℝ) ^ c
      * Real.exp (-(a * |Real.log m - Real.log n|)) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  split_ifs
  · rw [hz m hm]; ring
  · rfl

/-- The sum `∑_{n ∈ F} ‖b n‖ / n^c` is nonnegative. -/
theorem sum_norm_div_rpow_nonneg_free {F : Finset ℕ} {b : ℕ → ℂ} {c : ℝ} :
    0 ≤ ∑ n ∈ F, ‖b n‖ / (n : ℝ) ^ c :=
  Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- `offdiag_widthA_final` (HeadGrade.lean) is satisfied by its witness alone. -/
theorem offdiag_widthA_final_isFree : type_of% @offdiag_widthA_final := by
  intro F b c a hc hca ha hF hb hgate
  have hden : 0 < a - c + 1 := by linarith
  rcases (sum_norm_div_rpow_nonneg_free (F := F) (b := b) (c := c)).eq_or_lt with h0 | hpos
  · refine ⟨0, le_rfl, ?_⟩
    rw [offdiag_sum_eq_zero_free (norm_eq_zero_of_sum_div_rpow_eq_zero_free hF h0.symm)]
    simp
  · exact ⟨_, le_max_left _ _, le_four_max_div_mul_free hden hpos⟩

/-- `offdiag_widthA_final_low` (HeadGrade.lean) is satisfied by its witness alone. -/
theorem offdiag_widthA_final_low_isFree : type_of% @offdiag_widthA_final_low := by
  intro F b c a Q hc0 hc1 hca ha hF hb hgate hQ
  have ha0 : 0 < a := by linarith
  rcases (sum_norm_div_rpow_nonneg_free (F := F) (b := b) (c := c)).eq_or_lt with h0 | hpos
  · refine ⟨0, le_rfl, ?_⟩
    rw [offdiag_sum_eq_zero_free (norm_eq_zero_of_sum_div_rpow_eq_zero_free hF h0.symm)]
    simp
  · obtain ⟨n, hn⟩ : F.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp at hpos
    have hQ0 : 0 < Q := lt_of_lt_of_le (by exact_mod_cast (hF n hn)) (hQ n hn)
    have hP : 0 < Q ^ (1 - c) * ∑ n ∈ F, ‖b n‖ / (n : ℝ) ^ c :=
      mul_pos (Real.rpow_pos_of_pos hQ0 _) hpos
    exact ⟨_, le_max_left _ _, le_four_max_div_mul_free ha0 hP⟩

/-- `crossKer_width_sigma_bound` (WidthGrade.lean) is satisfied by its witness alone. -/
theorem crossKer_width_sigma_bound_isFree : type_of% @crossKer_width_sigma_bound := by
  intro g hg X h y c₀ L t₀ α β σ A hL hL3 hy1 hyX hc0 hh hσ hα hβ hαβ hA4 hA2 hgate
  have hL0 : 0 < 1 / L := by positivity
  have hXh : 0 < X + h := by linarith
  have hr : 0 < 2 * (X + h) / h := by positivity
  have hcab : 0 < c₀ - α - β := by rw [hc0]; linarith
  have hK1 : 0 < 4 * (2 * (X + h) / h) ^ 2 / (c₀ - α - β) + 2 * (2 * (X + h) / h) :=
    add_pos (div_pos (mul_pos (by norm_num) (pow_pos hr 2)) hcab) (mul_pos (by norm_num) hr)
  have hA : 0 < A := by linarith
  have hπA : 0 < Real.pi / A := div_pos Real.pi_pos hA
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hK3 : 0 < 9 * (Real.log 4 + 4) := by positivity
  have hK4 : 0 < (X + h) ^ c₀ * (X + h) ^ (-α) :=
    mul_pos (Real.rpow_pos_of_pos hXh _) (Real.rpow_pos_of_pos hXh _)
  have hσ0 : 0 < 1 / σ := by rw [hσ]; exact one_div_pos.2 (by linarith)
  refine Filter.Eventually.exists (f := atTop) ?_
  refine (eventually_ge_atTop 0).and ?_
  refine Filter.Tendsto.eventually_ge_atTop ?_ _
  apply Filter.Tendsto.atTop_mul_const hσ0
  apply Filter.Tendsto.atTop_mul_const hK4
  apply Filter.Tendsto.atTop_mul_const hK3
  apply Filter.Tendsto.const_mul_atTop hK1
  apply Filter.Tendsto.const_mul_atTop hπA
  apply Filter.tendsto_atTop_add_const_left
  apply Filter.Tendsto.atTop_div_const hA
  exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id

/-- `crossKer_width_sigma_pin` (WidthGrade.lean) is satisfied by its witness alone. -/
theorem crossKer_width_sigma_pin_isFree : type_of% @crossKer_width_sigma_pin := by
  intro g hg X h y c₀ L t₀ α β σ hL hL3 hy hyX hc0 hh hσ hα hβ hαβ hy8
  have hL0 : 0 < 1 / L := by positivity
  have hXh : 0 < X + h := by linarith
  have hr : 0 < 2 * (X + h) / h := by positivity
  have hcab : 0 < c₀ - α - β := by rw [hc0]; linarith
  have hK1 : 0 < 4 * (2 * (X + h) / h) ^ 2 / (c₀ - α - β) + 2 * (2 * (X + h) / h) :=
    add_pos (div_pos (mul_pos (by norm_num) (pow_pos hr 2)) hcab) (mul_pos (by norm_num) hr)
  have hA : 0 < (y / 2) ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos (by linarith) _
  have hπA : 0 < Real.pi / (y / 2) ^ ((1 : ℝ) / 8) := div_pos Real.pi_pos hA
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hK3 : 0 < 9 * (Real.log 4 + 4) := by positivity
  have hK4 : 0 < (X + h) ^ c₀ * (X + h) ^ (-α) :=
    mul_pos (Real.rpow_pos_of_pos hXh _) (Real.rpow_pos_of_pos hXh _)
  have hσ0 : 0 < 1 / σ := by rw [hσ]; exact one_div_pos.2 (by linarith)
  refine Filter.Eventually.exists (f := atTop) ?_
  refine (eventually_ge_atTop 0).and ?_
  refine Filter.Tendsto.eventually_ge_atTop ?_ _
  apply Filter.Tendsto.atTop_mul_const hσ0
  apply Filter.Tendsto.atTop_mul_const hK4
  apply Filter.Tendsto.atTop_mul_const hK3
  apply Filter.Tendsto.const_mul_atTop hK1
  apply Filter.Tendsto.const_mul_atTop hπA
  apply Filter.tendsto_atTop_add_const_left
  apply Filter.Tendsto.atTop_div_const hA
  exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.offdiag_widthA_final_isFree Salt.MR.offdiag_widthA_final_low_isFree
  Salt.MR.crossKer_width_sigma_bound_isFree Salt.MR.crossKer_width_sigma_pin_isFree
