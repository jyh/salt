/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.HeadGrade
import Salt.MR.WidthGrade

/-!
# Six moment lines of `Salt/MR`: the `free` class driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, so the WITNESS ALONE satisfies the statement.

In the six second-moment statements below, `Cb` multiplies `S = ∑_{n ∈ F} ‖b n‖ / n^c ≥ 0`
(times `Q^(1-c)` in the `_low` forms), inside a positive prefactor. When `S > 0`, the witness
read off the two sides closes each. When `S = 0`, every `‖b n‖` on `F` is `0` (`n ≥ 1`, so
`n^c > 0`). Then the Dirichlet polynomial `∑ b n / n^s` is `0`, so the integral on the left is
`0`, and the right side is `0` at `Cb = 0`. This case reads the left side's SHAPE (an integral of
the polynomial's norm squared), never a bound on it.

Each theorem `<name>_isFree` has EXACTLY the landed statement's type (`type_of% @<name>`) and a
proof that never names the landed theorem. The helpers state no `∃`.
-/

namespace Salt.MR

/-- `v ≤ K (S₂ + 4 M / D · P)` at `M = max 0 ((v/K − S₂) D / (4P))`, for `K, D, P > 0`. -/
theorem le_mul_add_four_max_free {v K S2 D P : ℝ} (hK : 0 < K) (hD : 0 < D) (hP : 0 < P) :
    v ≤ K * (S2 + 4 * max 0 ((v / K - S2) * D / (4 * P)) / D * P) := by
  have hM := le_max_right 0 ((v / K - S2) * D / (4 * P))
  generalize max 0 ((v / K - S2) * D / (4 * P)) = M at hM ⊢
  have hK' : K ≠ 0 := hK.ne'
  have hD' : D ≠ 0 := hD.ne'
  have hP' : P ≠ 0 := hP.ne'
  have h1 : v / K - S2 ≤ 4 * M / D * P := by
    have he : v / K - S2 = 4 * ((v / K - S2) * D / (4 * P)) / D * P := by field_simp
    rw [he]
    gcongr
  have h2 : v / K ≤ S2 + 4 * M / D * P := by linarith
  calc v = K * (v / K) := by field_simp
    _ ≤ K * (S2 + 4 * M / D * P) := by gcongr

/-- `v ≤ K ((E + 4 M / D) P)` at `M = max 0 ((v/(KP) − E) D / 4)`, for `K, D, P > 0`. -/
theorem le_mul_add_four_max_mul_free {v K E D P : ℝ} (hK : 0 < K) (hD : 0 < D) (hP : 0 < P) :
    v ≤ K * ((E + 4 * max 0 ((v / (K * P) - E) * D / 4) / D) * P) := by
  have hM := le_max_right 0 ((v / (K * P) - E) * D / 4)
  generalize max 0 ((v / (K * P) - E) * D / 4) = M at hM ⊢
  have hK' : K ≠ 0 := hK.ne'
  have hD' : D ≠ 0 := hD.ne'
  have hP' : P ≠ 0 := hP.ne'
  have h1 : v / (K * P) - E ≤ 4 * M / D := by
    have he : v / (K * P) - E = 4 * ((v / (K * P) - E) * D / 4) / D := by field_simp
    rw [he]
    gcongr
  have h2 : v / (K * P) ≤ E + 4 * M / D := by linarith
  calc v = K * (v / (K * P) * P) := by field_simp
    _ ≤ K * ((E + 4 * M / D) * P) := by gcongr

/-- `S = ∑_{n ∈ F} ‖b n‖ / n^c ≥ 0`. -/
theorem sum_norm_div_rpow_nonneg_moment_free {F : Finset ℕ} {b : ℕ → ℂ} {c : ℝ} :
    0 ≤ ∑ n ∈ F, ‖b n‖ / (n : ℝ) ^ c :=
  Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- If `S = 0` and every `n ∈ F` is `≥ 1`, then `b n = 0` on `F`. -/
theorem eq_zero_of_sum_div_rpow_eq_zero_moment_free {F : Finset ℕ} {b : ℕ → ℂ} {c : ℝ}
    (hF : ∀ n ∈ F, 1 ≤ n) (h0 : ∑ n ∈ F, ‖b n‖ / (n : ℝ) ^ c = 0) : ∀ n ∈ F, b n = 0 := by
  intro n hn
  have hnn : ∀ i ∈ F, 0 ≤ ‖b i‖ / (i : ℝ) ^ c := fun i _ =>
    div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 n hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ c :=
    Real.rpow_pos_of_pos (by exact_mod_cast (hF n hn)) c
  exact norm_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hpos.ne')

/-- When `b = 0` on `F`, the Dirichlet polynomial `∑_{n ∈ F} b n / n^(c + iτ)` is `0`. -/
theorem dirichlet_poly_eq_zero_free {F : Finset ℕ} {b : ℕ → ℂ} {c : ℝ}
    (hb0 : ∀ n ∈ F, b n = 0) (τ : ℝ) :
    ∑ n ∈ F, b n / (n : ℂ) ^ ((c : ℂ) + (τ : ℂ) * Complex.I) = 0 :=
  Finset.sum_eq_zero fun n hn => by rw [hb0 n hn, zero_div]

/-- When `b = 0` on `F`, `∑_{n ∈ F} ‖b n‖² / (n n)^c = 0`. -/
theorem sum_sq_eq_zero_moment_free {F : Finset ℕ} {b : ℕ → ℂ} {c : ℝ}
    (hb0 : ∀ n ∈ F, b n = 0) : ∑ n ∈ F, ‖b n‖ ^ 2 / ((n * n : ℕ) : ℝ) ^ c = 0 :=
  Finset.sum_eq_zero fun n hn => by rw [hb0 n hn]; simp

/-- A nonempty `F` with `n ≤ Q` on it and `1 ≤ n` gives `0 < Q`, read from `S > 0`. -/
theorem Q_pos_of_sum_pos_free {F : Finset ℕ} {b : ℕ → ℂ} {c Q : ℝ} (hF : ∀ n ∈ F, 1 ≤ n)
    (hQ : ∀ n ∈ F, (n : ℝ) ≤ Q) (hpos : 0 < ∑ n ∈ F, ‖b n‖ / (n : ℝ) ^ c) : 0 < Q := by
  obtain ⟨n, hn⟩ : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hpos
  exact lt_of_lt_of_le (by exact_mod_cast (hF n hn)) (hQ n hn)

/-- `head_second_moment_grade` (HeadGrade.lean) is satisfied by its witness alone. -/
theorem head_second_moment_grade_isFree : type_of% @head_second_moment_grade := by
  intro F b c cw T₀ hc hcw hT₀ hcT hF hb hgate
  rcases (sum_norm_div_rpow_nonneg_moment_free (F := F) (b := b) (c := c)).eq_or_lt with h0 | hpos
  · have hb0 := eq_zero_of_sum_div_rpow_eq_zero_moment_free hF h0.symm
    refine ⟨0, le_rfl, ?_⟩
    rw [← h0, sum_sq_eq_zero_moment_free hb0]
    simp [dirichlet_poly_eq_zero_free hb0]
  · have hK : 0 < 2 * Real.pi * T₀ / cw := by have := Real.pi_pos; positivity
    exact ⟨_, le_max_left _ _, le_mul_add_four_max_free hK (by linarith) hpos⟩

/-- `head_second_moment_grade_low` (HeadGrade.lean) is satisfied by its witness alone. -/
theorem head_second_moment_grade_low_isFree : type_of% @head_second_moment_grade_low := by
  intro F b c cw T₀ Q hc0 hc1 hcw hT₀ hF hb hgate hQ
  rcases (sum_norm_div_rpow_nonneg_moment_free (F := F) (b := b) (c := c)).eq_or_lt with h0 | hpos
  · have hb0 := eq_zero_of_sum_div_rpow_eq_zero_moment_free hF h0.symm
    refine ⟨0, le_rfl, ?_⟩
    rw [← h0, sum_sq_eq_zero_moment_free hb0]
    simp [dirichlet_poly_eq_zero_free hb0]
  · have hK : 0 < 2 * Real.pi * T₀ / cw := by have := Real.pi_pos; positivity
    have hQ0 := Q_pos_of_sum_pos_free hF hQ hpos
    exact ⟨_, le_max_left _ _, le_mul_add_four_max_free hK (by linarith)
      (mul_pos (Real.rpow_pos_of_pos hQ0 _) hpos)⟩

/-- `head_second_moment_grade_low_width` (WidthGrade.lean) is satisfied by its witness alone. -/
theorem head_second_moment_grade_low_width_isFree :
    type_of% @head_second_moment_grade_low_width := by
  intro F b c cw A T₀ Q hc0 hc1 hcw hA hAT hF hb hgate hQ
  rcases (sum_norm_div_rpow_nonneg_moment_free (F := F) (b := b) (c := c)).eq_or_lt with h0 | hpos
  · have hb0 := eq_zero_of_sum_div_rpow_eq_zero_moment_free hF h0.symm
    refine ⟨0, le_rfl, ?_⟩
    rw [← h0, sum_sq_eq_zero_moment_free hb0]
    simp [dirichlet_poly_eq_zero_free hb0]
  · have hA0 : 0 < A := by linarith
    have hT0 : 0 < T₀ := by linarith
    have hK : 0 < 2 * Real.pi * T₀ ^ 2 / (A * cw) := by have := Real.pi_pos; positivity
    have hQ0 := Q_pos_of_sum_pos_free hF hQ hpos
    exact ⟨_, le_max_left _ _, le_mul_add_four_max_free hK hA0
      (mul_pos (Real.rpow_pos_of_pos hQ0 _) hpos)⟩

/-- `head_second_moment_grade_width` (WidthGrade.lean) is satisfied by its witness alone. -/
theorem head_second_moment_grade_width_isFree : type_of% @head_second_moment_grade_width := by
  intro F b c cw A T₀ hc hcw hA hAT hcA hF hb hgate
  rcases (sum_norm_div_rpow_nonneg_moment_free (F := F) (b := b) (c := c)).eq_or_lt with h0 | hpos
  · have hb0 := eq_zero_of_sum_div_rpow_eq_zero_moment_free hF h0.symm
    refine ⟨0, le_rfl, ?_⟩
    rw [← h0, sum_sq_eq_zero_moment_free hb0]
    simp [dirichlet_poly_eq_zero_free hb0]
  · have hA0 : 0 < A := by linarith
    have hT0 : 0 < T₀ := by linarith
    have hK : 0 < 2 * Real.pi * T₀ ^ 2 / (A * cw) := by have := Real.pi_pos; positivity
    exact ⟨_, le_max_left _ _, le_mul_add_four_max_free hK (by linarith) hpos⟩

/-- `line_moment_grade_low_width` (WidthGrade.lean) is satisfied by its witness alone. -/
theorem line_moment_grade_low_width_isFree : type_of% @line_moment_grade_low_width := by
  intro F b c A Q hc34 hc1 hA hQ1 hF hb hgate hQ
  rcases (sum_norm_div_rpow_nonneg_moment_free (F := F) (b := b) (c := c)).eq_or_lt with h0 | hpos
  · have hb0 := eq_zero_of_sum_div_rpow_eq_zero_moment_free hF h0.symm
    refine ⟨0, le_rfl, ?_⟩
    rw [← h0]
    simp [dirichlet_poly_eq_zero_free hb0]
  · have hA0 : 0 < A := by linarith
    have hK : 0 < Real.pi / A := div_pos Real.pi_pos hA0
    exact ⟨_, le_max_left _ _, le_mul_add_four_max_mul_free hK hA0
      (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hpos)⟩

/-- `line_moment_grade_width` (WidthGrade.lean) is satisfied by its witness alone. -/
theorem line_moment_grade_width_isFree : type_of% @line_moment_grade_width := by
  intro F b c A hc hA hcA hF hb hgate
  rcases (sum_norm_div_rpow_nonneg_moment_free (F := F) (b := b) (c := c)).eq_or_lt with h0 | hpos
  · have hb0 := eq_zero_of_sum_div_rpow_eq_zero_moment_free hF h0.symm
    refine ⟨0, le_rfl, ?_⟩
    rw [← h0]
    simp [dirichlet_poly_eq_zero_free hb0]
  · have hA0 : 0 < A := by linarith
    have hK : 0 < Real.pi / A := div_pos Real.pi_pos hA0
    exact ⟨_, le_max_left _ _, le_mul_add_four_max_mul_free hK (by linarith) hpos⟩

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.head_second_moment_grade_isFree Salt.MR.head_second_moment_grade_low_isFree
  Salt.MR.head_second_moment_grade_low_width_isFree Salt.MR.head_second_moment_grade_width_isFree
  Salt.MR.line_moment_grade_low_width_isFree Salt.MR.line_moment_grade_width_isFree
