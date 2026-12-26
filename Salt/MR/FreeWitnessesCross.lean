/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.HeadGrade
import Salt.MR.JointHead

/-!
# `crossKer_grade_decayed`: the `free` class driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists `crossKer_grade_decayed` as `free`: its two constants
`Clo` and `Chi` enter the right side only through `4 Clo / c₁ · (Q · S₁)` and
`4 Chi / c₂ · S₁'` inside two square roots. Here `S₁ = ∑ ‖λ n‖ / n^(c₀−β)` and
`S₁' = ∑ ‖λ n‖ / n^(c₀+β)` run over the window `⌊y⌋ < n < ⌈X/y⌉`, and `Q = (X/y)^(1−(c₀−β))`.

* When `S₁ > 0`, some `λ n ≠ 0` on the window, so `S₁' > 0` and `X/y ≥ n ≥ 1`. Taking
  `Clo = Chi = t`, the right side grows like `t`, so a large `t` puts it above `crossKer`.
* When `S₁ = 0`, `λ` vanishes on the window, so `windowSum ≡ 0` and `crossKer = 0`, while the
  right side is `≥ 0` at `Clo = Chi = 0`. This case reads the left side's SHAPE (the integral of a
  product of `windowSum` norms), never a bound on it.

The theorem `crossKer_grade_decayed_isFree` has EXACTLY the landed statement's type
(`type_of% @crossKer_grade_decayed`) and a proof that never names the landed theorem.
The witness is drawn from an `Eventually`, so no helper states an `∃`.
-/

open Filter

namespace Salt.MR

/-- `crossKer_grade_decayed` (HeadGrade.lean) is satisfied by its witnesses alone. -/
theorem crossKer_grade_decayed_isFree : type_of% @crossKer_grade_decayed := by
  intro g X h y c₀ t₀ α β hg hX hh hcab hcb hcb1 hcb2 h4 hcbK hgate hwin
  have hXh : 0 < X + h := by linarith
  have hP : 0 < (X + h) ^ (c₀ - α - β) := Real.rpow_pos_of_pos hXh _
  have hc1 : 0 < 2 * (X + h) / h := by positivity
  have hc2 : 0 < 2 * (X + h) / h - (c₀ + β) + 1 := by linarith
  have hK : 0 < 2 * Real.pi * (2 * (X + h) / h) / (c₀ - α - β) := by
    have := Real.pi_pos; positivity
  have hn1 : ∀ n ∈ Finset.Ioo ⌊y⌋₊ ⌈X / y⌉₊, (1 : ℝ) ≤ (n : ℝ) := by
    intro n hn
    have := (Finset.mem_Ioo.1 hn).1
    exact_mod_cast (by omega : 1 ≤ n)
  have hS1nn : 0 ≤ ∑ n ∈ Finset.Ioo ⌊y⌋₊ ⌈X / y⌉₊,
      ‖lambdaLin (restrictAbove y g) n‖ / (n : ℝ) ^ (c₀ - β) :=
    Finset.sum_nonneg fun n _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hS2nn : 0 ≤ ∑ n ∈ Finset.Ioo ⌊y⌋₊ ⌈X / y⌉₊,
      ‖lambdaLin (restrictAbove y g) n‖ / (n : ℝ) ^ (c₀ + β) :=
    Finset.sum_nonneg fun n _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rcases hS1nn.eq_or_lt with h0 | hpos
  · -- the window carries no `λ`: `crossKer = 0`
    have hL0 : ∀ n ∈ Finset.Ioo ⌊y⌋₊ ⌈X / y⌉₊, lambdaLin (restrictAbove y g) n = 0 := by
      intro n hn
      have hnn : ∀ i ∈ Finset.Ioo ⌊y⌋₊ ⌈X / y⌉₊,
          0 ≤ ‖lambdaLin (restrictAbove y g) i‖ / (i : ℝ) ^ (c₀ - β) := fun i _ =>
        div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have ht := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0.symm n hn
      have hd : (0 : ℝ) < (n : ℝ) ^ (c₀ - β) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hn1 n hn)) _
      exact norm_eq_zero.1 ((div_eq_zero_iff.1 ht).resolve_right hd.ne')
    have hw : ∀ s, windowSum g X y s = 0 := fun s =>
      Finset.sum_eq_zero fun n hn => by rw [hL0 n hn, zero_div]
    have hcz : crossKer g X h y c₀ t₀ α β = 0 := by
      unfold crossKer
      simp [hw]
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    rw [hcz]
    exact add_nonneg (mul_nonneg (mul_nonneg hP.le zero_le_two)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg hS1nn hS2nn) (mul_nonneg zero_le_two hP.le))
  · -- some `λ n ≠ 0` on the window
    obtain ⟨n0, hn0, hpos0⟩ : ∃ n ∈ Finset.Ioo ⌊y⌋₊ ⌈X / y⌉₊,
        0 < ‖lambdaLin (restrictAbove y g) n‖ / (n : ℝ) ^ (c₀ - β) := by
      by_contra hne
      simp only [not_exists, not_and, not_lt] at hne
      have := Finset.sum_nonpos hne
      linarith
    have hLn : 0 < ‖lambdaLin (restrictAbove y g) n0‖ := by
      rcases (norm_nonneg (lambdaLin (restrictAbove y g) n0)).eq_or_lt with hz | hz
      · rw [← hz, zero_div] at hpos0
        exact absurd hpos0 (lt_irrefl 0)
      · exact hz
    have hn01 := hn1 n0 hn0
    have hS2 : 0 < ∑ n ∈ Finset.Ioo ⌊y⌋₊ ⌈X / y⌉₊,
        ‖lambdaLin (restrictAbove y g) n‖ / (n : ℝ) ^ (c₀ + β) :=
      Finset.sum_pos'
        (fun n _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        ⟨n0, hn0, div_pos hLn (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hn01) _)⟩
    have hXy : 0 < X / y := lt_of_lt_of_le (lt_of_lt_of_le one_pos hn01) (hwin n0 hn0)
    have hB1 : 0 < (X / y) ^ (1 - (c₀ - β)) * ∑ n ∈ Finset.Ioo ⌊y⌋₊ ⌈X / y⌉₊,
        ‖lambdaLin (restrictAbove y g) n‖ / (n : ℝ) ^ (c₀ - β) :=
      mul_pos (Real.rpow_pos_of_pos hXy _) hpos
    refine (Filter.Eventually.exists (f := atTop) ?_).elim
      (fun t (ht : 0 ≤ t ∧ _) => ⟨t, t, ht.1, ht.1, ht.2⟩)
    refine (eventually_ge_atTop 0).and ?_
    refine Filter.Tendsto.eventually_ge_atTop ?_ _
    apply Filter.tendsto_atTop_add_const_right
    apply Filter.Tendsto.const_mul_atTop (mul_pos hP two_pos)
    apply Filter.Tendsto.atTop_mul_atTop₀
    · refine Real.tendsto_sqrt_atTop.comp ?_
      apply Filter.Tendsto.const_mul_atTop hK
      apply Filter.tendsto_atTop_add_const_left
      apply Filter.Tendsto.atTop_mul_const hB1
      apply Filter.Tendsto.atTop_div_const hc1
      exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
    · refine Real.tendsto_sqrt_atTop.comp ?_
      apply Filter.Tendsto.const_mul_atTop hK
      apply Filter.tendsto_atTop_add_const_left
      apply Filter.Tendsto.atTop_mul_const hS2
      apply Filter.Tendsto.atTop_div_const hc2
      exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.crossKer_grade_decayed_isFree
