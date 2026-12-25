/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.HeadGrade

/-!
# `hband_discharge` is satisfied by its own constant (O114)

`scripts/check_free_constants.py` reads two shapes of statement whose real constant is free, and
declares that it does not see a constant with a `∀` after it. `hband_discharge` is such a case: its
`Cb` is bound after the finite set `F`, the coefficients `b` and the width `a`, and what follows
ranges over `F` and over fibres of a map on `F`. A weighted sum over `F × F` satisfies it, with no
use of the bound on `b` or of the gate on `F`.

The landed proof gives more than the statement says: its constant is that of
`shortInterval_vonMangoldt_le`, the same for every `F`, `b` and `a`.

The theorem below has EXACTLY the landed statement's type (`type_of%`) and a proof that never names
the landed theorem.
-/

namespace Salt.MR

/-- `hband_discharge` (HeadGrade.lean) is satisfied by its witness alone: `Cb` is bound after `F`,
`b` and `a`, `n` and `m` run over the finite set `F`, and each `m` lies in one fibre `k`, so a
weighted sum over `F × F` serves. -/
theorem hband_discharge_isFree : type_of% @hband_discharge := by
  intro F b a ha4 hF hb hygate
  have ha : 0 < a := by linarith
  let w : ℕ → ℕ → ℝ := fun n m => ‖b m‖ * (a / (n : ℝ))
    * Real.exp (((⌊a * (Real.log (n : ℝ) - Real.log (m : ℝ))⌋₊ : ℕ) : ℝ) / a)
  have hw0 : ∀ n m, 0 ≤ w n m := fun n m =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg ha.le (Nat.cast_nonneg _)))
      (Real.exp_pos _).le
  refine ⟨∑ n ∈ F, ∑ m ∈ F, w n m,
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => hw0 n m, fun n hn k => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hF n hn
  have hE : 0 ≤ (n : ℝ) / a * Real.exp (-((k : ℝ) / a)) := by positivity
  have h1 : ∀ m ∈ (F.filter (· < n)).filter
      (fun m : ℕ => ⌊a * (Real.log (n : ℝ) - Real.log (m : ℝ))⌋₊ = k),
      ‖b m‖ = w n m * ((n : ℝ) / a * Real.exp (-((k : ℝ) / a))) := by
    intro m hm
    have hk := (Finset.mem_filter.1 hm).2
    change ‖b m‖ = ‖b m‖ * (a / (n : ℝ))
      * Real.exp (((⌊a * (Real.log (n : ℝ) - Real.log (m : ℝ))⌋₊ : ℕ) : ℝ) / a)
      * ((n : ℝ) / a * Real.exp (-((k : ℝ) / a)))
    rw [hk]
    have he : Real.exp ((k : ℝ) / a) * Real.exp (-((k : ℝ) / a)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hc : a / (n : ℝ) * ((n : ℝ) / a) = 1 := by field_simp
    calc ‖b m‖ = ‖b m‖ * (a / (n : ℝ) * ((n : ℝ) / a))
          * (Real.exp ((k : ℝ) / a) * Real.exp (-((k : ℝ) / a))) := by rw [he, hc]; ring
      _ = _ := by ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    ((Finset.filter_subset (fun m : ℕ => ⌊a * (Real.log (n : ℝ) - Real.log (m : ℝ))⌋₊ = k)
      (F.filter (· < n))).trans (Finset.filter_subset (· < n) F)) fun m _ _ => hw0 n m
  have h3 : ∑ m ∈ F, w n m ≤ ∑ n ∈ F, ∑ m ∈ F, w n m :=
    Finset.single_le_sum (f := fun n => ∑ m ∈ F, w n m)
      (fun n _ => Finset.sum_nonneg fun m _ => hw0 n m) hn
  exact (mul_le_mul_of_nonneg_right (h2.trans h3) hE).trans (le_of_eq (by ring))

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.hband_discharge_isFree
