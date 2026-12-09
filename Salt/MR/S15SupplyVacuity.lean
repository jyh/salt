/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.S15Compose
import Salt.Entropy.Chowla.HloExport
import Salt.Tactic.AuditAxioms

/-!
# ⟦S15-SUPPLY-VACUITY⟧ — the four S15 supply antecedents are refutable

Four witnessed-scale corollaries of `S15Compose` take an antecedent
`∀ R : ChowlaRegime, S15Supply… Cg δ₀ Ct ρ x₀ Mfl R` at
`ρ = doorRhoOfDelta (s12DeltaSock δ₀ Kc)`:

* `logChowla2_witnessed_scale_conditional_graded` (`S15SupplyGraded`),
* `logChowla2_witnessed_scale_sharp` (`S15SupplySharp`),
* `logChowla2_witnessed_scale_conditional_graded_gk` (`S15SupplyGraded_gk K`),
* `logChowla2_witnessed_scale_sharp_gk` (`S15SupplySharp_gk K`).

Each supply's register (`S15Sel`, `S15Sel'`, `S15Sel_gk`, `S15Sel'_gk`) carries the line
`anchor : 14·loglog H₊ + log(1/ρ) + 33 ≤ 39·10^8`, which does not involve `M`.  The parameter
`ρ` is fixed before the `∀ R`, so `log(1/ρ)` is one real number, while a regime with
`loglog H₊` as large as asked exists (`chowlaRegime_exists_param_tower_45_hloCap` pins
`Hlo₀ ≤ H₋`, and `H₋ ≤ H₊` in every regime).  At such a regime `anchor` fails at every `M`,
so each `∀ R` antecedent is false, at every `ρ` and every constant tuple, with no hypothesis.
The four corollaries are therefore vacuous.  The model is `S15Supply_not_forall`
(`S15Compose`, §6), which settles the base `S15Supply` by its `∀ C'` clause instead.
-/

noncomputable section

namespace Salt.MR

open Salt.Entropy.Chowla

/-- For every real `T` there is a regime whose window top satisfies `T ≤ loglog H₊`: the
builder at `Hlo₀ = ⌈e^{e^T}⌉₊`, then `H₋ ≤ H₊` and `log` monotone twice. -/
theorem chowlaRegime_exists_loglog_Hhi_ge (T : ℝ) :
    ∃ R : ChowlaRegime, T ≤ Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) := by
  obtain ⟨R, -, hHlo, -, -⟩ :=
    chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num) le_rfl
      ⌈Real.exp (Real.exp T)⌉₊
  refine ⟨R, ?_⟩
  have hlo : ((⌈Real.exp (Real.exp T)⌉₊ : ℕ) : ℝ) ≤ ((R.Hlo : ℕ) : ℝ) := by
    exact_mod_cast hHlo
  have hhi : ((R.Hlo : ℕ) : ℝ) ≤ ((R.Hhi : ℕ) : ℝ) := by
    exact_mod_cast R.hHlohi
  have h1 : Real.exp (Real.exp T) ≤ ((R.Hhi : ℕ) : ℝ) :=
    le_trans (Nat.le_ceil _) (le_trans hlo hhi)
  have h2 : Real.exp T ≤ Real.log ((R.Hhi : ℕ) : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

/-- **⟦THE ANCHOR LINE FAILS AT SOME REGIME⟧** (`s15_anchor_refuted`) — at every real `ρ`,
some regime violates `14·loglog H₊ + log(1/ρ) + 33 ≤ 39·10^8`: take
`loglog H₊ ≥ |log(1/ρ)| + 3·10^8`. -/
theorem s15_anchor_refuted (ρ : ℝ) :
    ∃ R : ChowlaRegime,
      ¬ (14 * Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) + Real.log (1 / ρ) + 33 ≤ 39 * 10 ^ 8) := by
  obtain ⟨R, hR⟩ := chowlaRegime_exists_loglog_Hhi_ge (|Real.log (1 / ρ)| + 3 * 10 ^ 8)
  refine ⟨R, fun h => ?_⟩
  have ha := neg_abs_le (Real.log (1 / ρ))
  have hb := abs_nonneg (Real.log (1 / ρ))
  linarith

/-! ## The general forms, at every `ρ` -/

/-- `∀ R, S15SupplyGraded … R` is false at every constant tuple and every `ρ`. -/
theorem S15SupplyGraded_not_forall (Cg δ₀ Ct ρ : ℝ) (x₀ Mfl : ℕ) :
    ¬ ∀ R : ChowlaRegime, S15SupplyGraded Cg δ₀ Ct ρ x₀ Mfl R := by
  intro h
  obtain ⟨R, hR⟩ := s15_anchor_refuted ρ
  obtain ⟨M, -, hsel, -⟩ := h R
  exact hR hsel.anchor

/-- `∀ R, S15SupplySharp … R` is false at every constant tuple and every `ρ`. -/
theorem S15SupplySharp_not_forall (Cg δ₀ Ct ρ : ℝ) (x₀ Mfl : ℕ) :
    ¬ ∀ R : ChowlaRegime, S15SupplySharp Cg δ₀ Ct ρ x₀ Mfl R := by
  intro h
  obtain ⟨R, hR⟩ := s15_anchor_refuted ρ
  obtain ⟨M, hsel, -⟩ := h R
  exact hR hsel.anchor

/-- `∀ R, S15SupplyGraded_gk K … R` is false at every `K`, constant tuple and `ρ`. -/
theorem S15SupplyGraded_gk_not_forall (K : ℕ) (Cg δ₀ Ct ρ : ℝ) (x₀ Mfl : ℕ) :
    ¬ ∀ R : ChowlaRegime, S15SupplyGraded_gk K Cg δ₀ Ct ρ x₀ Mfl R := by
  intro h
  obtain ⟨R, hR⟩ := s15_anchor_refuted ρ
  obtain ⟨M, -, hsel, -⟩ := h R
  exact hR hsel.anchor

/-- `∀ R, S15SupplySharp_gk K … R` is false at every `K`, constant tuple and `ρ`. -/
theorem S15SupplySharp_gk_not_forall (K : ℕ) (Cg δ₀ Ct ρ : ℝ) (x₀ Mfl : ℕ) :
    ¬ ∀ R : ChowlaRegime, S15SupplySharp_gk K Cg δ₀ Ct ρ x₀ Mfl R := by
  intro h
  obtain ⟨R, hR⟩ := s15_anchor_refuted ρ
  obtain ⟨M, hsel, -⟩ := h R
  exact hR hsel.anchor

/-! ## The four consumer antecedents, at `ρ = doorRhoOfDelta (s12DeltaSock δ₀ Kc)`

The antecedent of each corollary, at every constant tuple its `∃` could pick: false, so the
corollary is vacuous. -/

/-- The antecedent of `logChowla2_witnessed_scale_conditional_graded` is false. -/
theorem S15SupplyGraded_forall_false (Cg δ₀ Ct Kc : ℝ) (x₀ Mfl : ℕ) :
    ¬ ∀ R : ChowlaRegime,
      S15SupplyGraded Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ Mfl R :=
  S15SupplyGraded_not_forall _ _ _ _ _ _

/-- The antecedent of `logChowla2_witnessed_scale_sharp` is false. -/
theorem S15SupplySharp_forall_false (Cg δ₀ Ct Kc : ℝ) (x₀ Mfl : ℕ) :
    ¬ ∀ R : ChowlaRegime,
      S15SupplySharp Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ Mfl R :=
  S15SupplySharp_not_forall _ _ _ _ _ _

/-- The antecedent of `logChowla2_witnessed_scale_conditional_graded_gk` is false. -/
theorem S15SupplyGraded_gk_forall_false (K : ℕ) (Cg δ₀ Ct Kc : ℝ) (x₀ Mfl : ℕ) :
    ¬ ∀ R : ChowlaRegime,
      S15SupplyGraded_gk K Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ Mfl R :=
  S15SupplyGraded_gk_not_forall _ _ _ _ _ _ _

/-- The antecedent of `logChowla2_witnessed_scale_sharp_gk` is false. -/
theorem S15SupplySharp_gk_forall_false (K : ℕ) (Cg δ₀ Ct Kc : ℝ) (x₀ Mfl : ℕ) :
    ¬ ∀ R : ChowlaRegime,
      S15SupplySharp_gk K Cg δ₀ Ct (doorRhoOfDelta (s12DeltaSock δ₀ Kc)) x₀ Mfl R :=
  S15SupplySharp_gk_not_forall _ _ _ _ _ _ _

end Salt.MR

end

#audit_axioms Salt.MR.chowlaRegime_exists_loglog_Hhi_ge
#audit_axioms Salt.MR.s15_anchor_refuted
#audit_axioms Salt.MR.S15SupplyGraded_not_forall
#audit_axioms Salt.MR.S15SupplySharp_not_forall
#audit_axioms Salt.MR.S15SupplyGraded_gk_not_forall
#audit_axioms Salt.MR.S15SupplySharp_gk_not_forall
#audit_axioms Salt.MR.S15SupplyGraded_forall_false
#audit_axioms Salt.MR.S15SupplySharp_forall_false
#audit_axioms Salt.MR.S15SupplyGraded_gk_forall_false
#audit_axioms Salt.MR.S15SupplySharp_gk_forall_false
