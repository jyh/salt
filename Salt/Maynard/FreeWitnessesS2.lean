/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Maynard.Endgame
import Salt.Maynard.S2MainLowerRel

/-!
# Three Maynard `S₂` lines: the `free` class driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, or its size can make the antecedent false,
so the WITNESS ALONE satisfies the statement.

* `s2CompatFormM_ge_sixteenth` assumes `0 < B₁`, so a large `C` makes its antecedent
  `32 C log R ≤ B₁ D₀` false.
* `s2CompatFormM_ge_cheb` and `s2main_lower_rel`: `C` multiplies `B₁ · A₁^(k-1) ≥ 0`, inside a
  positive factor `log R / D₀`. When `B₁ · A₁^(k-1) > 0`, the witness read off the two sides
  closes each. When it is `0`, the box `sqfCop (R₀ k R T) (W k)` is EMPTY (each of its terms
  `fWt r / φ r` and `fWt r² / φ r` is positive, `fWt_pos`). Then `fTilde ≡ 0` and the tensor
  weight `yTensor ≡ 0`, so both sides are `0`: `s2CompatFormM`, `Qdiag_m` and the `Δ`-sum of the
  zero weight vanish. This case is reached at an admitted point (any `T ≤ 0` gives `R₀ ≤ 1`).
  It closes by the weight's own shape, never by a bound on either side.

Each theorem `<name>_isFree` has EXACTLY the landed statement's type (`type_of% @<name>`) and a
proof that never names the landed theorem. The helpers state no `∃`.
-/

namespace Salt.Maynard

/-- `B₁ A₁^(k-1) = 0` with `R ≥ 2` empties the box `sqfCop (R₀ k R T) (W k)`. -/
theorem sqfCop_eq_empty_of_B1_mul_free [TupleChoice] {k R : ℕ} {T : ℝ} (hR : 2 ≤ R)
    (h0 : B1 k R (W k) T * A1 k R (W k) T ^ (k - 1) = 0) :
    sqfCop (R0 k R T) (W k) = ∅ := by
  by_contra hne
  obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hpos : ∀ s ∈ sqfCop (R0 k R T) (W k), 1 ≤ s ∧ (0 : ℝ) < (Nat.totient s : ℝ) := by
    intro s hs
    have hsq : Squarefree s := (Finset.mem_filter.1 hs).2.1
    have hs0 : s ≠ 0 := by rintro rfl; exact not_squarefree_zero hsq
    exact ⟨Nat.one_le_iff_ne_zero.2 hs0,
      by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hs0)⟩
  have hB : 0 < B1 k R (W k) T := by
    unfold B1
    exact Finset.sum_pos (fun s hs => div_pos (fWt_pos (hpos s hs).1 hR) (hpos s hs).2) ⟨r, hr⟩
  have hA : 0 < A1 k R (W k) T := by
    unfold A1
    exact Finset.sum_pos
      (fun s hs => div_pos (pow_pos (fWt_pos (hpos s hs).1 hR) 2) (hpos s hs).2) ⟨r, hr⟩
  exact mul_ne_zero hB.ne' (pow_ne_zero _ hA.ne') h0

/-- An empty box makes the tensor weight `0` (`k ≥ 1`). -/
theorem yTensor_eq_zero_of_empty_free [TupleChoice] {k R : ℕ} {T : ℝ} (hk : 1 ≤ k)
    (hS : sqfCop (R0 k R T) (W k) = ∅) : yTensor k R T = fun _ => 0 := by
  funext r
  unfold yTensor
  split_ifs
  · apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    unfold fTilde
    rw [hS]
    simp
  · rfl

/-- The compatible form of the zero weight is `0`. -/
theorem s2CompatFormM_zero_free (k R W : ℕ) (m : Fin k) :
    s2CompatFormM k R W m (fun _ => 0) = 0 := by
  simp [s2CompatFormM, s2Summand, lam, wSum]

/-- The diagonal form of the zero weight is `0`. -/
theorem Qdiag_m_zero_free [TupleChoice] (k R : ℕ) (m : Fin k) :
    Qdiag_m k R m (fun _ => 0) = 0 := by
  simp [Qdiag_m, lam, wSum]

/-- `v ≥ M − 4 C L / D · P − E` at `C = max 0 ((M − E − v) D / (4 L P))`, for `L, D, P > 0`. -/
theorem ge_sub_four_max_free {v M E L D P : ℝ} (hL : 0 < L) (hD : 0 < D) (hP : 0 < P) :
    v ≥ M - 4 * max 0 ((M - E - v) * D / (4 * L * P)) * L / D * P - E := by
  have hM := le_max_right 0 ((M - E - v) * D / (4 * L * P))
  generalize max 0 ((M - E - v) * D / (4 * L * P)) = C at hM ⊢
  have h4 : 0 < 4 * L * P := by positivity
  have h1 : (M - E - v) * D ≤ C * (4 * L * P) := (div_le_iff₀ h4).1 hM
  have h2 : M - E - v ≤ C * (4 * L * P) / D := (le_div_iff₀ hD).2 h1
  have h3 : 4 * C * L / D * P = C * (4 * L * P) / D := by ring
  rw [h3]
  linarith

/-- `v ≥ S − 2 C L / D · B · (2 A)` at `C = max 0 ((S − v) D / (4 L (B A)))`,
for `L, D, B A > 0`. -/
theorem ge_sub_two_max_free {v S L D B A : ℝ} (hL : 0 < L) (hD : 0 < D) (hBA : 0 < B * A) :
    v ≥ S - 2 * max 0 ((S - v) * D / (4 * L * (B * A))) * L / D * B * (2 * A) := by
  have hM := le_max_right 0 ((S - v) * D / (4 * L * (B * A)))
  generalize max 0 ((S - v) * D / (4 * L * (B * A))) = C at hM ⊢
  have h4 : 0 < 4 * L * (B * A) := by positivity
  have h1 : (S - v) * D ≤ C * (4 * L * (B * A)) := (div_le_iff₀ h4).1 hM
  have h2 : S - v ≤ C * (4 * L * (B * A)) / D := (le_div_iff₀ hD).2 h1
  have h3 : 2 * C * L / D * B * (2 * A) = C * (4 * L * (B * A)) / D := by ring
  rw [h3]
  linarith

/-- `D₀ k > 0` from `c k² ≤ D₀ k`, `c > 0`, `k ≥ 1`. -/
theorem D0_pos_free [TupleChoice] {k c : ℕ} (hc : 0 < c) (hk : 1 ≤ k) (hD : c * k ^ 2 ≤ D₀ k) :
    (0 : ℝ) < (D₀ k : ℝ) := by
  have h : 0 < c * k ^ 2 := Nat.mul_pos hc (pow_pos hk 2)
  exact_mod_cast lt_of_lt_of_le h hD

/-- `s2CompatFormM_ge_sixteenth` (Endgame.lean) is satisfied by its witness alone. -/
theorem s2CompatFormM_ge_sixteenth_isFree : type_of% @s2CompatFormM_ge_sixteenth := by
  intro inst k R T m hR hk hD hB1pos hA1nn hcheb
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hBD : 0 ≤ B1 k R (W k) T * (D₀ k : ℝ) := mul_nonneg hB1pos.le (Nat.cast_nonneg _)
  refine ⟨B1 k R (W k) T * (D₀ k : ℝ) / (32 * Real.log R) + 1,
    by have := div_nonneg hBD (by positivity : (0 : ℝ) ≤ 32 * Real.log R); linarith, ?_⟩
  intro h
  exfalso
  have he : 32 * (B1 k R (W k) T * (D₀ k : ℝ) / (32 * Real.log R) + 1) * Real.log R
      = B1 k R (W k) T * (D₀ k : ℝ) + 32 * Real.log R := by
    field_simp
  linarith

/-- `s2CompatFormM_ge_cheb` (Endgame.lean) is satisfied by its witness alone. -/
theorem s2CompatFormM_ge_cheb_isFree : type_of% @s2CompatFormM_ge_cheb := by
  intro inst k R T m hR hk hD hcheb
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hD0 := D0_pos_free (c := 24) (by norm_num) hk hD
  have hP : 0 ≤ B1 k R (W k) T * A1 k R (W k) T ^ (k - 1) :=
    mul_nonneg (B1_nonneg k R (W k) T hR) (pow_nonneg (A1_nonneg k R (W k) T) _)
  rcases hP.eq_or_lt with h0 | hpos
  · have hy := yTensor_eq_zero_of_empty_free (T := T) hk (sqfCop_eq_empty_of_B1_mul_free hR h0.symm)
    refine ⟨0, le_rfl, ?_⟩
    rw [hy, s2CompatFormM_zero_free]
    have h2 : B1 k R (W k) T ^ 2 * A1 k R (W k) T ^ (k - 1) = 0 := by
      have : B1 k R (W k) T ^ 2 * A1 k R (W k) T ^ (k - 1)
          = B1 k R (W k) T * (B1 k R (W k) T * A1 k R (W k) T ^ (k - 1)) := by ring
      rw [this, ← h0, mul_zero]
    have h3 : (1 / 4 : ℝ) * B1 k R (W k) T ^ 2 * A1 k R (W k) T ^ (k - 1)
        = 1 / 4 * (B1 k R (W k) T ^ 2 * A1 k R (W k) T ^ (k - 1)) := by ring
    rw [h3, h2, ← h0]
    norm_num
  · exact ⟨_, le_max_left _ _, ge_sub_four_max_free hL hD0 hpos⟩

/-- `s2main_lower_rel` (S2MainLowerRel.lean) is satisfied by its witness alone. -/
theorem s2main_lower_rel_isFree : type_of% @s2main_lower_rel := by
  intro inst k R m T hR hk hD
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hD0 := D0_pos_free (c := 12) (by norm_num) hk hD
  have hP : 0 ≤ B1 k R (W k) T * A1 k R (W k) T ^ (k - 1) :=
    mul_nonneg (B1_nonneg k R (W k) T hR) (pow_nonneg (A1_nonneg k R (W k) T) _)
  rcases hP.eq_or_lt with h0 | hpos
  · have hy := yTensor_eq_zero_of_empty_free (T := T) hk (sqfCop_eq_empty_of_B1_mul_free hR h0.symm)
    refine ⟨0, le_rfl, ?_⟩
    rw [hy, Qdiag_m_zero_free]
    simp
  · exact ⟨_, le_max_left _ _, ge_sub_two_max_free hL hD0 hpos⟩

end Salt.Maynard

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Maynard.s2CompatFormM_ge_sixteenth_isFree
  Salt.Maynard.s2CompatFormM_ge_cheb_isFree Salt.Maynard.s2main_lower_rel_isFree
