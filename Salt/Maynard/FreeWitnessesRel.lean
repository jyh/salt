/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Maynard.FreeWitnesses
import Salt.Maynard.LamBoundSharp
import Salt.Maynard.Lemma53Rel
import Salt.Maynard.S2CompatEH
import Salt.Maynard.S2MainLower

/-!
# Four more Maynard statements and the `free` class, driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, or its size can make the antecedent false,
so the WITNESS ALONE satisfies the statement.

* `lemma53_rel`: `C` multiplies `∏_{i≠m} fTilde (v i)`. Where that weight is positive, the witness
  read off the two sides closes the statement. Where it is `0`, both sides are `0` by the weight's
  own shape.
* `s2main_lower`: `C` multiplies a sum of absolute contractions. Where the sum is positive, the
  witness closes the statement. Where it is `0`, the statement says that the quadratic form is
  `≥ 0`, and the exact diagonal form (`s2_diag_lam_restricted`, an identity) gives that.
* `lam_abs_le_sharp`, which the baseline does not list (its shape is outside the checker's two):
  `C` is bound after `R`, `W` and `y`, and the bound runs over a finite index set, so the sum of
  the left sides serves.
* A FINDING, not a witness: in `abs_S2m_sub_compatMain_le_disc`, `L` multiplies a sum of
  discrepancies, and that sum is `0` at `k = 1` with `W 1 = 1`
  (`disc_multiplier_vanishes_free`), which a tuple choice admits (`W_one_eq_one_free`). There the
  statement is its content: an equation between `S2m` and its main term. Where the sum is
  positive a large `L` satisfies it.

Each theorem `<name>_isFree` has EXACTLY the landed statement's type (`type_of% @<name>`) and a
proof that never names the landed theorem. The helpers state no `∃`.
-/

namespace Salt.Maynard

/-- `v ≤ P · (C L / D)` at `C = max 0 (v D / (P L))`, for `P, L, D > 0`. -/
theorem le_mul_max_div_free {v P L D : ℝ} (hP : 0 < P) (hL : 0 < L) (hD : 0 < D) :
    v ≤ P * (max 0 (v * D / (P * L)) * L / D) := by
  have hPL : 0 < P * L := mul_pos hP hL
  have h2 := (div_le_iff₀ hPL).1 (le_max_right 0 (v * D / (P * L)))
  have h3 : P * (max 0 (v * D / (P * L)) * L / D)
      = max 0 (v * D / (P * L)) * (P * L) / D := by ring
  rw [h3]
  exact (le_div_iff₀ hD).2 h2

/-- `v ≥ M − (2 C L / D) · S` at `C = max 0 ((M − v) D / (2 L S))`, for `L, D, S > 0`. -/
theorem ge_sub_mul_max_free {v M L D S : ℝ} (hL : 0 < L) (hD : 0 < D) (hS : 0 < S) :
    v ≥ M - (2 * max 0 ((M - v) * D / (2 * L * S)) * L / D) * S := by
  have h4 : 0 < 2 * L * S := by positivity
  have h1 := (div_le_iff₀ h4).1 (le_max_right 0 ((M - v) * D / (2 * L * S)))
  have h2 := (le_div_iff₀ hD).2 h1
  have h3 : (2 * max 0 ((M - v) * D / (2 * L * S)) * L / D) * S
      = max 0 ((M - v) * D / (2 * L * S)) * (2 * L * S) / D := by ring
  rw [h3]
  linarith

/-- `D₀ k > 0` from `12 k² ≤ D₀ k` and `k ≥ 1`. -/
theorem D0_pos_of_twelve_free [TupleChoice] {k : ℕ} (hk : 1 ≤ k) (hD : 12 * k ^ 2 ≤ D₀ k) :
    (0 : ℝ) < (D₀ k : ℝ) := by
  have h12 : 0 < 12 * k ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hk 2)
  exact_mod_cast lt_of_lt_of_le h12 hD

/-- `lemma53_rel` (Lemma53Rel.lean) is satisfied by its witness alone; where the weight
`∏_{i≠m} fTilde (v i)` is `0`, both sides are `0` by the weight's own shape. -/
theorem lemma53_rel_isFree : type_of% @lemma53_rel := by
  intro inst k R T m v hvm hR hvsupp hk hD
  have hPnn : 0 ≤ ∏ i ∈ Finset.univ.erase m, fTilde k R T (v i) :=
    Finset.prod_nonneg fun i _ => fTilde_nonneg k R T _ hR
  rcases hPnn.eq_or_lt with h0 | hpos
  · obtain ⟨i₀, hi₀mem, hi₀0⟩ := Finset.prod_eq_zero_iff.mp h0.symm
    have hi₀ne : i₀ ≠ m := Finset.ne_of_mem_erase hi₀mem
    have hyM0 : yM k R (W k) m (yTensor k R T) v = 0 := by
      have hV0 : lamPhiContractM k R (W k) m (yTensor k R T) v = 0 := by
        rw [lamPhiContractM_collapse k R (W k) m (yTensor k R T) v hvm]
        refine Finset.sum_eq_zero fun a ha => ?_
        by_cases hcond : ∀ i, v i ∣ a i
        · have hya : yTensor k R T a = 0 := by
            simp only [yTensor, if_pos ha]
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            have hle : fTilde k R T (a i₀) ≤ fTilde k R T (v i₀) :=
              fTilde_anti k R T hR (v i₀) (a i₀)
                (Nat.pos_of_ne_zero (((mem_kSieveIndex_iff a).mp ha).1 i₀).ne_zero) (hcond i₀)
            exact le_antisymm (hi₀0 ▸ hle) (fTilde_nonneg k R T _ hR)
          rw [if_pos hcond, hya]
          ring
        · rw [if_neg hcond]
      simp only [yM, hV0, mul_zero]
    have hsum : (∑ am ∈ Finset.range R,
        yTensor k R T (Function.update v m am) / (Nat.totient am : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun am _ => ?_
      have hya : yTensor k R T (Function.update v m am) = 0 := by
        simp only [yTensor]
        split_ifs with hmem
        · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
          rw [Function.update_of_ne hi₀ne]
          exact hi₀0
        · rfl
      rw [hya, zero_div]
    exact ⟨0, le_rfl, by rw [hyM0, hsum]; simp⟩
  · exact ⟨_, le_max_left _ _,
      le_mul_max_div_free hpos (log_R_pos_free hR) (D0_pos_of_twelve_free hk hD)⟩

/-- `s2main_lower` (S2MainLower.lean) is satisfied by its witness wherever the sum that `C`
multiplies is positive. Where that sum is `0`, every contraction is `0` and the statement says
that the quadratic form is `≥ 0`, which its exact diagonal form gives (`s2_diag_lam_restricted`,
an identity). -/
theorem s2main_lower_isFree : type_of% @s2main_lower := by
  intro inst k R m y hy1 hysupp hR hk hD
  have hnn : ∀ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
      0 ≤ |∑ am ∈ Finset.range R, y (Function.update u m am) / (Nat.totient am : ℝ)|
        / ∏ i, (Nat.totient (u i) : ℝ) := fun u _ =>
    div_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
  rcases (Finset.sum_nonneg hnn).eq_or_lt with h0 | hpos
  · refine ⟨0, le_rfl, ?_⟩
    have hM : (∑ u ∈ (kSieveIndex k R (W k)).filter (fun u => u m = 1),
        (∑ am ∈ Finset.range R, y (Function.update u m am) / (Nat.totient am : ℝ)) ^ 2
          / ∏ i, (Nat.totient (u i) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rcases div_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0.symm u hu) with h | h
      · rw [abs_eq_zero.1 h]
        simp
      · rw [h, div_zero]
    rw [hM, ← h0, s2_diag_lam_restricted k R (W k) m y, mul_zero, sub_zero]
    exact Finset.sum_nonneg fun u _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _) (sq_nonneg _)
  · exact ⟨_, le_max_left _ _,
      ge_sub_mul_max_free (log_R_pos_free hR) (D0_pos_of_twelve_free hk hD) hpos⟩

/-- `lam_abs_le_sharp` (LamBoundSharp.lean) is satisfied by its witness alone: `C` is bound after
`R`, `W` and `y`, and the bound runs over the finite set `kSieveIndex k R W`, so the sum of the
left sides serves. `lam_abs_le_sharp_uniform` binds its constant before `R` and `y`. -/
theorem lam_abs_le_sharp_isFree : type_of% @lam_abs_le_sharp := by
  intro k R W y hy1 hR hW
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hL : 1 ≤ (1 + Real.log (R : ℝ)) ^ (k + 1) :=
    one_le_pow₀ (by have := Real.log_nonneg hR1; linarith)
  refine ⟨max 1 (∑ d ∈ kSieveIndex k R W, |lam k R W y d|), le_max_left _ _, fun d hd => ?_⟩
  have h1 : |lam k R W y d| ≤ ∑ d ∈ kSieveIndex k R W, |lam k R W y d| :=
    Finset.single_le_sum (f := fun d => |lam k R W y d|) (fun _ _ => abs_nonneg _) hd
  exact (h1.trans (le_max_right _ _)).trans
    (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) hL)

/-- At modulus `1` the maximal discrepancy is `0`. -/
theorem maxDiscrepancy_one_free (x : ℕ) : maxDiscrepancy x 1 = 0 := by
  unfold maxDiscrepancy
  rw [dif_neg one_ne_zero]
  refine le_antisymm (Finset.sup'_le _ _ fun a ha => ?_) ?_
  · have ha0 : a = 0 := by
      have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      omega
    simp [ha0]
  · exact (abs_nonneg _).trans (Finset.le_sup'
      (fun a => |(primesCount x 1 a : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient 1 : ℝ)|)
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 one_pos, by simp⟩ :
        0 ∈ (Finset.range 1).filter (fun a => Nat.Coprime a 1)))

/-- A FINDING, not a witness: the multiplier of `L` in `abs_S2m_sub_compatMain_le_disc`
(S2CompatEH.lean) is `0` for every `R`, `N`, `K₀` when `k = 1` and `W 1 = 1`. -/
theorem disc_multiplier_vanishes_free [TupleChoice] (hW : W 1 = 1) (K₀ N R : ℕ) (m : Fin 1) :
    (∑ d ∈ (kSieveIndex 1 R (W 1)).filter (fun d => d m = 1),
      ∑ e ∈ (kSieveIndex 1 R (W 1)).filter (fun e => e m = 1),
        (if IsCollisionPair d e then 0
          else maxDiscrepancy (K₀ * N + hSeq 1 m) (qMod 1 d e)
            + maxDiscrepancy (N + hSeq 1 m) (qMod 1 d e))) = 0 := by
  refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun e he => ?_
  have hd1 := (Finset.mem_filter.1 hd).2
  have he1 := (Finset.mem_filter.1 he).2
  have hq : qMod 1 d e = 1 := by
    have h0 : m = 0 := Subsingleton.elim _ _
    subst h0
    simp [qMod, hW, hd1, he1]
  rw [hq, maxDiscrepancy_one_free, maxDiscrepancy_one_free]
  simp

/-- The tuple choice `c` with its one-element tuple changed to `0`. -/
@[reducible] noncomputable def oneAtZeroFree (c : TupleChoice) : TupleChoice where
  tup k i := if k = 1 then 0 else c.tup k i
  inj k := by
    by_cases hk : k = 1
    · subst hk
      exact Function.injective_of_subsingleton _
    · simpa [hk] using c.inj k
  admissible k := by
    by_cases hk : k = 1
    · subst hk
      intro p hp
      haveI : Fact p.Prime := ⟨hp⟩
      refine ⟨1, fun h hh => ?_⟩
      have h0 : h = 0 := by simpa using hh
      rw [h0, Nat.cast_zero]
      exact zero_ne_one
    · simpa [hk] using c.admissible k
  sup_cube k hk := by
    have hk1 : k ≠ 1 := by omega
    simpa [hk1] using c.sup_cube k hk

/-- `W 1 = 1` is admitted: it holds for the choice `oneAtZeroFree c`. -/
theorem W_one_eq_one_free (c : TupleChoice) : @W (oneAtZeroFree c) 1 = 1 := by
  letI := oneAtZeroFree c
  have hH : (H 1).sup id = 0 := by
    refine Nat.le_zero.1 (Finset.sup_le fun h hh => ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hh
    change (if (1 : ℕ) = 1 then 0 else c.tup 1 i) ≤ 0
    rw [if_pos rfl]
  have hD : D₀ 1 = 1 := by simp [D₀, hH]
  rw [W, hD]
  decide

/-- `disc_multiplier_vanishes_free` USED at the tuple choice `oneAtZeroFree c` and
`K₀ = N = R = 1`: its hypothesis `W 1 = 1` holds there (`W_one_eq_one_free`). -/
theorem disc_multiplier_vanishes_free_at (c : TupleChoice) :
    type_of% (@disc_multiplier_vanishes_free (oneAtZeroFree c) (W_one_eq_one_free c) 1 1 1 0) :=
  @disc_multiplier_vanishes_free (oneAtZeroFree c) (W_one_eq_one_free c) 1 1 1 0

end Salt.Maynard

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Maynard.lemma53_rel_isFree Salt.Maynard.s2main_lower_isFree
  Salt.Maynard.lam_abs_le_sharp_isFree
  Salt.Maynard.disc_multiplier_vanishes_free Salt.Maynard.W_one_eq_one_free
  Salt.Maynard.disc_multiplier_vanishes_free_at
