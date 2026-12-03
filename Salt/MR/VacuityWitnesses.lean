/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.USetPins
import Salt.MR.BigXiArc
import Salt.MR.LargeValues
import Salt.MR.USetChiTS
import Salt.MR.M4RowsChiZero
import Salt.MR.M4Band
import Salt.MR.SupStation
import Salt.MR.M4Puncture
import Salt.Tactic.AuditAxioms
import Salt.Twelve.PhiUpperReindex
import Salt.Parity.Z
import Salt.BV.AbelCore
import Salt.SW.Gate
import Salt.HB.CrownAssembly
import Salt.BrunLower.Defs
import Salt.TwinBar.WallUnconditional
import Salt.MR.GradeWindowC
import Salt.Chen.WeightTrivia
import Salt.MR.StrideGradeReceipt12b
import Salt.TwinBar.ParityWall
import Salt.MaynardK.ICRel
import Salt.MaynardK.JMainSplit
import Salt.MaynardK.F1

/-!
# Witnesses for hypothesis bundles (O114, Tier A)

The corpus takes each bundle below as a hypothesis. The vacuity census (`scripts/vacuity_census.py`,
Tier A) asks of such a bundle that it CAN hold: one closed declaration that inhabits it. Each
theorem here is that declaration. Where a producing theorem exists, the witness instantiates it at a
concrete point, so the producer's own hypotheses are discharged there:

| bundle | uses | witness | producer |
|---|---|---|---|
| `TannGate` | 71 | `X = e^1024`, `Tann = X / log X` | `TannGate_of_row_height` |
| `NearRatTight` | 58 | `Q = 1`, `H = 1`, `α = 0` | `nearRatTight_zero` |
| `WellSpaced` | 47 | the set `{0, 1}` | (direct) |
| `FibreWellSpaced` | 39 | every fibre `{0, 1}`, modulus 1 | `fibreWellSpaced_fibrePack` |
| `SeamCoefWS` | 16 | trivial χ, `J = 1`, `Qseq = 2 < P = 3` | `memSCoeff_seamCoefWS_band_gen` |
| `JointIntegrableAt` | 11 | `g = 1` at `k = ⌈e^64⌉` | `jointIntegrableAt_pin_free` |
| `BlockLive` | 8 | `J = 1`, `j = 1` | `blockLive_memSCoeff` |

The uses are the census's count of hypothesis sites at salt 0036977b. The table is batch 1's (seven
`Salt.MR` bundles); batch 2, below, adds thirteen, eleven of them from other namespaces.

Four of these bundles are `∀` statements (`WellSpaced`, `FibreWellSpaced`, `SeamCoefWS`,
`BlockLive`), so a witness of one is itself a statement with hidden hypotheses, and it could hold
vacuously (`WellSpaced ∅` does). Each such witness is therefore USED below (`…_at`) at a point where
those hidden hypotheses hold: two distinct points of `{0, 1}`; `p = 3`, `m = 4` in the seam window;
`n = 3`, whose prime lies in the block `[2, 3]`. A witness shows the bundle
holds at ONE point; whether it holds at the parameters a particular theorem uses is that theorem's
question, and non-degeneracy stays with review (the census prints both limits).
-/

namespace Salt.MR

/-- `TannGate` holds: `TannGate_of_row_height` at `X = e^1024` and `Tann = X / log X`. -/
theorem tannGate_witness : TannGate (Real.exp 1024) (Real.exp 1024 / 1024) :=
  TannGate_of_row_height _ _ (Real.exp_pos _) (le_of_eq (Real.log_exp 1024).symm)
    (le_of_eq (by rw [Real.log_exp]))

/-- `NearRatTight` holds: `nearRatTight_zero` at `Q = 1`, `H = 1`. -/
theorem nearRatTight_witness : NearRatTight 1 1 0 := nearRatTight_zero le_rfl

/-- `WellSpaced` holds at the two-point set `{0, 1}`. -/
theorem wellSpaced_witness : WellSpaced ({0, 1} : Finset ℝ) := by
  intro t ht r hr hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht hr
  rcases ht with rfl | rfl <;> rcases hr with rfl | rfl <;> first | exact absurd rfl hne | norm_num

/-- `FibreWellSpaced` holds: `fibreWellSpaced_fibrePack` at modulus 1, every fibre `{0, 1}`. -/
theorem fibreWellSpaced_witness :
    FibreWellSpaced (fibrePack (q := 1) fun _ => ({0, 1} : Finset ℝ)) :=
  fibreWellSpaced_fibrePack _ fun _ => wellSpaced_witness

/-- `SeamCoefWS` holds: `memSCoeff_seamCoefWS_band_gen` with the trivial character of modulus 1,
`J = 1`, `Pseq = 1`, `Qseq = 2 < P = 3`, `Xd = 10`, `Q = 5`. -/
theorem seamCoefWS_witness :
    SeamCoefWS 10 3 5
      (memSCoeff (fun _ => 1) (fun _ => 2) 1 (liouChi (1 : DirichletCharacter ℂ 1)))
      (memSCoeff (fun _ => 1) (fun _ => 2) 1 (liouChi (1 : DirichletCharacter ℂ 1)))
      (liouChi (1 : DirichletCharacter ℂ 1)) :=
  memSCoeff_seamCoefWS_band_gen 1 (fun _ => 1) (fun _ => 2) 1 10 3 5 _
    (fun _ _ => by norm_num) (fun _ _ _ => rfl)

/-- `JointIntegrableAt` holds: `jointIntegrableAt_pin_free` with `g = 1`, `t₀' = M = 0`, at
`k = ⌈e^64⌉`. -/
theorem jointIntegrableAt_witness :
    ∃ (d : ℕ → ℂ) (t₀' M k L c₀ y η h : ℝ), JointIntegrableAt d t₀' M k L c₀ y η h :=
  ⟨_, _, _, _, _, _, _, _, _,
    jointIntegrableAt_pin_free (g := fun _ => 1) (fun _ _ => by simp) 0 0
      (k := ⌈Real.exp 64⌉₊) (Nat.le_ceil _)⟩

/-- `BlockLive` holds: `blockLive_memSCoeff` at `J = j = 1`, `Pseq = 2`, `Qseq = 3`, `F = 1`. -/
theorem blockLive_witness :
    BlockLive 2 3 (memSCoeff (fun _ => 2) (fun _ => 3) 1 fun _ => 1) :=
  blockLive_memSCoeff (fun _ => 2) (fun _ => 3) 1 (fun _ => 1) (j := 1) (by simp)

/-! ### The `∀` witnesses at a point where their hidden hypotheses hold -/

/-- `wellSpaced_witness` at the two distinct points `0, 1` of its set. -/
theorem wellSpaced_witness_at : (1 : ℝ) ≤ |(0 : ℝ) - 1| :=
  wellSpaced_witness 0 (by simp) 1 (by simp) zero_ne_one

/-- `fibreWellSpaced_witness` at the pairs `(1, 0)` and `(1, 1)` of one fibre. -/
theorem fibreWellSpaced_witness_at : (1 : ℝ) ≤ |(0 : ℝ) - 1| :=
  fibreWellSpaced_witness ((1 : DirichletCharacter ℂ 1), 0) (by simp)
    ((1 : DirichletCharacter ℂ 1), 1) (by simp) rfl zero_ne_one

/-- `seamCoefWS_witness` at `p = 3`, `m = 4`: `3` is prime, `3 ≤ 3 ≤ 5`, `3 ∤ 4`, `10 < 12 ≤ 20`. -/
theorem seamCoefWS_witness_at :
    memSCoeff (fun _ => 1) (fun _ => 2) 1 (liouChi (1 : DirichletCharacter ℂ 1)) (3 * 4)
      = memSCoeff (fun _ => 1) (fun _ => 2) 1 (liouChi (1 : DirichletCharacter ℂ 1)) 4
        * liouChi (1 : DirichletCharacter ℂ 1) 3 :=
  seamCoefWS_witness 3 4 Nat.prime_three le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- `blockLive_witness` at `n = 3`: the coefficient is `1` there, since `3` is a prime of the block
`[2, 3]`. -/
theorem blockLive_witness_at : blockOmega 2 3 3 ≠ 0 :=
  blockLive_witness 3 (by
    have hS : MemS (fun _ => 2) (fun _ => 3) 1 3 := fun _ _ =>
      (blockOmega_prime_in (P := 2) (Q := 3) Nat.prime_three (by norm_num) le_rfl).ge
    simp [memSCoeff, hS])

/-! ### Batch 2 (row 415): thirteen more bundles

The first three sit at a non-degenerate point. Of the rest, the docstrings say where the point is
degenerate or the family's trivial member. -/

/-- `PhiUpperAtom` holds: `phiUpperAtom_final` at `W' = 6`. -/
theorem phiUpperAtom_witness : Salt.Twelve.PhiUpperAtom 6 :=
  Salt.Twelve.phiUpperAtom_final 6 (by norm_num)

/-- `Completion` holds: `twinFree_mem` at `θ = 1/4`, `A₀ = 2`, for the twin-free weight. -/
theorem completion_witness : Salt.Parity.Completion (1 / 4) 2 Salt.Parity.twinFree :=
  Salt.Parity.twinFree_mem (by norm_num) (by norm_num) le_rfl

/-- `HasLevel` holds: level `1/2`, from Siegel–Walfisz (`siegelWalfisz_holds`) through
`hasLevel_half_of_siegelWalfisz`. The corpus also takes `HasLevel (3999/4000)` as a hypothesis; that
level stays open, and this witness says nothing about it. -/
theorem hasLevel_witness : HasLevel (1 / 2) :=
  Salt.BV.hasLevel_half_of_siegelWalfisz Salt.SW.siegelWalfisz_holds

/-- `hasLevel_witness` at `A = 1`, where its hidden hypothesis `0 < A` holds. -/
theorem hasLevel_witness_at : ∃ (B C : ℝ), 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
    (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / (Real.log x) ^ B⌋₊, maxDiscrepancy x q)
      ≤ C * (x : ℝ) / (Real.log x) ^ (1 : ℝ) :=
  hasLevel_witness 1 one_pos

/-- `IsAdditiveOn` holds: `Real.log` on the divisors of `6` (log 1 = 0, and log is additive on the
nonzero divisors). -/
theorem isAdditiveOn_witness : Salt.HB.IsAdditiveOn 6 (fun n => Real.log n) := by
  refine ⟨by simp, fun d e hd he _ => ?_⟩
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hd (by norm_num)).ne'
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos he (by norm_num)).ne'
  simp only [Nat.cast_mul]
  exact Real.log_mul hd0 he0

/-- `chi` holds: `chi_prime` at the prime `2` (`Λ = 1`, `z = 2`, side 1, `b = 1`). -/
theorem chi_witness : Salt.BrunLower.chi 1 2 1 1 2 :=
  Salt.BrunLower.chi_prime 1 2 Nat.prime_two le_rfl (by norm_num)

/-- `chi_witness` at `n = 1`, where its hidden hypothesis `1 ≤ n` holds. -/
theorem chi_witness_at :
    (Salt.BrunLower.bigOmegaGe 1 2 1 2 : ℤ) ≤ Salt.BrunLower.blockBound 1 1 1 :=
  chi_witness 1 le_rfl

/-- `LambdaSummatory` holds at `A = 1`: `lambdaSummatory_holds`. -/
theorem lambdaSummatory_witness : Salt.TwinBar.LambdaSummatory 1 :=
  Salt.TwinBar.lambdaSummatory_holds 1 one_pos

/-- `JointIntegrableAtC` holds: `jointIntegrableAtC_pin_free` with `g = 1`, `c = 1`,
`t₀' = M = 0`, at `k = ⌈e^64⌉`. -/
theorem jointIntegrableAtC_witness :
    ∃ (c : ℝ) (d : ℕ → ℂ) (t₀' M k L c₀ y η h : ℝ), JointIntegrableAtC c d t₀' M k L c₀ y η h :=
  ⟨_, _, _, _, _, _, _, _, _, _,
    jointIntegrableAtC_pin_free (g := fun _ => 1) (fun _ _ => by simp) 1 0 0
      (k := ⌈Real.exp 64⌉₊) (Nat.le_ceil _)⟩

/-- `IsP2` holds: `3` is prime, so it is a `P₂` number at any `z`. -/
theorem isP2_witness : Salt.Chen.IsP2 2 3 := Or.inl Nat.prime_three

/-- `GradedAffHeadAt_g12b` holds: `log_chowla_aff_of_door_crowned_unslotted_g12b` at `a = 1`,
`b = 0`, `h = 1` (`log (a h) = 0 ≤ 9`), `A₀ = 0`. The analytic content is the producer's; the point
is the family's trivial member (`a = 1`, `b = 0` is the identity map). -/
theorem gradedAffHeadAt_g12b_witness : Salt.Entropy.Chowla.GradedAffHeadAt_g12b 1 0 1 0 :=
  log_chowla_aff_of_door_crowned_unslotted_g12b 1 0 1 one_pos one_pos one_pos (by norm_num)
    (by norm_num) 0

/-- `SieveAgree` holds: `sieveAgree_pair` for the twin sieves at `x = 2`, `D = 1`, with `B` the
larger of the two remainders. So the two bounds hold by construction; the content shown is the three
equalities at that point, not the grade its consumer uses. -/
theorem sieveAgree_witness :
    Salt.TwinBar.SieveAgree (Salt.TwinBar.sPlus 2) (Salt.TwinBar.sMinus 2) 1
      (max (Salt.Chen.rosserRemainder (Salt.TwinBar.sPlus 2) ((1 : ℕ) : ℝ))
        (Salt.Chen.rosserRemainder (Salt.TwinBar.sMinus 2) ((1 : ℕ) : ℝ))) :=
  Salt.TwinBar.sieveAgree_pair 2 1 _ (le_max_left _ _) (le_max_right _ _)

/-- `InnerContractRelGen` holds: `inner_contract_rel_gen` for the corpus's own `F1` (`n = 104`),
at `m = 0`. -/
theorem innerContractRelGen_witness : Salt.MaynardK.InnerContractRelGen 104 Salt.MaynardK.F1 0 :=
  Salt.MaynardK.inner_contract_rel_gen 104 (by norm_num) Salt.MaynardK.F1 0

/-- `MvJMainSplitGen` holds: `mv_J_main_split_gen` for `F1` (`n = 104`), at `m = 0`. -/
theorem mvJMainSplitGen_witness : Salt.MaynardK.MvJMainSplitGen 104 Salt.MaynardK.F1 0 :=
  Salt.MaynardK.mv_J_main_split_gen 104 (by norm_num) Salt.MaynardK.F1 0

/-- The hidden hypotheses of `InnerContractRelGen` and `MvJMainSplitGen` (under their `∃ A`) hold
together at `W' = 6`, `D = 3`: `6` is squarefree and positive, `PhiUpperAtom 6` is
`phiUpperAtom_witness`, and every prime not dividing `6` exceeds `3`. -/
theorem maynardK_hyps_six :
    Squarefree (6 : ℕ) ∧ 0 < (6 : ℕ) ∧ Salt.Twelve.PhiUpperAtom 6 ∧ (3 : ℕ) ≤ 3 ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ 6 → 3 < p := by
  refine ⟨?_, by norm_num, phiUpperAtom_witness, le_rfl, ?_⟩
  · have h := (Nat.squarefree_mul (m := 2) (n := 3) (by norm_num)).2
      ⟨Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩
    simpa using h
  · intro p hp hnd
    by_contra h
    replace h : p ≤ 3 := not_lt.mp h
    interval_cases p
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd (by norm_num : (2 : ℕ) ∣ 6) hnd
    · exact absurd (by norm_num : (3 : ℕ) ∣ 6) hnd

/-- `innerContractRelGen_witness` USED at `W' = 6`, `D = 3`, where its hidden hypotheses hold
(`maynardK_hyps_six`). The statement is only the existence of the constant `c` it supplies there;
the content is that the kernel accepts the use. -/
theorem innerContractRelGen_witness_at : ∃ c : ℝ, 0 ≤ c := by
  obtain ⟨_, _, h⟩ := innerContractRelGen_witness
  obtain ⟨h1, h2, h3, h4, h5⟩ := maynardK_hyps_six
  obtain ⟨c, hc, -⟩ := h 6 3 h1 h2 h3 h4 h5
  exact ⟨c, hc⟩

/-- `mvJMainSplitGen_witness` USED at `W' = 6`, `D = 3`, as `innerContractRelGen_witness_at`. -/
theorem mvJMainSplitGen_witness_at : ∃ c : ℝ, 0 ≤ c := by
  obtain ⟨_, _, h⟩ := mvJMainSplitGen_witness
  obtain ⟨h1, h2, h3, h4, h5⟩ := maynardK_hyps_six
  obtain ⟨c, hc, -⟩ := h 6 3 h1 h2 h3 h4 h5
  exact ⟨c, hc⟩

/-- `NearRat` holds: the frequency `0` is the rational `0/1`, with denominator cap `1` and
radius `0`, a degenerate point of a predicate of data. -/
theorem nearRat_witness : NearRat 1 0 0 := ⟨0, 1, Nat.one_pos, by norm_num, by simp⟩

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.tannGate_witness Salt.MR.nearRatTight_witness Salt.MR.wellSpaced_witness
#audit_axioms Salt.MR.fibreWellSpaced_witness Salt.MR.seamCoefWS_witness
#audit_axioms Salt.MR.jointIntegrableAt_witness Salt.MR.blockLive_witness
#audit_axioms Salt.MR.wellSpaced_witness_at Salt.MR.fibreWellSpaced_witness_at
#audit_axioms Salt.MR.seamCoefWS_witness_at Salt.MR.blockLive_witness_at
#audit_axioms Salt.MR.phiUpperAtom_witness Salt.MR.completion_witness Salt.MR.hasLevel_witness
#audit_axioms Salt.MR.hasLevel_witness_at Salt.MR.isAdditiveOn_witness
#audit_axioms Salt.MR.chi_witness Salt.MR.chi_witness_at Salt.MR.lambdaSummatory_witness
#audit_axioms Salt.MR.jointIntegrableAtC_witness
#audit_axioms Salt.MR.isP2_witness Salt.MR.gradedAffHeadAt_g12b_witness Salt.MR.sieveAgree_witness
#audit_axioms Salt.MR.innerContractRelGen_witness Salt.MR.mvJMainSplitGen_witness
#audit_axioms Salt.MR.nearRat_witness
#audit_axioms Salt.MR.maynardK_hyps_six Salt.MR.innerContractRelGen_witness_at
#audit_axioms Salt.MR.mvJMainSplitGen_witness_at
