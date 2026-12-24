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
import Salt.MR.M4CoprimeSupply
import Salt.MR.M4BaseNarrow
import Salt.MR.S14Compose
import Salt.MR.TierSSocket
import Salt.Entropy.Chowla.HloExport
import Salt.Entropy.Chowla.TowerFlatBuilder
import Salt.Chen.BrunEll1
import Salt.HB.CrownWireHB
import Salt.MR.S15Compose
import Salt.MR.S16FlatTerminalLinear
import Mathlib.Tactic.IrreducibleDef
import Salt.MR.CapFreeArm3
import Salt.MR.RamareWindows
import Salt.MR.Decomp
import Salt.MR.M4Join
import Salt.MR.M4Dyadic
import Salt.MR.M4NonCoprime
import Salt.MR.M4WaveClosed
import Salt.Maynard.GehSW
import Salt.Chen.SharpClose
import Salt.Brun.Sieve
import Salt.MR.S13FramesA
import Salt.MR.CapFreeAssembly
import Salt.MR.S15Witness
import Salt.MR.S15SelLinear
import Salt.MR.S13FramesLinear
import Salt.MR.S13MSelect2
import Salt.MR.FlatDoorEpsRung2
import Salt.MR.M4LadderLinear
import Salt.MR.FlatDoorEpsChain
import Salt.MR.FlatDoorAllGradesBand
import Salt.MR.FlatDoorUniform
import Salt.MR.StridePairReceipt
import Salt.MR.StridePairReceiptG
import Salt.MR.StridePairReceiptG12b
import Salt.MR.TierSBand
import Salt.MR.StrideDoorAllGrades
import Salt.Entropy.Chowla.GoldbachEnergyKcH
import Salt.Entropy.Chowla.ShiftFork
import Salt.Entropy.Chowla.StridePair
import Salt.MR.XThread
import Salt.Entropy.Chowla.StrideFork
import Salt.MR.M4ArithPage
import Salt.MR.M4Maximal
import Salt.SW.WellSpacedAt
import Salt.Vmvt.Linnik
import Salt.Vmvt.Defs
import Salt.MR.M4RowLinear
import Salt.MR.M4WaveLinear
import Salt.MR.M4RowAssemblyLinear
import Salt.MR.M4DoorClose
import Salt.MR.M4DoorRow
import Salt.MR.TLegKill
import Salt.Chen.SwitchDyadic
import Salt.LS.AnalyticLS
import Salt.Chen.Assembly
import Salt.Chen.TwinDeficit
import Salt.TwinBar.Constrained
import Salt.MR.TierSLadder
import Salt.Chen.WeightNoGo
import Salt.MR.Eq26Bridge
import Salt.MR.Sec9Glue
import Salt.Chen.TnInduction
import Salt.HB.StarStep
import Salt.TwinBar.SiegelCorr
import Salt.MaynardK.Slack105
import Salt.MaynardK.Tuple105
import Salt.MaynardK.WinCore105
import Salt.Maynard.GehWindowPnt
import Salt.Twelve.InnerS1
import Salt.Twelve.FstarNorm
import Salt.Chen.TripleCount
import Salt.Twelve.WindowPNTDischarge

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

The uses are the census's count of hypothesis sites at salt 0036977b (main `6a0daf73` plus O13
batch 77, a branch never published; the counts are this table's). The table is batch 1's (seven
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

/-- `JointIntegrableAt` holds at some data (proof: `jointIntegrableAt_pin_free` with `g = 1`,
`t₀' = M = 0`, `k = ⌈e^64⌉`). -/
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

/-- `JointIntegrableAtC` holds at some data (proof: `jointIntegrableAtC_pin_free` with `g = 1`,
`c = 1`, `t₀' = M = 0`, `k = ⌈e^64⌉`). -/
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

/-! ### Batch 3 (row 423): the estimate leaves

Six `M4` row families bound a normalised short-sum mean square by a grade `MS`. Each holds at EVERY
regime with the trivial grade `MS = 4`, from 1-bounded coefficients alone
(`meanSq_shortSum_le_four`), so these witnesses are not at a degenerate parameter. What the corpus
leaves open is a grade below that, the saving its consumers need; no witness here says anything
about it. Each witness is used (`…_at`) at the regime's own floor `H = Hlo`, where its hidden
hypotheses hold at every regime.

`SmallQTypeII` is different: its content is a `(log x)^(-A)` saving at every `A`, which has no
trivial grade. Its witness sits where the Type-II datum vanishes (`V x = 2x`, so no divisor of a
block element exceeds `V x`), the corpus's own route for `SWAt` (`swat_zero_family`). That point is
degenerate. The open case, `V x` below the block's top `2 M x`, is the flagged Siegel–Walfisz
floor of `Salt/Maynard/GehSW.lean`. The witness is used (`swAt_typeIIData_vanishing`) through its
one consumer, whose other hypotheses all hold there. -/

section EstimateLeaves

open MeasureTheory Salt.Entropy.Chowla

/-- **The trivial grade**: the normalised mean square over `[X, 2X]` of a 1-bounded datum's short
sums of integer length `h` is at most `4`, since `‖shortSum‖ ≤ h + 1 ≤ 2h` (`norm_shortSum_le`).
At `h = 0` and at `X = 0` the normalisers are `0` in Lean and the bound is `0 ≤ 4`. -/
theorem meanSq_shortSum_le_four {a : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (s0 : Finset ℕ) {X : ℝ}
    (hX : 0 ≤ X) (h : ℕ) :
    1 / X * (∫ y in X..(2 * X), ‖((1 / (h : ℝ) : ℝ) : ℂ) * shortSum a s0 y (h : ℝ)‖ ^ 2) ≤ 4 := by
  have hpt : ∀ y ∈ Set.uIoc X (2 * X),
      ‖‖((1 / (h : ℝ) : ℝ) : ℂ) * shortSum a s0 y (h : ℝ)‖ ^ 2‖ ≤ 4 := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hy0 : 0 ≤ y := le_trans hX (le_of_lt hy.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul]
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · simp
    · have hh : (1 : ℝ) ≤ h := by exact_mod_cast hpos
      have hS := norm_shortSum_le ha s0 hy0 (Nat.cast_nonneg h)
      have hn : ‖((1 / (h : ℝ) : ℝ) : ℂ)‖ = 1 / (h : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hn]
      have hb : 1 / (h : ℝ) * ‖shortSum a s0 y (h : ℝ)‖ ≤ 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
        linarith
      have h0 : 0 ≤ 1 / (h : ℝ) * ‖shortSum a s0 y (h : ℝ)‖ := by positivity
      nlinarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show 2 * X - X = X by ring, abs_of_nonneg hX] at hint
  set I := ∫ y in X..(2 * X), ‖((1 / (h : ℝ) : ℝ) : ℂ) * shortSum a s0 y (h : ℝ)‖ ^ 2
  have hle : I ≤ 4 * X := le_trans (le_abs_self I) (by rwa [← Real.norm_eq_abs])
  rcases eq_or_lt_of_le hX with h0 | hpos
  · rw [← h0]; simp
  · calc 1 / X * I ≤ 1 / X * (4 * X) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 := by field_simp

/-- The door's phased datum is 1-bounded when its coefficients are: `e(αm)` has norm `1`. -/
theorem norm_doorCoeffPhase_le_one {c : ℕ → ℂ} (hc : ∀ m, ‖c m‖ ≤ 1) (α : ℝ) (m : ℕ) :
    ‖doorCoeffPhase c α m‖ ≤ 1 := by
  simp only [doorCoeffPhase]
  have he : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * ((m : ℕ) : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * ((m : ℕ) : ℂ)
        = ((2 * Real.pi * α * m : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, he, mul_one]
  exact hc m

/-- `M4ChiFreeRowMeanSq` holds at every regime and every `M`, at the trivial grade `4`. -/
theorem m4ChiFreeRowMeanSq_four (R : ChowlaRegime) (M : ℕ) :
    M4ChiFreeRowMeanSq R M (fun _ _ => 4) := by
  intro H _ _ L _ q _ _ χ j _ A _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `M4ChiFreeRowMeanSq_gk` holds at every lever, regime and `M`, at the trivial grade `4`. -/
theorem m4ChiFreeRowMeanSq_gk_four (K : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4ChiFreeRowMeanSq_gk K R M (fun _ _ => 4) := by
  intro H _ _ L _ q _ _ χ j _ A _ s _
  exact meanSq_shortSum_le_four (fun m => norm_memSCoeff_le_one (norm_liouChi_le_one χ) _ _ 2 m)
    _ (Nat.cast_nonneg _) (2 ^ j)

/-- `M4ChiFreeRowMeanSqN` holds at every regime, `M` and base floor `Φ`, at the trivial grade
`4`. -/
theorem m4ChiFreeRowMeanSqN_four (R : ChowlaRegime) (M : ℕ) (Φ : ℕ → ℝ) :
    M4ChiFreeRowMeanSqN R M (fun _ _ => 4) Φ := by
  intro H _ _ L _ q _ _ χ j _ A _ _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `M4ChiFreeRowMeanSqN_gk` holds at every lever, regime, `M` and `Φ`, at the trivial grade `4`. -/
theorem m4ChiFreeRowMeanSqN_gk_four (K : ℕ) (R : ChowlaRegime) (M : ℕ) (Φ : ℕ → ℝ) :
    M4ChiFreeRowMeanSqN_gk K R M (fun _ _ => 4) Φ := by
  intro H _ _ L _ q _ _ χ j _ A _ _ s _
  exact meanSq_shortSum_le_four (fun m => norm_memSCoeff_le_one (norm_liouChi_le_one χ) _ _ 2 m)
    _ (Nat.cast_nonneg _) (2 ^ j)

/-- `M4RowMeanSq` holds at every regime, `M` and ladder depth `k`, at the trivial grade `4`. -/
theorem m4RowMeanSq_four (R : ChowlaRegime) (M k : ℕ) : M4RowMeanSq R M k (fun _ => 4) := by
  intro H _ _ α _ i _
  exact meanSq_shortSum_le_four
    (norm_doorCoeffPhase_le_one (norm_doorSievedCoeff_le_one M) α) _ (Nat.cast_nonneg _) H

/-- `M4RowMeanSq_gk` holds at every lever, regime, `M` and `k`, at the trivial grade `4`. -/
theorem m4RowMeanSq_gk_four (K : ℕ) (R : ChowlaRegime) (M k : ℕ) :
    M4RowMeanSq_gk K R M k (fun _ => 4) := by
  intro H _ _ α _ i _
  exact meanSq_shortSum_le_four
    (norm_doorCoeffPhase_le_one (norm_doorSievedCoeff_le_one_gk K M) α) _ (Nat.cast_nonneg _) H

/-- `m4ChiFreeRowMeanSq_four` USED at the regime's floor: `H = Hlo`, `L = 0`, the trivial character
of modulus `1` (`1 ≤ arcDen 12 Hlo`, `one_le_arcDen_of_regime`), `j = 0`, `A = 1`, `s = 0`. -/
theorem m4ChiFreeRowMeanSq_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiFreeRowMeanSq_four R M R.Hlo le_rfl R.hHlohi 0 (Nat.zero_le _) 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 1 0 (by simp) 1 one_pos 0 le_rfl

/-- `m4ChiFreeRowMeanSq_gk_four` USED at the same point, lever `K = 0`. -/
theorem m4ChiFreeRowMeanSq_gk_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_gk 0 (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiFreeRowMeanSq_gk_four 0 R M R.Hlo le_rfl R.hHlohi 0 (Nat.zero_le _) 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 1 0 (by simp) 1 one_pos 0 le_rfl

/-- `m4ChiFreeRowMeanSqN_four` USED at the same point, for every `Φ`: the narrowing
`Φ Hlo · 0 ≤ 1` holds since `L = 0`. -/
theorem m4ChiFreeRowMeanSqN_four_at (R : ChowlaRegime) (M : ℕ) (Φ : ℕ → ℝ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiFreeRowMeanSqN_four R M Φ R.Hlo le_rfl R.hHlohi 0 (Nat.zero_le _) 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 1 0 (by simp) 1 one_pos
    (by simp) 0 le_rfl

/-- `m4ChiFreeRowMeanSqN_gk_four` USED at the same point, lever `K = 0`, for every `Φ`. -/
theorem m4ChiFreeRowMeanSqN_gk_four_at (R : ChowlaRegime) (M : ℕ) (Φ : ℕ → ℝ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_gk 0 (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiFreeRowMeanSqN_gk_four 0 R M Φ R.Hlo le_rfl R.hHlohi 0 (Nat.zero_le _) 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 1 0 (by simp) 1 one_pos
    (by simp) 0 le_rfl

/-- `m4RowMeanSq_four` USED at the regime's floor `H = Hlo`, frequency `α = 0` (near the rational
`0/1`: `nearRatTight_zero`), depth `k = 1`, block `i = 0`. -/
theorem m4RowMeanSq_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / (doorLadder R.x R.Hlo (0 + 1) : ℝ)
        * (∫ y in (doorLadder R.x R.Hlo (0 + 1) : ℝ)..(2 * (doorLadder R.x R.Hlo (0 + 1) : ℝ)),
            ‖((1 / (R.Hlo : ℝ) : ℝ) : ℂ)
                * shortSum (doorCoeffPhase (doorSievedCoeff M) 0)
                    (seamS0 (2 * doorLadder R.x R.Hlo (0 + 1))
                      (doorLadder R.x R.Hlo (0 + 1) : ℝ)) y (R.Hlo : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4RowMeanSq_four R M 1 R.Hlo le_rfl R.hHlohi 0
    (nearRatTight_zero (one_le_arcDen_of_regime (R := R) le_rfl)) 0 one_pos

/-- `m4RowMeanSq_gk_four` USED at the same point, lever `K = 0`. -/
theorem m4RowMeanSq_gk_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / (doorLadder R.x R.Hlo (0 + 1) : ℝ)
        * (∫ y in (doorLadder R.x R.Hlo (0 + 1) : ℝ)..(2 * (doorLadder R.x R.Hlo (0 + 1) : ℝ)),
            ‖((1 / (R.Hlo : ℝ) : ℝ) : ℂ)
                * shortSum (doorCoeffPhase (doorSievedCoeff_gk 0 M) 0)
                    (seamS0 (2 * doorLadder R.x R.Hlo (0 + 1))
                      (doorLadder R.x R.Hlo (0 + 1) : ℝ)) y (R.Hlo : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4RowMeanSq_gk_four 0 R M 1 R.Hlo le_rfl R.hHlohi 0
    (nearRatTight_zero (one_le_arcDen_of_regime (R := R) le_rfl)) 0 one_pos

end EstimateLeaves

/-- `SmallQTypeII` holds where the Type-II datum vanishes: `M x = x`, `V x = 2x`. Every element `n`
of the block `(x, 2x]` has its divisors `≤ n ≤ 2x`, so none exceeds `V x` and `typeIIData` is `0`
there; the discrepancy of the zero weight is `0` (`seqDiscrepancy_const_zero`), so `K = 0` serves at
every `A`. A degenerate point: the open case is `V x < 2 M x`. -/
theorem smallQTypeII_vanishing (j : ℕ) :
    Salt.Maynard.SmallQTypeII (fun x => x) (fun x => 2 * x) j := by
  intro A _
  refine ⟨0, le_rfl, fun x r q _ _ _ _ _ => ?_⟩
  have hz : (fun n => if Nat.Coprime n r then
        (if n ∈ Finset.Ioc x (2 * x) then Salt.LS.typeIIData (2 * x) n else 0) else 0)
      = fun _ => (0 : ℝ) := by
    funext n
    by_cases hc : Nat.Coprime n r
    · by_cases hn : n ∈ Finset.Ioc x (2 * x)
      · rw [if_pos hc, if_pos hn]
        unfold Salt.LS.typeIIData
        refine Finset.sum_eq_zero fun c hcd => ?_
        simp only [Finset.mem_filter, Nat.mem_divisors] at hcd
        rw [Finset.mem_Ioc] at hn
        have hcn : c ≤ n := Nat.le_of_dvd (by omega) hcd.1.1
        exfalso
        omega
      · rw [if_pos hc, if_neg hn]
    · rw [if_neg hc]
  beta_reduce
  rw [hz, seqDiscrepancy_const_zero]
  simp

/-- `smallQTypeII_vanishing` USED through its one consumer, `swAt_typeIIData`, at `ε₀ = 1`: the
window `x^1 ≤ x ≤ x` and the threshold `x^(1/3) ≤ x ≤ 2x` hold at every `x ≥ 2`. -/
theorem swAt_typeIIData_vanishing :
    SWAt (fun x m => if m ∈ Finset.Ioc x (2 * x) then Salt.LS.typeIIData (2 * x) m else 0)
      (fun x => x) :=
  Salt.Maynard.swAt_typeIIData (fun x => x) (fun x => 2 * x) (ε₀ := 1) one_pos
    (fun x _ => by simp) (fun x _ => le_rfl)
    (fun x hx => by
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
      have h13 : (x : ℝ) ^ ((1 : ℝ) / 3) ≤ (x : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      rw [Real.rpow_one] at h13
      push_cast
      linarith)
    (smallQTypeII_vanishing 3)

/-! ### The socket bases (batch 4)

`SocketBase`, `SocketBaseL` and `SocketBaseLH` take a regime `R` and a door `M`. Their producers
(`s14_socketBase_witness`, `socketBaseL_inhabited_at_twice_x`, `socketBaseLH_inhabited_at_twice_x`)
need the door's row floor to fit under the window's top: `2 ^ (row floor) ≤ R.Hhi`. At `M = 0` the
floor is `0`, so every regime fits, but many consumers require `1 ≤ M` and could not use that point.
So for each door a regime is chosen whose `H`-floor is at least `2 ^ (row floor)`
(`chowlaRegime_exists_param_tower_45_hloCap`, at `ε = 1/2`), and each bundle is inhabited at every
door `M + 1` there. No single regime serves every door: in a fixed regime the socket is empty at
every door whose row floor exceeds `log₂ R.Hhi`, so these witnesses say nothing to a consumer that
fixes its regime first. -/

section SocketBases

open Salt.Entropy.Chowla

/-- A regime whose `H`-floor is at least `F`, at `ε = 1/2`. -/
noncomputable def socketRegime (F : ℕ) : ChowlaRegime :=
  Classical.choose (chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num) (by norm_num) F)

/-- The window's top of `socketRegime F` is at least `F`. -/
theorem le_socketRegime_Hhi (F : ℕ) : F ≤ (socketRegime F).Hhi :=
  le_trans (Classical.choose_spec
    (chowlaRegime_exists_param_tower_45_hloCap (1 / 2) (by norm_num) (by norm_num) F)).2.1
    (socketRegime F).hHlohi

/-- **`SocketBase` at every door `M + 1`**, at `H = L = R.Hhi`, `q = 1`, `j = doorRowFloor (M + 1)`,
`A = 2·R.x`, `s = 0`, in the regime `socketRegime (2 ^ doorRowFloor (M + 1))`. -/
theorem socketBase_witness (M : ℕ) :
    SocketBase (socketRegime (2 ^ doorRowFloor (M + 1))) (M + 1)
      (socketRegime (2 ^ doorRowFloor (M + 1))).Hhi (socketRegime (2 ^ doorRowFloor (M + 1))).Hhi 1
      (doorRowFloor (M + 1)) (2 * (socketRegime (2 ^ doorRowFloor (M + 1))).x) 0 :=
  s14_socketBase_witness (le_socketRegime_Hhi _)

/-- **`SocketBaseL` at every door `M + 1`**, at the linear row floor, in the regime
`socketRegime (2 ^ doorRowFloorL (M + 1))`; the other arguments as for `socketBase_witness`. -/
theorem socketBaseL_witness (M : ℕ) :
    SocketBaseL (socketRegime (2 ^ doorRowFloorL (M + 1))) (M + 1)
      (socketRegime (2 ^ doorRowFloorL (M + 1))).Hhi (socketRegime (2 ^ doorRowFloorL (M + 1))).Hhi
      1 (doorRowFloorL (M + 1)) (2 * (socketRegime (2 ^ doorRowFloorL (M + 1))).x) 0 :=
  socketBaseL_inhabited_at_twice_x (by omega) (socketRegime _).hHlohi le_rfl le_rfl one_pos
    (by rw [Nat.cast_one]; exact one_le_arcDen_of_regime (socketRegime _).hHlohi)
    (Nat.le_log_of_pow_le (by norm_num) (le_socketRegime_Hhi _)) le_rfl (Nat.zero_le _)

/-- **`SocketBaseLH` at every inflation `h + 1` and door `M + 1`**, in the regime of
`socketBaseL_witness`. At `h = 0` the bundle is empty (`0 < q ≤ 0`), so `h + 1` covers every `h` it
admits. -/
theorem socketBaseLH_witness (h M : ℕ) :
    SocketBaseLH (h + 1) (socketRegime (2 ^ doorRowFloorL (M + 1))) (M + 1)
      (socketRegime (2 ^ doorRowFloorL (M + 1))).Hhi (socketRegime (2 ^ doorRowFloorL (M + 1))).Hhi
      1 (doorRowFloorL (M + 1)) (2 * (socketRegime (2 ^ doorRowFloorL (M + 1))).x) 0 :=
  socketBaseLH_inhabited_at_twice_x (by omega) (by omega) (socketRegime _).hHlohi le_rfl le_rfl
    one_pos
    (by
      have ha := one_le_arcDen_of_regime (socketRegime (2 ^ doorRowFloorL (M + 1))).hHlohi
      have hh : (1 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 h
      rw [Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le hh ha)
    (Nat.le_log_of_pow_le (by norm_num) (le_socketRegime_Hhi _)) le_rfl (Nat.zero_le _)

/-- `socketBaseL_witness` USED through `socketBase_of_socketBaseL`, a consumer that requires
`1 ≤ M`: the linear socket gives the landed one at the same door. -/
theorem socketBase_witness_of_L (M : ℕ) :
    SocketBase (socketRegime (2 ^ doorRowFloorL (M + 1))) (M + 1)
      (socketRegime (2 ^ doorRowFloorL (M + 1))).Hhi (socketRegime (2 ^ doorRowFloorL (M + 1))).Hhi
      1 (doorRowFloorL (M + 1)) (2 * (socketRegime (2 ^ doorRowFloorL (M + 1))).x) 0 :=
  socketBase_of_socketBaseL (by omega) (socketBaseL_witness M)

/-! ### Three structures without parameters (batch 4)

Each comes from a corpus constructor whose side conditions are discharged here: the flat regime's
three (`26 ≤ A`, `0 < ε`, `ε ≤ 1/2`) at `A = 26`, `ε = 1/2`; the block sieve's one (`1 ≤ b`) at
`b = 1`, whose side `2` is the one `linear_sieve_lower_div` requires; the HB wire's two
(`χ ^ 2 = 1`, `2 ≤ z`) at the principal character mod `3`, `z = 2`, `x = 1`, the family's smallest
member. -/

/-- **`ChowlaRegimeFlat` is inhabited**: a flat regime at the design floor `A = 26`, `ε = 1/2`
(`chowlaRegimeFlat_exists_param_gen`). -/
theorem chowlaRegimeFlat_nonempty : Nonempty ChowlaRegimeFlat :=
  ⟨Classical.choose
    (chowlaRegimeFlat_exists_param_gen 26 le_rfl (1 / 2) (by norm_num) (by norm_num) 0)⟩

/-- **`Chen.TruncSieve` is inhabited**: the lower-bound block sieve `blockTruncSieve₂` at `b = 1`,
whose `side` is `2`, the side `linear_sieve_lower_div` requires. -/
theorem truncSieve_nonempty : Nonempty Salt.Chen.TruncSieve :=
  ⟨Salt.Chen.blockTruncSieve₂ 2 2 1 le_rfl⟩

/-- **`HB.HBSieveData` is inhabited**: the crown path's wire `hbDataHB` at the principal character
mod `3` (real: its square is `1`), `z = 2`, `x = 1`. -/
theorem hbSieveData_nonempty : Nonempty Salt.HB.HBSieveData :=
  ⟨Salt.HB.hbDataHB (q := 3) (1 : DirichletCharacter ℂ 3) (one_pow 2) (z := 2) le_rfl 1⟩

end SocketBases

/-! ### The door frames (batch 5)

`DoorArithFrameRho_L`, `DoorArithFrameRho` and `DoorBaseFrame` are produced from a socket
(`s15_doorArithFrameRho_L_at_socket''`, `s15_doorArithFrameRho_at_socket''`,
`doorBaseFrame_at_socket_L`), but those producers also need the regime's top bounded ABOVE:
`14·log log R.Hhi + log(1/ρ) + 33 ≤ 3.9·10⁹·M` (the anchor), with `log log H ≥ 50` and the arm
`gArmDoorRho 0 0 ω ρ H ≤ x`. `socketRegime` bounds the top only from below, so the frames use their
own regime: `chowlaRegime_exists_param_head_tower45'_hloCap` at the floor `2 ^ 2 ^ 75`, with the arm
at `ρ = 1` under its outer scale. There `log log H₋ = 75·log 2 + log log 2 ∈ [50, 52]`, so
`log log H₊ ≤ 52 ^ (9/2) ≤ 52 ^ 5`, and the anchor holds at the door `M = 2`. The exponent is an
`irreducible_def`, so the floor is never evaluated. The same regime serves every door
`2 ≤ M ≤ 741455` (the socket needs `2 ^ 36 · M ² ≤ 2 ^ 75`, and the anchor's right side grows with
`M`); the witnesses state `M = 2`. -/

section DoorFrames

open Salt.Entropy.Chowla

/-- The exponent of the frame regime's floor. -/
irreducible_def frameExp : ℕ := 2 ^ 75

/-- The frame regime's floor, `2 ^ 2 ^ 75`. -/
def frameFloor : ℕ := 2 ^ frameExp

/-- The `ρ`-frame's arm at `ρ = 1`, as a natural ceiling. -/
noncomputable def frameArm (H ω : ℕ) : ℕ := ⌈gArmDoorRho 0 0 (ω : ℝ) 1 H⌉₊

theorem frameRegime_exists : ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧ frameFloor ≤ R.Hlo ∧
    frameArm R.Hhi R.ω ≤ R.x ∧
    (50 ≤ Real.log (Real.log (R.Hlo : ℝ)) →
      Real.log (Real.log (R.Hhi : ℝ)) ≤ Real.log (Real.log (R.Hlo : ℝ)) ^ ((9 : ℝ) / 2)) ∧
    R.Hlo = max 4000000 (max frameFloor (4 * ⌈(1 / (1 / 2) : ℚ)⌉₊ ^ 4)) :=
  chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num) (by norm_num) frameFloor
    frameArm

/-- The regime of the door frames. -/
noncomputable def frameRegime : ChowlaRegime := Classical.choose frameRegime_exists

theorem frameRegime_spec : frameRegime.eps = 1 / 2 ∧ frameFloor ≤ frameRegime.Hlo ∧
    frameArm frameRegime.Hhi frameRegime.ω ≤ frameRegime.x ∧
    (50 ≤ Real.log (Real.log (frameRegime.Hlo : ℝ)) →
      Real.log (Real.log (frameRegime.Hhi : ℝ))
        ≤ Real.log (Real.log (frameRegime.Hlo : ℝ)) ^ ((9 : ℝ) / 2)) ∧
    frameRegime.Hlo = max 4000000 (max frameFloor (4 * ⌈(1 / (1 / 2) : ℚ)⌉₊ ^ 4)) :=
  Classical.choose_spec frameRegime_exists

theorem four_million_le_frameFloor : 4000000 ≤ frameFloor :=
  le_trans (by norm_num : (4000000 : ℕ) ≤ 2 ^ 22)
    (Nat.pow_le_pow_right (by norm_num) (by rw [frameExp_def]; norm_num : 22 ≤ frameExp))

/-- The floor is exactly `frameFloor`: the other two arms of the `max` are below it. -/
theorem frameRegime_Hlo : frameRegime.Hlo = frameFloor := by
  obtain ⟨-, hge, -, -, heq⟩ := frameRegime_spec
  refine le_antisymm ?_ hge
  rw [heq]
  refine max_le four_million_le_frameFloor (max_le le_rfl ?_)
  have hc : ⌈(1 / (1 / 2) : ℚ)⌉₊ ≤ 2 := Nat.ceil_le.mpr (by norm_num)
  calc 4 * ⌈(1 / (1 / 2) : ℚ)⌉₊ ^ 4 ≤ 4 * 2 ^ 4 := by gcongr
    _ ≤ 4000000 := by norm_num
    _ ≤ frameFloor := four_million_le_frameFloor

theorem loglog_frameFloor :
    Real.log (Real.log (frameFloor : ℝ)) = 75 * Real.log 2 + Real.log (Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ((frameFloor : ℕ) : ℝ) = (2 : ℝ) ^ frameExp := by
    rw [frameFloor, Nat.cast_pow, Nat.cast_ofNat]
  have h3 : ((frameExp : ℕ) : ℝ) = (2 : ℝ) ^ (75 : ℕ) := by
    rw [frameExp_def, Nat.cast_pow, Nat.cast_ofNat]
  rw [h1, Real.log_pow, h3, Real.log_mul (by positivity) hl2.ne', Real.log_pow]
  norm_num

theorem frame_L_bounds :
    50 ≤ 75 * Real.log 2 + Real.log (Real.log 2) ∧
      75 * Real.log 2 + Real.log (Real.log 2) ≤ 52 := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hl2 : 0 < Real.log 2 := by linarith
  have hneg : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos hl2.le (by linarith)
  have hinv := Real.one_sub_inv_le_log_of_pos hl2
  have hmul : (Real.log 2)⁻¹ * Real.log 2 = 1 := inv_mul_cancel₀ hl2.ne'
  have hy : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hl2
  constructor
  · nlinarith [mul_pos hy (sub_pos.mpr hlo)]
  · linarith

theorem frame_loglog_Hlo :
    Real.log (Real.log (frameRegime.Hlo : ℝ)) = 75 * Real.log 2 + Real.log (Real.log 2) := by
  rw [frameRegime_Hlo]; exact loglog_frameFloor

/-- `log log` of the frame regime's top is at most `52 ^ 5`. -/
theorem frame_loglog_Hhi_le : Real.log (Real.log (frameRegime.Hhi : ℝ)) ≤ 380204032 := by
  have hb := frame_L_bounds
  have hcap := frameRegime_spec.2.2.2.1 (by rw [frame_loglog_Hlo]; exact hb.1)
  rw [frame_loglog_Hlo] at hcap
  have h1 : (75 * Real.log 2 + Real.log (Real.log 2)) ^ ((9 : ℝ) / 2) ≤ (52 : ℝ) ^ ((9 : ℝ) / 2) :=
    Real.rpow_le_rpow (by linarith [hb.1]) hb.2 (by norm_num)
  have h2 : (52 : ℝ) ^ ((9 : ℝ) / 2) ≤ (52 : ℝ) ^ ((5 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_natCast] at h2
  have h3 : (52 : ℝ) ^ (5 : ℕ) = 380204032 := by norm_num
  linarith

theorem frame_hHreg :
    0 ≤ Real.log (frameRegime.Hhi : ℝ) ∧ 50 ≤ Real.log (Real.log (frameRegime.Hhi : ℝ)) := by
  have hle : (frameRegime.Hlo : ℝ) ≤ (frameRegime.Hhi : ℝ) := by exact_mod_cast frameRegime.hHlohi
  have h4 : (4000000 : ℝ) ≤ (frameRegime.Hlo : ℝ) := by exact_mod_cast frameRegime.hHlo_floor
  have hlogpos : 0 < Real.log (frameRegime.Hlo : ℝ) := Real.log_pos (by linarith)
  have hlogle : Real.log (frameRegime.Hlo : ℝ) ≤ Real.log (frameRegime.Hhi : ℝ) :=
    Real.log_le_log (by linarith) hle
  have hL : 50 ≤ Real.log (Real.log (frameRegime.Hlo : ℝ)) := by
    rw [frame_loglog_Hlo]; exact frame_L_bounds.1
  exact ⟨by linarith, le_trans hL (Real.log_le_log hlogpos hlogle)⟩

theorem frame_hg : gArmDoorRho 0 0 (frameRegime.ω : ℝ) 1 frameRegime.Hhi ≤ (frameRegime.x : ℝ) := by
  have h : frameArm frameRegime.Hhi frameRegime.ω ≤ frameRegime.x := frameRegime_spec.2.2.1
  have hc : gArmDoorRho 0 0 (frameRegime.ω : ℝ) 1 frameRegime.Hhi
      ≤ (frameArm frameRegime.Hhi frameRegime.ω : ℝ) := Nat.le_ceil _
  exact le_trans hc (by exact_mod_cast h)

/-- The linear anchor at the door `M = 2`, `ρ = 1`. -/
theorem frame_hanchor_L :
    14 * Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ)) + Real.log (1 / (1 : ℝ)) + 33
      ≤ 39 * 10 ^ 8 * ((2 : ℕ) : ℝ) := by
  have h := frame_loglog_Hhi_le
  norm_num
  linarith

/-- The anchor at the door `M = 2`, `ρ = 1`, where `log₂ 2 + 1 = 2`. -/
theorem frame_hanchor :
    14 * Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ)) + Real.log (1 / (1 : ℝ)) + 33
      ≤ 39 * 10 ^ 8 * ((Nat.log 2 2 + 1 : ℕ) : ℝ) := by
  rw [(Nat.log_eq_one_iff' (b := 2) (n := 2)).mpr ⟨le_rfl, by norm_num⟩]
  exact frame_hanchor_L

theorem frame_rowL_le : doorRowFloorL 2 ≤ frameExp := by
  rw [frameExp_def]; unfold doorRowFloorL AdoorL; norm_num

theorem frame_row_le : doorRowFloor 2 ≤ frameExp := by
  rw [frameExp_def]; unfold doorRowFloor Adoor
  rw [(Nat.log_eq_one_iff' (b := 2) (n := 2)).mpr ⟨le_rfl, by norm_num⟩]; norm_num

theorem frameFloor_le_Hhi : frameFloor ≤ frameRegime.Hhi :=
  le_trans (le_of_eq frameRegime_Hlo.symm) frameRegime.hHlohi

/-- The linear socket in the frame regime, at the door `M = 2`. -/
theorem frame_socketL :
    SocketBaseL frameRegime 2 frameRegime.Hhi frameRegime.Hhi 1 (doorRowFloorL 2)
      (2 * frameRegime.x) 0 :=
  socketBaseL_inhabited_at_twice_x (by norm_num) frameRegime.hHlohi le_rfl le_rfl one_pos
    (by rw [Nat.cast_one]; exact one_le_arcDen_of_regime frameRegime.hHlohi)
    (Nat.le_log_of_pow_le (by norm_num)
      (le_trans (Nat.pow_le_pow_right (by norm_num) frame_rowL_le) frameFloor_le_Hhi))
    le_rfl (Nat.zero_le _)

/-- **`DoorArithFrameRho_L` is inhabited**, in the frame regime at the door `M = 2`, `ρ = 1`,
`C₁ = 0`, from the linear socket. -/
theorem doorArithFrameRho_L_witness :
    DoorArithFrameRho_L 2 frameRegime.Hhi (doorRowFloorL 2) (((2 * frameRegime.x + 0 : ℕ)) : ℝ) 0
      (s13BandM0 frameRegime 1 (fun _ => 0) (2 * frameRegime.x + 0)) 0 1 :=
  s15_doorArithFrameRho_L_at_socket'' (C₁ := fun _ => 0) (by norm_num) one_pos le_rfl
    frame_hanchor_L frame_hHreg frame_hg le_rfl frame_socketL

/-- **`DoorArithFrameRho` is inhabited**, likewise, from the landed socket. -/
theorem doorArithFrameRho_witness :
    DoorArithFrameRho 2 frameRegime.Hhi (doorRowFloor 2) (((2 * frameRegime.x + 0 : ℕ)) : ℝ) 0
      (s13BandM0 frameRegime 1 (fun _ => 0) (2 * frameRegime.x + 0)) 0 1 :=
  s15_doorArithFrameRho_at_socket'' (C₁ := fun _ => 0) (by norm_num) one_pos le_rfl
    frame_hanchor frame_hHreg frame_hg le_rfl
    (s14_socketBase_witness
      (le_trans (Nat.pow_le_pow_right (by norm_num) frame_row_le) frameFloor_le_Hhi))

/-- **`DoorBaseFrame` is inhabited**: the linear socket and its `ρ`-frame give the base frame at
`X_d = 2·x`, `j = doorRowFloorL 2` (`doorBaseFrame_at_socket_L`). -/
theorem doorBaseFrame_witness : DoorBaseFrame (2 * frameRegime.x + 0) (doorRowFloorL 2) :=
  doorBaseFrame_at_socket_L frame_socketL doorArithFrameRho_L_witness

end DoorFrames

/-! ### The co-factor socket (batch 6)

`CofactorSocket H N Xd P Q Tann Rrad t₁ Rbar b` bounds the co-factor polynomial `ramR` by `Rbar`
on an annulus. Its terms are `b m / m ^ (1 + it) · (ω(m) + 1)⁻¹` over `m ∈ [1, N]`, each of norm
at most `‖b m‖`, so the socket holds at every parameter and every datum `b` with
`Rbar = Σ_{m ∈ [1, N]} ‖b m‖`: the trivial grade. The open content is an `Rbar` with a saving, which
no witness here touches. -/

/-- The trivial bound on the co-factor polynomial: `‖R_{j,H}(1 + it)‖ ≤ Σ_{m ∈ [1, N]} ‖b m‖`. -/
theorem norm_ramR_le_trivial (H : ℝ) (N X P Q j : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    ‖ramR H N X P Q j b t‖ ≤ ∑ m ∈ Finset.Icc 1 N, ‖b m‖ := by
  unfold ramR ramRrange
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun m hm => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun m _ _ => norm_nonneg _)))
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hre : ((1 : ℂ) + (t : ℂ) * Complex.I).re = 1 := by simp
  rw [norm_mul, norm_div, Complex.norm_natCast_cpow_of_pos hm1, hre, Real.rpow_one]
  calc ‖b m‖ / (m : ℝ) * ‖((blockOmega P Q m : ℂ) + 1)⁻¹‖ ≤ ‖b m‖ * 1 :=
        mul_le_mul (div_le_self (norm_nonneg _) hmR) (norm_blockOmega_inv_le_one P Q m)
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖b m‖ := mul_one _

/-- **`CofactorSocket` at the trivial grade, at every parameter and every datum.** -/
theorem cofactorSocket_trivial (H : ℝ) (N Xd P Q : ℕ) (Tann Rrad t₁ : ℝ) (b : ℕ → ℂ) :
    CofactorSocket H N Xd P Q Tann Rrad t₁ (∑ m ∈ Finset.Icc 1 N, ‖b m‖) b :=
  fun j _ t _ _ => norm_ramR_le_trivial H N Xd P Q j b t

/-- `cofactorSocket_trivial` USED where its three antecedents hold together: the block
`j = ⌊H · log P⌋₊` at `Q = P` (then `ramI` is that one block), and `t = t₁ + Rrad` on the annulus
of height `|t₁ + Rrad|`. -/
theorem cofactorSocket_trivial_at (H : ℝ) (N Xd P : ℕ) (Rrad t₁ : ℝ) (b : ℕ → ℂ) :
    ‖ramR H N Xd P P ⌊H * Real.log (P : ℝ)⌋₊ b (t₁ + Rrad)‖ ≤ ∑ m ∈ Finset.Icc 1 N, ‖b m‖ :=
  cofactorSocket_trivial H N Xd P P |t₁ + Rrad| Rrad t₁ b ⌊H * Real.log (P : ℝ)⌋₊
    (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) (t₁ + Rrad) le_rfl
    (by rw [add_sub_cancel_left]; exact le_abs_self Rrad)

/-! ## Batch 7: the Chen windowed step contracts

`StepHypWPC` (14 uses) and `StepHypWP` (8) are the per-step contracts of the windowed Buchstab
induction. Each has a producer whose only hypotheses are bounds on `ε`, so a witness instantiates
it at `ε = 1/1000`: `StepHypWPC` at the sharp coefficients the twin carriers take
(`stepHypWPC_sharpB`), `StepHypWP` at the absolute constants and every `τ` (`stepHypWP_const`).

Both contracts unfold to a `∀` with antecedents, so each witness is USED (`…_at`) at one point
where all of them hold: the sieve with no sifting primes (`TwinSieve.sieve 1 1`), cutoff `z = 2`,
level `D' = 4` (so `logRatio 2 4 = 2`), side `2`, depth `n = 1`. For `StepHypWPC` the
`τ`-recursion there is the sharp sequence's own (`tauSharpB_hτrec`); for `StepHypWP` it is a
sequence that is `0` up to depth 1 and closes the depth-1 recursion with equality (`chenWitTau`).
The sum on the left is then empty: the use shows the antecedents hold together, nothing more. -/

section ChenStep
open Salt.Chen

/-- `logRatio 2 4 = log 4 / log 2 = 2`. -/
theorem logRatio_two_four : logRatio 2 4 = 2 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp only [logRatio, Nat.cast_ofNat, h4]
  rw [mul_div_assoc, div_self h2, mul_one]

/-- A `τ` for `StepHypWP`'s `_at` use: `0` up to depth 1, then the value that closes the depth-1
recursion `c_f(1) + ε e² c_h(1) τ(1) ≤ ε e² τ(2)` with equality, at `ε = 1/1000`. -/
noncomputable def chenWitTau (k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else cf_const 1 (1 / 1000) / (1 / 1000 * Real.exp 2)

theorem chenWitTau_rec :
    cf_const 1 (1 / 1000) + 1 / 1000 * Real.exp 2 * ch_const 1 (1 / 1000) * chenWitTau 1
      ≤ 1 / 1000 * Real.exp 2 * chenWitTau (1 + 1) := by
  have hpos : (0 : ℝ) < 1 / 1000 * Real.exp 2 := by positivity
  have h1 : chenWitTau 1 = 0 := by simp [chenWitTau]
  have h2 : chenWitTau (1 + 1) = cf_const 1 (1 / 1000) / (1 / 1000 * Real.exp 2) := by
    simp [chenWitTau]
  refine le_of_eq ?_
  rw [h1, h2, mul_zero, add_zero, ← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']

/-- **`StepHypWPC` at `ε = 1/1000`, at the sharp coefficients** the twin carriers' `hstepWPC` slot
takes (`TwinSharp.twin_A1_lower_B`, `twin_A2_per_prime_B`). -/
theorem stepHypWPC_witness :
    StepHypWPC (fun n => cfSharpB n (1 / 1000)) (fun _ => chSharpB (1 / 1000)) (1 / 1000)
      (tauSharpB (1 / 1000)) :=
  stepHypWPC_sharpB _ (by norm_num) le_rfl

/-- **`StepHypWP` at `ε = 1/1000`, at the absolute constants, for every `τ`.** -/
theorem stepHypWP_witness (tau : ℕ → ℝ) :
    StepHypWP (fun n => cf_const n (1 / 1000)) (fun n => ch_const n (1 / 1000)) (1 / 1000) tau :=
  stepHypWP_const _ (by norm_num) tau

/-- `stepHypWPC_witness` USED where its twelve antecedents hold together (the point above). -/
theorem stepHypWPC_witness_at :
    (∑ p ∈ (Salt.TwinSieve.sieve 1 1 squarefree_one).prodPrimes.primeFactors.filter
          (fun p => 2 % 2 = 1 → p ^ 3 < 4),
        (Salt.TwinSieve.sieve 1 1 squarefree_one).nu p *
          fseqBound' logRatio (1 / 1000) (tauSharpB (1 / 1000))
            (sieveBelow (Salt.TwinSieve.sieve 1 1 squarefree_one) p) p (3 - 2) (cdiv 4 p) 1)
      ≤ fseqBound' logRatio (1 / 1000) (tauSharpB (1 / 1000))
          (Salt.TwinSieve.sieve 1 1 squarefree_one) 2 2 4 (1 + 1) :=
  stepHypWPC_witness _ 2 2 4 1 (Or.inr rfl) (by norm_num) le_rfl
    (tauSharpB_nonneg (by norm_num) 1)
    (by simp) (by simp)
    (by simp)
    (by rw [logRatio_two_four]; norm_num) (by rw [logRatio_two_four]; norm_num)
    (by rw [logRatio_two_four]; norm_num [loBnd]) (by decide)
    (tauSharpB_hτrec 1)

/-- `stepHypWP_witness` USED where its ten antecedents hold together (the point above, with
`τ = chenWitTau`). -/
theorem stepHypWP_witness_at :
    (∑ p ∈ (Salt.TwinSieve.sieve 1 1 squarefree_one).prodPrimes.primeFactors.filter
          (fun p => 2 % 2 = 1 → p ^ 3 < 4),
        (Salt.TwinSieve.sieve 1 1 squarefree_one).nu p *
          fseqBound' logRatio (1 / 1000) chenWitTau
            (sieveBelow (Salt.TwinSieve.sieve 1 1 squarefree_one) p) p (3 - 2) (cdiv 4 p) 1)
      ≤ fseqBound' logRatio (1 / 1000) chenWitTau
          (Salt.TwinSieve.sieve 1 1 squarefree_one) 2 2 4 (1 + 1) :=
  stepHypWP_witness chenWitTau _ 2 2 4 1 (Or.inr rfl) (by norm_num) le_rfl
    (by simp [chenWitTau])
    (by simp) (by simp)
    (by simp)
    (by rw [logRatio_two_four]; norm_num) (by rw [logRatio_two_four]; norm_num)
    chenWitTau_rec

end ChenStep

/-! ## Batch 7 (continued): the door-glue registers `M4DoorGates` and `M4DoorGates_gk`

Each register (11 and 7 uses) has a producer, `s13_doorGates_of_arm` (`_gk`), whose hypotheses are
`1 ≤ M`, `0 < δ`, the `b`-floor `24·Cg/δ ≤ M` and one arm `s13GArm … ≤ x`. At the capstone's own
constants `(CgExpr, s13Delta0, s13M)` the first three are `s13M_pos`, `s13Delta0_pos` and
`s13_b_floor_cert`; the arm is placed under `x` by the regime existence lemma, which takes the arm
as its `g`. The `_gk` witness holds at every `K`, with a regime per `K`. -/

section DoorGates

open Salt.Entropy.Chowla

theorem doorGateRegime_exists : ∃ R : ChowlaRegime, s13GArm s13M s13Delta0 R.Hhi R.ω ≤ R.x := by
  obtain ⟨R, -, -, h, -, -⟩ := chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num)
    (by norm_num) 0 (s13GArm s13M s13Delta0)
  exact ⟨R, h⟩

/-- The regime of the door-glue witness: one whose `x` sits above the arm at the capstone's
constants. -/
noncomputable def doorGateRegime : ChowlaRegime := Classical.choose doorGateRegime_exists

/-- **`M4DoorGates` at the capstone's constants**, at `k = doorCount ω`. -/
theorem m4DoorGates_witness :
    M4DoorGates CgExpr doorGateRegime s13M (doorCount doorGateRegime.ω) s13Delta0 :=
  s13_doorGates_of_arm s13M_pos s13Delta0_pos s13_b_floor_cert
    (Classical.choose_spec doorGateRegime_exists)

theorem doorGateRegime_gk_exists (K : ℕ) :
    ∃ R : ChowlaRegime, s13GArm_gk K s13M s13Delta0 R.Hhi R.ω ≤ R.x := by
  obtain ⟨R, -, -, h, -, -⟩ := chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num)
    (by norm_num) 0 (s13GArm_gk K s13M s13Delta0)
  exact ⟨R, h⟩

/-- The regime of the `_gk` door-glue witness at grade family `K`. -/
noncomputable def doorGateRegimeGk (K : ℕ) : ChowlaRegime :=
  Classical.choose (doorGateRegime_gk_exists K)

/-- **`M4DoorGates_gk` at the capstone's constants, at every `K`**, at `k = doorCount ω`. -/
theorem m4DoorGates_gk_witness (K : ℕ) :
    M4DoorGates_gk K CgExpr (doorGateRegimeGk K) s13M (doorCount (doorGateRegimeGk K).ω)
      s13Delta0 :=
  s13_doorGates_of_arm_gk K s13M_pos s13Delta0_pos s13_b_floor_cert
    (Classical.choose_spec (doorGateRegime_gk_exists K))

end DoorGates

/-! ## Batch 7 (continued): the cap-free floor at the `3X` box (`CapFreeFloor3`, 10 uses)

`cffK_spec Q` gives `CapFreeFloor3 (lamChi χ) X` for every character of modulus `q ≤ Q` once
`40·logloglog X + capC < loglog X`, where the constant `capC` holds the chosen `cffK`. At
`Q = q = 1` (the trivial character) the witness takes `loglog X = (81 + |capC|)²`: then
`40·log((81 + |capC|)²) ≤ 80·(80 + |capC|)`, which the square beats. `CapFreeFloor3` is a `∀`
over the box `|v| ≤ 3X`, so the witness is USED at `v = 0`. -/

/-- The constant of `cffK_spec 1`'s scale condition at `q = 1`. -/
noncomputable def capC : ℝ :=
  32 * ((1 / 8) * Real.log ((1 : ℕ) : ℝ) + (1 / 4) * ((1 : ℕ) : ℝ)
    + vkDebitConst (vkEulerCorr 1 * vkTwistConst 1) + vkMidDebit 1 + cffK 1 + 25)

/-- The witness scale: `loglog capX = (81 + |capC|)²`. -/
noncomputable def capX : ℝ := Real.exp (Real.exp ((81 + |capC|) ^ 2))

theorem capX_loglog : Real.log (Real.log capX) = (81 + |capC|) ^ 2 := by
  simp only [capX, Real.log_exp]

theorem capX_ge : Real.exp (Real.exp 1) ≤ capX := by
  have h1 : (1 : ℝ) ≤ (81 + |capC|) ^ 2 := by nlinarith [abs_nonneg capC]
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h1)

theorem capX_scale :
    40 * Real.log (Real.log (Real.log capX)) + capC < Real.log (Real.log capX) := by
  have ha := abs_nonneg capC
  have hC := le_abs_self capC
  have hs : (0 : ℝ) < 81 + |capC| := by linarith
  have hlog : Real.log (81 + |capC|) ≤ (81 + |capC|) - 1 := Real.log_le_sub_one_of_pos hs
  rw [capX_loglog, Real.log_pow]
  push_cast
  nlinarith [sq_nonneg |capC|]

/-- **`CapFreeFloor3` at the trivial character, at the scale `capX`.** -/
theorem capFreeFloor3_witness : CapFreeFloor3 (Salt.MR.lamChi (1 : DirichletCharacter ℂ 1)) capX :=
  cffK_spec 1 1 1 capX le_rfl capX_ge capX_scale

/-- `capFreeFloor3_witness` USED at `v = 0`, inside the box `|v| ≤ 3·capX`. -/
theorem capFreeFloor3_witness_at :
    (1 / 32) * Real.log (Real.log capX) + 25
      < pretDistSq (Salt.MR.lamChi (1 : DirichletCharacter ℂ 1)) (costwist 0) capX :=
  capFreeFloor3_witness 0 (by rw [abs_zero, capX]; positivity)

/-! ## Batch 7 (continued): the four-slot gates `GRowsZeroGate'''` and `GRowsZeroGate'''_L`

Both are inhabited in the frame regime (batch 5) at the door `M = 2`, `ρ = 1`, `C_cc = 0`, on the
constant pool, at `X_d = 2·x`. The linear gate's producer (`gRowsZeroGate'''_L_of_budget`) reads
three budgets; the flat gate's (`s15_gRows_const_at_socket_flat`) reads a socket base (at `M = 2`,
`s14_socketBase_witness`), the frame's floor and tower, and one budget. Every budget has
`loglog Hhi ≤ 52 ^ 5` on its left (`frame_loglog_Hhi_le`) and `2 ^ 37 · log 2` on its right
(`Adoor 2 = AdoorL 2 = 2 ^ 37`); the endpoint's `log X_d` lies above `exp (7000 · loglog Hhi)` by
the frame's arm (`frame_hg`). Both gates are Prop structures, so no use is owed. -/

section GRowsGates

theorem adoor_two : Adoor 2 = 2 ^ 37 := by
  unfold Adoor
  rw [(Nat.log_eq_one_iff' (b := 2) (n := 2)).mpr ⟨le_rfl, by norm_num⟩]
  norm_num

theorem adoorL_two : AdoorL 2 = 2 ^ 37 := by
  unfold AdoorL; norm_num

/-- `loglog` of the seam's `Q₁` at the door `M = 2`, for an anchor `1 ≤ A ≤ 2 ^ 37`: the power
`2 ^ (2·A)` is never evaluated. -/
theorem loglog_calQK_two_le {A : ℕ} (hA1 : 1 ≤ A) (hA : A ≤ 2 ^ 37) :
    Real.log (Real.log ((calQK A (3072 * 2) 2 1 : ℕ) : ℝ)) ≤ 38 := by
  have hk : calQK A (3072 * 2) 2 1 = 2 ^ (2 * A) := by
    rw [calQK, calE]; norm_num [Nat.factorial]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hApos : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have hAle : (A : ℝ) ≤ 2 ^ 37 := by exact_mod_cast hA
  have hlog : Real.log ((calQK A (3072 * 2) 2 1 : ℕ) : ℝ) = 2 * (A : ℝ) * Real.log 2 := by
    rw [hk, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [hlog]
  have hpos : (0 : ℝ) < 2 * (A : ℝ) * Real.log 2 := by positivity
  have hle : 2 * (A : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ 38 := by nlinarith
  calc Real.log (2 * (A : ℝ) * Real.log 2) ≤ Real.log ((2 : ℝ) ^ 38) := Real.log_le_log hpos hle
    _ = 38 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 38 := by linarith

/-- The budgets' right side at the door `M = 2`: `(1/12)·2 ^ 37·log 2 ≥ 7.9·10⁹`. -/
theorem budget_rhs_two {A : ℕ} (hA : A = 2 ^ 37) :
    (7900000000 : ℝ) ≤ (1 / 12) * ((A : ℕ) : ℝ) * Real.log 2 := by
  have hl2 := Real.log_two_gt_d9
  rw [hA]
  push_cast
  nlinarith

/-- The frame regime's `H`-floor clears `loglogFloor50`. -/
theorem frame_loglogFloor50 : loglogFloor50 ≤ frameRegime.Hlo := by
  have h50 : (50 : ℝ) ≤ Real.log (Real.log ((frameRegime.Hlo : ℕ) : ℝ)) := by
    rw [frame_loglog_Hlo]; exact frame_L_bounds.1
  have h4 : (4000000 : ℝ) ≤ ((frameRegime.Hlo : ℕ) : ℝ) := by
    exact_mod_cast frameRegime.hHlo_floor
  have hH : (0 : ℝ) < ((frameRegime.Hlo : ℕ) : ℝ) := by linarith
  have hlog : 0 < Real.log ((frameRegime.Hlo : ℕ) : ℝ) := Real.log_pos (by linarith)
  unfold loglogFloor50
  rw [Nat.ceil_le]
  calc Real.exp (Real.exp 50)
      ≤ Real.exp (Real.exp (Real.log (Real.log ((frameRegime.Hlo : ℕ) : ℝ)))) :=
        Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h50)
    _ = ((frameRegime.Hlo : ℕ) : ℝ) := by rw [Real.exp_log hlog, Real.exp_log hH]

/-- The frame regime's tower: `loglog Hhi ≤ 52 ^ 5 ≤ e ^ 25 ≤ e ^ (loglog Hlo / 2)`. -/
theorem frame_htow :
    Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ))
      ≤ Real.exp (Real.log (Real.log ((frameRegime.Hlo : ℕ) : ℝ)) / 2) := by
  have hH := frame_loglog_Hhi_le
  rw [frame_loglog_Hlo]
  have hb := frame_L_bounds.1
  have h25 : Real.exp 25 ≤ Real.exp ((75 * Real.log 2 + Real.log (Real.log 2)) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp : (380204032 : ℝ) ≤ Real.exp 25 := by
    have he := Real.exp_one_gt_d9
    have h : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    calc (380204032 : ℝ) ≤ (27 / 10 : ℝ) ^ 25 := by norm_num
      _ ≤ Real.exp 1 ^ 25 := pow_le_pow_left₀ (by norm_num) (by linarith) 25
  linarith

/-- The frame's arm puts `log x` above `exp (7000 · loglog Hhi + 6600)`. -/
theorem frame_log_x :
    Real.exp (7000 * Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ)) + 6600)
      ≤ Real.log ((frameRegime.x : ℕ) : ℝ) := by
  have hω : (2 : ℝ) ≤ (frameRegime.ω : ℝ) := by exact_mod_cast frameRegime.hω
  have harc : (1 : ℝ) ≤ arcDen 12 frameRegime.Hhi := one_le_arcDen_of_regime frameRegime.hHlohi
  have hmax : 16 * (frameRegime.ω : ℝ) * arcDen 12 frameRegime.Hhi
      * Real.exp (Real.exp (7000 * Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ)) + 6600))
      ≤ (frameRegime.x : ℝ) := by
    refine le_trans ?_ frame_hg
    unfold gArmDoorRho
    simp only [div_one, Real.log_one, mul_zero, add_zero]
    exact le_max_right _ _
  have h1 : (1 : ℝ) ≤ 16 * (frameRegime.ω : ℝ) * arcDen 12 frameRegime.Hhi := by nlinarith
  have hx : Real.exp (Real.exp (7000 * Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ)) + 6600))
      ≤ (frameRegime.x : ℝ) :=
    le_trans (le_mul_of_one_le_left (Real.exp_pos _).le h1) hmax
  have := Real.log_le_log (Real.exp_pos _) hx
  rwa [Real.log_exp] at this

/-- The endpoint budget at `ρ = 1`, `X_d = 2·x`. -/
theorem frame_hend :
    26 + 14 * Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ)) + (-Real.log 1)
      ≤ Real.log (((2 * frameRegime.x + 0 : ℕ)) : ℝ) := by
  have hLL := frame_hHreg.2
  have hlx := frame_log_x
  have hexp :=
    Real.add_one_le_exp (7000 * Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ)) + 6600)
  have hx2 : (2 : ℝ) ≤ ((frameRegime.x : ℕ) : ℝ) := by exact_mod_cast frameRegime.hx
  have hmono :
      Real.log ((frameRegime.x : ℕ) : ℝ) ≤ Real.log (((2 * frameRegime.x + 0 : ℕ)) : ℝ) :=
    Real.log_le_log (by linarith) (by push_cast; linarith)
  rw [Real.log_one]
  linarith

/-- The socket base in the frame regime, at the door `M = 2`. -/
theorem frame_socket :
    SocketBase frameRegime 2 frameRegime.Hhi frameRegime.Hhi 1 (doorRowFloor 2)
      (2 * frameRegime.x) 0 :=
  s14_socketBase_witness
    (le_trans (Nat.pow_le_pow_right (by norm_num) frame_row_le) frameFloor_le_Hhi)

/-- The flat gate's budget at the door `M = 2`, `ρ = 1`. -/
theorem frame_hbud :
    26 + 14 * Real.log (Real.log ((frameRegime.Hhi : ℕ) : ℝ))
        + (1 / 3) * Real.log (Real.log ((calQK (Adoor 2) (3072 * 2) 2 1 : ℕ) : ℝ))
        + (-Real.log 1)
      ≤ (1 / 12) * ((Adoor 2 : ℕ) : ℝ) * Real.log 2 := by
  have hH := frame_loglog_Hhi_le
  have hQ := loglog_calQK_two_le (A := Adoor 2) (by rw [adoor_two]; norm_num) (by rw [adoor_two])
  have hR := budget_rhs_two adoor_two
  rw [Real.log_one]
  linarith

/-- **`GRowsZeroGate'''` in the frame regime**, at `M = 2`, `X_d = 2·x`, `C_cc = 0`, the
constant pool at `ρ = 1`. -/
theorem gRowsZeroGate'''_witness :
    GRowsZeroGate''' 2 (2 * frameRegime.x + 0) 0 (constPool 1 frameRegime.Hhi) :=
  s15_gRows_const_at_socket_flat frame_loglogFloor50 frame_socket (by norm_num) one_pos le_rfl
    frame_htow (by norm_num) frame_hbud

/-- The linear gate's level-1 budget at the door `M = 2`, `ρ = 1`. -/
theorem frame_hlvl_L :
    26 + 14 * Real.log (Real.log (frameRegime.Hhi : ℝ))
        + (1 / 3) * Real.log (Real.log ((calQK (AdoorL 2) (3072 * 2) 2 1 : ℕ) : ℝ))
      ≤ (1 / 12) * ((AdoorL 2 : ℕ) : ℝ) * Real.log 2 + Real.log 1 := by
  have hH := frame_loglog_Hhi_le
  have hQ :=
    loglog_calQK_two_le (A := AdoorL 2) (by rw [adoorL_two]; norm_num) (by rw [adoorL_two])
  have hR := budget_rhs_two adoorL_two
  rw [Real.log_one]
  linarith

/-- The linear gate's `p²` budget at the door `M = 2`, `ρ = 1`. -/
theorem frame_hp2_L :
    27 + 14 * Real.log (Real.log (frameRegime.Hhi : ℝ))
      ≤ ((AdoorL 2 : ℕ) : ℝ) * Real.log 2 + Real.log 1 := by
  have hH := frame_loglog_Hhi_le
  have hR := budget_rhs_two adoorL_two
  rw [Real.log_one]
  nlinarith

/-- **`GRowsZeroGate'''_L` in the frame regime**, at `M = 2`, `X_d = 2·x`, `C_cc = 0`, the
constant pool at `ρ = 1`. -/
theorem gRowsZeroGate'''_L_witness :
    GRowsZeroGate'''_L 2 (2 * frameRegime.x + 0) 0 (constPool 1 frameRegime.Hhi) :=
  gRowsZeroGate'''_L_of_budget (by norm_num) (by have := frameRegime.hx; omega) one_pos
    frame_hlvl_L frame_hp2_L frame_hend

end GRowsGates

/-! ## Batch 7 (continued): the levered gates `GRowsZeroGate'''_gk` and `GRowsZeroGate'''_L_gk`

At level `j = 1` the seam's `𝒬₁` does not read its `G` argument (`calE_one`), so the lever's
budgets are the plain door's (`calQK_L_one_gk_eq` in the corpus for the linear anchor,
`calQK_one_gk_eq_two` here for `Adoor 2`). Both gates are inhabited at every `K`, at the point
of `gRowsZeroGate'''_witness`. -/

section GRowsGatesGk

theorem calQK_one_gk_eq_two (K : ℕ) :
    calQK (Adoor 2) (s13GK K 2) 2 1 = calQK (Adoor 2) (3072 * 2) 2 1 := by
  rw [calQK, calE_one, calQK, calE_one]

/-- **`GRowsZeroGate'''_gk` in the frame regime, at every `K`**, at the point of
`gRowsZeroGate'''_witness`. -/
theorem gRowsZeroGate'''_gk_witness (K : ℕ) :
    GRowsZeroGate'''_gk K 2 (2 * frameRegime.x + 0) 0 (constPool 1 frameRegime.Hhi) :=
  s15_gRows_const_at_socket_gk_flat K frame_loglogFloor50 frame_socket (by norm_num) one_pos
    le_rfl frame_htow (by norm_num) (by rw [calQK_one_gk_eq_two]; exact frame_hbud)

/-- **`GRowsZeroGate'''_L_gk` in the frame regime, at every `K`**, at the point of
`gRowsZeroGate'''_L_witness`. -/
theorem gRowsZeroGate'''_L_gk_witness (K : ℕ) :
    GRowsZeroGate'''_L_gk K 2 (2 * frameRegime.x + 0) 0 (constPool 1 frameRegime.Hhi) :=
  gRowsZeroGate'''_L_gk_of_budget K (by norm_num) (by have := frameRegime.hx; omega) one_pos
    (by rw [calQK_L_one_gk_eq]; exact frame_hlvl_L) frame_hp2_L frame_hend

end GRowsGatesGk

/-! ## Batch 10: the three-slot gates `GRowsZeroGate''` and its lever and linear forms

Each four-slot gate at `C_cc = 0` implies its three-slot form on a nonnegative pool
(`gRowsZeroGate''_of_gate'''` and its `_gk`, `_L`, `_L_gk` copies: the shares only shrink). The
constant pool is nonnegative, so the four witnesses above give these four at the same point. -/

section GRowsGatesTwo

theorem constPool_one_nonneg (H : ℕ) : 0 ≤ constPool 1 H := by
  unfold constPool; positivity

/-- **`GRowsZeroGate''` in the frame regime**, at the point of `gRowsZeroGate'''_witness`. -/
theorem gRowsZeroGate''_witness :
    GRowsZeroGate'' 2 (2 * frameRegime.x + 0) (constPool 1 frameRegime.Hhi) :=
  gRowsZeroGate''_of_gate''' (constPool_one_nonneg _) gRowsZeroGate'''_witness

/-- **`GRowsZeroGate''_gk` in the frame regime, at every `K`.** -/
theorem gRowsZeroGate''_gk_witness (K : ℕ) :
    GRowsZeroGate''_gk K 2 (2 * frameRegime.x + 0) (constPool 1 frameRegime.Hhi) :=
  gRowsZeroGate''_of_gate'''_gk (constPool_one_nonneg _) (gRowsZeroGate'''_gk_witness K)

/-- **`GRowsZeroGate''_L` in the frame regime.** -/
theorem gRowsZeroGate''_L_witness :
    GRowsZeroGate''_L 2 (2 * frameRegime.x + 0) (constPool 1 frameRegime.Hhi) :=
  gRowsZeroGate''_of_gate'''_L (constPool_one_nonneg _) gRowsZeroGate'''_L_witness

/-- **`GRowsZeroGate''_L_gk` in the frame regime, at every `K`.** -/
theorem gRowsZeroGate''_L_gk_witness (K : ℕ) :
    GRowsZeroGate''_L_gk K 2 (2 * frameRegime.x + 0) (constPool 1 frameRegime.Hhi) :=
  gRowsZeroGate''_of_gate'''_L_gk (constPool_one_nonneg _) (gRowsZeroGate'''_L_gk_witness K)

end GRowsGatesTwo

/-! ## Batch 11: the `M`-selection registers and the systems they supply

`S15Witness` discharges `S15Sel'` and `S15Sel''` (and their levers) at any regime with `ε ≥ 1/2^9`
and two facts about its range (`s15_sel'_witness`: `log H₋ ≥ 10^30`, `log log H₊ ≤ 2·10^8`;
`s15_sel''_witness`: `log H₋ ≥ 2^400`, `log log H₊ ≤ 9.87·10^10`). Both hold under the head tower
(`log log H₊ ≤ (log log H₋)^(9/2)`) at the corpus's own floors `s15WitFloor = ⌈e^(10^30)⌉` and
`s15WitFloor2 = ⌈e^(2^400)⌉` (`s15w_tower_bound`, `s15w2_tower_bound`). Each regime below is
`chowlaRegime_exists_param_head_tower45'_hloCap` at one of those floors, `ε = 1/2`, the zero arm.

The second regime also carries the linear register `S15Sel''_L` at the flat design point `A = 26`
(`s15_sel''_L_witness_flat`): there `e^(3.2A) = e^83.2 ≤ 2^400` and `9.87·10^10 ≤ 2·e^(1.6A)`.
Each register then supplies its selection system (`s13_MSelect'_of_halfWindow`,
`MSelect'_L_of_S15Sel''_L` and the lever copies), so `MSelect'` and `MSelect'_L` are witnessed at
`Λ = log log H₊` of the same regime; the linear register also gives its tower-relative charge form
(`S15Sel''_L_T`, `S15Sel''_L_gk_T`, through `.toT`).

The opaque constants are all `1` (`Cg`, `δ₀`, `Ct`, `K`, `x₀`, `Mfl`, and the shift `c`), inside
every window the producers ask for. The levers are stated at their cap `K = 170000000`. -/

section SelRegisters

open Salt.Entropy.Chowla

/-- `4000000 ≤ s15WitFloor`, through `arcFloor36 = 10^138`. -/
theorem four_million_le_s15WitFloor : 4000000 ≤ s15WitFloor :=
  le_trans (by unfold arcFloor36; norm_num) s15WitFloor_arc

/-- `4000000 ≤ s15WitFloor2`, through `arcFloor36 = 10^138`. -/
theorem four_million_le_s15WitFloor2 : 4000000 ≤ s15WitFloor2 :=
  le_trans (by unfold arcFloor36; norm_num) s15WitFloor2_arc

/-- The `max` in `chowlaRegime_exists_param_head_tower45'_hloCap` at `ε = 1/2` is the floor
itself, once the floor is at least `4000000`. -/
theorem hloCap_half_eq {F : ℕ} (hF : 4000000 ≤ F) :
    max 4000000 (max F (4 * ⌈(1 / (1 / 2) : ℚ)⌉₊ ^ 4)) = F := by
  have hc : ⌈(1 / (1 / 2) : ℚ)⌉₊ ≤ 2 := Nat.ceil_le.mpr (by norm_num)
  have h64 : 4 * ⌈(1 / (1 / 2) : ℚ)⌉₊ ^ 4 ≤ F := by
    calc 4 * ⌈(1 / (1 / 2) : ℚ)⌉₊ ^ 4 ≤ 4 * 2 ^ 4 := by gcongr
      _ ≤ 4000000 := by norm_num
      _ ≤ F := hF
  rw [max_eq_left h64, max_eq_right hF]

theorem selRegime_exists : ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧ R.Hlo = s15WitFloor ∧
    (50 ≤ Real.log (Real.log (R.Hlo : ℝ)) →
      Real.log (Real.log (R.Hhi : ℝ)) ≤ Real.log (Real.log (R.Hlo : ℝ)) ^ ((9 : ℝ) / 2)) := by
  obtain ⟨R, he, -, -, htow, hcap⟩ :=
    chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num) (by norm_num)
      s15WitFloor (fun _ _ => 0)
  exact ⟨R, he, hcap.trans (hloCap_half_eq four_million_le_s15WitFloor), htow⟩

/-- The regime of `S15Sel'` and `MSelect'`: floor `s15WitFloor`, `ε = 1/2`. -/
noncomputable def selRegime : ChowlaRegime := Classical.choose selRegime_exists

theorem selRegime_spec : selRegime.eps = 1 / 2 ∧ selRegime.Hlo = s15WitFloor ∧
    (50 ≤ Real.log (Real.log (selRegime.Hlo : ℝ)) →
      Real.log (Real.log (selRegime.Hhi : ℝ))
        ≤ Real.log (Real.log (selRegime.Hlo : ℝ)) ^ ((9 : ℝ) / 2)) :=
  Classical.choose_spec selRegime_exists

theorem selRegime_log_Hlo : (10 : ℝ) ^ 30 ≤ Real.log ((selRegime.Hlo : ℕ) : ℝ) := by
  rw [selRegime_spec.2.1]; exact s15WitFloor_log_ge

theorem selRegime_loglog_Hhi : Real.log (Real.log ((selRegime.Hhi : ℕ) : ℝ)) ≤ 2 * 10 ^ 8 := by
  obtain ⟨-, hHlo, htow⟩ := selRegime_spec
  have h50 : (50 : ℝ) ≤ Real.log (Real.log ((selRegime.Hlo : ℕ) : ℝ)) := by
    rw [hHlo]; exact s15WitFloor_loglog_ge
  have hlam : Real.log (Real.log ((selRegime.Hlo : ℕ) : ℝ)) ≤ 69315 / 1000 := by
    rw [hHlo]; exact s15WitFloor_loglog_le
  exact le_trans (htow h50) (s15w_tower_bound (by linarith) hlam)

/-- `0 ≤ log log H₊` from `log H₋ ≥ 1` (any regime). -/
theorem loglog_Hhi_nonneg_of_log_Hlo {R : ChowlaRegime}
    (h : 1 ≤ Real.log ((R.Hlo : ℕ) : ℝ)) : 0 ≤ Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) := by
  have hpos : (0 : ℝ) < ((R.Hlo : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) R.hHlo_floor)
  have hmono : Real.log ((R.Hlo : ℕ) : ℝ) ≤ Real.log ((R.Hhi : ℕ) : ℝ) :=
    Real.log_le_log hpos (by exact_mod_cast R.hHlohi)
  exact Real.log_nonneg (by linarith)

theorem selRegime_loglog_Hhi_nonneg : 0 ≤ Real.log (Real.log ((selRegime.Hhi : ℕ) : ℝ)) :=
  loglog_Hhi_nonneg_of_log_Hlo (le_trans (by norm_num) selRegime_log_Hlo)

theorem selRegime_eps : (1 : ℚ) / 2 ^ 9 ≤ selRegime.eps := by
  rw [selRegime_spec.1]; norm_num

/-- **`S15Sel'` holds** (`s15_sel'_witness`) in `selRegime`, every constant `1`. -/
theorem s15Sel'_witness_reg :
    S15Sel' 1 1 1 (doorRhoOfDelta (s12DeltaSock 1 1)) 1 1 selRegime (s15WitM 1 1 1 1) :=
  s15_sel'_witness (by norm_num) one_pos (by norm_num) one_pos (by norm_num) one_pos
    (by norm_num) (by norm_num) (by norm_num) selRegime_eps selRegime_log_Hlo selRegime_loglog_Hhi

/-- **`S15Sel'_gk` holds** (`s15_sel'_witness_gk`) at the lever's cap `K = 170000000`. -/
theorem s15Sel'_gk_witness_reg :
    S15Sel'_gk 170000000 1 1 1 (doorRhoOfDelta (s12DeltaSock 1 1)) 1 1 selRegime
      (s15WitM 1 1 1 1) :=
  s15_sel'_witness_gk 170000000 le_rfl (by norm_num) one_pos (by norm_num) one_pos (by norm_num)
    one_pos (by norm_num) (by norm_num) (by norm_num) selRegime_eps selRegime_log_Hlo
    selRegime_loglog_Hhi

theorem selRegime_loglogFloor50 : loglogFloor50 ≤ selRegime.Hlo := by
  rw [selRegime_spec.2.1]; exact s15WitFloor_ll

/-- **`MSelect'` holds**: `S15Sel'` supplies it (`s13_MSelect'_of_halfWindow`), at
`Λ = log log H₊`. -/
theorem mSelect'_witness :
    MSelect' 1 1 (Real.log (Real.log ((selRegime.Hhi : ℕ) : ℝ)))
      (doorRhoOfDelta (s12DeltaSock 1 1)) selRegime (s15WitM 1 1 1 1) :=
  s13_MSelect'_of_halfWindow selRegime_loglogFloor50 s15Sel'_witness_reg.bfloor
    s15Sel'_witness_reg.gRows s15Sel'_witness_reg.half
    (s15Sel'_witness_reg.head selRegime_loglog_Hhi_nonneg)

/-- **`MSelect'_gk` holds** at `K = 170000000`, from `S15Sel'_gk`. -/
theorem mSelect'_gk_witness :
    MSelect'_gk 170000000 1 1 (Real.log (Real.log ((selRegime.Hhi : ℕ) : ℝ)))
      (doorRhoOfDelta (s12DeltaSock 1 1)) selRegime (s15WitM 1 1 1 1) :=
  s13_MSelect'_of_halfWindow_gk 170000000 selRegime_loglogFloor50 s15Sel'_gk_witness_reg.bfloor
    s15Sel'_gk_witness_reg.gRows s15Sel'_gk_witness_reg.half
    (s15Sel'_gk_witness_reg.head selRegime_loglog_Hhi_nonneg)

theorem selRegime2_exists : ∃ R : ChowlaRegime, R.eps = 1 / 2 ∧ R.Hlo = s15WitFloor2 ∧
    (50 ≤ Real.log (Real.log (R.Hlo : ℝ)) →
      Real.log (Real.log (R.Hhi : ℝ)) ≤ Real.log (Real.log (R.Hlo : ℝ)) ^ ((9 : ℝ) / 2)) := by
  obtain ⟨R, he, -, -, htow, hcap⟩ :=
    chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num) (by norm_num)
      s15WitFloor2 (fun _ _ => 0)
  exact ⟨R, he, hcap.trans (hloCap_half_eq four_million_le_s15WitFloor2), htow⟩

/-- The regime of `S15Sel''`, `S15Sel''_L` and `MSelect'_L`: floor `s15WitFloor2`, `ε = 1/2`. -/
noncomputable def selRegime2 : ChowlaRegime := Classical.choose selRegime2_exists

theorem selRegime2_spec : selRegime2.eps = 1 / 2 ∧ selRegime2.Hlo = s15WitFloor2 ∧
    (50 ≤ Real.log (Real.log (selRegime2.Hlo : ℝ)) →
      Real.log (Real.log (selRegime2.Hhi : ℝ))
        ≤ Real.log (Real.log (selRegime2.Hlo : ℝ)) ^ ((9 : ℝ) / 2)) :=
  Classical.choose_spec selRegime2_exists

theorem selRegime2_log_Hlo : (2 : ℝ) ^ 400 ≤ Real.log ((selRegime2.Hlo : ℕ) : ℝ) := by
  rw [selRegime2_spec.2.1]; exact s15WitFloor2_log_ge

theorem selRegime2_loglog_Hhi :
    Real.log (Real.log ((selRegime2.Hhi : ℕ) : ℝ)) ≤ 987 * 10 ^ 8 := by
  obtain ⟨-, hHlo, htow⟩ := selRegime2_spec
  have h50 : (50 : ℝ) ≤ Real.log (Real.log ((selRegime2.Hlo : ℕ) : ℝ)) := by
    rw [hHlo]; exact s15WitFloor2_loglog_ge
  have hlam : Real.log (Real.log ((selRegime2.Hlo : ℕ) : ℝ)) ≤ 2772589 / 10000 := by
    rw [hHlo]; exact s15WitFloor2_loglog_le
  exact le_trans (htow h50) (s15w2_tower_bound (by linarith) hlam)

theorem selRegime2_loglog_Hhi_nonneg : 0 ≤ Real.log (Real.log ((selRegime2.Hhi : ℕ) : ℝ)) :=
  loglog_Hhi_nonneg_of_log_Hlo (le_trans (one_le_pow₀ (by norm_num)) selRegime2_log_Hlo)

theorem selRegime2_eps : (1 : ℚ) / 2 ^ 9 ≤ selRegime2.eps := by
  rw [selRegime2_spec.1]; norm_num

theorem selRegime2_loglogFloor50 : loglogFloor50 ≤ selRegime2.Hlo := by
  rw [selRegime2_spec.2.1]; exact s15WitFloor2_ll

/-- `24·1/1 ≤ 2^355`, by `2^5 ≤ 2^355` (no `2^355` is evaluated). -/
theorem bfloor_one_le_pow355 : 24 * (1 : ℝ) / 1 ≤ 2 ^ 355 := by
  rw [mul_one, div_one]
  calc (24 : ℝ) ≤ 2 ^ 5 := by norm_num
    _ ≤ 2 ^ 355 := pow_le_pow_right₀ (by norm_num) (by norm_num)

theorem one_le_exp_exp_275 : ((1 : ℕ) : ℝ) ≤ Real.exp (Real.exp 275) := by
  rw [Nat.cast_one]; exact Real.one_le_exp (Real.exp_pos _).le

set_option exponentiation.threshold 400 in
-- `Mfl = 1 ≤ 2^355` is closed by `Nat.one_le_two_pow`, whose check evaluates `2^355` (107 digits)
/-- **`S15Sel''` holds** (`s15_sel''_witness`) in `selRegime2`, at its door `M = 2^355`. -/
theorem s15Sel''_witness_reg2 :
    S15Sel'' 1 1 1 (doorRhoOfDelta (s12DeltaSock 1 1)) 1 1 selRegime2 (2 ^ 355) :=
  s15_sel''_witness one_pos (by norm_num) one_pos (by norm_num) one_pos (by norm_num)
    bfloor_one_le_pow355 Nat.one_le_two_pow one_le_exp_exp_275 selRegime2_eps selRegime2_log_Hlo
    selRegime2_loglog_Hhi

set_option exponentiation.threshold 400 in
-- as `s15Sel''_witness_reg2`: the `Mfl` step evaluates `2^355`
/-- **`S15Sel''_gk` holds** (`s15_sel''_witness_gk`) at the lever's cap `K = 170000000`. -/
theorem s15Sel''_gk_witness_reg2 :
    S15Sel''_gk 170000000 1 1 1 (doorRhoOfDelta (s12DeltaSock 1 1)) 1 1 selRegime2 (2 ^ 355) :=
  s15_sel''_witness_gk 170000000 le_rfl one_pos (by norm_num) one_pos (by norm_num) one_pos
    (by norm_num) bfloor_one_le_pow355 Nat.one_le_two_pow one_le_exp_exp_275 selRegime2_eps
    selRegime2_log_Hlo selRegime2_loglog_Hhi

/-- `e^(3.2·26) ≤ 2^400`: `e^83.2 ≤ e^84 = (e^1)^84 ≤ 3^84`. -/
theorem exp_flat26_le : Real.exp (3.2 * 26) ≤ (2 : ℝ) ^ 400 := by
  have he : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h84 : Real.exp (3.2 * 26) ≤ Real.exp 84 := Real.exp_le_exp.mpr (by norm_num)
  have hE : Real.exp 84 = Real.exp 1 ^ (84 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
  have hp : Real.exp 1 ^ (84 : ℕ) ≤ (3 : ℝ) ^ (84 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he 84
  have hn : (3 : ℝ) ^ (84 : ℕ) ≤ (2 : ℝ) ^ 400 :=
    calc (3 : ℝ) ^ (84 : ℕ) ≤ 2 ^ 200 := by norm_num
      _ ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [hE] at h84
  exact h84.trans (hp.trans hn)

/-- `24 ≤ flatDoorM 26`: `flatDoorM_ge` with `e^41.6 ≥ 10^17` (`flat_exp_half_ge`). -/
theorem flatDoorM_26_ge : (24 : ℝ) ≤ ((flatDoorM 26 : ℕ) : ℝ) := by
  have h := flatDoorM_ge 26
  have he : (10 : ℝ) ^ 17 ≤ Real.exp (3.2 * 26 / 2) := flat_exp_half_ge le_rfl
  have hd : (25 : ℝ) ≤ Real.exp (3.2 * 26 / 2) / 310301 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  linarith

theorem selRegime2_flat_hlo : Real.exp (3.2 * 26) ≤ Real.log ((selRegime2.Hlo : ℕ) : ℝ) :=
  le_trans exp_flat26_le selRegime2_log_Hlo

theorem selRegime2_flat_hhi :
    Real.log (Real.log ((selRegime2.Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * 26 / 2) := by
  have he : (10 : ℝ) ^ 17 ≤ Real.exp (3.2 * 26 / 2) := flat_exp_half_ge le_rfl
  have h := selRegime2_loglog_Hhi
  linarith

theorem selRegime2_flat_eps : (1 : ℚ) / (2 ^ 9 * ((1 : ℕ) : ℚ)) ≤ selRegime2.eps := by
  rw [selRegime2_spec.1]; norm_num

theorem one_le_exp_flat26 : ((1 : ℕ) : ℝ) ≤ Real.exp (Real.exp (3.2 * 26) / 10) := by
  rw [Nat.cast_one]; exact Real.one_le_exp (by positivity)

theorem flat26_bfloor : 24 * (1 : ℝ) / 1 ≤ ((flatDoorM 26 : ℕ) : ℝ) := by
  rw [mul_one, div_one]; exact flatDoorM_26_ge

/-- **`S15Sel''_L` holds** (`s15_sel''_L_witness_flat` at `A = 26`, `c = 1`) in `selRegime2`. -/
theorem s15Sel''_L_witness_reg2 :
    S15Sel''_L 1 1 1 (doorRhoOfDelta (s12DeltaSock 1 1)) 1 1 selRegime2 (flatDoorM 26) :=
  s15_sel''_L_witness_flat (A := 26) le_rfl (c := 1) le_rfl (by norm_num) one_pos (by norm_num)
    one_pos (by norm_num) one_pos (by norm_num) flat26_bfloor (flatDoorM_one_le le_rfl)
    one_le_exp_flat26 selRegime2_flat_eps selRegime2_flat_hlo selRegime2_flat_hhi

/-- **`S15Sel''_L_gk` holds** at `Klev = 170000000` (inside `170000000 · flatDoorM 26`). -/
theorem s15Sel''_L_gk_witness_reg2 :
    S15Sel''_L_gk 170000000 1 1 1 (doorRhoOfDelta (s12DeltaSock 1 1)) 1 1 selRegime2
      (flatDoorM 26) :=
  s15_sel''_L_gk_witness_flat (A := 26) le_rfl 170000000
    (by have := flatDoorM_one_le (A := 26) le_rfl; omega) (c := 1) le_rfl (by norm_num)
    one_pos (by norm_num) one_pos (by norm_num) one_pos (by norm_num) flat26_bfloor
    (flatDoorM_one_le le_rfl) one_le_exp_flat26 selRegime2_flat_eps selRegime2_flat_hlo
    selRegime2_flat_hhi

/-- **`MSelect'_L` holds**: `S15Sel''_L` supplies it (`MSelect'_L_of_S15Sel''_L`). -/
theorem mSelect'_L_witness :
    MSelect'_L 1 1 (Real.log (Real.log ((selRegime2.Hhi : ℕ) : ℝ)))
      (doorRhoOfDelta (s12DeltaSock 1 1)) selRegime2 (flatDoorM 26) :=
  MSelect'_L_of_S15Sel''_L selRegime2_loglogFloor50 selRegime2_loglog_Hhi_nonneg
    s15Sel''_L_witness_reg2 s15Sel''_L_witness_reg2.gRows

/-- **`MSelect'_L_gk` holds** at `K = 170000000`, from `S15Sel''_L_gk`. -/
theorem mSelect'_L_gk_witness :
    MSelect'_L_gk 170000000 1 1 (Real.log (Real.log ((selRegime2.Hhi : ℕ) : ℝ)))
      (doorRhoOfDelta (s12DeltaSock 1 1)) selRegime2 (flatDoorM 26) :=
  MSelect'_L_gk_of_S15Sel''_L_gk selRegime2_loglogFloor50 selRegime2_loglog_Hhi_nonneg
    s15Sel''_L_gk_witness_reg2 s15Sel''_L_gk_witness_reg2.gRows

theorem selRegime2_loglog_Hlo : 50 ≤ Real.log (Real.log ((selRegime2.Hlo : ℕ) : ℝ)) := by
  rw [selRegime2_spec.2.1]; exact s15WitFloor2_loglog_ge

/-- **`S15Sel''_L_T` holds**: the linear register at the tower-relative charge
(`S15Sel''_L.toT`, which asks `log log H₋ ≥ 50`). -/
theorem s15Sel''_L_T_witness_reg2 :
    S15Sel''_L_T 1 1 1 (doorRhoOfDelta (s12DeltaSock 1 1)) 1 1 selRegime2 (flatDoorM 26) :=
  s15Sel''_L_witness_reg2.toT selRegime2_loglog_Hlo

/-- **`S15Sel''_L_gk_T` holds** at `K = 170000000` (`S15Sel''_L_gk.toT`). -/
theorem s15Sel''_L_gk_T_witness_reg2 :
    S15Sel''_L_gk_T 170000000 1 1 1 (doorRhoOfDelta (s12DeltaSock 1 1)) 1 1 selRegime2
      (flatDoorM 26) :=
  s15Sel''_L_gk_witness_reg2.toT selRegime2_loglog_Hlo

end SelRegisters

/-! ## Batch 11 (continued): the linear door-glue registers `M4DoorGates_L` and `M4DoorGates_L_gk`

The corpus has no producer for these two (7 and 6 uses): `s13_doorGates_of_arm` (`S13FramesA`)
has no linear twin. Its proof reads the block floor in one place, `s13_sieveBlockGate`; at the
linear door that step is `s13_sieveBlockGate_L` (`_L_gk`), so it ports with the arm's block
summand at `s13BlockFloor_L` and nothing else changed. The gates do not read the endpoint summand
`⌈128·ω/δ⌉₊`, so the linear arm drops it. The witnesses then take batch 7's form: the capstone's
constants `(CgExpr, s13Delta0, s13M)`, and a regime whose `x` sits above the arm. -/

section DoorGatesL

open Salt.Entropy.Chowla

/-- The linear door-glue arm: `s13GArm`'s first three summands at the linear block floor. -/
def doorArmL (M : ℕ) : ℕ → ℕ → ℕ := fun Hhi ω =>
  2 * ω * (Hhi + 2) + 8 * ω + 4 * ω * s13BlockFloor_L M

/-- `s13_doorGates_of_arm` at the linear door. -/
theorem m4DoorGates_L_of_arm {Cg δ : ℝ} {R : ChowlaRegime} {M : ℕ}
    (hM : 1 ≤ M) (hδ : 0 < δ) (hMδ : 24 * Cg / δ ≤ (M : ℝ))
    (harm : doorArmL M R.Hhi R.ω ≤ R.x) :
    M4DoorGates_L Cg R M (doorCount R.ω) δ := by
  have hω1 : 1 ≤ R.ω := by have := R.hω; omega
  have hcount : ((doorCount R.ω : ℕ) : ℝ) ≤ Real.log (R.ω : ℝ) / Real.log 2 + 2 :=
    doorCount_le hω1
  have harm1 : 2 * R.ω * (R.Hhi + 2) ≤ R.x := by rw [doorArmL] at harm; omega
  have harm2 : 8 * R.ω ≤ R.x := by rw [doorArmL] at harm; omega
  have harm3 : 4 * R.ω * s13BlockFloor_L M ≤ R.x := by rw [doorArmL] at harm; omega
  refine ⟨hM, hδ, hMδ, s13_logOmega_ge R, ?_, hcount, ?_, ?_⟩
  · have h4 : 2 ^ (doorCount R.ω) ≤ 4 * R.ω :=
      two_pow_le_four_mul_of_count R.hω hcount
    have : 2 ^ (doorCount R.ω + 1) = 2 ^ (doorCount R.ω) * 2 := by rw [pow_succ]
    omega
  · intro H hlo hhi
    have hbig : 2 * (R.ω : ℝ) * ((H : ℝ) + 2) ≤ (R.x : ℝ) := by
      have hHle : (H : ℝ) ≤ (R.Hhi : ℝ) := by exact_mod_cast hhi
      have hω0 : (0 : ℝ) ≤ (R.ω : ℝ) := Nat.cast_nonneg _
      have h1 : ((2 * R.ω * (R.Hhi + 2) : ℕ) : ℝ) ≤ (R.x : ℝ) := by exact_mod_cast harm1
      push_cast at h1
      nlinarith
    exact (doorCount_gates hω1 hbig).1
  · intro H hlo hhi i hik
    have hmid : s13BlockFloor_L M ≤ R.x / (4 * R.ω) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc s13BlockFloor_L M * (4 * R.ω) = 4 * R.ω * s13BlockFloor_L M := by ring
        _ ≤ R.x := harm3
    exact s13_sieveBlockGate_L hM
      (le_trans hmid (doorLadder_ge_x_div_four_omega (H := H) R.hω hcount (by omega)))

/-- The linear door-glue arm at the lever. -/
def doorArmL_gk (K M : ℕ) : ℕ → ℕ → ℕ := fun Hhi ω =>
  2 * ω * (Hhi + 2) + 8 * ω + 4 * ω * s13BlockFloor_L_gk K M

/-- `m4DoorGates_L_of_arm` at the lever. -/
theorem m4DoorGates_L_gk_of_arm (K : ℕ) {Cg δ : ℝ} {R : ChowlaRegime} {M : ℕ}
    (hM : 1 ≤ M) (hδ : 0 < δ) (hMδ : 24 * Cg / δ ≤ (M : ℝ))
    (harm : doorArmL_gk K M R.Hhi R.ω ≤ R.x) :
    M4DoorGates_L_gk K Cg R M (doorCount R.ω) δ := by
  have hω1 : 1 ≤ R.ω := by have := R.hω; omega
  have hcount : ((doorCount R.ω : ℕ) : ℝ) ≤ Real.log (R.ω : ℝ) / Real.log 2 + 2 :=
    doorCount_le hω1
  have harm1 : 2 * R.ω * (R.Hhi + 2) ≤ R.x := by rw [doorArmL_gk] at harm; omega
  have harm2 : 8 * R.ω ≤ R.x := by rw [doorArmL_gk] at harm; omega
  have harm3 : 4 * R.ω * s13BlockFloor_L_gk K M ≤ R.x := by rw [doorArmL_gk] at harm; omega
  refine ⟨hM, hδ, hMδ, s13_logOmega_ge R, ?_, hcount, ?_, ?_⟩
  · have h4 : 2 ^ (doorCount R.ω) ≤ 4 * R.ω :=
      two_pow_le_four_mul_of_count R.hω hcount
    have : 2 ^ (doorCount R.ω + 1) = 2 ^ (doorCount R.ω) * 2 := by rw [pow_succ]
    omega
  · intro H hlo hhi
    have hbig : 2 * (R.ω : ℝ) * ((H : ℝ) + 2) ≤ (R.x : ℝ) := by
      have hHle : (H : ℝ) ≤ (R.Hhi : ℝ) := by exact_mod_cast hhi
      have hω0 : (0 : ℝ) ≤ (R.ω : ℝ) := Nat.cast_nonneg _
      have h1 : ((2 * R.ω * (R.Hhi + 2) : ℕ) : ℝ) ≤ (R.x : ℝ) := by exact_mod_cast harm1
      push_cast at h1
      nlinarith
    exact (doorCount_gates hω1 hbig).1
  · intro H hlo hhi i hik
    have hmid : s13BlockFloor_L_gk K M ≤ R.x / (4 * R.ω) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc s13BlockFloor_L_gk K M * (4 * R.ω) = 4 * R.ω * s13BlockFloor_L_gk K M := by ring
        _ ≤ R.x := harm3
    exact s13_sieveBlockGate_L_gk hM
      (le_trans hmid (doorLadder_ge_x_div_four_omega (H := H) R.hω hcount (by omega)))

theorem doorGateRegimeL_exists : ∃ R : ChowlaRegime, doorArmL s13M R.Hhi R.ω ≤ R.x := by
  obtain ⟨R, -, -, h, -, -⟩ := chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num)
    (by norm_num) 0 (doorArmL s13M)
  exact ⟨R, h⟩

/-- The regime of the linear door-glue witness. -/
noncomputable def doorGateRegimeL : ChowlaRegime := Classical.choose doorGateRegimeL_exists

/-- **`M4DoorGates_L` at the capstone's constants**, at `k = doorCount ω`. -/
theorem m4DoorGates_L_witness :
    M4DoorGates_L CgExpr doorGateRegimeL s13M (doorCount doorGateRegimeL.ω) s13Delta0 :=
  m4DoorGates_L_of_arm s13M_pos s13Delta0_pos s13_b_floor_cert
    (Classical.choose_spec doorGateRegimeL_exists)

theorem doorGateRegimeL_gk_exists (K : ℕ) :
    ∃ R : ChowlaRegime, doorArmL_gk K s13M R.Hhi R.ω ≤ R.x := by
  obtain ⟨R, -, -, h, -, -⟩ := chowlaRegime_exists_param_head_tower45'_hloCap (1 / 2) (by norm_num)
    (by norm_num) 0 (doorArmL_gk K s13M)
  exact ⟨R, h⟩

/-- The regime of the levered linear door-glue witness at grade family `K`. -/
noncomputable def doorGateRegimeLGk (K : ℕ) : ChowlaRegime :=
  Classical.choose (doorGateRegimeL_gk_exists K)

/-- **`M4DoorGates_L_gk` at the capstone's constants, at every `K`**, at `k = doorCount ω`. -/
theorem m4DoorGates_L_gk_witness (K : ℕ) :
    M4DoorGates_L_gk K CgExpr (doorGateRegimeLGk K) s13M (doorCount (doorGateRegimeLGk K).ω)
      s13Delta0 :=
  m4DoorGates_L_gk_of_arm K s13M_pos s13Delta0_pos s13_b_floor_cert
    (Classical.choose_spec (doorGateRegimeL_gk_exists K))

end DoorGatesL

/-! ## Batch 12: the flat door-head forms (`FlatHeadForm…`, nine bundles)

Each form is the conclusion of a corpus theorem whose hypotheses are numerals about `ε`, `c`, the
shift `h` and, for the shift forms, a count ceiling on the frequency family `Xi`. The `ε`-forms take
a payload `P`; their producers either fix `P = True` or carry one implication into `P`, which
`P = True` meets. The shift forms run at `h = 1` on the corpus's own family `bigXiH 1`, whose count
ceiling is `bigXiH_bounded_ceiling_of_pin`, and the `Z`-form on `bigXiAffD 1 0 1` with
`zCount_affine`, the pair `flat_door_head_xceil_h_Z`'s own consumer uses. Throughout `ε = 1/500`,
the largest the producers allow, and `c = 1`. -/

section FlatHeadForms

open Salt.Entropy.Chowla

/-- **`FlatHeadFormEps` holds** at `ε = 1/500`, payload `True` (`flat_head_uniform_xceil_eps`). -/
theorem flatHeadFormEps_witness : FlatHeadFormEps (1 / 500) (fun _ => True) :=
  flat_head_uniform_xceil_eps (1 / 500) (by norm_num) le_rfl (by norm_num) (fun _ => True)
    (fun _ _ _ _ => trivial)

/-- **`FlatHeadFormEpsW` holds** at `ε = 1/500`, `c = 1`, payload `True`. -/
theorem flatHeadFormEpsW_witness : FlatHeadFormEpsW (1 / 500) 1 (fun _ => True) :=
  flat_head_uniform_xceil_epsW (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num)
    (fun _ => True) (fun _ _ _ _ => trivial)

/-- **`FlatHeadFormEpsW_band` holds** at `ε = 1/500`, `c = 1`
(`flat_head_uniform_xceil_epsW_band`). -/
theorem flatHeadFormEpsW_band_witness : FlatHeadFormEpsW_band (1 / 500) 1 (fun _ => True) :=
  flat_head_uniform_xceil_epsW_band (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num)

/-- **`FlatHeadFormU` holds** at `ε = 1/500`, `c = 1` (`flatHeadFormU_trivial`). -/
theorem flatHeadFormU_witness : FlatHeadFormU (1 / 500) 1 (fun _ => True) :=
  flatHeadFormU_trivial (1 / 500) (by norm_num) le_rfl (c := 1) le_rfl (by norm_num)

/-- The shift-`1` frequency family `bigXiH 1`, as a `XiFamily`. -/
noncomputable def xiH1 : XiFamily := fun eps H _ => bigXiH 1 eps H

theorem log_one_nat_le {b : ℝ} (hb : 0 ≤ b) : Real.log ((1 : ℕ) : ℝ) ≤ b := by
  rw [Nat.cast_one, Real.log_one]; exact hb

/-- The count ceiling of `xiH1` at `ε = 1/(500·1)` (`bigXiH_bounded_ceiling_of_pin`). -/
theorem xiH1_count : ∃ C : ℝ, 0 < C ∧ C ≤ 2 ^ 539 ∧ ∃ H₀ : ℕ, 2 ≤ H₀ ∧
    ∀ (H : ℕ) [NeZero H], H₀ ≤ H → ((xiH1 (1 / (500 * ((1 : ℕ) : ℚ))) H).card : ℝ) ≤ C :=
  bigXiH_bounded_ceiling_of_pin 1 one_pos (log_one_nat_le (by norm_num)) _ rfl

/-- **`FlatHeadFormH` holds** at `h = 1` on `bigXiH 1` (`flat_door_head_xceil_h_14`). -/
theorem flatHeadFormH_witness : FlatHeadFormH 1 xiH1 (MRTDoorReceiptSet 1 xiH1) :=
  flat_door_head_xceil_h_14 1 one_pos (log_one_nat_le (by norm_num)) xiH1 xiH1_count

/-- **`FlatHeadFormHG` holds** at `h = 1` on `bigXiH 1` (`flat_door_head_xceil_h_g`). -/
theorem flatHeadFormHG_witness : FlatHeadFormHG 1 xiH1 (MRTDoorReceiptSetG 1 xiH1) :=
  flat_door_head_xceil_h_g 1 one_pos (log_one_nat_le (by norm_num)) xiH1 xiH1_count

/-- **`FlatHeadFormHG_g12b` holds** at `h = 1` on `bigXiH 1` (`flat_door_head_xceil_h_g12b`). -/
theorem flatHeadFormHG_g12b_witness :
    FlatHeadFormHG_g12b 1 xiH1 (MRTDoorReceiptSetG_g12b 1 xiH1) :=
  flat_door_head_xceil_h_g12b 1 one_pos (log_one_nat_le (by norm_num)) xiH1 xiH1_count

/-- **`FlatHeadFormHG_g12b_band` holds** at `h = 1` on `bigXiH 1`. -/
theorem flatHeadFormHG_g12b_band_witness :
    FlatHeadFormHG_g12b_band 1 xiH1 (MRTDoorReceiptSetG_g12b 1 xiH1) :=
  flat_door_head_xceil_h_g12b_band 1 one_pos (log_one_nat_le (by norm_num)) xiH1 xiH1_count

/-- The affine family `bigXiAffD 1 0 1`, as a `XiFamily`. -/
noncomputable def xiAff101 : XiFamily := fun eps H _ => bigXiAffD 1 0 1 eps H

/-- **`FlatHeadFormHG_Z` holds** at `k = 1·1`, `ε = 1/500`, `c = 1`, `L = log k`, on
`bigXiAffD 1 0 1` (`flat_door_head_xceil_h_Z` with `zCount_affine`, as its consumer runs it). -/
theorem flatHeadFormHG_Z_witness :
    FlatHeadFormHG_Z (1 * 1) (1 / 500) 1 (Real.log ((1 * 1 : ℕ) : ℝ)) xiAff101 (fun _ => True) :=
  flat_door_head_xceil_h_Z (1 * 1) (by norm_num) (1 / 500) (by norm_num) le_rfl (by norm_num)
    (c := 1) le_rfl (by norm_num) (Real.log_nonneg (by norm_num)) le_rfl xiAff101
    (zCount_affine 1 0 1 one_pos one_pos (1 / 500) (by norm_num) le_rfl le_rfl (by norm_num))

end FlatHeadForms

/-! ## Batch 13: the outer-scale ceiling gates and riders (`XCeilGate`, `XCeilRider` and the `…At`)

A gate asks three things of `(H₊, ω)`: `4000000 ≤ H₊`, a floor on `log log H₊`, and
`log ω + ε²·H₊ ≤ (31/ε)·H₊`. At `H₊ = s15WitFloor` (`log log ≥ 50`), `ω = 1`, `ε = 1/2` all three
hold, and the `…At` gate takes the floor `50`. A rider asks that an arm `g` fit inside the budget on
every gate. The zero arm does (`log 0 = 0`), and the corpus uses it there itself
(`FlatDoorUniform`'s `hg0`). A rider is a `∀` over the gate, so each rider witness is USED at the
gate's point. -/

section XCeil

open Salt.Entropy.Chowla

/-- The gate's budget line at `ω = 1`, `ε = 1/2`, any `H`: `0 + H/4 ≤ 62·H`. -/
theorem xceil_budget_half (H : ℕ) :
    Real.log ((1 : ℕ) : ℝ) + ((1 / 2 : ℚ) : ℝ) ^ 2 * ((H : ℕ) : ℝ)
      ≤ 31 / ((1 / 2 : ℚ) : ℝ) * ((H : ℕ) : ℝ) := by
  have hH : (0 : ℝ) ≤ ((H : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  rw [Nat.cast_one, Real.log_one, hq]
  nlinarith [hH]

/-- **`XCeilGate` holds** at `H₊ = s15WitFloor`, `ω = 1`, `ε = 1/2`. -/
theorem xceilGate_witness : XCeilGate (1 / 2) s15WitFloor 1 := by
  unfold XCeilGate
  exact ⟨four_million_le_s15WitFloor, s15WitFloor_loglog_ge, xceil_budget_half _⟩

/-- **`XCeilGateAt` holds** at the floor `50`, the same point. -/
theorem xceilGateAt_witness : XCeilGateAt 50 (1 / 2) s15WitFloor 1 := by
  unfold XCeilGateAt
  exact ⟨four_million_le_s15WitFloor, s15WitFloor_loglog_ge, xceil_budget_half _⟩

/-- **`XCeilRider` holds** for the zero arm at `ε = 1/2`. -/
theorem xceilRider_witness : XCeilRider (1 / 2) (fun _ _ => 0) := by
  intro Hhi ω _
  simp only [Nat.cast_zero, Real.log_zero]
  exact mul_nonneg (div_nonneg (by norm_num) (by norm_num)) (Nat.cast_nonneg _)

/-- **`XCeilRiderAt` holds** for the zero arm at the floor `50`, `ε = 1/2`. -/
theorem xceilRiderAt_witness : XCeilRiderAt 50 (1 / 2) (fun _ _ => 0) := by
  intro Hhi ω _
  simp only [Nat.cast_zero, Real.log_zero]
  exact mul_nonneg (div_nonneg (by norm_num) (by norm_num)) (Nat.cast_nonneg _)

/-- `xceilRider_witness` USED at the gate's point. -/
theorem xceilRider_witness_at :
    Real.log ((0 : ℕ) : ℝ) ≤ 31 / ((1 / 2 : ℚ) : ℝ) * ((s15WitFloor : ℕ) : ℝ) :=
  xceilRider_witness s15WitFloor 1 xceilGate_witness

/-- `xceilRiderAt_witness` USED at the gate's point. -/
theorem xceilRiderAt_witness_at :
    Real.log ((0 : ℕ) : ℝ) ≤ 31 / ((1 / 2 : ℚ) : ℝ) * ((s15WitFloor : ℕ) : ℝ) :=
  xceilRiderAt_witness s15WitFloor 1 xceilGateAt_witness

end XCeil

/-! ## Batch 14: `ChowlaRegimeAff` and `CapFreeFloor`

`ChowlaRegimeAff` (a regime plus an offset `b ≤ H₋`) is a proof-carrying structure, and all of its
seventeen producers carry hypotheses. `ChowlaRegimeAff.ofRegime` at `selRegime` and `b = 0` is a
closed one. `CapFreeFloor` is `CapFreeFloor3` on the smaller box `|v| ≤ X`
(`capFreeFloor_of_capFreeFloor3`), so batch 7's point gives it. Like `CapFreeFloor3`, it is USED at
`v = 0`. -/

section AffFloor

open Salt.Entropy.Chowla

/-- **`ChowlaRegimeAff` is inhabited**: `selRegime` with the offset `b = 0`. -/
theorem chowlaRegimeAff_nonempty : Nonempty ChowlaRegimeAff :=
  ⟨ChowlaRegimeAff.ofRegime selRegime 0 (Nat.zero_le _)⟩

theorem capX_nonneg : 0 ≤ capX := by
  rw [capX]; positivity

/-- **`CapFreeFloor` holds** at batch 7's point (`capFreeFloor_of_capFreeFloor3`). -/
theorem capFreeFloor_witness : CapFreeFloor (Salt.MR.lamChi (1 : DirichletCharacter ℂ 1)) capX :=
  capFreeFloor_of_capFreeFloor3 capX_nonneg capFreeFloor3_witness

/-- `capFreeFloor_witness` USED at `v = 0`, inside the box `|v| ≤ capX`. -/
theorem capFreeFloor_witness_at :
    (1 / 32) * Real.log (Real.log capX) + 25
      < pretDistSq (Salt.MR.lamChi (1 : DirichletCharacter ℂ 1)) (costwist 0) capX :=
  capFreeFloor_witness 0 (by rw [abs_zero]; exact capX_nonneg)

end AffFloor

/-! ## Batch 15: the small-grade threshold `m4SmallGradeFits`

`s13_smallGradeFits` gives the threshold from one gate,
`(7/10)·j₀ + 3·G ≤ log H` with `G = log 9 + 84·log log H + 2·log(strataResidual H) − log ρ`,
at the corpus's own `Fan = 2·RSanDoorRho ρ` and `Ftr = 2·rStrWitness`. At `H = s15WitFloor`
(`log H ≥ 10^30`, `log log H ≤ 69.315`), `ρ = 1`, and the door `M = 2`'s row floor
`j₀ = doorRowFloor 2 = 2^38`, which is not the trivial grade, the left side is at most
`0.7·2^38 + 3·(8 + 108·69.315) < 2·10^11`. Here `strataResidual H = 1 + 12·log log H`
(`strataResidual_eq_of_pos`) and `log x ≤ x − 1` pays both logarithms. -/

section SmallGrade

theorem doorRowFloor_two : doorRowFloor 2 = 2 ^ 38 := by
  rw [doorRowFloor, adoor_two]; norm_num

/-- **`m4SmallGradeFits` holds** at `j₀ = doorRowFloor 2`, `ρ = 1`, `H = s15WitFloor`. -/
theorem m4SmallGradeFits_witness :
    m4SmallGradeFits (doorRowFloor 2) (fun H => 2 * RSanDoorRho 1 H) (fun H => 2 * rStrWitness H)
      s15WitFloor := by
  refine s13_smallGradeFits (R := selRegime) one_pos le_rfl (le_of_eq selRegime_spec.2.1) ?_
  have hL := s15WitFloor_log_ge
  have hlam := s15WitFloor_loglog_le
  have hlam0 := s15WitFloor_loglog_ge
  have hLpos : 0 < Real.log ((s15WitFloor : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < (10 : ℝ) ^ 30 := by norm_num
    linarith
  rw [strataResidual_eq_of_pos hLpos]
  have hpos : 0 < 1 + 12 * Real.log (Real.log ((s15WitFloor : ℕ) : ℝ)) := by linarith
  have h12 := Real.log_le_sub_one_of_pos hpos
  have h9 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
  have hj : ((doorRowFloor 2 : ℕ) : ℝ) = 2 ^ 38 := by
    rw [doorRowFloor_two]; norm_num
  rw [hj, Real.log_one]
  linarith [hL, hlam, h12, h9]

end SmallGrade

/-! ## Batch 16: three finite statements (`WellSpacedAt`, `DistinctModP`, `PowerSumEq`)

Each holds at a small explicit point that is not degenerate. `WellSpacedAt 1 {0, 1}` is batch 1's
`WellSpaced` at an explicit spacing, and it is USED at its two points. `DistinctModP` holds at
`m = (0, 1)` in `ZMod 9`, which are distinct mod `3`. `PowerSumEq 2 3` holds at the
Prouhet–Tarry–Escott pair `{1, 5, 6}`, `{2, 3, 7}`: sums `12 = 12`, squares `62 = 62`. -/

section FiniteStatements

/-- **`WellSpacedAt` holds** at spacing `1` on the set `{0, 1}`. -/
theorem wellSpacedAt_witness : Salt.SW.WellSpacedAt 1 ({0, 1} : Finset ℝ) := by
  intro t ht r hr hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht hr
  rcases ht with rfl | rfl <;> rcases hr with rfl | rfl <;> first | exact absurd rfl hne | norm_num

/-- `wellSpacedAt_witness` at the two distinct points `0, 1` of its set. -/
theorem wellSpacedAt_witness_at : (1 : ℝ) ≤ |(0 : ℝ) - 1| :=
  wellSpacedAt_witness 0 (by simp) 1 (by simp) zero_ne_one

/-- **`DistinctModP` holds** at `p = 3`, `k = 2`, `m = (0, 1)` in `ZMod 9`. -/
theorem distinctModP_witness :
    Salt.Vmvt.DistinctModP (p := 3) (k := 2) ![(0 : ZMod (3 ^ 2)), 1] := by
  decide

/-- **`PowerSumEq` holds** at the Prouhet–Tarry–Escott pair `{1, 5, 6}`, `{2, 3, 7}` of degree 2. -/
theorem powerSumEq_witness : Salt.Vmvt.PowerSumEq 2 3 ![1, 5, 6] ![2, 3, 7] := by
  decide

/-- `powerSumEq_witness` used at degree `j = 2`: `1² + 5² + 6² = 2² + 3² + 7²` (both `62`). -/
theorem powerSumEq_witness_deg_two :
    ∑ q, (![1, 5, 6] : Fin 3 → ℤ) q ^ 2 = ∑ q, (![2, 3, 7] : Fin 3 → ℤ) q ^ 2 :=
  powerSumEq_witness 2 (by simp)

end FiniteStatements

/-! ## Batch 17: the remaining short-sum row families, at the trivial grade `4`

Fourteen row bundles bound a normalised short-sum mean square of a door coefficient: the linear
`M4ChiFreeRowMeanSq_L` (`_gk`), the block rows `M4ChiRowMeanSq` (`_gk`, `_L`), the dyadic rows
`M4ChiDyadicRowMeanSq` (`_gk`, `_L`, `_L_gk`), and the row data `M4RowDatumAt` (`_gk`, `_L`,
`_L_gk`, `AZ`). Every coefficient is a `memSCoeff` of `liouChi χ`, so it is 1-bounded
(`norm_doorChiCoeff_le_one` and its `_gk`, `_L`, `_L_gk`, `AZ` copies). The grade `4` then holds at
every parameter, by batch 3's `meanSq_shortSum_le_four`. That grade is not a degenerate point, and
the saving the consumers need stays open. Each witness is USED (`…_at`): the regime families at the
regime's floor `H = Hlo`, the row data at `L = 0`, in both cases with the trivial character of
modulus `1`, `j = 0` and `s = 0`, and for the block rows depth `k = 1`, `i = 0`. Levers are at
`K = 0`. -/

section RowFamilies

open Salt.Entropy.Chowla

/-- `M4ChiFreeRowMeanSq_L` holds at every regime and `M`, at the trivial grade `4`. -/
theorem m4ChiFreeRowMeanSq_L_four (R : ChowlaRegime) (M : ℕ) :
    M4ChiFreeRowMeanSq_L R M (fun _ _ => 4) := by
  intro H _ _ L _ q _ _ χ j _ A _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_L χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4ChiFreeRowMeanSq_L_four` USED at the regime's floor. -/
theorem m4ChiFreeRowMeanSq_L_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_L (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiFreeRowMeanSq_L_four R M R.Hlo le_rfl R.hHlohi 0 (Nat.zero_le _) 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 1 0 (by simp) 1 one_pos 0 le_rfl

/-- `M4ChiFreeRowMeanSq_L_gk` holds at every lever, regime and `M`, at the trivial grade `4`. -/
theorem m4ChiFreeRowMeanSq_L_gk_four (K : ℕ) (R : ChowlaRegime) (M : ℕ) :
    M4ChiFreeRowMeanSq_L_gk K R M (fun _ _ => 4) := by
  intro H _ _ L _ q _ _ χ j _ A _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_L_gk K χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4ChiFreeRowMeanSq_L_gk_four` USED at the regime's floor. -/
theorem m4ChiFreeRowMeanSq_L_gk_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_L_gk 0 (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiFreeRowMeanSq_L_gk_four 0 R M R.Hlo le_rfl R.hHlohi 0 (Nat.zero_le _) 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 1 0 (by simp) 1 one_pos 0 le_rfl

/-- `M4ChiRowMeanSq` holds at every regime, `M` and depth `k`,
at the trivial grade `4`. -/
theorem m4ChiRowMeanSq_four (R : ChowlaRegime) (M k : ℕ) :
    M4ChiRowMeanSq R M k (fun _ => 4) := by
  intro H _ _ q _ _ i _ χ
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one χ M) _ (Nat.cast_nonneg _) H

/-- `m4ChiRowMeanSq_four` USED at the regime's floor, depth `k = 1`, block `i = 0`. -/
theorem m4ChiRowMeanSq_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / (doorLadder R.x R.Hlo (0 + 1) : ℝ)
        * (∫ y in (doorLadder R.x R.Hlo (0 + 1) : ℝ)..(2 * (doorLadder R.x R.Hlo (0 + 1) : ℝ)),
            ‖((1 / (R.Hlo : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * doorLadder R.x R.Hlo (0 + 1))
                      (doorLadder R.x R.Hlo (0 + 1) : ℝ)) y (R.Hlo : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiRowMeanSq_four R M 1 R.Hlo le_rfl R.hHlohi 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 0 one_pos 1

/-- `M4ChiRowMeanSq_gk` holds at every lever, regime, `M` and depth `k`,
at the trivial grade `4`. -/
theorem m4ChiRowMeanSq_gk_four (K : ℕ) (R : ChowlaRegime) (M k : ℕ) :
    M4ChiRowMeanSq_gk K R M k (fun _ => 4) := by
  intro H _ _ q _ _ i _ χ
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_gk K χ M) _ (Nat.cast_nonneg _) H

/-- `m4ChiRowMeanSq_gk_four` USED at the regime's floor, depth `k = 1`, block `i = 0`. -/
theorem m4ChiRowMeanSq_gk_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / (doorLadder R.x R.Hlo (0 + 1) : ℝ)
        * (∫ y in (doorLadder R.x R.Hlo (0 + 1) : ℝ)..(2 * (doorLadder R.x R.Hlo (0 + 1) : ℝ)),
            ‖((1 / (R.Hlo : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_gk 0 (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * doorLadder R.x R.Hlo (0 + 1))
                      (doorLadder R.x R.Hlo (0 + 1) : ℝ)) y (R.Hlo : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiRowMeanSq_gk_four 0 R M 1 R.Hlo le_rfl R.hHlohi 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 0 one_pos 1

/-- `M4ChiRowMeanSq_L` holds at every regime, `M` and depth `k`,
at the trivial grade `4`. -/
theorem m4ChiRowMeanSq_L_four (R : ChowlaRegime) (M k : ℕ) :
    M4ChiRowMeanSq_L R M k (fun _ => 4) := by
  intro H _ _ q _ _ i _ χ
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_L χ M) _ (Nat.cast_nonneg _) H

/-- `m4ChiRowMeanSq_L_four` USED at the regime's floor, depth `k = 1`, block `i = 0`. -/
theorem m4ChiRowMeanSq_L_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / (doorLadder R.x R.Hlo (0 + 1) : ℝ)
        * (∫ y in (doorLadder R.x R.Hlo (0 + 1) : ℝ)..(2 * (doorLadder R.x R.Hlo (0 + 1) : ℝ)),
            ‖((1 / (R.Hlo : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_L (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * doorLadder R.x R.Hlo (0 + 1))
                      (doorLadder R.x R.Hlo (0 + 1) : ℝ)) y (R.Hlo : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiRowMeanSq_L_four R M 1 R.Hlo le_rfl R.hHlohi 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 0 one_pos 1

/-- `M4ChiDyadicRowMeanSq` holds at every regime, `M` and depth `k`,
at the trivial grade `4`. -/
theorem m4ChiDyadicRowMeanSq_four (R : ChowlaRegime) (M k : ℕ) :
    M4ChiDyadicRowMeanSq R M k (fun _ _ => 4) := by
  intro H _ _ q _ _ i _ χ j _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4ChiDyadicRowMeanSq_four` USED at the regime's floor,
`k = 1`, `i = 0`, `j = 0`, `s = 0`. -/
theorem m4ChiDyadicRowMeanSq_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)
        * (∫ y in ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)..(2
              * ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (doorLadder R.x R.Hlo (0 + 1) + 0))
                      ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiDyadicRowMeanSq_four R M 1 R.Hlo le_rfl R.hHlohi 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 0 one_pos 1 0 (Nat.zero_le _) 0
    (Nat.zero_le _)

/-- `M4ChiDyadicRowMeanSq_gk` holds at every lever, regime, `M` and depth `k`,
at the trivial grade `4`. -/
theorem m4ChiDyadicRowMeanSq_gk_four (K : ℕ) (R : ChowlaRegime) (M k : ℕ) :
    M4ChiDyadicRowMeanSq_gk K R M k (fun _ _ => 4) := by
  intro H _ _ q _ _ i _ χ j _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_gk K χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4ChiDyadicRowMeanSq_gk_four` USED at the regime's floor,
`k = 1`, `i = 0`, `j = 0`, `s = 0`. -/
theorem m4ChiDyadicRowMeanSq_gk_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)
        * (∫ y in ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)..(2
              * ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_gk 0 (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (doorLadder R.x R.Hlo (0 + 1) + 0))
                      ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiDyadicRowMeanSq_gk_four 0 R M 1 R.Hlo le_rfl R.hHlohi 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 0 one_pos 1 0 (Nat.zero_le _) 0
    (Nat.zero_le _)

/-- `M4ChiDyadicRowMeanSq_L` holds at every regime, `M` and depth `k`,
at the trivial grade `4`. -/
theorem m4ChiDyadicRowMeanSq_L_four (R : ChowlaRegime) (M k : ℕ) :
    M4ChiDyadicRowMeanSq_L R M k (fun _ _ => 4) := by
  intro H _ _ q _ _ i _ χ j _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_L χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4ChiDyadicRowMeanSq_L_four` USED at the regime's floor,
`k = 1`, `i = 0`, `j = 0`, `s = 0`. -/
theorem m4ChiDyadicRowMeanSq_L_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)
        * (∫ y in ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)..(2
              * ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_L (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (doorLadder R.x R.Hlo (0 + 1) + 0))
                      ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiDyadicRowMeanSq_L_four R M 1 R.Hlo le_rfl R.hHlohi 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 0 one_pos 1 0 (Nat.zero_le _) 0
    (Nat.zero_le _)

/-- `M4ChiDyadicRowMeanSq_L_gk` holds at every lever, regime, `M` and depth `k`,
at the trivial grade `4`. -/
theorem m4ChiDyadicRowMeanSq_L_gk_four (K : ℕ) (R : ChowlaRegime) (M k : ℕ) :
    M4ChiDyadicRowMeanSq_L_gk K R M k (fun _ _ => 4) := by
  intro H _ _ q _ _ i _ χ j _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_L_gk K χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4ChiDyadicRowMeanSq_L_gk_four` USED at the regime's floor,
`k = 1`, `i = 0`, `j = 0`, `s = 0`. -/
theorem m4ChiDyadicRowMeanSq_L_gk_four_at (R : ChowlaRegime) (M : ℕ) :
    1 / ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)
        * (∫ y in ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)..(2
              * ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_L_gk 0 (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (doorLadder R.x R.Hlo (0 + 1) + 0))
                      ((doorLadder R.x R.Hlo (0 + 1) + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4ChiDyadicRowMeanSq_L_gk_four 0 R M 1 R.Hlo le_rfl R.hHlohi 1 one_pos
    (by exact_mod_cast one_le_arcDen_of_regime (R := R) le_rfl) 0 one_pos 1 0 (Nat.zero_le _) 0
    (Nat.zero_le _)

/-- `M4RowDatumAt` holds at every `M`, window and character,
at the trivial grade `4`. -/
theorem m4RowDatumAt_four (M H L : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (A : ℕ) :
    M4RowDatumAt M (fun _ _ => 4) H L χ A := by
  intro j _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4RowDatumAt_four` USED at `L = 0`, `A = 1`, `j = 0`, `s = 0`. -/
theorem m4RowDatumAt_four_at (M : ℕ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4RowDatumAt_four M 0 0 (1 : DirichletCharacter ℂ 1) 1 0 (by simp) 0 le_rfl

/-- `M4RowDatumAt_gk` holds at every lever, `M`, window and character,
at the trivial grade `4`. -/
theorem m4RowDatumAt_gk_four (K : ℕ) (M H L : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (A : ℕ) :
    M4RowDatumAt_gk K M (fun _ _ => 4) H L χ A := by
  intro j _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_gk K χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4RowDatumAt_gk_four` USED at `L = 0`, `A = 1`, `j = 0`, `s = 0`. -/
theorem m4RowDatumAt_gk_four_at (M : ℕ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_gk 0 (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4RowDatumAt_gk_four 0 M 0 0 (1 : DirichletCharacter ℂ 1) 1 0 (by simp) 0 le_rfl

/-- `M4RowDatumAt_L` holds at every `M`, window and character,
at the trivial grade `4`. -/
theorem m4RowDatumAt_L_four (M H L : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (A : ℕ) :
    M4RowDatumAt_L M (fun _ _ => 4) H L χ A := by
  intro j _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_L χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4RowDatumAt_L_four` USED at `L = 0`, `A = 1`, `j = 0`, `s = 0`. -/
theorem m4RowDatumAt_L_four_at (M : ℕ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_L (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4RowDatumAt_L_four M 0 0 (1 : DirichletCharacter ℂ 1) 1 0 (by simp) 0 le_rfl

/-- `M4RowDatumAt_L_gk` holds at every lever, `M`, window and character,
at the trivial grade `4`. -/
theorem m4RowDatumAt_L_gk_four (K : ℕ) (M H L : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (A : ℕ) :
    M4RowDatumAt_L_gk K M (fun _ _ => 4) H L χ A := by
  intro j _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeff_le_one_L_gk K χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4RowDatumAt_L_gk_four` USED at `L = 0`, `A = 1`, `j = 0`, `s = 0`. -/
theorem m4RowDatumAt_L_gk_four_at (M : ℕ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeff_L_gk 0 (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4RowDatumAt_L_gk_four 0 M 0 0 (1 : DirichletCharacter ℂ 1) 1 0 (by simp) 0 le_rfl

/-- `M4RowDatumAtAZ` holds at every door parameter pair, `M`, window and character,
at the trivial grade `4`. -/
theorem m4RowDatumAtAZ_four (Ad zd : ℕ) (M H L : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (A : ℕ) :
    M4RowDatumAtAZ Ad zd M (fun _ _ => 4) H L χ A := by
  intro j _ s _
  exact meanSq_shortSum_le_four (norm_doorChiCoeffAZ_le_one Ad zd χ M) _ (Nat.cast_nonneg _) (2 ^ j)

/-- `m4RowDatumAtAZ_four` USED at `L = 0`, `A = 1`, `j = 0`, `s = 0`. -/
theorem m4RowDatumAtAZ_four_at (Ad zd : ℕ) (M : ℕ) :
    1 / ((1 + 0 : ℕ) : ℝ)
        * (∫ y in ((1 + 0 : ℕ) : ℝ)..(2 * ((1 + 0 : ℕ) : ℝ)),
            ‖((1 / ((2 ^ 0 : ℕ) : ℝ) : ℝ) : ℂ)
                * shortSum (doorChiCoeffAZ Ad zd (1 : DirichletCharacter ℂ 1) M)
                    (seamS0 (2 * (1 + 0)) ((1 + 0 : ℕ) : ℝ)) y ((2 ^ 0 : ℕ) : ℝ)‖ ^ 2)
      ≤ 4 :=
  m4RowDatumAtAZ_four Ad zd M 0 0 (1 : DirichletCharacter ℂ 1) 1 0 (by simp) 0 le_rfl

end RowFamilies

/-! ## Batch 18: the ratified arithmetic frame `DoorArithFrame`

Every field is a numeral about `(M, H, j, X, C₁, M₀, K)`. At `H = s15WitFloor`
(`50 ≤ log log H ≤ 69.315`), `X = e^(e^700000)` (`log log X = 700000`), `M = 1`, `K = C₁ = 0`,
`M₀ = 60000`, `j = 2000` they hold with room. The arm is `7000·69.315 + 125000 ≤ 700000`, the
anchor `1240 ≤ 3.9·10⁹`, the window `e·16774 ≤ 60000`, and the floor `1824 ≤ 2000`. -/

section ArithFrame

/-- **`DoorArithFrame` holds** at `M = 1`, `H = s15WitFloor`, `j = 2000`, `X = e^(e^700000)`,
`C₁ = 0`, `M₀ = 60000`, `K = 0`. -/
theorem doorArithFrame_witness :
    DoorArithFrame 1 s15WitFloor 2000 (Real.exp (Real.exp 700000)) 0 60000 0 := by
  have hlam0 := s15WitFloor_loglog_ge
  have hlam := s15WitFloor_loglog_le
  have hL := s15WitFloor_log_ge
  have hXX : Real.log (Real.log (Real.exp (Real.exp 700000))) = 700000 := by
    rw [Real.log_exp, Real.log_exp]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine ⟨le_rfl, ?_, ?_, hlam0, le_rfl, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [Real.log_exp]; exact (Real.exp_pos _).le
  · have h0 : (0 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
    linarith
  · rw [hXX]; linarith
  · rw [Nat.log_one_right]; push_cast; linarith
  · rw [hXX, zero_add, Real.log_one]
    have hS0 :
        0 ≤ 700000 / 45 + 14 * Real.log (Real.log ((s15WitFloor : ℕ) : ℝ)) + 2 * 0 + 248 := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_right he.le hS0]
  · push_cast; linarith

end ArithFrame

/-! ## Batch 19: one cell of the `T`-leg kill, `CellGates`

Every field is a numeral about the two sequences at the cell `j` and `j − 1`. At `j = 2`,
`η = 1/10`, `Q ≡ 2^2200`, `P₁ = 2^2200`, `P₂ = 2^710000` they hold. Then
`log Q = log P₁ = 2200·log 2 ≈ 1525`, and `log log Q ≤ 8 ≤ (log P₁ − 1)/160`
(`2200·log 2 ≤ 2.718^8 ≤ e^8`). The second gate is
`8·2200·log 2 + 16·log 2 = 17616·log 2 ≤ 17750·log 2 = (η/4)·log P₂`. The powers are
`irreducible_def`s, so no `2^710000` is ever evaluated. -/

section CellGatesWitness

/-- `2^2200`, held irreducible. -/
irreducible_def cellWitA : ℕ := 2 ^ 2200

/-- `2^710000`, held irreducible. -/
irreducible_def cellWitB : ℕ := 2 ^ 710000

theorem log_cellWitA : Real.log ((cellWitA : ℕ) : ℝ) = 2200 * Real.log 2 := by
  rw [cellWitA_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num

theorem log_cellWitB : Real.log ((cellWitB : ℕ) : ℝ) = 710000 * Real.log 2 := by
  rw [cellWitB_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; norm_num

/-- The `P`-sequence of the witness cell: `P₁ = 2^2200`, every other term `2^710000`. -/
def cellWitP (n : ℕ) : ℕ := if n = 1 then cellWitA else cellWitB

/-- The `Q`-sequence of the witness cell: constant `2^2200`. -/
def cellWitQ (_ : ℕ) : ℕ := cellWitA

/-- **`CellGates` holds** at `j = 2`, `η = 1/10`, on `cellWitP`, `cellWitQ`. -/
theorem cellGates_witness : CellGates cellWitP cellWitQ (1 / 10) 2 := by
  have h2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hP1 : cellWitP (2 - 1) = cellWitA := by simp [cellWitP]
  have hP2 : cellWitP 2 = cellWitB := by simp [cellWitP]
  have hQ : ∀ n, cellWitQ n = cellWitA := fun _ => rfl
  have hll : Real.log (2200 * Real.log 2) ≤ 8 := by
    have hpos : 0 < 2200 * Real.log 2 := by linarith
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hE : Real.exp 8 = Real.exp 1 ^ (8 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    have hp : (2.718 : ℝ) ^ (8 : ℕ) ≤ Real.exp 1 ^ (8 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he.le 8
    have hn : (1530 : ℝ) ≤ (2.718 : ℝ) ^ (8 : ℕ) := by norm_num
    have h2hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h8 : 2200 * Real.log 2 ≤ Real.exp 8 := by rw [hE]; linarith
    calc Real.log (2200 * Real.log 2) ≤ Real.log (Real.exp 8) := Real.log_le_log hpos h8
      _ = 8 := Real.log_exp 8
  refine ⟨by norm_num, by norm_num, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP1, log_cellWitA]; linarith
  · rw [hP1, hQ]
  · rw [hQ, log_cellWitA]; linarith
  · rw [hQ, hP1, log_cellWitA, div_le_iff₀ (by linarith)]
    push_cast
    linarith
  · rw [hQ, hP2, log_cellWitA, log_cellWitB]
    push_cast
    linarith

end CellGatesWitness

/-! ## Batch 20: `windowDisjoint` (Chen) and `Spaced` (the large sieve)

`windowDisjoint x i j` holds at `x = 100`, `i = j = 1` by its second branch: the box's top
`2^(1+1+2) = 16` sits under `x/2 + 2 = 52`, a box below the window rather than the trivial
`x < 2^(i+j)` one. It is used at `boxCounts_zero_of_windowDisjoint`.

`Spaced (1/4) α` holds for the two points `α r = r/4` on `Fin 2`: their difference is `±1/4`,
inside `[-1/2, 1/2)`, so `round` is `0` and the circle distance is `1/4`. The consumer
`analytic_LS` also asks `0 < δ ≤ 1/2`, which `δ = 1/4` meets. -/

section WindowSpacedWitness

/-- **`windowDisjoint` holds** at `x = 100`, `i = j = 1`, by its second branch. -/
theorem windowDisjoint_witness : Salt.Chen.windowDisjoint 100 1 1 := by
  unfold Salt.Chen.windowDisjoint
  right
  norm_num

/-- The witness used through its consumer: both box counts vanish at `x = 100`, `i = j = 1`. -/
theorem windowDisjoint_witness_at (z y d : ℕ) :
    Salt.Chen.boxResCount 100 z y d 1 1 = 0 ∧ Salt.Chen.boxUnitCount 100 z y d 1 1 = 0 :=
  Salt.Chen.boxCounts_zero_of_windowDisjoint 100 z y d 1 1 windowDisjoint_witness

/-- The circle distance is the plain distance when the difference lies in `[-1/2, 1/2)`. -/
theorem dist₁_eq_abs_of_small {x y : ℝ} (h1 : -(1 / 2) ≤ x - y) (h2 : x - y < 1 / 2) :
    Salt.LS.dist₁ x y = |x - y| := by
  have hr : round (x - y) = 0 := by
    rw [round_eq, Int.floor_eq_zero_iff, Set.mem_Ico]
    constructor <;> linarith
  rw [Salt.LS.dist₁, hr, Int.cast_zero, sub_zero]

/-- **`Spaced` holds** for the two points `0` and `1/4` at `δ = 1/4`. -/
theorem spaced_witness : Salt.LS.Spaced (1 / 4 : ℝ) (fun r : Fin 2 => (r.val : ℝ) / 4) := by
  intro r s hrs
  have hne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
  have hr2 := r.isLt
  have hs2 := s.isLt
  have hdiff : (r.val : ℝ) / 4 - (s.val : ℝ) / 4 = ((r.val : ℝ) - (s.val : ℝ)) / 4 := by ring
  rcases (by omega : (r.val = 0 ∧ s.val = 1) ∨ (r.val = 1 ∧ s.val = 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hd : ((r.val : ℝ) - (s.val : ℝ)) / 4 = -(1 / 4) := by rw [h1, h2]; norm_num
    change (1 / 4 : ℝ) ≤ Salt.LS.dist₁ ((r.val : ℝ) / 4) ((s.val : ℝ) / 4)
    rw [dist₁_eq_abs_of_small (x := (r.val : ℝ) / 4) (y := (s.val : ℝ) / 4)
      (by rw [hdiff, hd]; norm_num) (by rw [hdiff, hd]; norm_num), hdiff, hd]
    exact le_trans (by norm_num) (neg_le_abs (-(1 / 4) : ℝ))
  · have hd : ((r.val : ℝ) - (s.val : ℝ)) / 4 = 1 / 4 := by rw [h1, h2]; norm_num
    change (1 / 4 : ℝ) ≤ Salt.LS.dist₁ ((r.val : ℝ) / 4) ((s.val : ℝ) / 4)
    rw [dist₁_eq_abs_of_small (x := (r.val : ℝ) / 4) (y := (s.val : ℝ) / 4)
      (by rw [hdiff, hd]; norm_num) (by rw [hdiff, hd]; norm_num), hdiff, hd]
    exact le_abs_self _

/-- The witness used through its consumer: the analytic large sieve at the two points, `δ = 1/4`. -/
theorem spaced_witness_at (N : ℕ) (a : ℕ → ℂ) :
    ∑ r : Fin 2, ‖Salt.LS.expSum N a ((r.val : ℝ) / 4)‖ ^ 2
      ≤ ((1 / 4 : ℝ)⁻¹ + 13 * (N : ℝ)) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 :=
  Salt.LS.analytic_LS a spaced_witness (by norm_num) (by norm_num)

end WindowSpacedWitness

/-! ## Batch 21: Chen's triple pattern `TripleP` and the two-factor class `IsE2`

`TripleP 3 105` holds by `105 = 3·5·7` with `3 ≤ 3 < 5 ≤ 7`. It is used where its consumer
`aCount_ge_one_of` needs all its hypotheses together: `x = 120`, `z = 3`, `P = 2`, `n = 103`.
Then `103` is prime and lies in the window `[60, 118]`, `2` is coprime to `105`, and the one
prime below `z = 3` divides `P = 2`, so the triple is counted and `aCount 120 3 3 103 ≥ 1`.

`IsE2 5 35` holds by `35 = 5·7` with both factors at least `5`; it is used at `IsE2.not_prime`. -/

section TripleE2Witness

/-- **`TripleP` holds** at `y = 3`, `m = 105 = 3·5·7`. -/
theorem tripleP_witness : Salt.Chen.TripleP 3 105 :=
  ⟨3, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, le_refl 3, by norm_num,
    by norm_num⟩

/-- The witness used through its consumer: the twin-window point `n = 103` (prime, `n + 2 = 105`)
at `x = 120`, `z = 3`, `P = 2` is a counted triple. -/
theorem tripleP_witness_at : (1 : ℝ) ≤ Salt.Chen.aCount 120 3 3 103 := by
  refine Salt.Chen.aCount_ge_one_of (P := 2) (by norm_num) ?_
    ⟨by norm_num, (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by norm_num)⟩ ?_
    tripleP_witness
  · change 103 ∈ Finset.Icc (120 / 2) (120 - 2)
    exact Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  · intro q hq hq3
    have h2 := hq.two_le
    have hq2 : q = 2 := by omega
    subst hq2
    exact dvd_refl 2

/-- **`IsE2` holds** at `z = 5`, `m = 35 = 5·7`. -/
theorem isE2_witness : Salt.Chen.IsE2 5 35 :=
  ⟨5, 7, by norm_num, by norm_num, by norm_num, le_refl 5, by norm_num⟩

/-- The witness used through its consumer: `35` is not prime. -/
theorem isE2_witness_at : ¬ Nat.Prime 35 :=
  Salt.Chen.IsE2.not_prime isE2_witness

end TripleE2Witness

/-! ## Batch 22: the admissible weight class `Admissible` (TwinBar, Q5a)

The corpus's own satisfiability certificate `admissible_witness` gives `∃ F, Admissible δ F ∧
0 < I₂e δ F` under `0 < δ`, with the tent `tentF (t₁, t₂) = max 0 (1 - t₁ - t₂)` as its weight.
Here the tent is named at `δ = 1/10` and used through `twin_bar_constrained`, whose one other
hypothesis is `0 < δ`; the tent's `I₂e` is positive there, so the bound is not `0 ≤ 0`. -/

section TwinBarAdmissibleWitness

/-- **`Admissible` holds** for the tent weight at `δ = 1/10`. -/
theorem twinBarAdmissible_witness : Salt.TwinBar.Admissible (1 / 10) Salt.TwinBar.tentF :=
  ⟨Salt.TwinBar.tentF_continuous.continuousOn, Salt.TwinBar.tent_marginalVanish⟩

/-- The witness used through its consumer: the constrained Cauchy–Schwarz bound for the tent. -/
theorem twinBarAdmissible_witness_at :
    Salt.TwinBar.J₁e (1 / 10) Salt.TwinBar.tentF + Salt.TwinBar.J₂e (1 / 10) Salt.TwinBar.tentF
      ≤ 2 * (1 + 1 / 10) * Real.log 2 * Salt.TwinBar.I₂e (1 / 10) Salt.TwinBar.tentF :=
  Salt.TwinBar.twin_bar_constrained (by norm_num) Salt.TwinBar.tentF twinBarAdmissible_witness

end TwinBarAdmissibleWitness

/-! ## Batch 23: `AffFullRangeAt`, `Feasible`, `Lemma4Datum`, each from the corpus's own producer

* `AffFullRangeAt` (TwinBar): the corpus ladder `ladder_affFullRange_g12b` at `P = 6` gives an
  infinite set `S` with the full-range bound at every `N ∈ S` and every admissible class; `5` is the
  one admissible class mod `6`. Taking `N ∈ S` above `6·10^6 + 5` gives the bound at `a = 6`,
  `b = 5`, `h = 2`, `ε = 1/3000`, `A = 1` and a range `M ≥ 10^6`, not a short one. It is used
  through `affFullRangeAt_normalise`, whose `A ≤ ε·log M + 1` holds at `A = 1`.
* `Feasible` (Chen's no-go): `corpus_feasible` at `x = 100`, `y = 4` (`100 < 5^3`), `z = 3`,
  `P = 2`, each row cap set to the row itself. That is the corpus's own row, the point the no-go is
  about; it is used through `impostor_feasible`.
* `Lemma4Datum` (MR's Lemma 4): the Liouville function, as a real sequence, is completely
  multiplicative and `±1`-valued off `0` (Mathlib's `liouville` is `0` at `0`). It is used through
  `Lemma4Datum.gJR_mul`. -/

section CorpusProducerWitness

/-- **`AffFullRangeAt` holds** at `(a, b, h) = (6, 5, 2)`, `ε = 1/3000`, `A = 1`, at a range
`M ≥ 10^6`, from the corpus ladder at `P = 6`. -/
theorem affFullRangeAt_witness :
    ∃ M : ℕ, 1000000 ≤ M ∧ Salt.TwinBar.AffFullRangeAt 6 5 2 (1 / (500 * 6)) 1 M := by
  obtain ⟨ε, A, hε, hA, S, hS, hall⟩ :=
    Salt.MR.ladder_affFullRange_g12b 6 (by norm_num) (by norm_num)
  obtain ⟨N, hNS, hN⟩ := hS.exists_gt (6 * 1000000 + 5)
  have h5 : 5 ∈ Salt.TwinBar.admClasses 6 := by
    unfold Salt.TwinBar.admClasses
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by decide⟩
  refine ⟨(N - 5) / 6, by omega, ?_⟩
  have h := hall N hNS 5 h5
  rw [hε, hA] at h
  exact_mod_cast h

/-- The witness used through its consumer: the normalised form `AffFullRangeAt … (2ε) 1 M`. -/
theorem affFullRangeAt_witness_at :
    ∃ M : ℕ, 1000000 ≤ M ∧ Salt.TwinBar.AffFullRangeAt 6 5 2 (2 * (1 / (500 * 6))) 1 M := by
  obtain ⟨M, hM, h⟩ := affFullRangeAt_witness
  refine ⟨M, hM, Salt.MR.affFullRangeAt_normalise 6 5 2 _ 1 M ?_ h⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have h0 : 0 ≤ (1 / (500 * 6) : ℝ) * Real.log (M : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg hM1)
  linarith

/-- The one prime below `3` divides `2`. -/
theorem primes_lt_three_dvd_two : ∀ q : ℕ, q.Prime → q < 3 → q ∣ 2 := by
  intro q hq hq3
  have h2 := hq.two_le
  have hq2 : q = 2 := by omega
  subst hq2
  exact dvd_refl 2

/-- **`Feasible` holds** at the corpus's own row: `x = 100`, `y = 4`, `z = 3`, `P = 2`, every row
cap equal to its row. -/
theorem feasible_witness :
    Salt.Chen.Feasible (Salt.Chen.A1primeSum 100 2) (Salt.Chen.A1primeSum 100 2)
      (Salt.Chen.omegaPrimeSum 100 2 4) (Salt.Chen.triplePrimeSum 100 2 4)
      (Salt.Chen.stripPrimeSum 100 2 4) (Salt.Chen.A1primeSum 100 2)
      (Salt.Chen.omegaPrimeSum 100 2 4) (Salt.Chen.triplePrimeSum 100 2 4)
      (Salt.Chen.stripPrimeSum 100 2 4) (Salt.Chen.p1PrimeSum 100 2)
      (Salt.Chen.e2PrimeSum 100 3 2) :=
  Salt.Chen.corpus_feasible (by norm_num) (by norm_num) primes_lt_three_dvd_two le_rfl le_rfl
    le_rfl le_rfl

/-- The witness used through its consumer: the impostor row (twin mass zeroed) is feasible too. -/
theorem feasible_witness_at :
    Salt.Chen.Feasible (Salt.Chen.A1primeSum 100 2) (Salt.Chen.A1primeSum 100 2)
      (Salt.Chen.omegaPrimeSum 100 2 4) (Salt.Chen.triplePrimeSum 100 2 4)
      (Salt.Chen.stripPrimeSum 100 2 4) (Salt.Chen.A1primeSum 100 2)
      (Salt.Chen.omegaPrimeSum 100 2 4) (Salt.Chen.triplePrimeSum 100 2 4)
      (Salt.Chen.stripPrimeSum 100 2 4) 0
      (Salt.Chen.p1PrimeSum 100 2 + Salt.Chen.e2PrimeSum 100 3 2) :=
  Salt.Chen.impostor_feasible feasible_witness

/-- **`Lemma4Datum` holds** for the Liouville function as a real sequence. -/
theorem lemma4Datum_witness : Lemma4Datum (fun n => (ArithmeticFunction.liouville n : ℝ)) where
  map_one := by
    show ((ArithmeticFunction.liouville 1 : ℤ) : ℝ) = 1
    rw [ArithmeticFunction.liouville_apply_one, Int.cast_one]
  map_mul := fun m n _ _ => by
    show ((ArithmeticFunction.liouville (m * n) : ℤ) : ℝ)
      = ((ArithmeticFunction.liouville m : ℤ) : ℝ) * ((ArithmeticFunction.liouville n : ℤ) : ℝ)
    rw [ArithmeticFunction.liouville_apply_mul, Int.cast_mul]
  abs_le_one := fun n => by
    show |((ArithmeticFunction.liouville n : ℤ) : ℝ)| ≤ 1
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h1 : |((ArithmeticFunction.liouville n : ℤ) : ℝ)| = 1 := by
        rw [ArithmeticFunction.liouville_apply hn, Int.cast_pow, Int.cast_neg, Int.cast_one,
          abs_pow, abs_neg, abs_one, one_pow]
      exact h1.le

/-- The witness used through its consumer: `g_𝒥·λ` is a Lemma-4 datum for every `𝒥`. -/
theorem lemma4Datum_witness_at (𝒥 : Finset ℕ) (Pseq Qseq : ℕ → ℕ) :
    Lemma4Datum (fun n => gJR 𝒥 Pseq Qseq n * (ArithmeticFunction.liouville n : ℝ)) :=
  lemma4Datum_witness.gJR_mul 𝒥 Pseq Qseq

end CorpusProducerWitness

/-! ## Batch 24: `MemS`, `isViolPrefix`, `HasExcSq`, `CorrWindow`

* `MemS` (MR §9): at `J = 1` with the block `[2, 3]` and `n = 3`, the one block holds the prime
  `3`, so `ω(3; 2, 3) = 1`. It is used through `memSPunct_of_memS`.
* `isViolPrefix` (Chen, BJS (28)): at `c = 2`, `side = 1`, `D = 8`, the one position is checked
  and `c · 2² = 8 ≥ D`: the smallest violating prefix.
* `HasExcSq` (HB): `101²` has the square prime `101 ≥ z = 100`, for every character.
* `CorrWindow` (TwinBar): at `q = 3`, `β = 999/1000` and `x = e^{16(log 3 + 2)²}`, from
  `log 3 ≤ 2` and `log(3/2) ≥ 1/3`. It is used through `residue_lower`, whose `9/10 ≤ β < 1` holds
  at the same `β`. -/

section MemSCorrWindowWitness

/-- **`MemS` holds** at `J = 1`, block `[2, 3]`, `n = 3`. -/
theorem memS_witness : MemS (fun _ => 2) (fun _ => 3) 1 3 := by
  intro j _
  have hpf : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors Nat.prime_three
  change 1 ≤ (BlockPrimeDivs 2 3 3).card
  exact Finset.card_pos.mpr ⟨3, by simp [BlockPrimeDivs, hpf]⟩

/-- The witness used through its consumer: the punctured membership at every `j`. -/
theorem memS_witness_at (j : ℕ) : MemSPunct (fun _ => 2) (fun _ => 3) 1 j 3 :=
  memSPunct_of_memS memS_witness

/-- `memS_witness_at` used at `j = 0` and block `i = 1`: the block `[2, 3]` holds a prime divisor
of `3`. -/
theorem memS_witness_at_use : 1 ≤ blockOmega 2 3 3 :=
  memS_witness_at 0 1 (by simp) (by decide)

/-- The descending prime-factor list of `2`. -/
theorem rlist_two : Salt.Chen.rlist 2 = [2] := by
  rw [Salt.Chen.rlist, Nat.Prime.primeFactors Nat.prime_two, Finset.sort_singleton]

/-- **`isViolPrefix` holds** at `side = 1`, `D = 8`, `c = 2`. -/
theorem isViolPrefix_witness : Salt.Chen.isViolPrefix 1 8 2 := by
  unfold Salt.Chen.isViolPrefix Salt.Chen.rprefix Salt.Chen.relem
  rw [rlist_two]
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro m hm1 hm2 _
  simp only [List.length_singleton] at hm2
  omega

/-- **`HasExcSq` holds** at `z = 100`, `m = 101²`, for every character. -/
theorem hasExcSq_witness {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Salt.HB.HasExcSq χ 100 (101 ^ 2) :=
  ⟨101, by norm_num, dvd_refl _, fun h => absurd h.1 (by norm_num)⟩

/-- **`CorrWindow` holds** at `q = 3`, `β = 999/1000`, `x = e^{16(log 3 + 2)²}`. -/
theorem corrWindow_witness :
    Salt.TwinBar.CorrWindow 3 (999 / 1000) (Real.exp (16 * (Real.log 3 + 2) ^ 2)) := by
  have hl3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hl3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl15 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at h ⊢
    linarith
  have hsq : (Real.log 3 + 2) ^ 2 ≤ 16 := by nlinarith
  refine ⟨by norm_num, ?_⟩
  rw [Real.log_exp]
  linarith

/-- The witness used through its consumer: the residue's lower bound at the window. -/
theorem corrWindow_witness_at : ∃ x β₁ : ℝ, 9 / 10 ≤ β₁ ∧ β₁ < 1 ∧
    x ^ 2 / 3 ≤ ‖(x : ℂ) ^ ((β₁ : ℂ) + 1) / ((β₁ : ℂ) * ((β₁ : ℂ) + 1))‖ :=
  ⟨_, 999 / 1000, by norm_num, by norm_num,
    Salt.TwinBar.residue_lower (by norm_num) (by norm_num) corrWindow_witness⟩

end MemSCorrWindowWitness

/-! ## Batch 25: the MaynardK window frontier `WinFrontierMW105`

`winFrontierMW105_all` gives a threshold `D₀` past which the frontier holds at every `D`, from the
standard tuple's bound `hSeq 105 i ≤ 743` (`hSeq_105_le_743`). The witness takes `D` at least
`12·105²`, the floor its consumer `gaps_le_of_frontier105` also asks. The use runs that consumer
with the corpus's `windowPNT_holds`, the level `hasLevel_witness` above, and the tuple's diameter
`636` (`hSeq_diam_le_636`); it re-derives the corpus's `gaps_le_636` by this route. -/

section WinFrontierWitness

/-- **`WinFrontierMW105` holds** at some `D ≥ 12·105²`, for the standard tuple. -/
theorem winFrontierMW105_witness :
    ∃ D : ℕ, 12 * 105 ^ 2 ≤ D ∧ Salt.MaynardK.WinFrontierMW105 D := by
  obtain ⟨D₀, _, hall⟩ := Salt.MaynardK.winFrontierMW105_all Salt.MaynardK.hSeq_105_le_743
  exact ⟨max D₀ (12 * 105 ^ 2), le_max_right _ _, hall _ (le_max_left _ _)⟩

/-- The witness used through its consumer: prime pairs at distance at most `636` past every `N`. -/
theorem winFrontierMW105_witness_at : ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧ p.Prime ∧
    q.Prime ∧ (q : ℤ) - (p : ℤ) ∈ Set.Icc (-636 : ℤ) 636 := by
  obtain ⟨D, hD, hF⟩ := winFrontierMW105_witness
  exact Salt.MaynardK.gaps_le_of_frontier105 D (le_trans (by norm_num) hD) hD
    Salt.MaynardK.hSeq_105_le_743 636 Salt.MaynardK.hSeq_diam_le_636
    Salt.Maynard.windowPNT_holds hasLevel_witness hF

end WinFrontierWitness

/-! ## Batch 26: the inner `S₁` bound `S1InnerBoundM`

The corpus's `s1_inner_bounded` gives the bound for every weight `y` that is `1`-bounded and
vanishes off the sieve index. The witness takes `y` the index's own indicator, at every `k`, `R`,
`W'`. It is used through `collision_lower_orderW_ofM` at `k = 2`, `D = 48 = 12·2²` and
`W' = primorial 48`, where the corpus's `primorial_hDlt` supplies the prime condition. -/

section S1InnerWitness

/-- **`S1InnerBoundM` holds** for the sieve index's indicator, at every `k`, `R`, `W'`. -/
theorem s1InnerBoundM_witness (k R W' : ℕ) :
    Salt.Twelve.S1InnerBoundM k R W'
      (fun r => if r ∈ Salt.Maynard.kSieveIndex k R W' then 1 else 0)
      (∑ r ∈ Salt.Maynard.kSieveIndex k R W', 1 / ∏ i, (Nat.totient (r i) : ℝ)) :=
  Salt.Twelve.s1_inner_bounded k R W' _ (fun r => by split_ifs <;> simp) (fun _ hr => if_neg hr)

/-- The witness used through its consumer: the collision form's bound at `k = 2`, `D = 48`. -/
theorem s1InnerBoundM_witness_at (R : ℕ) :
    |Salt.Maynard.s1CollisionForm 2 R (primorial 48)
        (fun r => if r ∈ Salt.Maynard.kSieveIndex 2 R (primorial 48) then 1 else 0)|
      ≤ 12 * ((2 : ℕ) : ℝ) ^ 2 / ((48 : ℕ) : ℝ) *
        ∑ r ∈ Salt.Maynard.kSieveIndex 2 R (primorial 48), 1 / ∏ i, (Nat.totient (r i) : ℝ) := by
  refine Salt.Twelve.collision_lower_orderW_ofM 2 R (primorial 48) 48 _ _ ?_ ?_
    (s1InnerBoundM_witness 2 R (primorial 48)) (Salt.Twelve.primorial_hDlt 48) (by norm_num)
    (by norm_num)
  · exact Finset.sum_nonneg fun r _ =>
      div_nonneg zero_le_one (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
  · intro r hr
    exact if_neg hr

end S1InnerWitness

/-! ## Batch 27: `PiAsymp`, the prime number theorem, from the corpus's own `ψ` bound

`PiAsymp` is a hypothesis of `windowPNT_of_piAsymp` and `gaps_le_twelve_of_piAsymp`. Its witness
assembles parts that already exist. The corpus's `psiTot_pnt` (unconditional, from the
Siegel–Walfisz gate) gives `ψ(x) − x = o(x)`. Mathlib's `isBigO_psi_sub_theta_sqrt` moves that to
`θ`. Mathlib's `primeCounting_sub_theta_div_log_isBigO` gives `π(x) − θ(x)/log x = O(x / log² x)`,
which is `o(x / log x)`. The use is `windowPNT_of_piAsymp`, whose only hypothesis is this one. -/

section PiAsympWitness

open Asymptotics Filter

/-- Mathlib's `ψ` at a real `x` is the corpus's `psiTot` at `⌊x⌋₊`. -/
theorem chebyshevPsi_eq_psiTot (x : ℝ) : Chebyshev.psi x = Salt.LS.psiTot ⌊x⌋₊ := by
  have h : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [Chebyshev.psi, Salt.LS.psiTot, h]

/-- `ψ(x) − x = o(x)`, from the corpus's `psiTot_pnt`. -/
theorem chebyshevPsi_sub_isLittleO :
    (fun x : ℝ => Chebyshev.psi x - x) =o[atTop] (fun x : ℝ => x) := by
  obtain ⟨K, hK0, hK⟩ := Salt.Chen.psiTot_pnt
  rw [isLittleO_iff]
  intro ε hε
  have hεne : ε ≠ 0 := hε.ne'
  have hεL : ε / 2 * (2 * (K + 1) / ε) = K + 1 := by field
  have hε2 : ε / 2 * (2 / ε) = 1 := by field
  filter_upwards [eventually_ge_atTop (Real.exp (2 * (K + 1) / ε) + 1),
    eventually_ge_atTop (2 / ε), eventually_ge_atTop (4 : ℝ)] with x hxL hx2 hx4
  have hx0 : 0 ≤ x := by linarith
  have hn3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hnle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hngt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
  have hx1pos : 0 < x - 1 := by linarith
  have hlogx1 : 2 * (K + 1) / ε ≤ Real.log (x - 1) := by
    rw [Real.le_log_iff_exp_le hx1pos]
    linarith
  have hKpos : 0 < 2 * (K + 1) / ε := div_pos (by linarith) hε
  have hlogpos : 0 < Real.log (x - 1) := lt_of_lt_of_le hKpos hlogx1
  have hlogn : Real.log (x - 1) ≤ Real.log ⌊x⌋₊ := Real.log_le_log hx1pos hngt.le
  have hlnpos : 0 < Real.log ⌊x⌋₊ := lt_of_lt_of_le hlogpos hlogn
  have hpsi := hK ⌊x⌋₊ hn3
  have hb1 : K * ⌊x⌋₊ / Real.log ⌊x⌋₊ ≤ K * x / Real.log (x - 1) := by
    rw [div_le_div_iff₀ hlnpos hlogpos]
    have h1 : K * ⌊x⌋₊ * Real.log (x - 1) ≤ K * x * Real.log (x - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnle hK0) hlogpos.le
    have h2 : K * x * Real.log (x - 1) ≤ K * x * Real.log ⌊x⌋₊ :=
      mul_le_mul_of_nonneg_left hlogn (mul_nonneg hK0 hx0)
    exact le_trans h1 h2
  have hb2 : K * x / Real.log (x - 1) ≤ ε / 2 * x := by
    rw [div_le_iff₀ hlogpos]
    have h3 : K + 1 ≤ ε / 2 * Real.log (x - 1) := by
      calc K + 1 = ε / 2 * (2 * (K + 1) / ε) := hεL.symm
        _ ≤ ε / 2 * Real.log (x - 1) := mul_le_mul_of_nonneg_left hlogx1 (by linarith)
    linarith [mul_le_mul_of_nonneg_right h3 hx0]
  have hb3 : 1 ≤ ε / 2 * x := by
    calc (1 : ℝ) = ε / 2 * (2 / ε) := hε2.symm
      _ ≤ ε / 2 * x := mul_le_mul_of_nonneg_left hx2 (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0, chebyshevPsi_eq_psiTot]
  obtain ⟨h1, h2⟩ := abs_le.mp hpsi
  rw [abs_le]
  constructor <;> linarith

/-- `θ(x) − x = o(x)`: the previous step and Mathlib's `ψ − θ = O(√x)`. -/
theorem chebyshevTheta_sub_isLittleO :
    (fun x : ℝ => Chebyshev.theta x - x) =o[atTop] (fun x : ℝ => x) := by
  have hsqrt : Real.sqrt =o[atTop] (fun x : ℝ => x) := by
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (1 / ε ^ 2), eventually_gt_atTop (0 : ℝ)] with x hx hx0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x), abs_of_pos hx0]
    have hs : 1 / ε ≤ Real.sqrt x := by
      rw [show 1 / ε = Real.sqrt ((1 / ε) ^ 2) by rw [Real.sqrt_sq (one_div_pos.mpr hε).le]]
      exact Real.sqrt_le_sqrt (by rwa [div_pow, one_pow])
    have h1 : 1 ≤ ε * Real.sqrt x := by
      rw [div_le_iff₀ hε] at hs
      linarith
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    calc Real.sqrt x = Real.sqrt x * 1 := (mul_one _).symm
      _ ≤ Real.sqrt x * (ε * Real.sqrt x) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)
      _ = ε * (Real.sqrt x * Real.sqrt x) := by ring
      _ = ε * x := by rw [hsq]
  have h1 : (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) =o[atTop] (fun x : ℝ => x) :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt
  exact (chebyshevPsi_sub_isLittleO.sub h1).congr (fun x => by ring) (fun _ => rfl)

/-- **`PiAsymp` holds**: `π(⌊x⌋₊) ~ x / log x`. -/
theorem piAsymp_witness : Salt.Twelve.PiAsymp := by
  have hsq : (fun x : ℝ => x / Real.log x ^ 2) =o[atTop] (fun x : ℝ => x / Real.log x) := by
    refine isLittleO_iff_tendsto' (by simp) |>.mpr ?_
    refine Tendsto.congr' (f₁ := fun x ↦ (Real.log x)⁻¹) ?_
      Real.tendsto_log_atTop.inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop 0] with x _
    field
  have hA : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
      =o[atTop] (fun x : ℝ => x / Real.log x) :=
    Chebyshev.primeCounting_sub_theta_div_log_isBigO.trans_isLittleO hsq
  have hB : (fun x : ℝ => (Chebyshev.theta x - x) / Real.log x)
      =o[atTop] (fun x : ℝ => x / Real.log x) :=
    (chebyshevTheta_sub_isLittleO.mul_isBigO
      (isBigO_refl (fun x : ℝ => (Real.log x)⁻¹) atTop)).congr
      (fun x => (div_eq_mul_inv _ _).symm) (fun x => (div_eq_mul_inv _ _).symm)
  unfold Salt.Twelve.PiAsymp Asymptotics.IsEquivalent
  exact (hA.add hB).congr (fun x => by simp only [Pi.sub_apply]; ring) (fun _ => rfl)

/-- The witness used through its consumer: the long-window prime count `WindowPNT`. -/
theorem piAsymp_witness_at : WindowPNT :=
  Salt.Twelve.windowPNT_of_piAsymp piAsymp_witness

end PiAsympWitness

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
#audit_axioms Salt.MR.meanSq_shortSum_le_four Salt.MR.norm_doorCoeffPhase_le_one
#audit_axioms Salt.MR.m4ChiFreeRowMeanSq_four Salt.MR.m4ChiFreeRowMeanSq_gk_four
#audit_axioms Salt.MR.m4ChiFreeRowMeanSqN_four Salt.MR.m4ChiFreeRowMeanSqN_gk_four
#audit_axioms Salt.MR.m4RowMeanSq_four Salt.MR.m4RowMeanSq_gk_four
#audit_axioms Salt.MR.m4ChiFreeRowMeanSq_four_at Salt.MR.m4ChiFreeRowMeanSq_gk_four_at
#audit_axioms Salt.MR.m4ChiFreeRowMeanSqN_four_at Salt.MR.m4ChiFreeRowMeanSqN_gk_four_at
#audit_axioms Salt.MR.m4RowMeanSq_four_at Salt.MR.m4RowMeanSq_gk_four_at
#audit_axioms Salt.MR.smallQTypeII_vanishing Salt.MR.swAt_typeIIData_vanishing
#audit_axioms Salt.MR.le_socketRegime_Hhi Salt.MR.socketBase_witness Salt.MR.socketBaseL_witness
#audit_axioms Salt.MR.socketBaseLH_witness Salt.MR.socketBase_witness_of_L
#audit_axioms Salt.MR.chowlaRegimeFlat_nonempty Salt.MR.truncSieve_nonempty
#audit_axioms Salt.MR.hbSieveData_nonempty
#audit_axioms Salt.MR.frameRegime_spec Salt.MR.frameRegime_Hlo Salt.MR.loglog_frameFloor
#audit_axioms Salt.MR.frame_L_bounds Salt.MR.frame_loglog_Hhi_le Salt.MR.frame_hHreg
#audit_axioms Salt.MR.frame_hg Salt.MR.frame_hanchor_L Salt.MR.frame_hanchor Salt.MR.frame_socketL
#audit_axioms Salt.MR.doorArithFrameRho_L_witness Salt.MR.doorArithFrameRho_witness
#audit_axioms Salt.MR.doorBaseFrame_witness
#audit_axioms Salt.MR.norm_ramR_le_trivial Salt.MR.cofactorSocket_trivial
#audit_axioms Salt.MR.cofactorSocket_trivial_at
#audit_axioms Salt.MR.logRatio_two_four Salt.MR.chenWitTau_rec
#audit_axioms Salt.MR.stepHypWPC_witness Salt.MR.stepHypWP_witness
#audit_axioms Salt.MR.stepHypWPC_witness_at Salt.MR.stepHypWP_witness_at
#audit_axioms Salt.MR.doorGateRegime_exists Salt.MR.m4DoorGates_witness
#audit_axioms Salt.MR.doorGateRegime_gk_exists Salt.MR.m4DoorGates_gk_witness
#audit_axioms Salt.MR.capX_loglog Salt.MR.capX_ge Salt.MR.capX_scale
#audit_axioms Salt.MR.capFreeFloor3_witness Salt.MR.capFreeFloor3_witness_at
#audit_axioms Salt.MR.adoor_two Salt.MR.adoorL_two Salt.MR.loglog_calQK_two_le
#audit_axioms Salt.MR.budget_rhs_two
#audit_axioms Salt.MR.frame_loglogFloor50 Salt.MR.frame_htow Salt.MR.frame_log_x Salt.MR.frame_hend
#audit_axioms Salt.MR.frame_socket Salt.MR.frame_hbud Salt.MR.gRowsZeroGate'''_witness
#audit_axioms Salt.MR.frame_hlvl_L Salt.MR.frame_hp2_L Salt.MR.gRowsZeroGate'''_L_witness
#audit_axioms Salt.MR.calQK_one_gk_eq_two Salt.MR.gRowsZeroGate'''_gk_witness
#audit_axioms Salt.MR.gRowsZeroGate'''_L_gk_witness
#audit_axioms Salt.MR.constPool_one_nonneg Salt.MR.gRowsZeroGate''_witness
#audit_axioms Salt.MR.gRowsZeroGate''_gk_witness Salt.MR.gRowsZeroGate''_L_witness
#audit_axioms Salt.MR.gRowsZeroGate''_L_gk_witness
#audit_axioms Salt.MR.frameRegime_exists Salt.MR.four_million_le_frameFloor Salt.MR.frame_loglog_Hlo
#audit_axioms Salt.MR.frame_rowL_le Salt.MR.frame_row_le Salt.MR.frameFloor_le_Hhi
#audit_axioms Salt.MR.four_million_le_s15WitFloor Salt.MR.four_million_le_s15WitFloor2
#audit_axioms Salt.MR.hloCap_half_eq Salt.MR.selRegime_exists Salt.MR.selRegime_spec
#audit_axioms Salt.MR.selRegime_log_Hlo Salt.MR.selRegime_loglog_Hhi
#audit_axioms Salt.MR.loglog_Hhi_nonneg_of_log_Hlo Salt.MR.selRegime_loglog_Hhi_nonneg
#audit_axioms Salt.MR.selRegime_eps Salt.MR.s15Sel'_witness_reg Salt.MR.s15Sel'_gk_witness_reg
#audit_axioms Salt.MR.selRegime_loglogFloor50 Salt.MR.mSelect'_witness Salt.MR.mSelect'_gk_witness
#audit_axioms Salt.MR.selRegime2_exists Salt.MR.selRegime2_spec Salt.MR.selRegime2_log_Hlo
#audit_axioms Salt.MR.selRegime2_loglog_Hhi Salt.MR.selRegime2_loglog_Hhi_nonneg
#audit_axioms Salt.MR.selRegime2_eps Salt.MR.selRegime2_loglogFloor50 Salt.MR.bfloor_one_le_pow355
#audit_axioms Salt.MR.one_le_exp_exp_275 Salt.MR.s15Sel''_witness_reg2
#audit_axioms Salt.MR.s15Sel''_gk_witness_reg2 Salt.MR.exp_flat26_le Salt.MR.flatDoorM_26_ge
#audit_axioms Salt.MR.selRegime2_flat_hlo Salt.MR.selRegime2_flat_hhi Salt.MR.selRegime2_flat_eps
#audit_axioms Salt.MR.one_le_exp_flat26 Salt.MR.flat26_bfloor Salt.MR.s15Sel''_L_witness_reg2
#audit_axioms Salt.MR.s15Sel''_L_gk_witness_reg2 Salt.MR.mSelect'_L_witness
#audit_axioms Salt.MR.mSelect'_L_gk_witness
#audit_axioms Salt.MR.selRegime2_loglog_Hlo Salt.MR.s15Sel''_L_T_witness_reg2
#audit_axioms Salt.MR.s15Sel''_L_gk_T_witness_reg2
#audit_axioms Salt.MR.m4DoorGates_L_of_arm Salt.MR.m4DoorGates_L_gk_of_arm
#audit_axioms Salt.MR.doorGateRegimeL_exists Salt.MR.m4DoorGates_L_witness
#audit_axioms Salt.MR.doorGateRegimeL_gk_exists Salt.MR.m4DoorGates_L_gk_witness
#audit_axioms Salt.MR.flatHeadFormEps_witness Salt.MR.flatHeadFormEpsW_witness
#audit_axioms Salt.MR.flatHeadFormEpsW_band_witness Salt.MR.flatHeadFormU_witness
#audit_axioms Salt.MR.log_one_nat_le Salt.MR.xiH1_count Salt.MR.flatHeadFormH_witness
#audit_axioms Salt.MR.flatHeadFormHG_witness Salt.MR.flatHeadFormHG_g12b_witness
#audit_axioms Salt.MR.flatHeadFormHG_g12b_band_witness Salt.MR.flatHeadFormHG_Z_witness
#audit_axioms Salt.MR.xceil_budget_half Salt.MR.xceilGate_witness Salt.MR.xceilGateAt_witness
#audit_axioms Salt.MR.xceilRider_witness Salt.MR.xceilRiderAt_witness
#audit_axioms Salt.MR.xceilRider_witness_at Salt.MR.xceilRiderAt_witness_at
#audit_axioms Salt.MR.chowlaRegimeAff_nonempty Salt.MR.capX_nonneg Salt.MR.capFreeFloor_witness
#audit_axioms Salt.MR.capFreeFloor_witness_at
#audit_axioms Salt.MR.doorRowFloor_two Salt.MR.m4SmallGradeFits_witness
#audit_axioms Salt.MR.wellSpacedAt_witness Salt.MR.wellSpacedAt_witness_at
#audit_axioms Salt.MR.distinctModP_witness Salt.MR.powerSumEq_witness
#audit_axioms Salt.MR.powerSumEq_witness_deg_two
#audit_axioms Salt.MR.m4ChiFreeRowMeanSq_L_four Salt.MR.m4ChiFreeRowMeanSq_L_four_at
#audit_axioms Salt.MR.m4ChiFreeRowMeanSq_L_gk_four Salt.MR.m4ChiFreeRowMeanSq_L_gk_four_at
#audit_axioms Salt.MR.m4ChiRowMeanSq_four Salt.MR.m4ChiRowMeanSq_four_at
#audit_axioms Salt.MR.m4ChiRowMeanSq_gk_four Salt.MR.m4ChiRowMeanSq_gk_four_at
#audit_axioms Salt.MR.m4ChiRowMeanSq_L_four Salt.MR.m4ChiRowMeanSq_L_four_at
#audit_axioms Salt.MR.m4ChiDyadicRowMeanSq_four Salt.MR.m4ChiDyadicRowMeanSq_four_at
#audit_axioms Salt.MR.m4ChiDyadicRowMeanSq_gk_four Salt.MR.m4ChiDyadicRowMeanSq_gk_four_at
#audit_axioms Salt.MR.m4ChiDyadicRowMeanSq_L_four Salt.MR.m4ChiDyadicRowMeanSq_L_four_at
#audit_axioms Salt.MR.m4ChiDyadicRowMeanSq_L_gk_four Salt.MR.m4ChiDyadicRowMeanSq_L_gk_four_at
#audit_axioms Salt.MR.m4RowDatumAt_four Salt.MR.m4RowDatumAt_four_at Salt.MR.m4RowDatumAt_gk_four
#audit_axioms Salt.MR.m4RowDatumAt_gk_four_at Salt.MR.m4RowDatumAt_L_four
#audit_axioms Salt.MR.m4RowDatumAt_L_four_at Salt.MR.m4RowDatumAt_L_gk_four
#audit_axioms Salt.MR.m4RowDatumAt_L_gk_four_at Salt.MR.m4RowDatumAtAZ_four
#audit_axioms Salt.MR.m4RowDatumAtAZ_four_at
#audit_axioms Salt.MR.doorArithFrame_witness
#audit_axioms Salt.MR.log_cellWitA Salt.MR.log_cellWitB Salt.MR.cellGates_witness
#audit_axioms Salt.MR.windowDisjoint_witness Salt.MR.windowDisjoint_witness_at
#audit_axioms Salt.MR.dist₁_eq_abs_of_small Salt.MR.spaced_witness Salt.MR.spaced_witness_at
#audit_axioms Salt.MR.tripleP_witness Salt.MR.tripleP_witness_at Salt.MR.isE2_witness
#audit_axioms Salt.MR.isE2_witness_at
#audit_axioms Salt.MR.twinBarAdmissible_witness Salt.MR.twinBarAdmissible_witness_at
#audit_axioms Salt.MR.affFullRangeAt_witness Salt.MR.affFullRangeAt_witness_at
#audit_axioms Salt.MR.primes_lt_three_dvd_two Salt.MR.feasible_witness Salt.MR.feasible_witness_at
#audit_axioms Salt.MR.lemma4Datum_witness Salt.MR.lemma4Datum_witness_at
#audit_axioms Salt.MR.memS_witness Salt.MR.memS_witness_at Salt.MR.rlist_two
#audit_axioms Salt.MR.memS_witness_at_use
#audit_axioms Salt.MR.isViolPrefix_witness Salt.MR.hasExcSq_witness
#audit_axioms Salt.MR.corrWindow_witness Salt.MR.corrWindow_witness_at
#audit_axioms Salt.MR.winFrontierMW105_witness Salt.MR.winFrontierMW105_witness_at
#audit_axioms Salt.MR.s1InnerBoundM_witness Salt.MR.s1InnerBoundM_witness_at
#audit_axioms Salt.MR.chebyshevPsi_eq_psiTot Salt.MR.chebyshevPsi_sub_isLittleO
#audit_axioms Salt.MR.chebyshevTheta_sub_isLittleO Salt.MR.piAsymp_witness
#audit_axioms Salt.MR.piAsymp_witness_at
