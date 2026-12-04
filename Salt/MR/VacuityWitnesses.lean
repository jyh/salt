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
#audit_axioms Salt.MR.frameRegime_exists Salt.MR.four_million_le_frameFloor Salt.MR.frame_loglog_Hlo
#audit_axioms Salt.MR.frame_rowL_le Salt.MR.frame_row_le Salt.MR.frameFloor_le_Hhi
