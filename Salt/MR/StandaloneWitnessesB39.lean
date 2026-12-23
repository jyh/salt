/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Maynard.GehVaughan
import Salt.BV.DispersionClose
import Salt.SW.Gate
import Salt.Twelve.QdiagFloor
import Salt.Twelve.PrimorialRatio
import Salt.Twelve.PhiUpperReindex
import Salt.Twelve.FstarNorm
import Salt.MR.CofactorSupplier

/-!
# O114 inhabitants, batch 39: four standalone witnesses

PURELY ADDITIVE: no landed declaration is touched.

This is an O114 INHABITANT file. Each theorem named `…_witness` is a closed witness of one
hypothesis bundle at a stated point, built from a landed producer. Its theorems are
witnesses, not producers: no consumer outside this file reads them (§5 uses three at a point).

* `LambdaLevelU (1 / 2)`: the Bombieri–Vinogradov level. The landed producer is
  `Salt.BV.psi_BV_of_siegelWalfisz'` at `Salt.SW.siegelWalfisz_holds`; the bridge
  `seqDiscrepancy_vonMangoldt_eq_dispDisc` says the two discrepancy summands agree at `q ≥ 1`.
* `Salt.Twelve.S2InnerBoundQC` at `k = 5`, `m = 0`, `W' = primorial D`, `y = yF R W' Fstar1`:
  `qdiag_cmp` composed with `s2_inner_termwise`, as in `s2_collision_floor`'s `hInner`.
* `SWAtData` at the spike `β x n = [n = ⌊√x⌋ + 1]`, `M x = ⌊√x⌋`, `j = 0`: the crude bound
  `seqDiscrepancy_le_two_mul_sum_abs` and `(log x) ^ A ≤ 2 ^ A A ^ A √x`; the same `β` and `M`
  satisfy `CoeffAt`, which its consumers ask beside it.
* `CaseASocketGen` at the trivial grade `S = 1`, at the door's piece datum: the triangle
  inequality with `‖dampDatum‖ ≤ 1` and `‖eIu‖ = 1`.
-/

namespace Salt.MR

/-! ## 1. `LambdaLevelU` at `θ = 1 / 2` -/

/-- At `q ≥ 1` the von Mangoldt `seqDiscrepancy` summand is the BV `dispDisc` summand: the same
reduced residues, the residue sum is `psiAP`, and the coprime mean is `psiChi` at the trivial
character over `φ(q)`. -/
theorem seqDiscrepancy_vonMangoldt_eq_dispDisc (y q : ℕ) (hq : 1 ≤ q) :
    seqDiscrepancy (fun n => ArithmeticFunction.vonMangoldt n) y q = Salt.BV.dispDisc y q := by
  have hq0 : q ≠ 0 := by omega
  haveI : NeZero q := ⟨hq0⟩
  have hterm : ∀ a, a < q →
      |(∑ n ∈ Finset.Icc 1 y, if n % q = a then ArithmeticFunction.vonMangoldt n else 0)
        - (∑ n ∈ Finset.Icc 1 y,
            if Nat.Coprime n q then ArithmeticFunction.vonMangoldt n else 0) / (q.totient : ℝ)|
      = ‖(Salt.LS.psiAP y q a : ℂ)
          - Salt.LS.psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖ := by
    intro a ha
    have hAP : Salt.LS.psiAP y q a
        = ∑ n ∈ Finset.Icc 1 y, if n % q = a then ArithmeticFunction.vonMangoldt n else 0 := by
      rw [Salt.LS.psiAP, Finset.sum_filter, Nat.mod_eq_of_lt ha]
    have hChi : Salt.LS.psiChi y (1 : DirichletCharacter ℂ q)
        = ((∑ n ∈ Finset.Icc 1 y,
            if Nat.Coprime n q then ArithmeticFunction.vonMangoldt n else 0 : ℝ) : ℂ) := by
      rw [Salt.LS.psiChi, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases h : Nat.Coprime n q
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h), if_pos h, mul_one]
      · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n q).mp h), if_neg h, mul_zero,
          Complex.ofReal_zero]
    rw [hAP, hChi]
    rw [show ∀ u v : ℝ, (u : ℂ) - (v : ℂ) / (q.totient : ℂ) = ((u - v / q.totient : ℝ) : ℂ) from
      fun u v => by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs]
  unfold seqDiscrepancy Salt.BV.dispDisc
  rw [dif_neg hq0]
  split_ifs with hne
  · apply le_antisymm
    · refine Finset.sup'_le _ _ (fun a ha => ?_)
      obtain ⟨har, hac⟩ := Finset.mem_filter.mp ha
      dsimp only
      rw [hterm a (Finset.mem_range.mp har)]
      exact Finset.le_sup'_of_le _ (Finset.mem_filter.mpr ⟨har, hac.symm⟩) le_rfl
    · refine Finset.sup'_le _ _ (fun a ha => ?_)
      obtain ⟨har, hac⟩ := Finset.mem_filter.mp ha
      dsimp only
      rw [← hterm a (Finset.mem_range.mp har)]
      exact Finset.le_sup'_of_le _ (Finset.mem_filter.mpr ⟨har, hac.symm⟩) le_rfl
  · exfalso
    obtain ⟨a, ha⟩ := Salt.BV.reduced_nonempty hq
    exact hne ⟨a, Finset.mem_filter.mpr (Finset.mem_filter.mp ha)⟩

/-- **Witness.** `LambdaLevelU` holds at `θ = 1 / 2`, from `Salt.BV.psi_BV_of_siegelWalfisz'`
at `Salt.SW.siegelWalfisz_holds`. -/
theorem lambdaLevelU_half_witness : LambdaLevelU (1 / 2) := by
  intro A hA
  obtain ⟨B, C, hB, -, hBV⟩ :=
    Salt.BV.psi_BV_of_siegelWalfisz' Salt.SW.siegelWalfisz_holds A hA
  refine ⟨B, C, hB, fun x y hx hy => ?_⟩
  rw [← Real.sqrt_eq_rpow]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_)) (hBV x y hx hy)
  exact seqDiscrepancy_vonMangoldt_eq_dispDisc y q (Finset.mem_Icc.mp hq).1

/-! ## 2. `S2InnerBoundQC` at `k = 5` -/

/-- **Witness.** `Salt.Twelve.S2InnerBoundQC` holds at `k = 5`, `m = 0`, `W' = primorial D`,
`D = Dthr`, `R = max R₀ 3`, from `Salt.Twelve.qdiag_cmp` and `Salt.Twelve.s2_inner_termwise`. -/
theorem s2InnerBoundQC_witness :
    ∃ (D R : ℕ) (CF : ℝ), 300 ≤ D ∧ 0 ≤ CF ∧
      Salt.Twelve.S2InnerBoundQC 5 R (primorial D) 0
        (Salt.Twelve.yF R (primorial D) Salt.Twelve.Fstar1) CF := by
  obtain ⟨CF, hCF, D, h300, hcmp⟩ := Salt.Twelve.qdiag_cmp 0
  have hsq := Salt.Twelve.primorial_sqf' D
  have hpos := primorial_pos D
  have hDlt := Salt.Twelve.primorial_hDlt D
  obtain ⟨R₀, hR₀⟩ := hcmp (primorial D) D hsq hpos
    (Salt.Twelve.phiUpperAtom_final _ hpos.ne') le_rfl hDlt
    (Salt.Twelve.primorial_ratio_le D (by omega))
  set R : ℕ := max R₀ 3 with hRdef
  have hR3 : 3 ≤ R := le_max_right _ _
  have hlogR : 1 ≤ Real.log (R : ℝ) := by
    have h3 : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
    have he := Real.exp_one_lt_d9
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (R : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hqd := hR₀ R (le_max_left _ _) hlogR
  refine ⟨D, R, CF, h300, hCF, ?_⟩
  intro s hs α hα
  have htw := Salt.Twelve.s2_inner_termwise Salt.Twelve.Fstar1 0
    (le_of_eq Salt.Twelve.Qabs_Fstar1) R (primorial D) D (by omega) hsq hpos hDlt h300 hs α hα
  refine le_trans htw ?_
  have hA : (0 : ℝ) ≤ 3 ^ s.primeFactors.card
      * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2) := by positivity
  have hreassoc : 3 ^ s.primeFactors.card
        * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2) * CF
          * Salt.Maynard.Qdiag_gv 5 R (primorial D) 0
              (Salt.Twelve.yF R (primorial D) Salt.Twelve.Fstar1)
      = (3 ^ s.primeFactors.card * (∏ p ∈ s.primeFactors, (((p : ℝ) - 2)⁻¹) ^ 2))
          * (CF * Salt.Maynard.Qdiag_gv 5 R (primorial D) 0
              (Salt.Twelve.yF R (primorial D) Salt.Twelve.Fstar1)) := by ring
  rw [hreassoc]
  exact mul_le_mul_of_nonneg_left hqd hA

/-! ## 3. `SWAtData` at the spike -/

/-- `(log x) ^ A ≤ A ^ A · x` at `A > 0`, `x ≥ 1`: `log x ≤ A · x ^ (1 / A)`
(`Real.log_le_rpow_div` at `ε = 1 / A`), raised to the power `A`. -/
theorem log_rpow_le_pow_mul (A x : ℝ) (hA : 0 < A) (hx : 1 ≤ x) :
    Real.log x ^ A ≤ A ^ A * x := by
  have hx0 : 0 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ A * x ^ (1 / A) :=
    calc Real.log x ≤ x ^ (1 / A) / (1 / A) := Real.log_le_rpow_div hx0 (by positivity)
      _ = A * x ^ (1 / A) := by rw [div_div_eq_mul_div, div_one, mul_comm]
  calc Real.log x ^ A ≤ (A * x ^ (1 / A)) ^ A := Real.rpow_le_rpow hlog0 h1 hA.le
    _ = A ^ A * (x ^ (1 / A)) ^ A := Real.mul_rpow hA.le (Real.rpow_nonneg hx0 _)
    _ = A ^ A * x := by rw [← Real.rpow_mul hx0, one_div_mul_cancel hA.ne', Real.rpow_one]

/-- **Witness.** `SWAtData` holds at the spike `β x n = [n = ⌊√x⌋ + 1]` (`0` at `x = 0`),
`M x = ⌊√x⌋`, `j = 0`, `KF A = 4 · 2 ^ A · A ^ A`, from `seqDiscrepancy_le_two_mul_sum_abs` and
`log_rpow_le_pow_mul` at `√x`. The consumers also ask `CoeffAt` of the same `β` and `M`: that is
`sWAtData_spike_coeffAt`. -/
theorem sWAtData_spike_witness :
    SWAtData (fun x n => if n = Nat.sqrt x + 1 then (if x = 0 then 0 else 1) else 0) Nat.sqrt 0
      (fun A => 4 * (2 ^ A * A ^ A)) := by
  intro A hA x r q hx _ _
  refine le_trans (seqDiscrepancy_le_two_mul_sum_abs _ x q) ?_
  have hS : ∑ n ∈ Finset.Icc 1 x, |(if Nat.Coprime n r then
      (if n = Nat.sqrt x + 1 then (if x = 0 then (0 : ℝ) else 1) else 0) else 0)| ≤ 1 := by
    calc ∑ n ∈ Finset.Icc 1 x, |(if Nat.Coprime n r then
          (if n = Nat.sqrt x + 1 then (if x = 0 then (0 : ℝ) else 1) else 0) else 0)|
        ≤ ∑ n ∈ Finset.Icc 1 x, (if n = Nat.sqrt x + 1 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum (fun n _ => by split_ifs <;> norm_num)
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hL : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hLA : 0 < Real.log (x : ℝ) ^ A := Real.rpow_pos_of_pos hL A
  have hC : (0 : ℝ) ≤ 2 ^ A * A ^ A := by positivity
  have hs1 : 1 ≤ √(x : ℝ) := Real.one_le_sqrt.mpr hx1.le
  have hsq : √(x : ℝ) ≤ 2 * (Nat.sqrt x : ℝ) := by
    have h1 := Real.real_sqrt_le_nat_sqrt_succ (a := x)
    have h2 : (1 : ℝ) ≤ (Nat.sqrt x : ℝ) := by
      exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < x)
    linarith
  have key : Real.log (x : ℝ) ^ A ≤ 2 ^ A * A ^ A * √(x : ℝ) := by
    have hl : Real.log (x : ℝ) = 2 * Real.log (√(x : ℝ)) := by
      rw [Real.log_sqrt (Nat.cast_nonneg x)]
      ring
    rw [hl, Real.mul_rpow (by norm_num) (Real.log_nonneg hs1), mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_rpow_le_pow_mul A _ hA hs1) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hsq hC
  dsimp only
  rw [pow_zero, mul_one, le_div_iff₀ hLA]
  have h4 := mul_le_mul_of_nonneg_right hS hLA.le
  linarith

/-- The spike of `sWAtData_spike_witness` is also a `CoeffAt` family at `k = 0`: its support lies
in `(M x, 2 M x]` and its values are at most `1`. So the two hypotheses that each consumer of
`SWAtData` puts on `β` and `M` hold together. The consumers in `GehMulti` also bound `M x` by
powers of `x`; that is not claimed here. -/
theorem sWAtData_spike_coeffAt :
    CoeffAt (fun x n => if n = Nat.sqrt x + 1 then (if x = 0 then 0 else 1) else 0)
      Nat.sqrt 0 := by
  intro x n
  constructor
  · intro h
    by_cases hn : n = Nat.sqrt x + 1
    · by_cases hx : x = 0
      · simp [hx] at h
      · have h0 : 0 < Nat.sqrt x := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hx)
        rw [Finset.mem_Ioc]
        omega
    · simp [hn] at h
  · rw [pow_zero, pow_zero, mul_one]
    dsimp only
    split_ifs <;> norm_num

/-! ## 4. `CaseASocketGen` at the trivial grade -/

/-- **Witness.** `CaseASocketGen` holds at the trivial grade `S = 1`, at the door's piece datum
`pieceDatum χ 𝒥 Pseq Qseq` and every `P Q X θ k₀ M t`: `norm_dampDatum_le_one`, `norm_eIu`
and the triangle inequality. -/
theorem caseASocketGen_trivial_witness {q : ℕ} (χ : DirichletCharacter ℂ q) (𝒥 : Finset ℕ)
    (Pseq Qseq : ℕ → ℕ) (P Q : ℕ) (X θ : ℝ) (k₀ M : ℕ) (t : ℝ) :
    CaseASocketGen (pieceDatum χ 𝒥 Pseq Qseq) P Q X θ k₀ M t 1 := by
  intro x hx0 hx1 _ k _ _
  calc ‖∑ n ∈ Finset.Icc 1 k, dampDatum (pieceDatum χ 𝒥 Pseq Qseq) P Q x n * eIu (-t) n‖
      ≤ ∑ n ∈ Finset.Icc 1 k,
          ‖dampDatum (pieceDatum χ 𝒥 Pseq Qseq) P Q x n * eIu (-t) n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 k, (1 : ℝ) := Finset.sum_le_sum (fun n _ => by
        rw [norm_mul, norm_eIu, mul_one]
        exact norm_dampDatum_le_one (norm_pieceDatum_le_one χ 𝒥 Pseq Qseq) P Q hx0 hx1 n)
    _ = 1 * (k : ℝ) := by simp

/-! ## 5. Three witnesses used (the vacuity gate's Tier B) -/

/-- `lambdaLevelU_half_witness` USED at `A = 1`: its one hypothesis, `0 < A`, holds there. The
use shows that the hypothesis is satisfiable, and nothing more. -/
theorem lambdaLevelU_half_witness_at : type_of% (lambdaLevelU_half_witness 1 one_pos) :=
  lambdaLevelU_half_witness 1 one_pos

/-- `sWAtData_spike_witness` USED at `A = 1`, `x = 2`, `r = q = 1`: its hypotheses `0 < A`,
`2 ≤ x`, `0 < r` and `0 < q` hold there. The use shows that they are jointly satisfiable, and
nothing more. -/
theorem sWAtData_spike_witness_at :
    type_of% (sWAtData_spike_witness 1 one_pos 2 1 1 le_rfl one_pos one_pos) :=
  sWAtData_spike_witness 1 one_pos 2 1 1 le_rfl one_pos one_pos

/-- `pretDistSq f g 1 = 0`: no prime is at most `1`. -/
theorem pretDistSq_one_b39 (f g : ℕ → ℂ) : pretDistSq f g 1 = 0 := by
  have h : (Finset.range (⌊(1 : ℝ)⌋₊ + 1)).filter Nat.Prime = ∅ := by
    rw [Nat.floor_one]
    decide
  rw [pretDistSq, h, Finset.sum_empty]

/-- `cofactorMfl 1 θ 1 = 0`: `log (log 1) = 0` and the Mertens difference at `X = W` is `0`. -/
theorem cofactorMfl_one_one_b39 (θ : ℝ) : cofactorMfl 1 θ 1 = 0 := by
  rw [cofactorMfl, Real.log_one, Real.log_zero, mul_zero, sub_self, mul_zero, sub_zero]

/-- `caseASocketGen_trivial_witness` USED at every datum, at `X = 1`, `θ = 0`, `k₀ = M = 1`,
`x = 0` and `k = 1`: its hypotheses hold there (the window floor reads `0 ≤ 0`, since
`cofactorMfl 1 0 1 = 0` and `pretDistSq _ _ 1 = 0`). The use shows that they are jointly
satisfiable, and nothing more. -/
theorem caseASocketGen_trivial_witness_at {q : ℕ} (χ : DirichletCharacter ℂ q) (𝒥 : Finset ℕ)
    (Pseq Qseq : ℕ → ℕ) (P Q : ℕ) (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 1, dampDatum (pieceDatum χ 𝒥 Pseq Qseq) P Q 0 n * eIu (-t) n‖
      ≤ 1 * ((1 : ℕ) : ℝ) := by
  refine caseASocketGen_trivial_witness χ 𝒥 Pseq Qseq P Q 1 0 1 1 t 0 le_rfl zero_le_one
    (fun k hk1 hkM v _ => ?_) 1 le_rfl le_rfl
  have hk : k = 1 := le_antisymm hkM hk1
  subst hk
  rw [Nat.cast_one, cofactorMfl_one_one_b39, pretDistSq_one_b39]

end Salt.MR

#audit_axioms Salt.MR.seqDiscrepancy_vonMangoldt_eq_dispDisc
  Salt.MR.lambdaLevelU_half_witness
  Salt.MR.s2InnerBoundQC_witness
  Salt.MR.log_rpow_le_pow_mul
  Salt.MR.sWAtData_spike_witness
  Salt.MR.sWAtData_spike_coeffAt
  Salt.MR.caseASocketGen_trivial_witness
  Salt.MR.lambdaLevelU_half_witness_at Salt.MR.sWAtData_spike_witness_at
  Salt.MR.pretDistSq_one_b39 Salt.MR.cofactorMfl_one_one_b39
  Salt.MR.caseASocketGen_trivial_witness_at
