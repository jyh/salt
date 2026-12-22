/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.V7Ks
import Salt.MR.V7Headline
import Salt.MR.V7Rated
import Salt.MR.XThread
import Salt.MR.S16FlatTerminalLinear
import Salt.MR.S15SelLinear
import Salt.MR.BigXiArc

/-!
# The `Ks`-arm terminals bound a cushion on a function of their own (O114)

`logChowla2_ineffective_v7_ksarm` (V7Ks.lean) and its two `g ≡ 0` forms,
`logChowla2_ineffective_v7_ksarm_g0` (V7Headline.lean) and
`logChowla2_ineffective_v7_ksarm_g0_of_rated` (V7Rated.lean), choose a function `Kvt` in their
own `∃` and export only `0 ≤ Kvt K Q`. Their conclusion at the regime is an implication whose
antecedent is the cushion
`32·Kvt (KlevF A) ⌈arcDen 12 H₊⌉₊ + 32·(2 log M + log 4 + 50) ≤ (log H₊)/4`. With `Kvt K Q = Q` the
cushion is false at every regime (`arcDen 12 H₊ = (log H₊)^12 ≥ log H₊`), so the statements hold
whatever their conclusion says.

The growth of `Kvt` in `Q` is not what the statements lack. `A` is bound before `Kvt`, and each
statement exports `log (log H₊) ≤ 2·exp(3.2·A/2)` beside the cushion. So at the CONSTANT function
`Kvt K Q = exp (2·exp(3.2·A/2))` every `H₊` that meets that conjunct has `log H₊ ≤ Kvt K Q`, and
the cushion is false again (`ksarm_cushion_false_const`, and the three `_isFree_const` below). A
bound on how `Kvt` grows in `K` or `Q` therefore does not make the cushion satisfiable.

Each `<name>_isFree` below has EXACTLY the landed statement's type (`type_of% @<name>`) and a proof
that never names a landed terminal. Its regime comes from the flat builder
`chowlaRegimeFlat_exists_param_head_xceil` at `ε = 1/2` and `H₋ = flatDesignBase A`
(`ksarm_regime_free`); its other constants are numerals. No Liouville sum and no L-function is read.

The same cushion stands in sixteen more terminals: `logChowla2_ineffective_v6`, `_v6_csarm`,
`_v6_T0arm`, `_v7`, `_v7_g0`, `_v7_of_ksarm`, and the ten `_of_standoff` and `_of_sevenEighths`
forms of the first five. Three supply lemmas put it on a `Kvt` of their own as well:
`cofkR_cofactorSupply_L_gk`, `cofkL_cofactorSupply_L_gk_of_bulk`, `cofkL_cofactorSupply_L_gk_flat`.
Each of the nineteen already has its own `_isFree` in `RiderWitnesses.lean` or
`RiderWitnessesSteps.lean`; the three here had none. The sixteen terminals' witnesses do not go
through the cushion: they take `Ks = e^(-101)` against the rider `e^(-100) ≤ Ks`. A repair of that
rider alone leaves the cushion where it is, and `ksarm_cushion_false_const` does not depend on
which statement the cushion sits in.

What this does not say: no proof of a landed terminal is wrong. `logChowla2_v7_rated` carries the
window bound at one regime in its CONCLUSION, with no cushion on a constant of its own; it is the
form to cite.
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-- The strict caller-side rider gives the builder-side one: the strict form adds `ε²·H₊ ≥ 0`. -/
theorem xceilRider_of_strict {eps : ℚ} {g : ℕ → ℕ → ℕ} (hg : XCeilRiderStrict eps g) :
    XCeilRider eps g := fun Hhi ω hgate => by
  have h := hg Hhi ω hgate
  have h0 : 0 ≤ (eps : ℝ) ^ 2 * ((Hhi : ℕ) : ℝ) := by positivity
  linarith

/-- The request `g ≡ 0` meets the builder-side rider: `log 0 = 0`. -/
theorem xceilRider_zero (eps : ℚ) (heps : 0 < eps) : XCeilRider eps (fun _ _ => 0) :=
  fun Hhi _ _ => by
    have hepsR : (0 : ℝ) < (eps : ℝ) := by exact_mod_cast heps
    simp only [Nat.cast_zero, Real.log_zero]
    positivity

/-- **The regime of the three witnesses.** At `A ≥ 162` and any request `g` the builder accepts,
a regime at `ε = 1/2` with `H₋ = flatDesignBase A`, the request met, the three tower conjuncts of
the `Ks`-arm terminals, and the cushion at `Kvt K Q = Q` FALSE. -/
theorem ksarm_regime_free (A : ℝ) (hA : 162 ≤ A) (g : ℕ → ℕ → ℕ)
    (hg : XCeilRider (1 / 2) g) :
    ∃ R : ChowlaRegime,
      R.eps = 1 / 2 ∧ R.Hlo = flatDesignBase A ∧ g R.Hhi R.ω ≤ R.x ∧
      (50 ≤ Real.log (Real.log (R.Hlo : ℝ)) →
        Real.log (Real.log (R.Hhi : ℝ))
          ≤ Real.exp (Real.log (Real.log (R.Hlo : ℝ)) / 2)) ∧
      3.2 * A ≤ Real.log (Real.log (R.Hlo : ℝ)) ∧
      Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * A / 2) ∧
      ¬ (32 * ((⌈arcDen 12 R.Hhi⌉₊ : ℕ) : ℝ)
            + 32 * (2 * Real.log ((flatDoorM A : ℕ) : ℝ) + Real.log 4 + 50)
          ≤ Real.log (R.Hhi : ℝ) / 4) := by
  obtain ⟨R, hReps, hRA, -, hgx, hRHlo, hll, -⟩ :=
    chowlaRegimeFlat_exists_param_head_xceil A (by linarith) (1 / 2) (by norm_num) (by norm_num)
      (flatDesignBase A) g hg
  have h4e6 := flat_designBase_ge_4e6 hA
  have hbase : R.Hlo = flatDesignBase A := by
    rw [hRHlo, flat_designFloor_eq_designBase hA]
    have hc : ⌈(1 / (1 / 2 : ℚ) : ℚ)⌉₊ = 2 := by norm_num
    rw [hc]
    have h64 : 4 * 2 ^ 4 ≤ flatDesignBase A := by omega
    rw [max_eq_left h64, max_self]
  have hHhi : (4000000 : ℝ) ≤ ((R.Hhi : ℕ) : ℝ) := by
    exact_mod_cast le_trans R.hHlo_floor R.hHlohi
  refine ⟨R.toChowlaRegime, hReps, hbase, hgx, fun _ => hll, ?_, ?_, ?_⟩
  · have h := R.hflat
    rw [hRA] at h
    exact h
  · have h2 : Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ≤ 3.2 * A + Real.log 2 := by
      rw [hbase]
      exact flatDesignBase_loglog_le hA
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    calc Real.log (Real.log ((R.Hhi : ℕ) : ℝ))
        ≤ Real.exp (Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) / 2) := hll
      _ ≤ Real.exp (3.2 * A / 2 + Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 * Real.exp (3.2 * A / 2) := by
          rw [Real.exp_add, Real.exp_log two_pos]
          ring
  · intro h
    have hL1 : 1 ≤ Real.log ((R.Hhi : ℕ) : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have hpow : Real.log ((R.Hhi : ℕ) : ℝ) ≤ arcDen 12 R.Hhi := by
      unfold arcDen
      calc Real.log ((R.Hhi : ℕ) : ℝ) = Real.log ((R.Hhi : ℕ) : ℝ) ^ (1 : ℝ) :=
            (Real.rpow_one _).symm
        _ ≤ Real.log ((R.Hhi : ℕ) : ℝ) ^ (12 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hceil : arcDen 12 R.Hhi ≤ ((⌈arcDen 12 R.Hhi⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hM : 0 ≤ Real.log ((flatDoorM A : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith

/-- **The cushion is false at a constant.** Whatever `A`, `M` and `H₊` are, if
`log (log H₊) ≤ 2·exp(3.2·A/2)` (a conjunct the `Ks`-arm terminals export) then the cushion at the
constant `exp (2·exp(3.2·A/2))` fails: `log H₊` is at most that constant, and the cushion asks for
32 times it under `(log H₊)/4`. -/
theorem ksarm_cushion_false_const (A : ℝ) (M Hhi : ℕ)
    (hll : Real.log (Real.log ((Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * A / 2)) :
    ¬ (32 * Real.exp (2 * Real.exp (3.2 * A / 2))
          + 32 * (2 * Real.log ((M : ℕ) : ℝ) + Real.log 4 + 50)
        ≤ Real.log (Hhi : ℝ) / 4) := by
  intro h
  have hc : 0 < Real.exp (2 * Real.exp (3.2 * A / 2)) := Real.exp_pos _
  have hM : 0 ≤ Real.log ((M : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hle : Real.log ((Hhi : ℕ) : ℝ) ≤ Real.exp (2 * Real.exp (3.2 * A / 2)) := by
    rcases le_or_gt (Real.log ((Hhi : ℕ) : ℝ)) 0 with h0 | h0
    · exact le_trans h0 hc.le
    · calc Real.log ((Hhi : ℕ) : ℝ) = Real.exp (Real.log (Real.log ((Hhi : ℕ) : ℝ))) :=
            (Real.exp_log h0).symm
        _ ≤ Real.exp (2 * Real.exp (3.2 * A / 2)) := Real.exp_le_exp.mpr hll
  linarith

/-- `logChowla2_ineffective_v7_ksarm` (V7Ks.lean) is satisfied by `Kvt K Q = Q`, whose cushion is
false at every regime. -/
theorem logChowla2_ineffective_v7_ksarm_isFree :
    type_of% @logChowla2_ineffective_v7_ksarm := fun A₀ => by
  have hA : (162 : ℝ) ≤ max A₀ 162 := le_max_right _ _
  refine ⟨1 / 2, 1, 1, 1, 1, max A₀ 162, 1, 1, 1, 1, 3, 1, 1, 1, fun _ Q => (Q : ℝ),
    by norm_num, le_rfl, one_pos, one_pos, one_pos, le_rfl, one_pos, one_pos,
    Real.exp_le_one_iff.mpr (by norm_num), le_rfl, one_pos, one_pos, one_pos,
    by rw [Real.log_one]; norm_num, by norm_num, by norm_num, by norm_num,
    flatDoorM_one_le (by linarith), one_pos, hA, le_max_left _ _, fun _ _ => Nat.cast_nonneg _,
    fun g hg => ?_⟩
  obtain ⟨R, h1, h2, h3, h4, h5, h6, h7⟩ :=
    ksarm_regime_free (max A₀ 162) hA g (xceilRider_of_strict hg)
  exact ⟨R, h1, h2, h3, h4, h5, h6, fun h => absurd h h7⟩

/-- `logChowla2_ineffective_v7_ksarm_g0` (V7Headline.lean) is satisfied by `Kvt K Q = Q`. -/
theorem logChowla2_ineffective_v7_ksarm_g0_isFree :
    type_of% @logChowla2_ineffective_v7_ksarm_g0 := fun A₀ => by
  have hA : (162 : ℝ) ≤ max A₀ 162 := le_max_right _ _
  obtain ⟨R, h1, h2, -, h4, h5, h6, h7⟩ :=
    ksarm_regime_free (max A₀ 162) hA (fun _ _ => 0) (xceilRider_zero _ (by norm_num))
  exact ⟨1 / 2, 1, 1, 1, 1, max A₀ 162, 1, 1, 1, 1, 3, 1, 1, 1, fun _ Q => (Q : ℝ),
    by norm_num, le_rfl, one_pos, one_pos, one_pos, le_rfl, one_pos, one_pos,
    Real.exp_le_one_iff.mpr (by norm_num), le_rfl, one_pos, one_pos, one_pos,
    by rw [Real.log_one]; norm_num, by norm_num, by norm_num, by norm_num,
    flatDoorM_one_le (by linarith), one_pos, hA, le_max_left _ _, fun _ _ => Nat.cast_nonneg _,
    R, h1, h2, h4, h5, h6, fun h => absurd h h7⟩

/-- `logChowla2_ineffective_v7_ksarm_g0_of_rated` (V7Rated.lean) is satisfied by `Kvt K Q = Q`. -/
theorem logChowla2_ineffective_v7_ksarm_g0_of_rated_isFree :
    type_of% @logChowla2_ineffective_v7_ksarm_g0_of_rated := fun A₀ => by
  have hA : (162 : ℝ) ≤ max A₀ 162 := le_max_right _ _
  obtain ⟨R, h1, h2, -, h4, h5, h6, h7⟩ :=
    ksarm_regime_free (max A₀ 162) hA (fun _ _ => 0) (xceilRider_zero _ (by norm_num))
  exact ⟨1 / 2, 1, 1, 1, 1, max A₀ 162, 1, 1, 1, 1, 3, 1, 1, 1, fun _ Q => (Q : ℝ),
    by norm_num, le_rfl, one_pos, one_pos, one_pos, le_rfl, one_pos, one_pos,
    Real.exp_le_one_iff.mpr (by norm_num), le_rfl, one_pos, one_pos, one_pos,
    by rw [Real.log_one]; norm_num, by norm_num, by norm_num, by norm_num,
    flatDoorM_one_le (by linarith), one_pos, hA, le_max_left _ _, fun _ _ => Nat.cast_nonneg _,
    R, h1, h2, h4, h5, h6, fun h => absurd h h7⟩

/-- `logChowla2_ineffective_v7_ksarm` (V7Ks.lean) is also satisfied by a CONSTANT `Kvt`,
`exp (2·exp(3.2·A/2))` at the statement's own `A`. -/
theorem logChowla2_ineffective_v7_ksarm_isFree_const :
    type_of% @logChowla2_ineffective_v7_ksarm := fun A₀ => by
  have hA : (162 : ℝ) ≤ max A₀ 162 := le_max_right _ _
  refine ⟨1 / 2, 1, 1, 1, 1, max A₀ 162, 1, 1, 1, 1, 3, 1, 1, 1,
    fun _ _ => Real.exp (2 * Real.exp (3.2 * max A₀ 162 / 2)),
    by norm_num, le_rfl, one_pos, one_pos, one_pos, le_rfl, one_pos, one_pos,
    Real.exp_le_one_iff.mpr (by norm_num), le_rfl, one_pos, one_pos, one_pos,
    by rw [Real.log_one]; norm_num, by norm_num, by norm_num, by norm_num,
    flatDoorM_one_le (by linarith), one_pos, hA, le_max_left _ _,
    fun _ _ => (Real.exp_pos _).le, fun g hg => ?_⟩
  obtain ⟨R, h1, h2, h3, h4, h5, h6, -⟩ :=
    ksarm_regime_free (max A₀ 162) hA g (xceilRider_of_strict hg)
  exact ⟨R, h1, h2, h3, h4, h5, h6, fun h => absurd h (ksarm_cushion_false_const _ _ _ h6)⟩

/-- `logChowla2_ineffective_v7_ksarm_g0` (V7Headline.lean) is also satisfied by a constant `Kvt`. -/
theorem logChowla2_ineffective_v7_ksarm_g0_isFree_const :
    type_of% @logChowla2_ineffective_v7_ksarm_g0 := fun A₀ => by
  have hA : (162 : ℝ) ≤ max A₀ 162 := le_max_right _ _
  obtain ⟨R, h1, h2, -, h4, h5, h6, -⟩ :=
    ksarm_regime_free (max A₀ 162) hA (fun _ _ => 0) (xceilRider_zero _ (by norm_num))
  exact ⟨1 / 2, 1, 1, 1, 1, max A₀ 162, 1, 1, 1, 1, 3, 1, 1, 1,
    fun _ _ => Real.exp (2 * Real.exp (3.2 * max A₀ 162 / 2)),
    by norm_num, le_rfl, one_pos, one_pos, one_pos, le_rfl, one_pos, one_pos,
    Real.exp_le_one_iff.mpr (by norm_num), le_rfl, one_pos, one_pos, one_pos,
    by rw [Real.log_one]; norm_num, by norm_num, by norm_num, by norm_num,
    flatDoorM_one_le (by linarith), one_pos, hA, le_max_left _ _,
    fun _ _ => (Real.exp_pos _).le,
    R, h1, h2, h4, h5, h6, fun h => absurd h (ksarm_cushion_false_const _ _ _ h6)⟩

/-- `logChowla2_ineffective_v7_ksarm_g0_of_rated` (V7Rated.lean) is also satisfied by a constant
`Kvt`. -/
theorem logChowla2_ineffective_v7_ksarm_g0_of_rated_isFree_const :
    type_of% @logChowla2_ineffective_v7_ksarm_g0_of_rated := fun A₀ => by
  have hA : (162 : ℝ) ≤ max A₀ 162 := le_max_right _ _
  obtain ⟨R, h1, h2, -, h4, h5, h6, -⟩ :=
    ksarm_regime_free (max A₀ 162) hA (fun _ _ => 0) (xceilRider_zero _ (by norm_num))
  exact ⟨1 / 2, 1, 1, 1, 1, max A₀ 162, 1, 1, 1, 1, 3, 1, 1, 1,
    fun _ _ => Real.exp (2 * Real.exp (3.2 * max A₀ 162 / 2)),
    by norm_num, le_rfl, one_pos, one_pos, one_pos, le_rfl, one_pos, one_pos,
    Real.exp_le_one_iff.mpr (by norm_num), le_rfl, one_pos, one_pos, one_pos,
    by rw [Real.log_one]; norm_num, by norm_num, by norm_num, by norm_num,
    flatDoorM_one_le (by linarith), one_pos, hA, le_max_left _ _,
    fun _ _ => (Real.exp_pos _).le,
    R, h1, h2, h4, h5, h6, fun h => absurd h (ksarm_cushion_false_const _ _ _ h6)⟩

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.xceilRider_of_strict
  Salt.MR.xceilRider_zero
  Salt.MR.ksarm_regime_free
  Salt.MR.logChowla2_ineffective_v7_ksarm_isFree
  Salt.MR.logChowla2_ineffective_v7_ksarm_g0_isFree
  Salt.MR.logChowla2_ineffective_v7_ksarm_g0_of_rated_isFree
  Salt.MR.ksarm_cushion_false_const
  Salt.MR.logChowla2_ineffective_v7_ksarm_isFree_const
  Salt.MR.logChowla2_ineffective_v7_ksarm_g0_isFree_const
  Salt.MR.logChowla2_ineffective_v7_ksarm_g0_of_rated_isFree_const
