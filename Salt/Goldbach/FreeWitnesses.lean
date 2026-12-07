/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Chen.FreeWitnesses
import Salt.Goldbach.A1
import Salt.Goldbach.A1W
import Salt.Goldbach.A2W
import Salt.Goldbach.CountFinal

/-!
# The `free` class of `Salt/Goldbach`, driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, or its size can make the antecedent false,
so the WITNESS ALONE satisfies the statement.

These four statements mirror the four of `Salt/Chen` that `Salt.Chen.FreeWitnesses` drives, and
their proofs reuse its sign helpers. Each theorem `<name>_isFree` below has EXACTLY the landed
statement's type (`type_of% @<name>`) and a proof that never names the landed theorem nor any
bound on the statement's left side (`rosserRemainder`, `goldTripleSum`): it picks the witness and
uses only the statement's own hypotheses and the signs of the objects (`cbar_pos`, `Ifun_nonneg`,
`hbjs_nonneg_free`). So the statement, as written, says nothing its hypotheses do not.

| statement | the witness that satisfies it alone |
|---|---|
| `goldBVSum` | `B = √N / log log N`: the level antecedent fails, as `Q·D ≥ 1` |
| `goldBVSum_W` | the same `B`: `Qm·(Qlev·D) ≥ 1` |
| `goldA2_hBVagg_W` | the same `B`: `Qm·(Qlev·(Dtot + y)) ≥ 1` |
| `goldTripleSum_le_cbar_final` | a large `K`: its multiplier carries `(c̄/2)·N/log N > 0` |

The file states no `∃`: a statement of the free shape would itself be a new baseline line.
-/

open Filter

namespace Salt.Goldbach

open Salt.Chen

/-- `goldBVSum` (A1.lean) is satisfied by its witnesses alone. -/
theorem goldBVSum_isFree : type_of% @goldBVSum := by
  intro N z D P ε Q hP hPodd hPz hPlow hPN hN hε hw0 hwz hQ hD
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact ⟨_, 0, level_exponent_nonneg_free hN, le_rfl,
    fun hlev => absurd hlev (level_false_free hN (one_le_mul_of_one_le_of_one_le hQ hD'))⟩

/-- `goldBVSum_W` (A1W.lean) is satisfied by its witnesses alone. -/
theorem goldBVSum_W_isFree : type_of% @goldBVSum_W := by
  intro Qm a N z D P ε Qlev hP hPodd hPz hPlow hN hε hw0 hwz hQm1 hQmP hQma hPN hQlev hD
  have hQm' : (1 : ℝ) ≤ (Qm : ℝ) := by exact_mod_cast hQm1
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact ⟨_, 0, level_exponent_nonneg_free hN, le_rfl,
    fun hlev => absurd hlev (level_false_free hN
      (one_le_mul_of_one_le_of_one_le hQm' (one_le_mul_of_one_le_of_one_le hQlev hD')))⟩

/-- `goldA2_hBVagg_W` (A2W.lean) is satisfied by its witnesses alone. -/
theorem goldA2_hBVagg_W_isFree : type_of% @goldA2_hBVagg_W := by
  intro Qm a N z y Dtot P ε Qlev hP hPodd hPz hPlow hPN hN hz3 hε hw0 hwz hQm1 hQmP hQma
    hQmPr hQlev hD1
  have hQm' : (1 : ℝ) ≤ (Qm : ℝ) := by exact_mod_cast hQm1
  have hD' : (1 : ℝ) ≤ (Dtot : ℝ) + (y : ℝ) := by
    have : (1 : ℝ) ≤ (Dtot : ℝ) := by exact_mod_cast hD1
    have : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    linarith
  exact ⟨_, 0, level_exponent_nonneg_free hN, le_rfl,
    fun hlev => absurd hlev (level_false_free hN
      (one_le_mul_of_one_le_of_one_le hQm' (one_le_mul_of_one_le_of_one_le hQlev hD')))⟩

/-- `goldTripleSum_le_cbar_final` (CountFinal.lean) is satisfied by its witness alone: the
multiplier of `K` is `(32/log yN)·((c̄/2)·N/log N + (N/2)·[corrections])`. Its first term is
positive (`cbar_pos`, `N > 1`, `yN ≥ 6`) and the corrections are nonnegative (`Ifun_nonneg` at
`zN`, `yN`, `zR`; `hbjs ≥ 0` on `S1set`), so a large `K` puts the right side above
`goldTripleSum`. -/
theorem goldTripleSum_le_cbar_final_isFree : type_of% @goldTripleSum_le_cbar_final := by
  intro N zN yN zR yR hy6 hlogNz hx1 hzR2 hzRyR hlogz hlogy hzN_le hzN_ge hyN_le hyN_ge
  have hy6R : (6 : ℝ) ≤ (yN : ℝ) := by exact_mod_cast hy6
  have hL : 0 < Real.log (yN : ℝ) := Real.log_pos (by linarith)
  have hlx : 0 < Real.log (N : ℝ) := Real.log_pos hx1
  have hxl : 0 < (N : ℝ) / Real.log N := div_pos (by linarith) hlx
  have hx2 : 0 < (N : ℝ) / 2 := by linarith
  have hc : 0 < cbar / 2 := by have := cbar_pos; linarith
  have hc0 : 0 ≤ 4 * Real.log 2 + 16 * Real.log 3 := by positivity
  have hyR0 : 0 < yR := by linarith
  have hzR0 : 0 < zR := by linarith
  have hlzR : 0 < Real.log zR := Real.log_pos (by linarith)
  have hlz3 : Real.log zR ≤ Real.log N / 3 := by rw [hlogz]; linarith
  have hlzN : Real.log (zN : ℝ) ≤ Real.log N / 3 :=
    (Real.log_le_log (by linarith) hzN_le).trans hlz3
  have hlyN : Real.log (yN : ℝ) ≤ Real.log N / 3 := by
    rw [← hlogy]; exact Real.log_le_log (by linarith) hyN_le
  refine Filter.Eventually.exists (f := atTop) ?_
  refine (eventually_ge_atTop 0).and ?_
  refine Filter.Tendsto.eventually_ge_atTop ?_ _
  apply Filter.tendsto_atTop_add_right_of_le' atTop 0
  · apply Filter.Tendsto.atTop_mul_const hxl
    apply Filter.Tendsto.atTop_mul_const hc
    apply Filter.tendsto_atTop_add_const_left
    apply Filter.Tendsto.atTop_div_const hL
    apply Filter.tendsto_atTop_add_const_left
    exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
  · filter_upwards [eventually_ge_atTop 0] with K hK
    have hA : 0 ≤ 1 + (4 * Real.log 2 + 16 * Real.log 3 + 32 * K) / Real.log (yN : ℝ) :=
      add_nonneg zero_le_one (div_nonneg (by linarith) hL.le)
    refine mul_nonneg (mul_nonneg hA hx2.le) ?_
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact div_nonneg (Ifun_nonneg hx1 hyR0 hlogy (by linarith) hlzN) (by linarith)
    · exact div_nonneg (Ifun_nonneg hx1 hyR0 hlogy (by linarith) hlyN) (by linarith)
    · exact mul_nonneg (div_nonneg (by norm_num) hlzR.le)
        (Ifun_nonneg hx1 hyR0 hlogy hzR0 hlz3)
    · apply Finset.sum_nonneg
      intro p hp
      have hpI := (Finset.mem_filter.1 hp).1
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hpI).1
      have hpx : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hpI).2
      have hs := mul_sqrt_div_le_free hp1 hpx
      have hfl : ((⌊Real.sqrt ((N : ℝ) / (p : ℝ))⌋₊ : ℕ) : ℝ)
          ≤ Real.sqrt ((N : ℝ) / (p : ℝ)) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      have hb1 : 0 ≤ hbjs (N : ℝ) (p : ℝ) (↑(⌊Real.sqrt ((N : ℝ) / (p : ℝ))⌋₊)) :=
        hbjs_nonneg_free (mul_nonneg (by linarith) (Nat.cast_nonneg _))
          ((mul_le_mul_of_nonneg_left hfl (by linarith)).trans hs)
      have hb2 : 0 ≤ hbjs (N : ℝ) (p : ℝ) (Real.sqrt ((N : ℝ) / (p : ℝ))) :=
        hbjs_nonneg_free (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hs
      have hlyR : 0 < Real.log yR := Real.log_pos (by linarith)
      exact mul_nonneg (div_nonneg zero_le_one (by linarith))
        (add_nonneg (div_nonneg hb1 (Nat.cast_nonneg _))
          (mul_nonneg (div_nonneg (by norm_num) hlyR.le) hb2))

end Salt.Goldbach

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Goldbach.goldBVSum_isFree Salt.Goldbach.goldBVSum_W_isFree
  Salt.Goldbach.goldA2_hBVagg_W_isFree Salt.Goldbach.goldTripleSum_le_cbar_final_isFree
