/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Chen.FreeWitnesses
import Salt.Chen.CountW

/-!
# The nested `free` line of `Salt/Chen/CountW`, driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists `tripleSum_le_cbar_final_W` as `nested` and `free`:
its constant `K` is the innermost `∃` under a `∀`. The class says the WITNESS ALONE satisfies the
statement.

The outer witnesses are `Ksw = 1` and `N₀ = 0`. Inside, `K` enters through `(1 + 3K/L₀)`, which
multiplies `(1 + W₀)·(c̄/2)·x/log x > 0` plus nonnegative corrections, all divided by
`φ(Q) > 0` (`0 < Q`), beside a tail that does not depend on `K`. So a large `K` puts the right
side above `tripleSumW`, as in `tripleSum_le_cbar_final_isFree` (`Salt.Chen.FreeWitnesses`),
whose sign helpers this file reuses. The theorem `tripleSum_le_cbar_final_W_isFree` has EXACTLY
the landed statement's type (`type_of% @tripleSum_le_cbar_final_W`) and a proof that never names
the landed theorem nor any bound on `tripleSumW`.
-/

open Filter

namespace Salt.Chen

/-- `tripleSum_le_cbar_final_W` (CountW.lean) is satisfied by its witnesses alone. -/
theorem tripleSum_le_cbar_final_W_isFree : type_of% @tripleSum_le_cbar_final_W := by
  intro A C hA hC
  refine ⟨1, 0, one_pos, ?_⟩
  intro Q a x zN yN zR yR hQ hQa hQp hL3 hN0 hQC hx1 hzR2 hzRyR hlogz hlogy hzN_le hzN_ge
    hyN_le hyN_ge hLval4
  have hL : 0 < Real.log (Lval x yN) := by linarith
  have hW : 0 < 1 + 4 * Real.log 2 / Real.log (2 * (Lval x yN : ℝ)) := by
    have h2L : (1 : ℝ) ≤ 2 * (Lval x yN : ℝ) := by
      have : (3 : ℝ) ≤ (Lval x yN : ℝ) := by exact_mod_cast hL3
      linarith
    have : 0 ≤ 4 * Real.log 2 / Real.log (2 * (Lval x yN : ℝ)) :=
      div_nonneg (by positivity) (Real.log_nonneg h2L)
    linarith
  have hφ : (0 : ℝ) < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hQ
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hxl : 0 < (x : ℝ) / Real.log x := div_pos (by linarith) hlx
  have hx2 : 0 < (x : ℝ) / 2 := by linarith
  have hc : 0 < cbar / 2 := by have := cbar_pos; linarith
  have hyR0 : 0 < yR := by linarith
  have hzR0 : 0 < zR := by linarith
  have hlzR : 0 < Real.log zR := Real.log_pos (by linarith)
  have hlz3 : Real.log zR ≤ Real.log x / 3 := by rw [hlogz]; linarith
  have hlzN : Real.log (zN : ℝ) ≤ Real.log x / 3 :=
    (Real.log_le_log (by linarith) hzN_le).trans hlz3
  have hlyN : Real.log (yN : ℝ) ≤ Real.log x / 3 := by
    rw [← hlogy]; exact Real.log_le_log (by linarith) hyN_le
  refine Filter.Eventually.exists (f := atTop) ?_
  refine (eventually_ge_atTop 0).and ?_
  refine Filter.Tendsto.eventually_ge_atTop ?_ _
  apply Filter.tendsto_atTop_add_const_right
  apply Filter.Tendsto.atTop_div_const hφ
  apply Filter.tendsto_atTop_add_right_of_le' atTop 0
  · apply Filter.Tendsto.atTop_mul_const hxl
    apply Filter.Tendsto.atTop_mul_const hc
    apply Filter.Tendsto.atTop_mul_const hW
    apply Filter.tendsto_atTop_add_const_left
    apply Filter.Tendsto.atTop_div_const hL
    exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
  · filter_upwards [eventually_ge_atTop 0] with K hK
    have hA0 : 0 ≤ 1 + 3 * K / Real.log (Lval x yN) :=
      add_nonneg zero_le_one (div_nonneg (by linarith) hL.le)
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA0 hW.le) hx2.le) ?_)
      (div_nonneg (Nat.cast_nonneg _) hL.le)
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact div_nonneg (Ifun_nonneg hx1 hyR0 hlogy (by linarith) hlzN) (by linarith)
    · exact div_nonneg (Ifun_nonneg hx1 hyR0 hlogy (by linarith) hlyN) (by linarith)
    · exact mul_nonneg (div_nonneg (by norm_num) hlzR.le)
        (Ifun_nonneg hx1 hyR0 hlogy hzR0 hlz3)
    · apply Finset.sum_nonneg
      intro p hp
      have hpI := (Finset.mem_filter.1 hp).1
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hpI).1
      have hpx : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hpI).2
      have hs := mul_sqrt_div_le_free hp1 hpx
      have hfl : ((⌊Real.sqrt ((x : ℝ) / (p : ℝ))⌋₊ : ℕ) : ℝ)
          ≤ Real.sqrt ((x : ℝ) / (p : ℝ)) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      have hb1 : 0 ≤ hbjs (x : ℝ) (p : ℝ) (↑(⌊Real.sqrt ((x : ℝ) / (p : ℝ))⌋₊)) :=
        hbjs_nonneg_free (mul_nonneg (by linarith) (Nat.cast_nonneg _))
          ((mul_le_mul_of_nonneg_left hfl (by linarith)).trans hs)
      have hb2 : 0 ≤ hbjs (x : ℝ) (p : ℝ) (Real.sqrt ((x : ℝ) / (p : ℝ))) :=
        hbjs_nonneg_free (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hs
      have hlyR : 0 < Real.log yR := Real.log_pos (by linarith)
      exact mul_nonneg (div_nonneg zero_le_one (by linarith))
        (add_nonneg (div_nonneg hb1 (Nat.cast_nonneg _))
          (mul_nonneg (div_nonneg (by norm_num) hlyR.le) hb2))

end Salt.Chen

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Chen.tripleSum_le_cbar_final_W_isFree
