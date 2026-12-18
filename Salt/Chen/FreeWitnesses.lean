/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Chen.BVSum
import Salt.Chen.TripleCount
import Salt.Chen.TwinA1W
import Salt.Chen.TwinA2W
import Salt.Chen.WeightedCount
import Salt.Chen.CountFinal

/-!
# The `free` class of `Salt/Chen`, driven by the kernel (O114)

`scripts/free_constants_baseline.tsv` lists the statements whose real constant is their last
quantifier, and a reader gave each a class. The class `free` says the unbounded constant stands
on the slack side of the statement's one inequality, or its size can make the antecedent false,
so the WITNESS ALONE satisfies the statement.

Each theorem `<name>_isFree` below has EXACTLY the landed statement's type
(`type_of% @<name>`) and a proof that never names the landed theorem nor any bound on the
statement's left side (`rosserRemainder`, `tripleSum`): it picks the witness and uses only the
statement's own hypotheses and the signs of the objects (`cbar_pos`, `Ifun_nonneg`, and the
sign helpers below). So the statement, as written, says nothing its hypotheses do not.

| statement | the witness that satisfies it alone |
|---|---|
| `twinA1_hBV` | `B = √x / log log x`: the level antecedent fails, as `Q·D ≥ 1` |
| `twinA1_hBV_W` | the same `B`: `Qm·(Qlev·D) ≥ 1` |
| `twinA2_hBVagg_W` | the same `B`: `Qm·(Qlev·(Dtot + y)) ≥ 1` |
| `triple_count_le` | a large `K`: its multiplier `(3/λ)(x/2)/λ·M₁M₂` is positive |
| `tripleSum_le_cbar_final` | a large `K`: its multiplier carries `(c̄/2)·x/log x > 0` |

A FINDING, not a witness: `tripleSum_le_weighted_pairSum` and its sharp twin
`tripleSum_le_weighted_pairSum'` are NOT satisfied by their witness alone. The multiplier of `K`
is the weighted pair sum, and it is `0` at an admitted point
(`weightedPairSum_multiplier_vanishes_free`), where the statement is its content.

The helpers state no `∃`: a helper of the free shape would itself be a new baseline line.
-/

open Filter

namespace Salt.Chen

/-- `1 < log x` for `x ≥ 4`. -/
theorem one_lt_log_of_four_le_free {x : ℝ} (hx : 4 ≤ x) : 1 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- For `x ≥ 4`, `√x < (log x) ^ (√x / log (log x))`, as
`(log x)^B = exp (B · log log x) ≥ 1 + B · log log x`. -/
theorem sqrt_lt_log_rpow_free {x : ℝ} (hx : 4 ≤ x) :
    Real.sqrt x < Real.log x ^ (Real.sqrt x / Real.log (Real.log x)) := by
  have hL1 := one_lt_log_of_four_le_free hx
  have hLL : 0 < Real.log (Real.log x) := Real.log_pos hL1
  rw [Real.rpow_def_of_pos (by linarith)]
  have h := Real.add_one_le_exp (Real.log (Real.log x) * (Real.sqrt x / Real.log (Real.log x)))
  have he : Real.log (Real.log x) * (Real.sqrt x / Real.log (Real.log x)) = Real.sqrt x := by
    field_simp
  rw [he] at h ⊢
  linarith

/-- The witness `B = √x / log log x` is nonnegative for `x ≥ 4`. -/
theorem level_exponent_nonneg_free {x : ℕ} (hx : 4 ≤ x) :
    0 ≤ Real.sqrt (x : ℝ) / Real.log (Real.log x) := by
  have hx' : (4 : ℝ) ≤ x := by exact_mod_cast hx
  exact div_nonneg (Real.sqrt_nonneg _) (Real.log_pos (one_lt_log_of_four_le_free hx')).le

/-- At the witness `B = √x / log log x`, no `M ≥ 1` satisfies the level antecedent
`M ≤ √x/(log x)^B`. -/
theorem level_false_free {x : ℕ} (hx : 4 ≤ x) {M : ℝ} (hM : 1 ≤ M) :
    ¬ M ≤ Real.sqrt (x : ℝ) / Real.log x ^ (Real.sqrt (x : ℝ) / Real.log (Real.log x)) := by
  have hx' : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have h := sqrt_lt_log_rpow_free hx'
  have hpos : 0 < Real.log x ^ (Real.sqrt (x : ℝ) / Real.log (Real.log x)) :=
    lt_of_le_of_lt (Real.sqrt_nonneg _) h
  have hlt :
      Real.sqrt (x : ℝ) / Real.log x ^ (Real.sqrt (x : ℝ) / Real.log (Real.log x)) < 1 :=
    (div_lt_one hpos).2 h
  intro hle
  linarith

/-- `twinA1_hBV` (BVSum.lean) is satisfied by its witnesses alone. -/
theorem twinA1_hBV_isFree : type_of% @twinA1_hBV := by
  intro x z D P ε Q hP hPodd hPz hPlow hx hε hw0 hwz hQ hD
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact ⟨_, 0, level_exponent_nonneg_free hx, le_rfl,
    fun hlev => absurd hlev (level_false_free hx (one_le_mul_of_one_le_of_one_le hQ hD'))⟩

/-- `twinA1_hBV_W` (TwinA1W.lean) is satisfied by its witnesses alone. -/
theorem twinA1_hBV_W_isFree : type_of% @twinA1_hBV_W := by
  intro Qm a x z D P ε Qlev hP hPodd hPz hPlow hx hε hw0 hwz hQm1 hQmP hQma hQlev hD
  have hQm' : (1 : ℝ) ≤ (Qm : ℝ) := by exact_mod_cast hQm1
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact ⟨_, 0, level_exponent_nonneg_free hx, le_rfl,
    fun hlev => absurd hlev (level_false_free hx
      (one_le_mul_of_one_le_of_one_le hQm' (one_le_mul_of_one_le_of_one_le hQlev hD')))⟩

/-- `twinA2_hBVagg_W` (TwinA2W.lean) is satisfied by its witnesses alone. -/
theorem twinA2_hBVagg_W_isFree : type_of% @twinA2_hBVagg_W := by
  intro Qm a x z y Dtot P ε Qlev hP hPodd hPz hPlow hx hz3 hε hw0 hwz hQm1 hQmP hQma hQmPr
    hQlev hD1
  have hQm' : (1 : ℝ) ≤ (Qm : ℝ) := by exact_mod_cast hQm1
  have hD' : (1 : ℝ) ≤ (Dtot : ℝ) + (y : ℝ) := by
    have : (1 : ℝ) ≤ (Dtot : ℝ) := by exact_mod_cast hD1
    have : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    linarith
  exact ⟨_, 0, level_exponent_nonneg_free hx, le_rfl,
    fun hlev => absurd hlev (level_false_free hx
      (one_le_mul_of_one_le_of_one_le hQm' (one_le_mul_of_one_le_of_one_le hQlev hD')))⟩

/-- `triple_count_le` (TripleCount.lean) is satisfied by its witness alone: the multiplier of
`K` is `(3/λ)·(x/2)/λ·M₁M₂ > 0`, so a large `K` puts the right side above `tripleSum`. -/
theorem triple_count_le_isFree : type_of% @triple_count_le := by
  intro x z y hz2 hzy hy1 hysx hLval3
  have hL3 : (3 : ℝ) ≤ (Lval x y : ℝ) := by exact_mod_cast hLval3
  have hlam : 0 < Real.log (Lval x y) := Real.log_pos (by linarith)
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp [Lval] at hLval3
    · exact h
  have hxR : (0 : ℝ) < (x : ℝ) / 2 := by positivity
  have hz : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
  have hzyR : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hzy
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hy1R : (2 : ℝ) ≤ (y : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
    linarith
  have hly : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
  have hM1 : 0 < Real.log (Real.log ((y : ℝ) + 1) / Real.log z) + 19 / Real.log z := by
    have hle : Real.log z ≤ Real.log ((y : ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have h0 : 0 ≤ Real.log (Real.log ((y : ℝ) + 1) / Real.log z) :=
      Real.log_nonneg ((one_le_div hlz).2 hle)
    have h19 : 0 < 19 / Real.log z := div_pos (by norm_num) hlz
    linarith
  have hM2 : 0 < Real.log (Real.log (Real.sqrt x + 1) / Real.log ((y : ℝ) + 1))
      + 19 / Real.log ((y : ℝ) + 1) := by
    have hle : Real.log ((y : ℝ) + 1) ≤ Real.log (Real.sqrt x + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    have h0 : 0 ≤ Real.log (Real.log (Real.sqrt x + 1) / Real.log ((y : ℝ) + 1)) :=
      Real.log_nonneg ((one_le_div hly).2 hle)
    have h19 : 0 < 19 / Real.log ((y : ℝ) + 1) := div_pos (by norm_num) hly
    linarith
  refine Filter.Eventually.exists (f := atTop) ?_
  refine (eventually_ge_atTop 0).and ?_
  refine Filter.Tendsto.eventually_ge_atTop ?_ _
  apply Filter.tendsto_atTop_add_const_right
  apply Filter.Tendsto.atTop_mul_const (mul_pos hM1 hM2)
  apply Filter.Tendsto.atTop_div_const hlam
  apply Filter.Tendsto.atTop_mul_const hxR
  apply Filter.tendsto_atTop_add_const_left
  apply Filter.Tendsto.atTop_div_const hlam
  exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id

/-- `hbjs N p t = (log (N/(p t)))⁻¹ ≥ 0` when `0 ≤ p t ≤ N`
(at `p t = 0` it is `(log 0)⁻¹ = 0`). -/
theorem hbjs_nonneg_free {N p t : ℝ} (hpt0 : 0 ≤ p * t) (hpt : p * t ≤ N) :
    0 ≤ hbjs N p t := by
  unfold hbjs
  rcases hpt0.eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero, inv_zero]
  · exact inv_nonneg.2 (Real.log_nonneg ((one_le_div h).2 hpt))

/-- For `1 ≤ p ≤ N`, `p · √(N/p) ≤ N`. -/
theorem mul_sqrt_div_le_free {N p : ℝ} (hp : 1 ≤ p) (hpN : p ≤ N) :
    p * Real.sqrt (N / p) ≤ N := by
  have hp0 : 0 < p := by linarith
  have hu : 1 ≤ N / p := (one_le_div hp0).2 hpN
  have h1 : Real.sqrt (N / p) ≤ N / p := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  calc p * Real.sqrt (N / p) ≤ p * (N / p) := mul_le_mul_of_nonneg_left h1 hp0.le
    _ = N := by field_simp

/-- `tripleSum_le_cbar_final` (CountFinal.lean) is satisfied by its witness alone: the
multiplier of `K` is `(3/L₀)(1 + W₀)·((c̄/2)·x/log x + (x/2)·[corrections])`. Its first term is
positive (`cbar_pos`, `x > 1`) and the corrections are nonnegative (`Ifun_nonneg` at `zN`, `yN`,
`zR`; `hbjs ≥ 0` on `S1set`), so a large `K` puts the right side above `tripleSum`. -/
theorem tripleSum_le_cbar_final_isFree : type_of% @tripleSum_le_cbar_final := by
  intro x zN yN zR yR hx1 hzR2 hzRyR hlogz hlogy hzN_le hzN_ge hyN_le hyN_ge hLval4
  have hL : 0 < Real.log (Lval x yN) := by linarith
  have hL1 : 1 ≤ Lval x yN := by
    rcases Nat.eq_zero_or_pos (Lval x yN) with h | h
    · rw [h, Nat.cast_zero, Real.log_zero] at hLval4; norm_num at hLval4
    · exact h
  have hW : 0 < 1 + 4 * Real.log 2 / Real.log (2 * (Lval x yN : ℝ)) := by
    have h2L : (1 : ℝ) ≤ 2 * (Lval x yN : ℝ) := by
      have : (1 : ℝ) ≤ (Lval x yN : ℝ) := by exact_mod_cast hL1
      linarith
    have : 0 ≤ 4 * Real.log 2 / Real.log (2 * (Lval x yN : ℝ)) :=
      div_nonneg (by positivity) (Real.log_nonneg h2L)
    linarith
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
  apply Filter.tendsto_atTop_add_right_of_le' atTop 0
  · apply Filter.Tendsto.atTop_mul_const hxl
    apply Filter.Tendsto.atTop_mul_const hc
    apply Filter.Tendsto.atTop_mul_const hW
    apply Filter.tendsto_atTop_add_const_left
    apply Filter.Tendsto.atTop_div_const hL
    exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
  · filter_upwards [eventually_ge_atTop 0] with K hK
    have hA : 0 ≤ 1 + 3 * K / Real.log (Lval x yN) :=
      add_nonneg zero_le_one (div_nonneg (by linarith) hL.le)
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA hW.le) hx2.le) ?_)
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

/-- `weightedPairSum x z y = 0` when `y < z`: `pairSet x z y` asks `z ≤ p₁ ≤ y`. -/
theorem weightedPairSum_eq_zero_of_lt_free {x z y : ℕ} (h : y < z) :
    weightedPairSum x z y = 0 := by
  unfold weightedPairSum
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hq).2
  omega

/-- `weightedPairSum' x z y = 0` when `y < z`: `pairSet' x z y` asks `z ≤ p₁ ≤ y`. -/
theorem weightedPairSum'_eq_zero_of_lt_free {x z y : ℕ} (h : y < z) :
    weightedPairSum' x z y = 0 := by
  unfold weightedPairSum'
  apply Finset.sum_eq_zero
  intro q hq
  obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hq).2
  omega

/-- **FINDING: the class `free` does not hold for `tripleSum_le_weighted_pairSum` and its sharp
twin `tripleSum_le_weighted_pairSum'`.** Their one conclusion is
`tripleSum ≤ (1 + 3K/L₀)(1 + W₀)(x/2)·P + |pairSet|/L₀` with `P` the weighted pair sum, so the
witness `K` reaches the slack side only through `P`. At an admitted point `P = 0`: `x = 120²`,
`z = 2 > y = 1` meets the one hypothesis `4 ≤ log (Lval x y)` (`Lval = 60`), `pairSet` and
`pairSet'` are empty, and the statement there reads `tripleSum x 2 1 ≤ 0`, which no choice of `K`
helps: there it is the statement's content. -/
theorem weightedPairSum_multiplier_vanishes_free :
    4 ≤ Real.log (Lval (120 * 120) 1) ∧ weightedPairSum (120 * 120) 2 1 = 0
      ∧ weightedPairSum' (120 * 120) 2 1 = 0 := by
  have hL : Lval (120 * 120) 1 = 60 := by
    simp only [Lval, Nat.sqrt_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hL, Real.le_log_iff_exp_le (by norm_num)]
    have he : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    have h1 := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h1.le 4
      _ ≤ 60 := by norm_num
  · exact weightedPairSum_eq_zero_of_lt_free (by norm_num)
  · exact weightedPairSum'_eq_zero_of_lt_free (by norm_num)

end Salt.Chen

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.Chen.twinA1_hBV_isFree Salt.Chen.twinA1_hBV_W_isFree
  Salt.Chen.twinA2_hBVagg_W_isFree Salt.Chen.triple_count_le_isFree
  Salt.Chen.tripleSum_le_cbar_final_isFree Salt.Chen.weightedPairSum_multiplier_vanishes_free
