/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.Mertens.Third
import Salt.MR.DoorFrame
import Salt.MR.M4T0Discharge

/-!
# The `T₀`-free door register is empty at a non-tiny `Ccc` (O114)

`DoorRowCarriedT0` (`M4T0Discharge`) carries four conjuncts that cannot hold together once
`Kbox ≥ 0` and `Ccc ≥ 10⁻⁸`, at ANY instance `(q, χ, M, X_d, j, B)` and any other constant. With
`Λ = log log X`:

1. the `ε`-window `0 ≤ ε ≤ θ₂₉₃ − 1/500`, `8640 ≤ (log X)^ε` forces `Λ ≥ 6300`;
2. the row sum `5760·(a2RowsSum M X_d + Ccc·(2/M)) ≤ (log X)^{−1/500}` forces
   `11520·Ccc ≤ M·e^{−Λ/500}` (`a2RowsSum ≥ 0`; `M ≥ 1` because `1 < 𝒫₂` fails at `M = 0`);
3. the mask `∑_{i ∈ {1,2}} ∑_{p ∈ blockWindowPrimes 𝒫ᵢ 𝒬Kᵢ X} 1/p ≤ Dmask` holds both door windows
   whole (`𝒬K₂ ≤ X_d = X`), and sharp Mertens-2 (`mertens_second_sharp_real`) prices them at
   `log M` and `log 4M` up to `1/2` each (`log 𝒬Kᵢ / log 𝒫ᵢ = i²M`), so `Dmask ≥ 2·log M`;
4. `DoorRowT0Gates`' `700`-threshold gives `Dmask ≤ Λ/700 − 4 − Kbox`, so `M ≤ e^{Λ/1400 − 2}`.

Then `11520·Ccc ≤ e^{Λ/1400 − 2 − Λ/500} ≤ e^{−10} < 1/8681`, against `Ccc ≥ 10⁻⁸`.

The base register `DoorRowCarried` is not touched: its mask floor's factor is `32`, not `700`.
-/

open Salt.Mertens

namespace Salt.MR.T0Empty


/-- The block window holds every prime of `(P, Q]` once `Q ≤ X`, so its reciprocal sum is at least
`S(Q) − S(P)`. -/
theorem sPartial_sub_le_blockWindow {P Q : ℕ} {X : ℝ} (hPQ : P ≤ Q) (hQX : (Q : ℝ) ≤ X) :
    SPartial (Q : ℝ) - SPartial (P : ℝ) ≤ ∑ p ∈ blockWindowPrimes P Q X, (1 : ℝ) / p := by
  set A := (Finset.range (Q + 1)).filter Nat.Prime with hA
  set B := (Finset.range (P + 1)).filter Nat.Prime with hB
  have hSQ : SPartial (Q : ℝ) = ∑ p ∈ A, (1 : ℝ) / p := by
    rw [SPartial, Nat.floor_natCast]
  have hSP : SPartial (P : ℝ) = ∑ p ∈ B, (1 : ℝ) / p := by
    rw [SPartial, Nat.floor_natCast]
  have hBA : B ⊆ A := by
    intro x hx
    simp only [hA, hB, Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hdiff : SPartial (Q : ℝ) - SPartial (P : ℝ) = ∑ p ∈ A \ B, (1 : ℝ) / p := by
    rw [hSQ, hSP, ← Finset.sum_sdiff hBA]
    ring
  rw [hdiff]
  have hQfl : Q ≤ ⌊X⌋₊ := Nat.le_floor hQX
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [hA, hB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, not_and] at hx
    have hxP : P < x := by
      by_contra h
      exact hx.2 (by omega) hx.1.2
    simp only [blockWindowPrimes, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega, hx.1.2⟩, by omega, by omega⟩
  · intro x _ _
    positivity

/-- Sharp Mertens-2 twice: `S(Q) − S(P) ≥ loglog Q − loglog P − 12/log Q − 12/log P`. -/
theorem sPartial_sub_ge {P Q : ℝ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) :
    Real.log (Real.log Q) - Real.log (Real.log P) - 12 / Real.log Q - 12 / Real.log P
      ≤ SPartial Q - SPartial P := by
  have h1 := mertens_second_sharp_real hQ
  have h2 := mertens_second_sharp_real hP
  rw [abs_le] at h1 h2
  linarith [h1.1, h2.2]

/-- At powers of two, `loglog 2^(r·e) − loglog 2^e = log r`. -/
theorem loglog_two_pow_sub {e r : ℕ} (he : 1 ≤ e) (hr : 1 ≤ r) :
    Real.log (Real.log (((2 ^ (r * e) : ℕ) : ℝ))) - Real.log (Real.log (((2 ^ e : ℕ) : ℝ)))
      = Real.log r := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  push_cast
  rw [Real.log_pow, Real.log_pow]
  push_cast
  rw [show (r : ℝ) * e * Real.log 2 = r * (e * Real.log 2) by ring,
    Real.log_mul hr'.ne' (by positivity)]
  ring

/-- `log 2^e ≥ 48` once `e ≥ 70`. -/
theorem log_two_pow_ge {e : ℕ} (he : 70 ≤ e) : (48 : ℝ) ≤ Real.log (((2 ^ e : ℕ) : ℝ)) := by
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have he' : (70 : ℝ) ≤ e := by exact_mod_cast he
  push_cast
  rw [Real.log_pow]
  nlinarith

/-- One window: `Σ_{p ∈ BWP 2^e 2^(r·e) X} 1/p ≥ log r − 1/2` when `e ≥ 70`, `r ≥ 1` and
`2^(r·e) ≤ X`. -/
theorem blockWindow_ge_log {e r : ℕ} {X : ℝ} (he : 70 ≤ e) (hr : 1 ≤ r)
    (hQX : (((2 ^ (r * e) : ℕ)) : ℝ) ≤ X) :
    Real.log r - 1 / 2 ≤ ∑ p ∈ blockWindowPrimes (2 ^ e) (2 ^ (r * e)) X, (1 : ℝ) / p := by
  have he1 : 1 ≤ e := by omega
  have hre : 70 ≤ r * e := le_trans he (Nat.le_mul_of_pos_left e hr)
  have hPQ : 2 ^ e ≤ 2 ^ (r * e) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left e hr)
  have hwin := sPartial_sub_le_blockWindow (X := X) hPQ (by exact_mod_cast hQX)
  have hP2 : (2 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
    exact_mod_cast this
  have hQ2 : (2 : ℝ) ≤ ((2 ^ (r * e) : ℕ) : ℝ) := le_trans hP2 (by exact_mod_cast hPQ)
  have hm := sPartial_sub_ge hP2 hQ2
  have hlr := loglog_two_pow_sub he1 hr
  have hlP := log_two_pow_ge he
  have hlQ := log_two_pow_ge hre
  have hq1 : 12 / Real.log (((2 ^ (r * e) : ℕ) : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hq2 : 12 / Real.log (((2 ^ e : ℕ) : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- `θ₂₉₃ ≤ 1/500 + 1/700`. -/
theorem theta293_le : theta293 ≤ 1 / 500 + 1 / 700 := by
  have he := Real.exp_one_gt_d9
  unfold theta293
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `exp 9 < 8640`. -/
theorem exp_nine_lt : Real.exp 9 < 8640 := by
  have he := Real.exp_one_lt_d9
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hpow : Real.exp 1 ^ 9 < (2.7182818286 : ℝ) ^ 9 := pow_lt_pow_left₀ he h0 (by norm_num)
  rw [Real.exp_one_pow] at hpow
  have : (2.7182818286 : ℝ) ^ 9 < 8640 := by norm_num
  push_cast at hpow
  linarith

/-- `8681 < exp 10`. -/
theorem exp_ten_gt : (8681 : ℝ) < Real.exp 10 := by
  have he := Real.exp_one_gt_d9
  have h0 : (0 : ℝ) ≤ 2.7182818283 := by norm_num
  have hpow : (2.7182818283 : ℝ) ^ 10 < Real.exp 1 ^ 10 := pow_lt_pow_left₀ he h0 (by norm_num)
  rw [Real.exp_one_pow] at hpow
  have : (8681 : ℝ) < (2.7182818283 : ℝ) ^ 10 := by norm_num
  push_cast at hpow
  linarith

/-- THE CORE: the ε-window, the 700 gate, the two Mertens windows and row 96 cannot hold
together once `Kbox ≥ 0` and `Ccc ≥ 10⁻⁸`. `Λ` is `loglog X`; the two rpow's are taken in their
`exp` form. -/
theorem t0_core_false {Λ ε Dmask Kbox Ccc a2 M q S1 S2 : ℝ}
    (hε0 : 0 ≤ ε) (hεθ : ε ≤ theta293 - 1 / 500) (hε : (8640 : ℝ) ≤ Real.exp (Λ * ε))
    (hM : 1 ≤ M) (hS1 : Real.log M - 1 / 2 ≤ S1) (hS2 : Real.log (4 * M) - 1 / 2 ≤ S2)
    (hD : S1 + S2 ≤ Dmask)
    (hgate : 700 * ((5 / 4) * Real.log Λ + (3 / 4) * Real.log q + q + (Kbox + (Dmask + 4))) ≤ Λ)
    (hq : 0 ≤ q) (hlq : 0 ≤ Real.log q)
    (hrow : 5760 * (a2 + Ccc * (2 / M)) ≤ Real.exp (Λ * (-(1 : ℝ) / 500)))
    (ha2 : 0 ≤ a2) (hK : 0 ≤ Kbox) (hC : 1 / 10 ^ 8 ≤ Ccc) : False := by
  -- the ε-window floor: Λ ≥ 6300
  have hε7 : ε ≤ 1 / 700 := by have := theta293_le; linarith
  have h9 : 9 < Λ * ε := by
    have h := lt_of_lt_of_le exp_nine_lt hε
    exact Real.exp_lt_exp.1 h
  have hΛ : 6300 ≤ Λ := by
    rcases le_or_gt 6300 Λ with h | hlt
    · exact h
    · rcases le_or_gt 0 Λ with hΛ0 | hΛ0
      · nlinarith [mul_nonneg hε0 (sub_nonneg.2 hlt.le)]
      · nlinarith
  -- the two windows: Dmask ≥ 2 log M
  have hM0 : 0 < M := by linarith
  have hl4 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hlog4M : Real.log (4 * M) = Real.log 4 + Real.log M := Real.log_mul (by norm_num) hM0.ne'
  have hDm : 2 * Real.log M ≤ Dmask := by linarith
  -- the 700 gate: Dmask ≤ Λ/700 − 4
  have hlΛ : 0 ≤ Real.log Λ := Real.log_nonneg (by linarith)
  have hDu : Dmask ≤ Λ / 700 - 4 := by nlinarith
  have hlogM : Real.log M ≤ Λ / 1400 - 2 := by linarith
  have hMexp : M ≤ Real.exp (Λ / 1400 - 2) := by
    rwa [← Real.log_le_iff_le_exp hM0]
  -- row 96: 11520·Ccc ≤ M·exp(−Λ/500)
  have hrow' : Ccc * (2 / M) * 5760 ≤ Real.exp (Λ * (-(1 : ℝ) / 500)) := by nlinarith
  have hC11 : 11520 * Ccc ≤ M * Real.exp (Λ * (-(1 : ℝ) / 500)) := by
    have h2 : Ccc * (2 / M) * 5760 = 11520 * Ccc / M := by field_simp; ring
    rw [h2, div_le_iff₀ hM0] at hrow'
    linarith
  have hprod : M * Real.exp (Λ * (-(1 : ℝ) / 500))
      ≤ Real.exp (Λ / 1400 - 2) * Real.exp (Λ * (-(1 : ℝ) / 500)) :=
    mul_le_mul_of_nonneg_right hMexp (Real.exp_pos _).le
  rw [← Real.exp_add] at hprod
  have hexp : Real.exp (Λ / 1400 - 2 + Λ * (-(1 : ℝ) / 500)) ≤ Real.exp (-10) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hten : Real.exp (-10) < 1 / 8681 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) exp_ten_gt
  have : 11520 * (1 / 10 ^ 8 : ℝ) ≤ 11520 * Ccc := by linarith
  norm_num at this hten
  linarith

/-- **THE GLUE**: the register's own conjuncts, as they are spelled, give `t0_core_false`'s
inputs. -/
theorem t0_from_parts {M : ℕ} {X ε Dmask Kbox Ccc a2 : ℝ} {q : ℕ}
    (hlogX : Real.exp 2 ≤ Real.log X)
    (hQ2X : ((calQK (Adoor M) (3072 * M) M 2 : ℕ) : ℝ) ≤ X)
    (hP2 : (1 : ℝ) < ((calP (Adoor M) (3072 * M) 2 : ℕ) : ℝ))
    (hε0 : (0 : ℝ) ≤ ε) (hεθ : ε ≤ theta293 - 1 / 500) (hε : (8640 : ℝ) ≤ (Real.log X) ^ ε)
    (hmask : ∀ 𝒥 ∈ (Finset.Icc 1 2).powerset,
      (∑ i ∈ 𝒥, ∑ p ∈ blockWindowPrimes (calP (Adoor M) (3072 * M) i)
          (calQK (Adoor M) (3072 * M) M i) X, (1 : ℝ) / (p : ℝ)) ≤ Dmask)
    (hgate : 700 * ((5 / 4) * Real.log (Real.log (Real.log X)) + (3 / 4) * Real.log (q : ℝ)
        + (q : ℝ) + (Kbox + (Dmask + 4))) ≤ Real.log (Real.log X))
    (hrow : 5760 * (a2 + Ccc * (2 / (M : ℝ))) ≤ (Real.log X) ^ (-(1 : ℝ) / 500))
    (ha2 : 0 ≤ a2) (hK : 0 ≤ Kbox) (hC : 1 / 10 ^ 8 ≤ Ccc) : False := by
  -- `M ≥ 1`: at `M = 0` the level-2 ladder point is `𝒫₂ = 2^0 = 1`
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0
      simp [calP, calE] at hP2
    · exact h0
  -- the ladder exponents
  have hA : 70 ≤ Adoor M := by
    unfold Adoor
    have : 1 ≤ Nat.log 2 M + 1 := by omega
    calc 70 ≤ 2 ^ 36 := by norm_num
      _ ≤ 2 ^ 36 * (Nat.log 2 M + 1) := Nat.le_mul_of_pos_right _ this
  have he1 : calE (Adoor M) (3072 * M) 1 = Adoor M := by simp [calE]
  have he2 : calE (Adoor M) (3072 * M) 2 = Adoor M * (3072 * M) * 4 := by
    simp only [calE]
    norm_num [Nat.factorial]
  have hAA : Adoor M ≤ Adoor M * (3072 * M) * 4 := by
    calc Adoor M = Adoor M * 1 * 1 := by ring
      _ ≤ Adoor M * (3072 * M) * 4 := by gcongr <;> omega
  have he1' : 70 ≤ calE (Adoor M) (3072 * M) 1 := by rw [he1]; exact hA
  have he2' : 70 ≤ calE (Adoor M) (3072 * M) 2 := by rw [he2]; exact le_trans hA hAA
  -- both windows sit below `X`
  have hQ12 : calQK (Adoor M) (3072 * M) M 1 ≤ calQK (Adoor M) (3072 * M) M 2 := by
    unfold calQK
    apply Nat.pow_le_pow_right (by norm_num)
    rw [he1, he2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right M (by norm_num)) hAA
  have hQ1X : ((calQK (Adoor M) (3072 * M) M 1 : ℕ) : ℝ) ≤ X :=
    le_trans (by exact_mod_cast hQ12) hQ2X
  -- the two Mertens windows
  have hW1 := blockWindow_ge_log (X := X) he1' (show 1 ≤ 1 ^ 2 * M by omega) hQ1X
  have hW2 := blockWindow_ge_log (X := X) he2' (show 1 ≤ 2 ^ 2 * M by omega) hQ2X
  have hS := hmask _ (Finset.mem_powerset_self _)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by norm_num)] at hS
  have hc1 : Real.log (((1 ^ 2 * M : ℕ)) : ℝ) = Real.log (M : ℝ) := by push_cast; norm_num
  have hc2 : Real.log (((2 ^ 2 * M : ℕ)) : ℝ) = Real.log (4 * (M : ℝ)) := by push_cast; norm_num
  rw [hc1] at hW1
  rw [hc2] at hW2
  -- the two `rpow`s in their `exp` form, at `Λ = log log X`
  have hlX : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos 2) hlogX
  rw [Real.rpow_def_of_pos hlX] at hε hrow
  exact t0_core_false (Λ := Real.log (Real.log X)) (M := (M : ℝ)) (q := (q : ℝ))
    hε0 hεθ hε (by exact_mod_cast hM1) hW1 hW2 hS hgate (Nat.cast_nonneg q)
    (Real.log_natCast_nonneg q) hrow ha2 hK hC


/-- `a2RowsSum` is a sum of nonnegative terms (a public copy of `ThmA2Rows`' private lemma). -/
theorem a2RowsSum_nonneg_pub {M Xd : ℕ} (hXd : 1 ≤ Xd) : 0 ≤ a2RowsSum M Xd := by
  have hX : (1 : ℝ) ≤ Xd := by exact_mod_cast hXd
  unfold a2RowsSum
  apply Finset.sum_nonneg
  intro j _
  have hH : 0 ≤ calH (H1door M) j := by
    unfold calH H1door
    apply mul_nonneg (by positivity)
    apply div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hlb : 0 ≤ Real.logb 2 (2 * (Xd : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have h1 : 0 ≤ (Xd : ℝ) * ((2 * Real.exp 1 * (Xd : ℝ) / calH (H1door M) j + 1)
      * (Real.exp 1 / (Xd : ℝ) ^ 2)) := by
    apply mul_nonneg (by positivity)
    apply mul_nonneg
    · have := div_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 * Xd) hH
      linarith
    · positivity
  have h2 : 0 ≤ 16 * Real.logb 2 (2 * (Xd : ℝ)) / ((calP (Adoor M) (3072 * M) j : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) hlb) (Nat.cast_nonneg _)
  have h3 : 0 ≤ 1 / (Xd : ℝ) := by positivity
  linarith

end Salt.MR.T0Empty

namespace Salt.MR

set_option maxHeartbeats 1600000 in
-- the register is a 98-conjunct existential, destructured whole (the cause
-- `doorRowCarried_of_t0free` names); no tactic search happens below, every step is a projection
/-- **THE `T₀`-FREE DOOR REGISTER IS EMPTY** (`doorRowCarriedT0_empty`) at `Kbox ≥ 0` and
`Ccc ≥ 10⁻⁸`, for every instance and every other constant. See the module header. -/
theorem doorRowCarriedT0_empty {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    (hK : 0 ≤ Kbox) (hC : 1 / 10 ^ 8 ≤ Ccc) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (M Xd j : ℕ) (B : ℝ) :
    ¬ DoorRowCarriedT0 Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail χ M Xd j B := by
  rintro ⟨P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW, SW,
    Rbar0, Dmask, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35,
    d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53,
    d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71,
    d72, d73, d74, d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89,
    d90, d91, d92, d93, d94, d95, d96, d97, d98⟩
  obtain ⟨-, -, -, -, -, g6, -, -⟩ := d93
  have hXd1 : 1 ≤ Xd := by
    have h1 : (1 : ℝ) ≤ Real.exp (Real.exp 1) := Real.one_le_exp (Real.exp_pos 1).le
    have : (1 : ℝ) ≤ Xd := by rw [d1]; linarith
    exact_mod_cast this
  have hQ2X : ((calQK (Adoor M) (3072 * M) M 2 : ℕ) : ℝ) ≤ X := by
    rw [← d1]; exact_mod_cast d14
  exact T0Empty.t0_from_parts d4 hQ2X d26 d60 d61 d62 d69 g6 d96
    (T0Empty.a2RowsSum_nonneg_pub hXd1) hK hC

/-- The emptiness at one concrete point (`Kbox = 0`, `Ccc = 1`, the trivial character mod `1`): its
two hypotheses are met there, so the lemma is not vacuous (the O114 witness). -/
theorem doorRowCarriedT0_empty_witness :
    ¬ DoorRowCarriedT0 0 0 0 0 0 0 0 1 0 0 0 0 (1 : DirichletCharacter ℂ 1) 1 1 0 0 :=
  doorRowCarriedT0_empty le_rfl (by norm_num) _ _ _ _ _

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.doorRowCarriedT0_empty Salt.MR.doorRowCarriedT0_empty_witness
  Salt.MR.T0Empty.t0_from_parts
  Salt.MR.T0Empty.t0_core_false Salt.MR.T0Empty.a2RowsSum_nonneg_pub
