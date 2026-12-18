/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.M4SocketDischarge
import Salt.MR.M4SocketLinear
import Salt.MR.DoorRowCarriedLW

/-!
# `DoorBandBase` and its three twins, inhabited at the w474 points (O114)

The per-base gate bundle of the `T₀`-band supplier, `DoorBandBase` (`M4SocketDischarge`), its
lever twin `DoorBandBase_gk`, and the linear-door twins `DoorBandBase_L`, `DoorBandBase_L_gk`
(`M4SocketLinear`), each witnessed at a door `M ≥ 1`, NOT at the degenerate `M = 0`:

| bundle | `K` | `x₀` | `C'` | `Aexp` | `M` | `X_d` | `q` | `C₁` | `M₀` |
|---|---|---|---|---|---|---|---|---|---|
| `DoorBandBase` | — | 0 | 1 | 1 | `w474M = 2^(2^115)` | `w474Xd = 2^(2^(2^150))` | 1 | 1 | 0 |
| `DoorBandBase_gk` | 0 | 0 | 1 | 1 | `w474M` | `w474Xd` | 1 | 1 | 0 |
| `DoorBandBase_L` | — | 0 | 1 | 1 | `w474LM = 2^115` | `w474Xd` | 1 | 1 | 0 |
| `DoorBandBase_L_gk` | 0 | 0 | 1 | 1 | `w474LM` | `w474Xd` | 1 | 1 | 0 |

Write `L = log X_d = 2^(2^150)·log 2` and `Λ = log L ∈ [9·10^44, 10^45]` (`w474_Λ_lo`). For
`k ∈ [X_d, 2X_d]`: `L ≤ log k` and `Λ ≤ log log k ≤ Λ + 1` (`dbbw_k`). The fields:

* `X400`, `C₁_one`, `x₀_le`, `qfit`: `X_d ≥ L + 1` and `L ≥ 1`.
* `gHalf`: `log(ℓ/32) ≤ ℓ/32 − 1` at `ℓ = log k`.
* `gO1`: `log 𝒬₂ ≤ exp c` with `c ≤ 10^36` (`log_calQK`, `calE_two`; base `c = (170 + 2^116)·log 2`,
  linear `c = 397·log 2`), and `8(Λ + 1)·exp c ≤ exp(Λ/2)² = L ≤ log k`.
* `gWin`: `log log 𝒫₁ ≥ 0` (`𝒫₁ ≥ 64`), `log log 𝒬₂ ≤ c`, and `2e(c + 25) ≤ Λ ≤ log log k`.
* `grade`, `err`: `L^{±s} = exp(±sΛ)` against `exp x ≥ 1 + x`.

At `K = 0` the lever is `s13GK 0 M = 3072·M` (`s13GK_zero`), so the `_gk` fields are the
untwinned ones after one rewrite. TOWER HAZARD (`Point.lean`): `w474M`, `w474Xd`, `w474LM` and
`w474_pow` are irreducible here; the towers are met only as `w474_pow k` at an abstract `k`.
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The tower wrapper -/

private lemma dbbw_pow_def (k : ℕ) : w474_pow k = 2 ^ k := rfl

private lemma dbbw_M_eq : w474M = w474_pow (2 ^ 115) := rfl

private lemma dbbw_pow_cast (k : ℕ) :
    ((w474_pow k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
  have h0 : (0 : ℝ) < ((w474_pow k : ℕ) : ℝ) := by exact_mod_cast w474_pow_pos k
  rw [← w474_log_pow, Real.exp_log h0]

attribute [local irreducible] w474M w474Xd w474_pow w474LM

/-! ## Abstract cores (no point in sight) -/

private lemma dbbw_gHalf_core {ℓ : ℝ} (h : 1000 ≤ ℓ) : 16 * (1 : ℝ) * Real.log ℓ ≤ ℓ := by
  have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ℓ / 32)
  rw [Real.log_div (by linarith : (0 : ℝ) < ℓ).ne' (by norm_num : (32 : ℝ) ≠ 0)] at h1
  have h32 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)
  linarith

private lemma dbbw_gO1_core {L Λ ℓ lk lQ c : ℝ} (hLe : Real.exp Λ = L) (hΛ : 1000 ≤ Λ)
    (hcΛ : c ≤ Λ / 2) (hl1 : L ≤ ℓ) (hlk : lk ≤ Λ + 1) (hQ0 : 0 ≤ lQ)
    (hQ : lQ ≤ Real.exp c) : 8 * (1 : ℝ) * lk * lQ ≤ ℓ := by
  have hy := Real.add_one_le_exp (Λ / 4)
  have hy2 : Real.exp (Λ / 2) = Real.exp (Λ / 4) * Real.exp (Λ / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsq := mul_le_mul hy hy (by linarith) (Real.exp_pos _).le
  have hΛΛ := mul_le_mul_of_nonneg_right hΛ (by linarith : (0 : ℝ) ≤ Λ)
  have h8 : 8 * (Λ + 1) ≤ Real.exp (Λ / 2) := by
    rw [hy2]; nlinarith
  have hcE : Real.exp c ≤ Real.exp (Λ / 2) := Real.exp_le_exp.mpr hcΛ
  have hL2 : Real.exp (Λ / 2) * Real.exp (Λ / 2) = L := by
    rw [← Real.exp_add, ← hLe]; congr 1; ring
  have h1 : 8 * (1 : ℝ) * lk ≤ 8 * (Λ + 1) := by linarith
  have h2 := mul_le_mul h1 hQ hQ0 (by linarith)
  have h3 := mul_le_mul h8 hcE (Real.exp_pos c).le (Real.exp_pos _).le
  calc 8 * (1 : ℝ) * lk * lQ ≤ 8 * (Λ + 1) * Real.exp c := h2
    _ ≤ Real.exp (Λ / 2) * Real.exp (Λ / 2) := h3
    _ = L := hL2
    _ ≤ ℓ := hl1

private lemma dbbw_gWin_core {ℓ Λ lQ lP c : ℝ} (hℓ : 0 < ℓ) (hΛℓ : Λ ≤ Real.log ℓ)
    (hcΛ : 6 * (c + 25) ≤ Λ) (hc0 : 0 ≤ c) (hlQ : Real.log lQ ≤ c) (hlP : 0 ≤ Real.log lP) :
    Real.exp (2 * Real.exp 1 * (Real.log lQ - Real.log lP + 25)) ≤ ℓ ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  refine (Real.exp_le_exp.mpr ?_).trans (le_of_eq (Real.exp_log hℓ))
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hx : Real.log lQ - Real.log lP + 25 ≤ c + 25 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * Real.exp 1)
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * Real.exp 1 ≤ 6)
    (by linarith : (0 : ℝ) ≤ c + 25)
  linarith

private lemma dbbw_qfit_core {L : ℝ} (hL : 1 ≤ L) : ((1 : ℕ) : ℝ) ≤ L ^ (10 : ℕ) := by
  rw [Nat.cast_one]
  exact one_le_pow₀ hL

private lemma dbbw_grade_core {L : ℝ} (hL : 0 < L) (hΛ : 1000 ≤ Real.log L) :
    8 * (1 : ℝ) ≤ L ^ ((1 : ℝ) + (-(1 : ℝ) / 2 + 1 / 1000)) := by
  rw [Real.rpow_def_of_pos hL]
  have h := Real.add_one_le_exp (Real.log L * ((1 : ℝ) + (-(1 : ℝ) / 2 + 1 / 1000)))
  have hx : Real.log L * ((1 : ℝ) + (-(1 : ℝ) / 2 + 1 / 1000)) = Real.log L * (501 / 1000) := by
    ring
  linarith

private lemma dbbw_err_core {L : ℝ} (hL : 0 < L) (hΛ : 1000 ≤ Real.log L) :
    4 * L ^ (-(1 : ℝ) / 2 + 1 / 1000) ≤ Real.exp (-(1 / (2 * Real.exp 1)) * 0) := by
  rw [mul_zero, Real.exp_zero, Real.rpow_def_of_pos hL]
  have hx : Real.log L * (-(1 : ℝ) / 2 + 1 / 1000) = -(Real.log L * (499 / 1000)) := by ring
  rw [hx, Real.exp_neg, ← div_eq_mul_inv, div_le_one₀ (Real.exp_pos _)]
  have ha := Real.add_one_le_exp (Real.log L * (499 / 1000))
  linarith

private lemma dbbw_llP {P : ℝ} (hP : 64 ≤ P) : 0 ≤ Real.log (Real.log P) := by
  apply Real.log_nonneg
  have he := Real.exp_one_lt_d9
  have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ P)
  rwa [Real.log_exp] at h

private lemma dbbw_mul_log2 {N E : ℝ} (hN0 : 0 ≤ N) (hNE : N ≤ E) : N * Real.log 2 ≤ E := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith [mul_nonneg hN0 (by linarith : (0 : ℝ) ≤ 1 - Real.log 2)]

/-! ## The block `X_d`, at the point -/

private lemma dbbw_L0 : 0 < Real.log ((w474Xd : ℕ) : ℝ) := w474Door_L_pos

private lemma dbbw_L1 : 1 ≤ Real.log ((w474Xd : ℕ) : ℝ) := by
  have h1 := w474Door_L_ge
  have h2 := w474_Λ_lo
  change 1 ≤ Real.log wX
  linarith

private lemma dbbw_Λ : 1000 ≤ Real.log (Real.log ((w474Xd : ℕ) : ℝ)) := by
  have h := w474_Λ_lo
  change 1000 ≤ Real.log (Real.log wX)
  linarith

private lemma dbbw_X400 : (400 : ℝ) ≤ ((w474Xd : ℕ) : ℝ) := by
  have hX4 := w474Door_wX_ge
  have hX0 : (0 : ℝ) < wX := by linarith
  have hL := w474Door_L_ge
  have hΛ := w474_Λ_lo
  have h := Real.add_one_le_exp (Real.log wX)
  rw [Real.exp_log hX0] at h
  change (400 : ℝ) ≤ wX
  linarith

/-- For `k ∈ [X_d, 2X_d]`: `L ≤ log k` and `Λ ≤ log log k ≤ Λ + 1`. -/
private lemma dbbw_k {k : ℕ} (h1 : w474Xd ≤ k) (h2 : k ≤ 2 * w474Xd) :
    Real.log wX ≤ Real.log (k : ℝ) ∧ Real.log (Real.log wX) ≤ Real.log (Real.log (k : ℝ)) ∧
      Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log wX) + 1 := by
  have hX4 := w474Door_wX_ge
  have hL0 := w474Door_L_pos
  have hLΛ := w474Door_L_ge
  have hΛlo := w474_Λ_lo
  have hΛ1 : 1 ≤ Real.log (Real.log wX) := by linarith
  clear hΛlo
  have hX0 : (0 : ℝ) < wX := by linarith
  have hk1 : wX ≤ (k : ℝ) := by
    change ((w474Xd : ℕ) : ℝ) ≤ (k : ℝ)
    exact_mod_cast h1
  have hk2 : (k : ℝ) ≤ 2 * wX := by
    change (k : ℝ) ≤ 2 * ((w474Xd : ℕ) : ℝ)
    exact_mod_cast h2
  have hl2' := Real.log_two_lt_d9
  have hl1 : Real.log wX ≤ Real.log (k : ℝ) := Real.log_le_log hX0 hk1
  have hl2 : Real.log (k : ℝ) ≤ 2 * Real.log wX := by
    have h := Real.log_le_log (by linarith) hk2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne'] at h
    linarith
  refine ⟨hl1, Real.log_le_log hL0 hl1, ?_⟩
  have h := Real.log_le_log (by linarith) hl2
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hL0.ne'] at h
  linarith

/-! ## The three `k`-gates, generic in the ladder's `𝒬₂` and `𝒫₁` -/

private lemma dbbw_gHalf : ∀ k : ℕ, w474Xd ≤ k → k ≤ 2 * w474Xd →
    16 * (1 : ℝ) * Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
  intro k h1 h2
  obtain ⟨hl1, -, -⟩ := dbbw_k h1 h2
  have hLΛ := w474Door_L_ge
  have hΛlo := w474_Λ_lo
  have h1000 : 1000 ≤ Real.log (k : ℝ) := by linarith
  clear hΛlo hLΛ
  exact dbbw_gHalf_core h1000

private lemma dbbw_gO1 {Q : ℕ} {c : ℝ} (hc : c ≤ 10 ^ 36)
    (hQ : Real.log ((Q : ℕ) : ℝ) ≤ Real.exp c) :
    ∀ k : ℕ, w474Xd ≤ k → k ≤ 2 * w474Xd →
      8 * (1 : ℝ) * Real.log (Real.log (k : ℝ)) * Real.log ((Q : ℕ) : ℝ)
        ≤ Real.log (k : ℝ) := by
  intro k h1 h2
  obtain ⟨hl1, -, hll2⟩ := dbbw_k h1 h2
  have hΛlo := w474_Λ_lo
  have hΛ : 1000 ≤ Real.log (Real.log wX) := by linarith
  have hcΛ : c ≤ Real.log (Real.log wX) / 2 := by linarith
  clear hΛlo hc
  exact dbbw_gO1_core (Real.exp_log w474Door_L_pos) hΛ hcΛ hl1 hll2 (Real.log_natCast_nonneg Q) hQ

private lemma dbbw_gWin {Q P : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 10 ^ 36)
    (hQ : Real.log ((Q : ℕ) : ℝ) ≤ Real.exp c) (hP : (64 : ℝ) ≤ ((P : ℕ) : ℝ)) :
    ∀ k : ℕ, w474Xd ≤ k → k ≤ 2 * w474Xd →
      Real.exp (2 * Real.exp 1 * (Real.log (Real.log ((Q : ℕ) : ℝ))
          - Real.log (Real.log ((P : ℕ) : ℝ)) + 25)) ≤ (Real.log (k : ℝ)) ^ (1 : ℝ) := by
  intro k h1 h2
  obtain ⟨hl1, hll1, -⟩ := dbbw_k h1 h2
  have hΛlo := w474_Λ_lo
  have hcΛ : 6 * (c + 25) ≤ Real.log (Real.log wX) := by linarith
  clear hΛlo hc
  have hlQ : Real.log (Real.log ((Q : ℕ) : ℝ)) ≤ c := by
    rcases (Real.log_natCast_nonneg Q).eq_or_lt with h | h
    · rw [← h, Real.log_zero]; exact hc0
    · exact (Real.log_le_iff_le_exp h).mpr hQ
  have hℓ : 0 < Real.log (k : ℝ) := by linarith [w474Door_L_pos]
  exact dbbw_gWin_core hℓ hll1 hcΛ hc0 hlQ (dbbw_llP hP)

/-! ## The ladder's `𝒬₂` at the two doors -/

private lemma dbbw_n2_gen (k : ℕ) (hA : Adoor (w474_pow k) ≤ 2 ^ 152) :
    (2 ^ 2 * w474_pow k) * calE (Adoor (w474_pow k)) (3072 * w474_pow k) 2
      ≤ w474_pow (170 + 2 * k) := by
  rw [calE_two]
  calc (2 ^ 2 * w474_pow k) * (4 * (Adoor (w474_pow k) * (3072 * w474_pow k)))
      ≤ (2 ^ 2 * w474_pow k) * (4 * (2 ^ 152 * (3072 * w474_pow k))) := by gcongr
    _ = (2 ^ 2 * 4 * 2 ^ 152 * 3072) * (w474_pow k * w474_pow k) := by ring
    _ ≤ 2 ^ 170 * (w474_pow k * w474_pow k) := Nat.mul_le_mul_right _ (by norm_num)
    _ = w474_pow (170 + 2 * k) := by rw [dbbw_pow_def, dbbw_pow_def]; ring

/-- The base door: `log 𝒬₂ ≤ exp((170 + 2^116)·log 2)`. -/
private lemma dbbw_lQ :
    Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ)
      ≤ Real.exp (((170 + 2 * 2 ^ 115 : ℕ) : ℝ) * Real.log 2) := by
  have hA := w474Door_A_le
  rw [dbbw_M_eq] at hA
  have hn := dbbw_n2_gen (2 ^ 115) hA
  rw [← dbbw_M_eq] at hn
  have hn' : (((2 ^ 2 * w474M) * calE (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ)
      ≤ Real.exp (((170 + 2 * 2 ^ 115 : ℕ) : ℝ) * Real.log 2) :=
    (Nat.cast_le.mpr hn).trans (le_of_eq (dbbw_pow_cast _))
  clear hn hA
  have hcast : ((2 : ℕ) : ℝ) ^ 2 * (w474M : ℝ)
      * ((calE (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ)
      = (((2 ^ 2 * w474M) * calE (Adoor w474M) (3072 * w474M) 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  rw [log_calQK, hcast]
  exact dbbw_mul_log2 (Nat.cast_nonneg _) hn'

private lemma dbbw_cB0 : 0 ≤ ((170 + 2 * 2 ^ 115 : ℕ) : ℝ) * Real.log 2 :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))

private lemma dbbw_cB : ((170 + 2 * 2 ^ 115 : ℕ) : ℝ) * Real.log 2 ≤ 10 ^ 36 := by
  have h1 : ((170 + 2 * 2 ^ 115 : ℕ) : ℝ) ≤ 10 ^ 36 := by norm_num
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  calc ((170 + 2 * 2 ^ 115 : ℕ) : ℝ) * Real.log 2 ≤ 10 ^ 36 * 1 :=
        mul_le_mul h1 h2 (Real.log_nonneg (by norm_num)) (by norm_num)
    _ = 10 ^ 36 := mul_one _

set_option exponentiation.threshold 500 in
/-- The linear door: `(2²·M)·calE(A_L, G, 2) = 3·2^395 ≤ 2^397` at `M = 2^115`. -/
private lemma dbbw_LN :
    (2 ^ 2 * w474LM) * calE (AdoorL w474LM) (3072 * w474LM) 2 ≤ w474_pow 397 := by
  rw [calE_two, w474L_A_eq, dbbw_pow_def]
  unfold w474LM
  norm_num

/-- The linear door: `log 𝒬₂ ≤ exp(397·log 2)`. -/
private lemma dbbw_lQL :
    Real.log ((calQK (AdoorL w474LM) (3072 * w474LM) w474LM 2 : ℕ) : ℝ)
      ≤ Real.exp (((397 : ℕ) : ℝ) * Real.log 2) := by
  have hn' : (((2 ^ 2 * w474LM) * calE (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ)
      ≤ Real.exp (((397 : ℕ) : ℝ) * Real.log 2) :=
    (Nat.cast_le.mpr dbbw_LN).trans (le_of_eq (dbbw_pow_cast _))
  have hcast : ((2 : ℕ) : ℝ) ^ 2 * (w474LM : ℝ)
      * ((calE (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ)
      = (((2 ^ 2 * w474LM) * calE (AdoorL w474LM) (3072 * w474LM) 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  rw [log_calQK, hcast]
  exact dbbw_mul_log2 (Nat.cast_nonneg _) hn'

private lemma dbbw_cL0 : 0 ≤ ((397 : ℕ) : ℝ) * Real.log 2 :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))

private lemma dbbw_cL : ((397 : ℕ) : ℝ) * Real.log 2 ≤ 10 ^ 36 := by
  have h1 : ((397 : ℕ) : ℝ) ≤ 10 ^ 36 := by norm_num
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  calc ((397 : ℕ) : ℝ) * Real.log 2 ≤ 10 ^ 36 * 1 :=
        mul_le_mul h1 h2 (Real.log_nonneg (by norm_num)) (by norm_num)
    _ = 10 ^ 36 := mul_one _

/-! ## The four witnesses -/

/-- **`DoorBandBase` holds** at the base point `M = 2^(2^115)`, `X_d = 2^(2^(2^150))`. -/
theorem doorBandBase_witness : DoorBandBase 0 1 1 w474M w474Xd 1 1 0 where
  X400 := dbbw_X400
  C₁_one := le_rfl
  x₀_le := Nat.zero_le _
  qfit := dbbw_qfit_core dbbw_L1
  gHalf := dbbw_gHalf
  gO1 := dbbw_gO1 dbbw_cB dbbw_lQ
  gWin := dbbw_gWin dbbw_cB0 dbbw_cB dbbw_lQ (calP_door_one_ge w474M)
  grade := dbbw_grade_core dbbw_L0 dbbw_Λ
  err := dbbw_err_core dbbw_L0 dbbw_Λ

/-- **`DoorBandBase_gk` holds** at `K = 0` and the base point. -/
theorem doorBandBase_gk_witness : DoorBandBase_gk 0 0 1 1 w474M w474Xd 1 1 0 where
  X400 := dbbw_X400
  C₁_one := le_rfl
  x₀_le := Nat.zero_le _
  qfit := dbbw_qfit_core dbbw_L1
  gHalf := dbbw_gHalf
  gO1 := dbbw_gO1 dbbw_cB (by rw [s13GK_zero]; exact dbbw_lQ)
  gWin := dbbw_gWin dbbw_cB0 dbbw_cB (by rw [s13GK_zero]; exact dbbw_lQ)
    (calP_door_one_ge_gk 0 w474M)
  grade := dbbw_grade_core dbbw_L0 dbbw_Λ
  err := dbbw_err_core dbbw_L0 dbbw_Λ

/-- **`DoorBandBase_L` holds** at the linear point `M = 2^115`, `X_d = 2^(2^(2^150))`. -/
theorem doorBandBase_L_witness : DoorBandBase_L 0 1 1 w474LM w474Xd 1 1 0 where
  X400 := dbbw_X400
  C₁_one := le_rfl
  x₀_le := Nat.zero_le _
  qfit := dbbw_qfit_core dbbw_L1
  gHalf := dbbw_gHalf
  gO1 := dbbw_gO1 dbbw_cL dbbw_lQL
  gWin := dbbw_gWin dbbw_cL0 dbbw_cL dbbw_lQL (calP_door_one_ge_L w474L_M_pos)
  grade := dbbw_grade_core dbbw_L0 dbbw_Λ
  err := dbbw_err_core dbbw_L0 dbbw_Λ

/-- **`DoorBandBase_L_gk` holds** at `K = 0` and the linear point. -/
theorem doorBandBase_L_gk_witness : DoorBandBase_L_gk 0 0 1 1 w474LM w474Xd 1 1 0 where
  X400 := dbbw_X400
  C₁_one := le_rfl
  x₀_le := Nat.zero_le _
  qfit := dbbw_qfit_core dbbw_L1
  gHalf := dbbw_gHalf
  gO1 := dbbw_gO1 dbbw_cL (by rw [s13GK_zero]; exact dbbw_lQL)
  gWin := dbbw_gWin dbbw_cL0 dbbw_cL (by rw [s13GK_zero]; exact dbbw_lQL)
    (calP_door_one_ge_L_gk 0 w474L_M_pos)
  grade := dbbw_grade_core dbbw_L0 dbbw_Λ
  err := dbbw_err_core dbbw_L0 dbbw_Λ

end Salt.MR

#audit_axioms Salt.MR.doorBandBase_witness Salt.MR.doorBandBase_gk_witness
#audit_axioms Salt.MR.doorBandBase_L_witness Salt.MR.doorBandBase_L_gk_witness
