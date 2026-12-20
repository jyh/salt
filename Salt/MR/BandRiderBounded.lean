/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.S16Budget
import Salt.MR.M4T0DatumDischarge
import Salt.MR.PortClose
import Salt.MR.MmuChiRateEps
import Salt.Tactic.AuditAxioms

/-!
# O114 row 502: the band-lane riders hold (`log C ≤ 40` at the chain's own constant)

`S16BandT0CBounded K` is the landed theorem
`m4_hT0band_at_door_discharged_split_graded_prod_gk K mmuChiRate_holds_gated s13Aexp s13Aexp_pos`
with one extra conjunct, `Real.log C ≤ 40`, after `0 < C`. That theorem's `C` is minted by
`MlambdaChi_rate` as `2·C_mu·4^A + 1` from `MmuChiRate`'s witness `C_mu`, and passes UNCHANGED
down four links. `MmuChiRate`'s witness is opaque, so this file re-runs the five links as `_at`
twins: each is a copy of the landed proof with its one `obtain … := <previous link> hMmu A hA`
replaced by the previous twin's body at an explicit constant `C`. The twins are fed from
`mmuChiRate_eps` at `ε = 1`, so the chain's constant is `2·1·4^3 + 1 = 129`, and `log 129 ≤ 40`.

* `MlambdaChi_rate_at` — `MlambdaChi_rate` from `MmuChiRateAt A C x₀mu`, constant `2·C·4^A + 1`;
* `MlamGrChiMask_rate_split_graded_at`, `piece_partial_sum_rate_split_graded_prod_at`,
  `m4_hpiece_at_door_split_graded_prod_gk_at`,
  `m4_hT0band_at_door_discharged_split_graded_prod_gk_at` — the next four links, each at the
  SAME `C` as its input;
* `s16BandT0CBounded_holds K : S16BandT0CBounded K` — the chain at `C_mu = 1`, `A = s13Aexp`;
* `s16BandLaneCBounded_holds K : S16BandLaneCBounded K` — through the landed bridge
  `s16_bandRider_of_T0CBounded`.

Nothing landed is edited: every landed theorem keeps its statement and proof.
-/

open scoped BigOperators

namespace Salt.MR


open ArithmeticFunction in
/-- **Link 1, twin** (`MlambdaChi_rate_at`) — `MlambdaChi_rate`'s proof at ONE saving `A`,
from the twisted Möbius rate with its constant `C` and threshold `x₀mu` named; the λ-side
constant is the landed `2·C·4^A + 1`, now visible. -/
theorem MlambdaChi_rate_at {A C : ℝ} {x₀mu : ℕ} (hA : 0 < A) (hCpos : 0 < C)
    (hMmuBound : MmuChiRateAt A C x₀mu) :
    ∃ x₀ : ℕ, ∀ y : ℕ, x₀ ≤ y →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q : ℝ) ≤ (Real.log y) ^ (11 : ℕ) → ∀ t : ℝ, |t| ≤ (Nat.sqrt y : ℝ) →
          ‖MlambdaChi χ t y‖ ≤ (2 * C * (4 : ℝ) ^ A + 1) * y / (Real.log y) ^ A := by
  have h4A : (0 : ℝ) < (4 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
  have key : ∀ᶠ y : ℕ in Filter.atTop,
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q : ℝ) ≤ (Real.log y) ^ (11 : ℕ) → ∀ t : ℝ, |t| ≤ (Nat.sqrt y : ℝ) →
          ‖MlambdaChi χ t y‖ ≤ (2 * C * (4 : ℝ) ^ A + 1) * y / (Real.log y) ^ A := by
    filter_upwards [Salt.TwinBar.eventually_pow4_le A, Filter.eventually_ge_atTop 16,
        Filter.eventually_ge_atTop (x₀mu ^ 2),
        eventually_log_ge ((4 : ℝ) ^ (12 : ℕ))] with y hpow4 hy16 hyx0 hlog4
    intro q _ χ hq t ht
    have hLpos : 0 < Real.log y := lt_of_lt_of_le (by positivity) hlog4
    have hL0 : (0 : ℝ) ≤ Real.log y := hLpos.le
    have hs1 : 1 ≤ Nat.sqrt y := Nat.le_sqrt.mpr (by nlinarith [hy16])
    have hq_le_s : Nat.sqrt (Nat.sqrt y) ≤ Nat.sqrt y := Nat.sqrt_le_self _
    have hq1 : 1 ≤ Nat.sqrt (Nat.sqrt y) := Nat.le_sqrt.mpr (by nlinarith [hs1])
    have hs_ge_x0 : x₀mu ≤ Nat.sqrt y := by
      rw [Nat.le_sqrt]
      calc x₀mu * x₀mu = x₀mu ^ 2 := by ring
        _ ≤ y := hyx0
    have hlogs : Real.log y / 4 ≤ Real.log (Nat.sqrt y) := Salt.TwinBar.log_natSqrt_ge hy16
    -- `(log y)^A ≤ √√y`
    have hlogAq : (Real.log y) ^ A ≤ (Nat.sqrt (Nat.sqrt y) : ℝ) := by
      have hLA_le_K : (Real.log y) ^ A ≤ (Nat.ceil ((Real.log y) ^ A) : ℝ) := Nat.le_ceil _
      have hK_le : (Nat.ceil ((Real.log y) ^ A) : ℝ) ≤ (Real.log y) ^ A + 1 :=
        (Nat.ceil_lt_add_one (Real.rpow_nonneg hL0 A)).le
      have hK4 : Nat.ceil ((Real.log y) ^ A) ^ 4 ≤ y := by
        have hle : ((Nat.ceil ((Real.log y) ^ A) : ℝ)) ^ 4 ≤ (y : ℝ) :=
          le_trans (by gcongr) hpow4
        exact_mod_cast hle
      calc (Real.log y) ^ A ≤ (Nat.ceil ((Real.log y) ^ A) : ℝ) := hLA_le_K
        _ ≤ (Nat.sqrt (Nat.sqrt y) : ℝ) := by
              exact_mod_cast Salt.TwinBar.le_sqrt_sqrt_of_pow4_le hK4
    -- expand and split the `d`-sum
    have hbound : ‖MlambdaChi χ t y‖
        ≤ ∑ d ∈ Finset.Icc 1 (Nat.sqrt y), ‖MmuChi χ t (y / d ^ 2)‖ := by
      rw [MlambdaChi_eq_sum_MmuChi]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun d _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_chiBarTwist_le_one χ t (d ^ 2))
    refine le_trans hbound ?_
    have hdisj : Disjoint (Finset.Icc 1 (Nat.sqrt (Nat.sqrt y)))
        (Finset.Ioc (Nat.sqrt (Nat.sqrt y)) (Nat.sqrt y)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_Ioc] at hb
      omega
    have hIccsplit : Finset.Icc 1 (Nat.sqrt y)
        = Finset.Icc 1 (Nat.sqrt (Nat.sqrt y))
          ∪ Finset.Ioc (Nat.sqrt (Nat.sqrt y)) (Nat.sqrt y) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hIccsplit, Finset.sum_union hdisj]
    -- the small range: the twisted μ-rate, at the UPGRADED conductor gate
    have hsmall : ∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt y)), ‖MmuChi χ t (y / d ^ 2)‖
        ≤ 2 * C * (4 : ℝ) ^ A * y / (Real.log y) ^ A := by
      have key_d : ∀ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt y)),
          ‖MmuChi χ t (y / d ^ 2)‖
            ≤ C * (4 : ℝ) ^ A * y / (Real.log y) ^ A * ((d : ℝ) ^ 2)⁻¹ := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        obtain ⟨hd1, hdq⟩ := hd
        have hd2s : d ^ 2 ≤ Nat.sqrt y :=
          le_trans (Nat.pow_le_pow_left hdq 2) (Nat.sqrt_le' (Nat.sqrt y))
        have hts : Nat.sqrt y ≤ y / d ^ 2 := by
          rw [Nat.le_div_iff_mul_le (show 0 < d ^ 2 by positivity)]
          calc Nat.sqrt y * d ^ 2 ≤ Nat.sqrt y * Nat.sqrt y := by gcongr
            _ ≤ y := Nat.sqrt_le y
        have htx : x₀mu ≤ y / d ^ 2 := le_trans hs_ge_x0 hts
        have hlogt : Real.log y / 4 ≤ Real.log ((y / d ^ 2 : ℕ) : ℝ) := by
          refine le_trans hlogs ?_
          apply Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.sqrt y))
          exact_mod_cast hts
        -- THE CONDUCTOR GATE UPGRADE: `q ≤ (log y)^11 ≤ (log y / 4)^12 ≤ (log⌊y/d²⌋)^12`
        have hgate : (q : ℝ) ≤ (Real.log ((y / d ^ 2 : ℕ) : ℝ)) ^ (12 : ℕ) := by
          have hratio : (1 : ℝ) ≤ Real.log y / (4 : ℝ) ^ (12 : ℕ) :=
            (one_le_div (by positivity)).mpr hlog4
          have h11 : (Real.log y) ^ (11 : ℕ) ≤ (Real.log y / 4) ^ (12 : ℕ) := by
            calc (Real.log y) ^ (11 : ℕ) = (Real.log y) ^ (11 : ℕ) * 1 := by ring
              _ ≤ (Real.log y) ^ (11 : ℕ) * (Real.log y / (4 : ℝ) ^ (12 : ℕ)) :=
                  mul_le_mul_of_nonneg_left hratio (pow_nonneg hL0 11)
              _ = (Real.log y / 4) ^ (12 : ℕ) := by
                  rw [div_pow]; ring
          have h12 : (Real.log y / 4) ^ (12 : ℕ)
              ≤ (Real.log ((y / d ^ 2 : ℕ) : ℝ)) ^ (12 : ℕ) := by
            have h04 : (0 : ℝ) ≤ Real.log y / 4 := by linarith
            gcongr
          linarith
        -- THE HEIGHT GATE TRANSFER: `|t| ≤ ⌊√y⌋ ≤ ⌊y/d²⌋`
        have hht : |t| ≤ ((y / d ^ 2 : ℕ) : ℝ) :=
          le_trans ht (by exact_mod_cast hts)
        have hMt := hMmuBound (y / d ^ 2) htx q χ hgate t hht
        have hL4pos : 0 < Real.log y / 4 := by linarith
        have hrpow : (Real.log y / 4) ^ A ≤ (Real.log ((y / d ^ 2 : ℕ) : ℝ)) ^ A :=
          Real.rpow_le_rpow hL4pos.le hlogt hA.le
        calc ‖MmuChi χ t (y / d ^ 2)‖
            ≤ C * ((y / d ^ 2 : ℕ) : ℝ) / (Real.log ((y / d ^ 2 : ℕ) : ℝ)) ^ A := hMt
          _ ≤ C * ((y / d ^ 2 : ℕ) : ℝ) / (Real.log y / 4) ^ A :=
                div_le_div_of_nonneg_left (mul_nonneg hCpos.le (Nat.cast_nonneg _))
                  (Real.rpow_pos_of_pos hL4pos A) hrpow
          _ = C * ((y / d ^ 2 : ℕ) : ℝ) * (4 : ℝ) ^ A / (Real.log y) ^ A := by
                rw [Real.div_rpow hL0 (by norm_num), div_div_eq_mul_div]
          _ ≤ C * (4 : ℝ) ^ A * y / (Real.log y) ^ A * ((d : ℝ) ^ 2)⁻¹ := by
                have hcast : ((y / d ^ 2 : ℕ) : ℝ) ≤ (y : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
                  have h := Nat.cast_div_le (m := y) (n := d ^ 2) (α := ℝ)
                  rwa [Nat.cast_pow, div_eq_mul_inv] at h
                have hCoef : (0 : ℝ) ≤ C * (4 : ℝ) ^ A / (Real.log y) ^ A :=
                  div_nonneg (mul_nonneg hCpos.le (Real.rpow_nonneg (by norm_num) A))
                    (Real.rpow_nonneg hL0 A)
                calc C * ((y / d ^ 2 : ℕ) : ℝ) * (4 : ℝ) ^ A / (Real.log y) ^ A
                    = (C * (4 : ℝ) ^ A / (Real.log y) ^ A) * ((y / d ^ 2 : ℕ) : ℝ) := by ring
                  _ ≤ (C * (4 : ℝ) ^ A / (Real.log y) ^ A) * ((y : ℝ) * ((d : ℝ) ^ 2)⁻¹) :=
                        mul_le_mul_of_nonneg_left hcast hCoef
                  _ = C * (4 : ℝ) ^ A * y / (Real.log y) ^ A * ((d : ℝ) ^ 2)⁻¹ := by ring
      calc ∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt y)), ‖MmuChi χ t (y / d ^ 2)‖
          ≤ ∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt y)),
              C * (4 : ℝ) ^ A * y / (Real.log y) ^ A * ((d : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum key_d
        _ = (C * (4 : ℝ) ^ A * y / (Real.log y) ^ A) *
              ∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt y)), ((d : ℝ) ^ 2)⁻¹ := by
              rw [Finset.mul_sum]
        _ ≤ (C * (4 : ℝ) ^ A * y / (Real.log y) ^ A) * 2 :=
              mul_le_mul_of_nonneg_left (Salt.TwinBar.sum_inv_sq_Icc_le _)
                (div_nonneg (mul_nonneg (mul_nonneg hCpos.le h4A.le) (Nat.cast_nonneg _))
                  (Real.rpow_nonneg hL0 A))
        _ = 2 * C * (4 : ℝ) ^ A * y / (Real.log y) ^ A := by ring
    -- the tail: the crude bound only (no character input)
    have hlarge : ∑ d ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt y)) (Nat.sqrt y),
        ‖MmuChi χ t (y / d ^ 2)‖ ≤ (y : ℝ) / (Real.log y) ^ A := by
      have hbd : ∀ d ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt y)) (Nat.sqrt y),
          ‖MmuChi χ t (y / d ^ 2)‖ ≤ (y : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
        intro d _
        calc ‖MmuChi χ t (y / d ^ 2)‖ ≤ ((y / d ^ 2 : ℕ) : ℝ) := norm_MmuChi_le _ _ _
          _ ≤ (y : ℝ) * ((d : ℝ) ^ 2)⁻¹ := by
                have h := Nat.cast_div_le (m := y) (n := d ^ 2) (α := ℝ)
                rwa [Nat.cast_pow, div_eq_mul_inv] at h
      calc ∑ d ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt y)) (Nat.sqrt y), ‖MmuChi χ t (y / d ^ 2)‖
          ≤ ∑ d ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt y)) (Nat.sqrt y),
              (y : ℝ) * ((d : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hbd
        _ = (y : ℝ) * ∑ d ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt y)) (Nat.sqrt y),
              ((d : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
        _ ≤ (y : ℝ) * (Nat.sqrt (Nat.sqrt y) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left (Salt.TwinBar.sum_inv_sq_Ioc_le hq1 hq_le_s)
                (Nat.cast_nonneg _)
        _ ≤ (y : ℝ) / (Real.log y) ^ A := by
              rw [div_eq_mul_inv]
              have hLA : (0 : ℝ) < (Real.log y) ^ A := Real.rpow_pos_of_pos hLpos A
              have hinv : (Nat.sqrt (Nat.sqrt y) : ℝ)⁻¹ ≤ ((Real.log y) ^ A)⁻¹ := by
                gcongr
              exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
    calc ∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt y)), ‖MmuChi χ t (y / d ^ 2)‖
          + ∑ d ∈ Finset.Ioc (Nat.sqrt (Nat.sqrt y)) (Nat.sqrt y), ‖MmuChi χ t (y / d ^ 2)‖
        ≤ 2 * C * (4 : ℝ) ^ A * y / (Real.log y) ^ A + (y : ℝ) / (Real.log y) ^ A :=
          add_le_add hsmall hlarge
      _ = (2 * C * (4 : ℝ) ^ A + 1) * y / (Real.log y) ^ A := by ring
  rw [Filter.eventually_atTop] at key
  obtain ⟨N, hN⟩ := key
  exact ⟨N, hN⟩

/-- **Link 2, twin** (`MlamGrChiMask_rate_split_graded_at`) — the landed proof, fed the
λ-rate at an explicit constant `C`; the hoisted constant is that same `C`. -/
theorem MlamGrChiMask_rate_split_graded_at {A C : ℝ} (hA : 0 < A) (hCpos : 0 < C)
    (hLam : ∃ x₀ : ℕ, ∀ y : ℕ, x₀ ≤ y →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
          (q : ℝ) ≤ (Real.log y) ^ (11 : ℕ) → ∀ t : ℝ, |t| ≤ (Nat.sqrt y : ℝ) →
            ‖MlambdaChi χ t y‖ ≤ C * y / (Real.log y) ^ A) :
    ∃ x₀ : ℕ, ∀ M : ℝ, 0 ≤ M → ∃ C' : ℝ, 0 < C' ∧
      C' ≤ C * (4 : ℝ) ^ A * M + 1 ∧ ∀ y : ℕ, x₀ ≤ y →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q : ℝ) ≤ (Real.log y) ^ (10 : ℕ) →
          ∀ t : ℝ, |t| ≤ (Nat.sqrt (Nat.sqrt y) : ℝ) →
            ∀ (mask : ℕ → Bool) (r : ℝ), 0 ≤ r → r ≤ 1 →
              (∑ b ∈ Finset.Icc 1 (Nat.sqrt y), maskTailWeight mask r b / (b : ℝ)) ≤ M →
              (∑ b ∈ Finset.Ioc (Nat.sqrt y) y, maskTailWeight mask r b / (b : ℝ))
                  ≤ 1 / (Real.log y) ^ A →
              ‖MlamGrChiMask χ t mask r y‖ ≤ C' * y / (Real.log y) ^ A := by
  obtain ⟨x₀lam, hLamBound⟩ := hLam
  have h4A : (0 : ℝ) < (4 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
  have key : ∀ᶠ y : ℕ in Filter.atTop,
      ∀ M : ℝ, 0 ≤ M →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (q : ℝ) ≤ (Real.log y) ^ (10 : ℕ) →
          ∀ t : ℝ, |t| ≤ (Nat.sqrt (Nat.sqrt y) : ℝ) →
            ∀ (mask : ℕ → Bool) (r : ℝ), 0 ≤ r → r ≤ 1 →
              (∑ b ∈ Finset.Icc 1 (Nat.sqrt y), maskTailWeight mask r b / (b : ℝ)) ≤ M →
              (∑ b ∈ Finset.Ioc (Nat.sqrt y) y, maskTailWeight mask r b / (b : ℝ))
                  ≤ 1 / (Real.log y) ^ A →
              ‖MlamGrChiMask χ t mask r y‖
                ≤ (C * (4 : ℝ) ^ A * M + 1) * y / (Real.log y) ^ A := by
    filter_upwards [Filter.eventually_ge_atTop 16, Filter.eventually_ge_atTop (x₀lam ^ 2),
        eventually_log_ge ((4 : ℝ) ^ (11 : ℕ))] with y hy16 hyx0 hlog4
    intro M hM q _ χ hq t ht mask r hr0 hr1 hmass htail
    have hLpos : 0 < Real.log y := lt_of_lt_of_le (by positivity) hlog4
    have hL0 : (0 : ℝ) ≤ Real.log y := hLpos.le
    have hLApos : (0 : ℝ) < (Real.log y) ^ A := Real.rpow_pos_of_pos hLpos A
    have hs1 : 1 ≤ Nat.sqrt y := Nat.le_sqrt.mpr (by nlinarith [hy16])
    have hs_ge_x0 : x₀lam ≤ Nat.sqrt y := by
      rw [Nat.le_sqrt]
      calc x₀lam * x₀lam = x₀lam ^ 2 := by ring
        _ ≤ y := hyx0
    have hlogs : Real.log y / 4 ≤ Real.log (Nat.sqrt y) := Salt.TwinBar.log_natSqrt_ge hy16
    have hL4pos : 0 < Real.log y / 4 := by linarith
    have hsmall : ∀ b ∈ Finset.Icc 1 (Nat.sqrt y),
        ‖MlambdaChi χ t (y / b)‖
          ≤ (C * (4 : ℝ) ^ A / (Real.log y) ^ A) * (y : ℝ) / (b : ℝ) := by
      intro b hb
      rw [Finset.mem_Icc] at hb
      obtain ⟨hb1, hbs⟩ := hb
      have hbpos : 0 < b := hb1
      have hts : Nat.sqrt y ≤ y / b := by
        rw [Nat.le_div_iff_mul_le hbpos]
        calc Nat.sqrt y * b ≤ Nat.sqrt y * Nat.sqrt y := by gcongr
          _ ≤ y := Nat.sqrt_le y
      have htx : x₀lam ≤ y / b := le_trans hs_ge_x0 hts
      have hlogt : Real.log y / 4 ≤ Real.log ((y / b : ℕ) : ℝ) := by
        refine le_trans hlogs ?_
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.sqrt y))
        exact_mod_cast hts
      have hgate : (q : ℝ) ≤ (Real.log ((y / b : ℕ) : ℝ)) ^ (11 : ℕ) := by
        have hratio : (1 : ℝ) ≤ Real.log y / (4 : ℝ) ^ (11 : ℕ) :=
          (one_le_div (by positivity)).mpr hlog4
        have h10 : (Real.log y) ^ (10 : ℕ) ≤ (Real.log y / 4) ^ (11 : ℕ) := by
          calc (Real.log y) ^ (10 : ℕ) = (Real.log y) ^ (10 : ℕ) * 1 := by ring
            _ ≤ (Real.log y) ^ (10 : ℕ) * (Real.log y / (4 : ℝ) ^ (11 : ℕ)) :=
                mul_le_mul_of_nonneg_left hratio (pow_nonneg hL0 10)
            _ = (Real.log y / 4) ^ (11 : ℕ) := by rw [div_pow]; ring
        have h11 : (Real.log y / 4) ^ (11 : ℕ)
            ≤ (Real.log ((y / b : ℕ) : ℝ)) ^ (11 : ℕ) := by
          have h04 : (0 : ℝ) ≤ Real.log y / 4 := by linarith
          gcongr
        linarith
      have hht : |t| ≤ (Nat.sqrt (y / b) : ℝ) :=
        le_trans ht (by exact_mod_cast Nat.sqrt_le_sqrt hts)
      have hMt := hLamBound (y / b) htx q χ hgate t hht
      have hrpow : (Real.log y / 4) ^ A ≤ (Real.log ((y / b : ℕ) : ℝ)) ^ A :=
        Real.rpow_le_rpow hL4pos.le hlogt hA.le
      have hcast : ((y / b : ℕ) : ℝ) ≤ (y : ℝ) / (b : ℝ) :=
        Nat.cast_div_le (m := y) (n := b) (α := ℝ)
      calc ‖MlambdaChi χ t (y / b)‖
          ≤ C * ((y / b : ℕ) : ℝ) / (Real.log ((y / b : ℕ) : ℝ)) ^ A := hMt
        _ ≤ C * ((y / b : ℕ) : ℝ) / (Real.log y / 4) ^ A :=
              div_le_div_of_nonneg_left (mul_nonneg hCpos.le (Nat.cast_nonneg _))
                (Real.rpow_pos_of_pos hL4pos A) hrpow
        _ = C * (4 : ℝ) ^ A * ((y / b : ℕ) : ℝ) / (Real.log y) ^ A := by
              rw [Real.div_rpow hL0 (by norm_num), div_div_eq_mul_div]; ring
        _ ≤ C * (4 : ℝ) ^ A * ((y : ℝ) / (b : ℝ)) / (Real.log y) ^ A := by
              have hCoef : (0 : ℝ) ≤ C * (4 : ℝ) ^ A := mul_nonneg hCpos.le h4A.le
              gcongr
        _ = (C * (4 : ℝ) ^ A / (Real.log y) ^ A) * (y : ℝ) / (b : ℝ) := by ring
    have hBnn : (0 : ℝ) ≤ C * (4 : ℝ) ^ A / (Real.log y) ^ A :=
      div_nonneg (mul_nonneg hCpos.le h4A.le) hLApos.le
    have hmono : ∀ b : ℕ,
        lamTailWeightMask mask r b / (b : ℝ) ≤ maskTailWeight mask r b / (b : ℝ) := by
      intro b
      have h := lamTailWeightMask_le_maskTailWeight (mask := mask) hr1 b
      gcongr
    have hsplit := norm_MlamGrChiMask_le_split χ t mask r y hr1 hBnn hsmall
      (le_trans (Finset.sum_le_sum fun b _ => hmono b) hmass)
      (le_trans (Finset.sum_le_sum fun b _ => hmono b) htail)
    calc ‖MlamGrChiMask χ t mask r y‖
        ≤ (C * (4 : ℝ) ^ A / (Real.log y) ^ A) * M * (y : ℝ)
            + (1 / (Real.log y) ^ A) * (y : ℝ) := hsplit
      _ = (C * (4 : ℝ) ^ A * M + 1) * y / (Real.log y) ^ A := by
          field_simp
  rw [Filter.eventually_atTop] at key
  obtain ⟨N, hN⟩ := key
  refine ⟨N, ?_⟩
  intro M hM
  refine ⟨C * (4 : ℝ) ^ A * M + 1, ?_, le_rfl, fun y hy => hN y hy M hM⟩
  have h : (0 : ℝ) ≤ C * (4 : ℝ) ^ A * M := mul_nonneg (mul_nonneg hCpos.le h4A.le) hM
  linarith

/-- **Link 3, twin** (`piece_partial_sum_rate_split_graded_prod_at`) — the landed proof,
fed link 2's body at `C`; the per-block cap reads the same `C`. -/
theorem piece_partial_sum_rate_split_graded_prod_at {A C : ℝ} (hA : 0 < A)
    (h : ∃ x₀ : ℕ, ∀ M : ℝ, 0 ≤ M → ∃ C' : ℝ, 0 < C' ∧
        C' ≤ C * (4 : ℝ) ^ A * M + 1 ∧ ∀ y : ℕ, x₀ ≤ y →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
          (q : ℝ) ≤ (Real.log y) ^ (10 : ℕ) →
            ∀ t : ℝ, |t| ≤ (Nat.sqrt (Nat.sqrt y) : ℝ) →
              ∀ (mask : ℕ → Bool) (r : ℝ), 0 ≤ r → r ≤ 1 →
                (∑ b ∈ Finset.Icc 1 (Nat.sqrt y), maskTailWeight mask r b / (b : ℝ)) ≤ M →
                (∑ b ∈ Finset.Ioc (Nat.sqrt y) y, maskTailWeight mask r b / (b : ℝ))
                    ≤ 1 / (Real.log y) ^ A →
                ‖MlamGrChiMask χ t mask r y‖ ≤ C' * y / (Real.log y) ^ A) :
    ∃ x₀ : ℕ, ∀ (P Q P₁ Q₁ P₂ Q₂ : ℕ), 4 ≤ P → P ≤ Q →
      4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ →
      ∃ C' : ℝ, 0 < C' ∧
        C' ≤ C * (4 : ℝ) ^ A * (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂) + 1 ∧
        ∀ k : ℕ, x₀ ≤ k → 16 ≤ k →
        16 * A * Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) →
        8 * A * Real.log (Real.log (k : ℝ)) * Real.log (Q : ℝ) ≤ Real.log (k : ℝ) →
        Real.exp (2 * Real.exp 1
            * (Real.log (Real.log (Q : ℝ)) - Real.log (Real.log (P : ℝ)) + 25))
          ≤ (Real.log (k : ℝ)) ^ A →
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
          (q : ℝ) ≤ (Real.log k) ^ (10 : ℕ) →
          ∀ t : ℝ, |t| ≤ (Nat.sqrt (Nat.sqrt k) : ℝ) →
          ∀ (𝒥 : Finset ℕ) (Pseq Qseq : ℕ → ℕ),
            (∀ j ∈ 𝒥, P ≤ Pseq j) → (∀ j ∈ 𝒥, Qseq j ≤ Q) →
            (∀ j ∈ 𝒥, (P₁ ≤ Pseq j ∧ Qseq j ≤ Q₁) ∨ (P₂ ≤ Pseq j ∧ Qseq j ≤ Q₂)) →
            ‖∑ n ∈ Finset.Icc 1 k, pieceDatum χ 𝒥 Pseq Qseq n * eIu (-t) n‖
              ≤ C' * k / (Real.log k) ^ A := by
  obtain ⟨x₀, hsplit⟩ := h
  refine ⟨x₀, ?_⟩
  intro P Q P₁ Q₁ P₂ Q₂ hP4 hPQ h₁4 h₁ h₂4 h₂
  obtain ⟨C', hC'pos, hC'le, hrate⟩ := hsplit
    (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  refine ⟨C', hC'pos, hC'le, ?_⟩
  intro k hk hk16 hgHalf hgO1 hgWin q _ χ hq t ht 𝒥 Pseq Qseq hP hQ hblk
  rw [piece_partial_sum_eq]
  have hts : |(-t)| ≤ (Nat.sqrt (Nat.sqrt k) : ℝ) := by rwa [abs_neg]
  exact hrate k hk q χ hq (-t) hts (jMask 𝒥 Pseq Qseq) 0 le_rfl zero_le_one
    (jMask_mass_le_prod _ h₁4 h₁ h₂4 h₂ hblk)
    (jMask_htail_le k A hA hP4 hPQ hk16 hgHalf hgO1 hgWin hP hQ)

/-- **Link 4, twin** (`m4_hpiece_at_door_split_graded_prod_gk_at`) — the landed proof, fed
link 3's body at `C`. -/
theorem m4_hpiece_at_door_split_graded_prod_gk_at (K : ℕ) {A C : ℝ} (hA : 0 < A)
    (h : ∃ x₀ : ℕ, ∀ (P Q P₁ Q₁ P₂ Q₂ : ℕ), 4 ≤ P → P ≤ Q →
        4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ →
        ∃ C' : ℝ, 0 < C' ∧
          C' ≤ C * (4 : ℝ) ^ A * (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂) + 1 ∧
          ∀ k : ℕ, x₀ ≤ k → 16 ≤ k →
          16 * A * Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) →
          8 * A * Real.log (Real.log (k : ℝ)) * Real.log (Q : ℝ) ≤ Real.log (k : ℝ) →
          Real.exp (2 * Real.exp 1
              * (Real.log (Real.log (Q : ℝ)) - Real.log (Real.log (P : ℝ)) + 25))
            ≤ (Real.log (k : ℝ)) ^ A →
          ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
            (q : ℝ) ≤ (Real.log k) ^ (10 : ℕ) →
            ∀ t : ℝ, |t| ≤ (Nat.sqrt (Nat.sqrt k) : ℝ) →
            ∀ (𝒥 : Finset ℕ) (Pseq Qseq : ℕ → ℕ),
              (∀ j ∈ 𝒥, P ≤ Pseq j) → (∀ j ∈ 𝒥, Qseq j ≤ Q) →
              (∀ j ∈ 𝒥, (P₁ ≤ Pseq j ∧ Qseq j ≤ Q₁) ∨ (P₂ ≤ Pseq j ∧ Qseq j ≤ Q₂)) →
              ‖∑ n ∈ Finset.Icc 1 k, pieceDatum χ 𝒥 Pseq Qseq n * eIu (-t) n‖
                ≤ C' * k / (Real.log k) ^ A) :
    ∃ x₀ : ℕ, ∀ (P Q P₁ Q₁ P₂ Q₂ : ℕ), 4 ≤ P → P ≤ Q →
      4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ →
      ∃ C' : ℝ, 0 < C' ∧
        C' ≤ C * (4 : ℝ) ^ A * (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂) + 1 ∧
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M Xd N : ℕ) {X : ℝ},
          ((Xd : ℕ) : ℝ) = X → (400 : ℝ) ≤ X → x₀ ≤ Xd → 16 ≤ Xd →
          (q : ℝ) ≤ (Real.log X) ^ (10 : ℕ) →
          (∀ j ∈ Finset.Icc 1 2, P ≤ calP (Adoor M) (s13GK K M) j) →
          (∀ j ∈ Finset.Icc 1 2, calQK (Adoor M) (s13GK K M) M j ≤ Q) →
          (∀ j ∈ Finset.Icc 1 2,
              (P₁ ≤ calP (Adoor M) (s13GK K M) j
                  ∧ calQK (Adoor M) (s13GK K M) M j ≤ Q₁)
                ∨ (P₂ ≤ calP (Adoor M) (s13GK K M) j
                  ∧ calQK (Adoor M) (s13GK K M) M j ≤ Q₂)) →
          (∀ k : ℕ, Xd ≤ k → k ≤ N →
            16 * A * Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ)) →
          (∀ k : ℕ, Xd ≤ k → k ≤ N →
            8 * A * Real.log (Real.log (k : ℝ)) * Real.log (Q : ℝ) ≤ Real.log (k : ℝ)) →
          (∀ k : ℕ, Xd ≤ k → k ≤ N →
            Real.exp (2 * Real.exp 1
                * (Real.log (Real.log (Q : ℝ)) - Real.log (Real.log (P : ℝ)) + 25))
              ≤ (Real.log (k : ℝ)) ^ A) →
          ∀ 𝒥 ∈ (Finset.Icc 1 2).powerset, ∀ t : ℝ, |t| ≤ seamT0 X →
            ∀ k : ℕ, Xd ≤ k → k ≤ N →
              ‖∑ n ∈ Finset.Icc 1 k,
                  pieceDatum χ 𝒥 (calP (Adoor M) (s13GK K M)) (calQK (Adoor M) (s13GK K M) M) n
                    * eIu (-t) n‖
                ≤ (C' / (Real.log X) ^ A) * (k : ℝ) := by
  obtain ⟨x₀, hsplit⟩ := h
  refine ⟨x₀, ?_⟩
  intro P Q P₁ Q₁ P₂ Q₂ hP4 hPQ h₁4 h₁ h₂4 h₂
  obtain ⟨C', hC'pos, hC'le, hrate⟩ := hsplit P Q P₁ Q₁ P₂ Q₂ hP4 hPQ h₁4 h₁ h₂4 h₂
  refine ⟨C', hC'pos, hC'le, ?_⟩
  intro q _ χ M Xd N X hXd hX400 hx₀ h16 hq hcovP hcovQ hcovB hgHalf hgO1 hgWin 𝒥 h𝒥 t ht k
    hk1 hk2
  have h𝒥sub : 𝒥 ⊆ Finset.Icc 1 2 := Finset.mem_powerset.mp h𝒥
  have hX0 : (0 : ℝ) < X := by linarith
  have hXk : X ≤ (k : ℝ) := by
    rw [← hXd]
    exact_mod_cast hk1
  have hLXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hLk : Real.log X ≤ Real.log (k : ℝ) := Real.log_le_log hX0 hXk
  have hLkpos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hLXpos hLk
  have hk16 : 16 ≤ k := le_trans h16 hk1
  have hkx₀ : x₀ ≤ k := le_trans hx₀ hk1
  have hqk : (q : ℝ) ≤ (Real.log (k : ℝ)) ^ (10 : ℕ) := by
    refine le_trans hq ?_
    gcongr
  have hth : |t| ≤ (Nat.sqrt (Nat.sqrt k) : ℝ) := by
    refine le_trans ht (le_trans (seamT0_le_sqrt_sqrt hXd hX400) ?_)
    exact_mod_cast Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hk1)
  have hmain := hrate k hkx₀ hk16 (hgHalf k hk1 hk2) (hgO1 k hk1 hk2) (hgWin k hk1 hk2)
    q χ hqk t hth 𝒥 _ _ (fun j hj => hcovP j (h𝒥sub hj)) (fun j hj => hcovQ j (h𝒥sub hj))
    (fun j hj => hcovB j (h𝒥sub hj))
  refine le_trans hmain ?_
  have hLAX : (0 : ℝ) < (Real.log X) ^ A := Real.rpow_pos_of_pos hLXpos A
  have hLAk : (Real.log X) ^ A ≤ (Real.log (k : ℝ)) ^ A :=
    Real.rpow_le_rpow hLXpos.le hLk hA.le
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [show C' / (Real.log X) ^ A * (k : ℝ) = C' * (k : ℝ) / (Real.log X) ^ A from by ring]
  exact div_le_div_of_nonneg_left (mul_nonneg hC'pos.le hk0) hLAX hLAk

/-- **Link 5, twin** (`m4_hT0band_at_door_discharged_split_graded_prod_gk_at`) — the landed
proof, fed link 4's body at `C`. -/
theorem m4_hT0band_at_door_discharged_split_graded_prod_gk_at (K : ℕ) {A C : ℝ}
    (h : ∃ x₀ : ℕ, ∀ (P Q P₁ Q₁ P₂ Q₂ : ℕ), 4 ≤ P → P ≤ Q →
        4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ →
        ∃ C' : ℝ, 0 < C' ∧
          C' ≤ C * (4 : ℝ) ^ A * (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂) + 1 ∧
          ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M Xd N : ℕ) {X : ℝ},
            ((Xd : ℕ) : ℝ) = X → (400 : ℝ) ≤ X → x₀ ≤ Xd → 16 ≤ Xd →
            (q : ℝ) ≤ (Real.log X) ^ (10 : ℕ) →
            (∀ j ∈ Finset.Icc 1 2, P ≤ calP (Adoor M) (s13GK K M) j) →
            (∀ j ∈ Finset.Icc 1 2, calQK (Adoor M) (s13GK K M) M j ≤ Q) →
            (∀ j ∈ Finset.Icc 1 2,
                (P₁ ≤ calP (Adoor M) (s13GK K M) j
                    ∧ calQK (Adoor M) (s13GK K M) M j ≤ Q₁)
                  ∨ (P₂ ≤ calP (Adoor M) (s13GK K M) j
                    ∧ calQK (Adoor M) (s13GK K M) M j ≤ Q₂)) →
            (∀ k : ℕ, Xd ≤ k → k ≤ N →
              16 * A * Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ)) →
            (∀ k : ℕ, Xd ≤ k → k ≤ N →
              8 * A * Real.log (Real.log (k : ℝ)) * Real.log (Q : ℝ) ≤ Real.log (k : ℝ)) →
            (∀ k : ℕ, Xd ≤ k → k ≤ N →
              Real.exp (2 * Real.exp 1
                  * (Real.log (Real.log (Q : ℝ)) - Real.log (Real.log (P : ℝ)) + 25))
                ≤ (Real.log (k : ℝ)) ^ A) →
            ∀ 𝒥 ∈ (Finset.Icc 1 2).powerset, ∀ t : ℝ, |t| ≤ seamT0 X →
              ∀ k : ℕ, Xd ≤ k → k ≤ N →
                ‖∑ n ∈ Finset.Icc 1 k,
                    pieceDatum χ 𝒥 (calP (Adoor M) (s13GK K M)) (calQK (Adoor M) (s13GK K M) M) n
                      * eIu (-t) n‖
                  ≤ (C' / (Real.log X) ^ A) * (k : ℝ)) :
    ∃ x₀ : ℕ, ∀ (P Q P₁ Q₁ P₂ Q₂ : ℕ), 4 ≤ P → P ≤ Q →
      4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ →
      ∃ C' : ℝ, 0 < C' ∧
        C' ≤ C * (4 : ℝ) ^ A * (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂) + 1 ∧
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M Xd N : ℕ) {X C₁ M₀ : ℝ},
          ((Xd : ℕ) : ℝ) = X → (400 : ℝ) ≤ X → Xd ≤ N → N ≤ 2 * Xd → 1 ≤ C₁ →
          x₀ ≤ Xd → 16 ≤ Xd →
          (q : ℝ) ≤ (Real.log X) ^ (10 : ℕ) →
          (∀ j ∈ Finset.Icc 1 2, P ≤ calP (Adoor M) (s13GK K M) j) →
          (∀ j ∈ Finset.Icc 1 2, calQK (Adoor M) (s13GK K M) M j ≤ Q) →
          (∀ j ∈ Finset.Icc 1 2,
              (P₁ ≤ calP (Adoor M) (s13GK K M) j
                  ∧ calQK (Adoor M) (s13GK K M) M j ≤ Q₁)
                ∨ (P₂ ≤ calP (Adoor M) (s13GK K M) j
                  ∧ calQK (Adoor M) (s13GK K M) M j ≤ Q₂)) →
          (∀ k : ℕ, Xd ≤ k → k ≤ N →
            16 * A * Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ)) →
          (∀ k : ℕ, Xd ≤ k → k ≤ N →
            8 * A * Real.log (Real.log (k : ℝ)) * Real.log (Q : ℝ) ≤ Real.log (k : ℝ)) →
          (∀ k : ℕ, Xd ≤ k → k ≤ N →
            Real.exp (2 * Real.exp 1
                * (Real.log (Real.log (Q : ℝ)) - Real.log (Real.log (P : ℝ)) + 25))
              ≤ (Real.log (k : ℝ)) ^ A) →
          8 * C' ≤ (Real.log X) ^ (A + (-(1 : ℝ) / 2 + 1 / 1000)) →
          4 * Real.log X ^ (-(1 : ℝ) / 2 + 1 / 1000)
              ≤ Real.exp (-(1 / (2 * Real.exp 1)) * M₀) →
          (∫ t in (-(seamT0 X))..(seamT0 X),
              ‖dpolyA (winCutH Xd (doorChiCoeff_gk K χ M)) (seamS0 N X) t‖ ^ 2)
            ≤ t0BandB X (cfbC₁ X C₁) M₀ := by
  obtain ⟨x₀, hsplit⟩ := h
  refine ⟨x₀, ?_⟩
  intro P Q P₁ Q₁ P₂ Q₂ hP4 hPQ h₁4 h₁ h₂4 h₂
  obtain ⟨C', hC'pos, hC'le, hpiece⟩ := hsplit P Q P₁ Q₁ P₂ Q₂ hP4 hPQ h₁4 h₁ h₂4 h₂
  refine ⟨C', hC'pos, hC'le, ?_⟩
  intro q _ χ M Xd N X C₁ M₀ hXd hX400 hXdN hN hC₁ hx₀ h16 hq hcovP hcovQ hcovB hgHalf hgO1
    hgWin hgrade hErr
  have hX3 : (3 : ℝ) ≤ X := by linarith
  have hLXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hLA : (0 : ℝ) < (Real.log X) ^ A := Real.rpow_pos_of_pos hLXpos A
  have hS₀ : (0 : ℝ) ≤ C' / (Real.log X) ^ A := le_of_lt (div_pos hC'pos hLA)
  have hSle : 8 * (C' / (Real.log X) ^ A)
      ≤ 2 * (C₁ * Real.exp (-(1 / (2 * Real.exp 1)) * M₀)
          + 4 * Real.log X ^ (-(1 : ℝ) / 2 + 1 / 1000)) := by
    refine t0datum_grade_of_fit hX3 hC₁ ?_
    calc C' ≤ 8 * C' := by linarith
      _ ≤ (Real.log X) ^ (A + (-(1 : ℝ) / 2 + 1 / 1000)) := hgrade
  exact m4_hT0band_at_door_gk K χ M hX3 hXd hXdN hN hC₁ hS₀ hSle
    (hpiece q χ M Xd N hXd hX400 hx₀ h16 hq hcovP hcovQ hcovB hgHalf hgO1 hgWin) hErr

/-- **⟦THE T0-BAND RIDER HOLDS⟧** (`s16BandT0CBounded_holds`) — the five twins at `C_mu = 1`
(`mmuChiRate_eps` at `ε = 1`) and `A = s13Aexp = 3`: the chain's constant is `2·1·4^3 + 1 = 129`,
and `log 129 ≤ log (exp 40) = 40` because `exp 40 = exp 20 · exp 20 ≥ 21 · 21`. -/
theorem s16BandT0CBounded_holds (K : ℕ) : S16BandT0CBounded K := by
  obtain ⟨x₀mu, hmu⟩ := mmuChiRate_eps mmuChiRate_holds_gated (ε := 1) s13Aexp_pos one_pos
  have hCpos : (0 : ℝ) < 2 * 1 * (4 : ℝ) ^ s13Aexp + 1 := by positivity
  have h1 := MlambdaChi_rate_at (C := 1) s13Aexp_pos one_pos hmu
  have h2 := MlamGrChiMask_rate_split_graded_at s13Aexp_pos hCpos h1
  have h3 := piece_partial_sum_rate_split_graded_prod_at s13Aexp_pos h2
  have h4 := m4_hpiece_at_door_split_graded_prod_gk_at K s13Aexp_pos h3
  obtain ⟨x₀, h5⟩ := m4_hT0band_at_door_discharged_split_graded_prod_gk_at K h4
  have h64 : (4 : ℝ) ^ s13Aexp = 64 := by
    rw [s13Aexp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hlog : Real.log (2 * 1 * (4 : ℝ) ^ s13Aexp + 1) ≤ 40 := by
    rw [h64]
    have h20 := Real.add_one_le_exp (20 : ℝ)
    have hm := mul_le_mul h20 h20 (by norm_num) (Real.exp_pos 20).le
    have h40 : Real.exp 40 = Real.exp 20 * Real.exp 20 := by
      rw [← Real.exp_add]; norm_num
    have hexp : (2 * 1 * 64 + 1 : ℝ) ≤ Real.exp 40 := by
      rw [h40]; nlinarith [hm]
    calc Real.log (2 * 1 * 64 + 1) ≤ Real.log (Real.exp 40) :=
          Real.log_le_log (by norm_num) hexp
      _ = 40 := Real.log_exp 40
  exact ⟨x₀, 2 * 1 * (4 : ℝ) ^ s13Aexp + 1, hCpos, hlog, h5⟩

/-- **⟦THE BAND-LANE RIDER HOLDS⟧** (`s16BandLaneCBounded_holds`) — through the landed bridge
`s16_bandRider_of_T0CBounded`. -/
theorem s16BandLaneCBounded_holds (K : ℕ) : S16BandLaneCBounded K :=
  s16_bandRider_of_T0CBounded K (s16BandT0CBounded_holds K)

/-- `MmuChiRateAt` INHABITED, with no hypothesis: at saving `A = 1` and constant `C = 1`, past the
threshold that `mmuChiRate_eps` reads off the landed `mmuChiRate_holds_gated` (ineffective, as
that threshold already was). -/
theorem mmuChiRateAt_sat : ∃ x₀ : ℕ, MmuChiRateAt 1 1 x₀ :=
  mmuChiRate_eps mmuChiRate_holds_gated one_pos one_pos

open Salt.Tactic in
#audit_axioms Salt.MR.MlambdaChi_rate_at Salt.MR.MlamGrChiMask_rate_split_graded_at
  Salt.MR.piece_partial_sum_rate_split_graded_prod_at
  Salt.MR.m4_hpiece_at_door_split_graded_prod_gk_at
  Salt.MR.m4_hT0band_at_door_discharged_split_graded_prod_gk_at
  Salt.MR.s16BandT0CBounded_holds Salt.MR.s16BandLaneCBounded_holds Salt.MR.mmuChiRateAt_sat

end Salt.MR
