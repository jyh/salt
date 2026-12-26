/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.BV.Abel
import Salt.BV.SWMaxY

/-!
# Bombieri–Vinogradov with the maximum over `y ≤ x` inside the sum, from Siegel–Walfisz

`psi_BV_of_siegelWalfisz'` bounds `∑_{q ≤ Q} max_a |ψ(y;q,a) − ψ(y,χ₀)/φ(q)|` for each fixed
`y ≤ x`, with constants that do not depend on `y`. The classical theorem has `max_{y ≤ x}` inside
the sum over `q`. The step between the two is elementary: a grid of step `h ≈ x/(log x)^{A+2}` has
at most `2(log x)^{A+2}` points below `x`; the fixed-`y` bound at the exponent `2A+2` pays for all
of them; and between two grid points the discrepancy moves by at most the trivial count of an
interval of length `h`.

* `psi_BV_max_of_siegelWalfisz`: the maximum over `y ≤ x` and over reduced residues, against
  `ψ(y,χ₀)/φ(q)`.
* `psi_BV_choice_of_siegelWalfisz`: the textbook form, against `y/φ(q)`, for every choice of a
  `y_q ≤ x` and of a residue `a_q` coprime to `q` at each modulus `q`.

`Salt/SW/BombieriVinogradovMax.lean` discharges the hypothesis in both.
-/

namespace Salt.BV

open Finset ArithmeticFunction Salt.LS

/-- `max_{y ≤ x}` of the dispersion discrepancy at the modulus `q`. -/
noncomputable def dispDiscMax (x q : ℕ) : ℝ :=
  (Finset.range (x + 1)).sup' ⟨0, by simp⟩ (fun y => dispDisc y q)

/-- An interval of length `h` holds at most `h/q + 1` members of one residue class mod `q`. -/
lemma card_Ioc_filter_mod_le (y₀ h a : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (((Finset.Ioc y₀ (y₀ + h)).filter (fun n => n % q = a % q)).card : ℝ) ≤ (h : ℝ) / q + 1 := by
  have key : (((Finset.Ioc y₀ (y₀ + h)).filter (fun n => n ≡ a [MOD q])).card : ℚ)
      ≤ (h : ℚ) / q + 1 := by
    have h2 := Nat.Ioc_filter_modEq_card y₀ (y₀ + h) (show 0 < q by omega) a
    have h3 : (((Finset.Ioc y₀ (y₀ + h)).filter (fun n => n ≡ a [MOD q])).card : ℚ)
        = ((max (⌊(((y₀ + h : ℕ) : ℚ) - a) / (q : ℚ)⌋
            - ⌊((y₀ : ℚ) - a) / (q : ℚ)⌋) 0 : ℤ) : ℚ) := by
      exact_mod_cast h2
    rw [h3, Int.cast_max, Int.cast_sub, Int.cast_zero]
    have hq0 : (0 : ℚ) ≤ (h : ℚ) / q := by positivity
    refine max_le ?_ (by linarith)
    have u1 := Int.floor_le ((((y₀ + h : ℕ) : ℚ) - a) / (q : ℚ))
    have u2 := Int.lt_floor_add_one (((y₀ : ℚ) - a) / (q : ℚ))
    have e : (((y₀ + h : ℕ) : ℚ) - a) / (q : ℚ) = ((y₀ : ℚ) - a) / q + (h : ℚ) / q := by
      push_cast; ring
    linarith
  have h4 : (((((Finset.Ioc y₀ (y₀ + h)).filter (fun n => n ≡ a [MOD q])).card : ℚ)) : ℝ)
      ≤ (((h : ℚ) / q + 1 : ℚ) : ℝ) := by exact_mod_cast key
  push_cast at h4
  exact h4

/-- `Λ(n) ≤ log x` for `1 ≤ n ≤ x`. -/
private lemma vonMangoldt_le_log_of_le {n x : ℕ} (hn : 1 ≤ n) (hx : n ≤ x) :
    vonMangoldt n ≤ Real.log x :=
  le_trans vonMangoldt_le_log (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hx))

/-- `ψ(y;q,a)` moves by at most `log x · (h/q + 1)` over an interval of length `h` below `x`. -/
lemma psiAP_sub_mem {x y y₀ h q : ℕ} (a : ℕ) (hq : 1 ≤ q) (h0 : y₀ ≤ y) (hy : y ≤ y₀ + h)
    (hyx : y ≤ x) (hx : 1 ≤ x) :
    0 ≤ psiAP y q a - psiAP y₀ q a ∧
      psiAP y q a - psiAP y₀ q a ≤ Real.log x * ((h : ℝ) / q + 1) := by
  have hsub : (Finset.Icc 1 y₀).filter (fun n => n % q = a % q)
      ⊆ (Finset.Icc 1 y).filter (fun n => n % q = a % q) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h0)
  have hsplit := Finset.sum_sdiff (f := fun n => vonMangoldt n) hsub
  have e : psiAP y q a - psiAP y₀ q a
      = ∑ n ∈ (Finset.Icc 1 y).filter (fun n => n % q = a % q) \
          (Finset.Icc 1 y₀).filter (fun n => n % q = a % q), vonMangoldt n := by
    unfold psiAP; linarith
  have hLx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  rw [e]
  refine ⟨Finset.sum_nonneg (fun n _ => vonMangoldt_nonneg), ?_⟩
  have hss : (Finset.Icc 1 y).filter (fun n => n % q = a % q) \
      (Finset.Icc 1 y₀).filter (fun n => n % q = a % q)
        ⊆ (Finset.Ioc y₀ (y₀ + h)).filter (fun n => n % q = a % q) := by
    intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
    refine ⟨⟨?_, by omega⟩, h3⟩
    by_contra hcon
    exact h4 ⟨⟨h1, by omega⟩, h3⟩
  have hb := Finset.sum_le_card_nsmul
    ((Finset.Icc 1 y).filter (fun n => n % q = a % q) \
      (Finset.Icc 1 y₀).filter (fun n => n % q = a % q)) (fun n => vonMangoldt n) (Real.log x)
    (fun n hn => by
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hn
      exact vonMangoldt_le_log_of_le hn.1.1.1 (le_trans hn.1.1.2 hyx))
  rw [nsmul_eq_mul] at hb
  refine le_trans hb ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (card_Ioc_filter_mod_le y₀ h a hq)) hLx
  exact_mod_cast Finset.card_le_card hss

/-- `ψ(y,χ₀)` moves by at most `h · log x` over an interval of length `h` below `x`. -/
lemma norm_psiChi_one_sub_le {x y y₀ h : ℕ} (q : ℕ) (h0 : y₀ ≤ y) (hy : y ≤ y₀ + h)
    (hyx : y ≤ x) (hx : 1 ≤ x) :
    ‖psiChi y (1 : DirichletCharacter ℂ q) - psiChi y₀ (1 : DirichletCharacter ℂ q)‖
      ≤ (h : ℝ) * Real.log x := by
  have hsub : Finset.Icc 1 y₀ ⊆ Finset.Icc 1 y := Finset.Icc_subset_Icc le_rfl h0
  have hsplit := Finset.sum_sdiff
    (f := fun n : ℕ => (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) hsub
  have e : psiChi y (1 : DirichletCharacter ℂ q) - psiChi y₀ (1 : DirichletCharacter ℂ q)
      = ∑ n ∈ Finset.Icc 1 y \ Finset.Icc 1 y₀,
          (vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q) := by
    unfold psiChi; rw [← hsplit]; ring
  have hLx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  rw [e]
  refine le_trans (norm_sum_le _ _) ?_
  have hb := Finset.sum_le_card_nsmul (Finset.Icc 1 y \ Finset.Icc 1 y₀)
    (fun n : ℕ => ‖(vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)‖) (Real.log x)
    (fun n hn => by
      simp only [Finset.mem_sdiff, Finset.mem_Icc] at hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
      calc vonMangoldt n * ‖(1 : DirichletCharacter ℂ q) (n : ZMod q)‖
          ≤ vonMangoldt n * 1 :=
            mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one _ _) vonMangoldt_nonneg
        _ = vonMangoldt n := mul_one _
        _ ≤ Real.log x := vonMangoldt_le_log_of_le hn.1.1 (le_trans hn.1.2 hyx))
  rw [nsmul_eq_mul] at hb
  refine le_trans hb (mul_le_mul_of_nonneg_right ?_ hLx)
  have hss : Finset.Icc 1 y \ Finset.Icc 1 y₀ ⊆ Finset.Ioc y₀ (y₀ + h) := by
    intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
    omega
  have hc := Finset.card_le_card hss
  rw [Nat.card_Ioc] at hc
  exact_mod_cast (by omega : (Finset.Icc 1 y \ Finset.Icc 1 y₀).card ≤ h)

/-- The discrepancy at `y` against that at a point `y₀ ≤ y ≤ y₀ + h`. -/
lemma dispDisc_le_add {x y y₀ h q : ℕ} (hq : 1 ≤ q) (h0 : y₀ ≤ y) (hy : y ≤ y₀ + h)
    (hyx : y ≤ x) (hx : 1 ≤ x) :
    dispDisc y q ≤ dispDisc y₀ q + (Real.log x * ((h : ℝ) / q + 1)
      + (h : ℝ) * Real.log x / q.totient) := by
  have hLx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have hnn : 0 ≤ Real.log x * ((h : ℝ) / q + 1) + (h : ℝ) * Real.log x / q.totient := by positivity
  unfold dispDisc
  split_ifs with hne
  · refine Finset.sup'_le hne _ (fun a ha => ?_)
    have hbase := Finset.le_sup' (fun a => ‖(psiAP y₀ q a : ℂ) -
      psiChi y₀ (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖) ha
    obtain ⟨hA0, hA⟩ := psiAP_sub_mem a hq h0 hy hyx hx
    have hχ := norm_psiChi_one_sub_le q h0 hy hyx hx
    have e : (psiAP y q a : ℂ) - psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)
        = (((psiAP y₀ q a : ℂ) - psiChi y₀ (1 : DirichletCharacter ℂ q) / (q.totient : ℂ))
            + ((psiAP y q a - psiAP y₀ q a : ℝ) : ℂ))
          - (psiChi y (1 : DirichletCharacter ℂ q) - psiChi y₀ (1 : DirichletCharacter ℂ q))
              / (q.totient : ℂ) := by
      push_cast; ring
    have hB : ‖((psiAP y q a - psiAP y₀ q a : ℝ) : ℂ)‖ ≤ Real.log x * ((h : ℝ) / q + 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hA0]; exact hA
    have hCc : ‖(psiChi y (1 : DirichletCharacter ℂ q) - psiChi y₀ (1 : DirichletCharacter ℂ q))
        / (q.totient : ℂ)‖ ≤ (h : ℝ) * Real.log x / q.totient := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hχ (Nat.cast_nonneg _)
    simp only [e]
    refine le_trans (norm_sub_le _ _) ?_
    refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
    linarith
  · linarith

/-- The maximum over `y ≤ x` against the grid `0, h, 2h, …` below `x`. -/
lemma dispDiscMax_le_grid {x h q : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hx : 1 ≤ x) :
    dispDiscMax x q ≤ ∑ j ∈ Finset.range (x / h + 1), dispDisc (h * j) q
      + (Real.log x * ((h : ℝ) / q + 1) + (h : ℝ) * Real.log x / q.totient) := by
  unfold dispDiscMax
  refine Finset.sup'_le _ _ (fun y hy => ?_)
  have hyx : y ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  have hj : y / h ∈ Finset.range (x / h + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hyx))
  have h0 : h * (y / h) ≤ y := Nat.mul_div_le y h
  have h1 : y ≤ h * (y / h) + h := by
    have h2 := Nat.lt_mul_div_succ y (show 0 < h by omega)
    rw [Nat.mul_add, Nat.mul_one] at h2
    exact h2.le
  have h2 := dispDisc_le_add hq h0 h1 hyx hx
  have h3 : dispDisc (h * (y / h)) q ≤ ∑ j ∈ Finset.range (x / h + 1), dispDisc (h * j) q :=
    Finset.single_le_sum (f := fun j => dispDisc (h * j) q)
      (fun j _ => dispDisc_nonneg (h * j) q) hj
  linarith

/-- `∑_{q ≤ Q} 1/q ≤ 1 + log Q`. -/
private lemma sum_one_div_Icc_le (Q : ℕ) : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / q ≤ 1 + Real.log Q := by
  have h := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- **The grid step, summed over `q ≤ Q`.** A bound `M` for every fixed `y ≤ x` gives one for the
maximum over `y ≤ x`, at the price of the number of grid points and of the trivial count between
them. -/
lemma sum_dispDiscMax_le {x h Q : ℕ} {M : ℝ} (hh : 1 ≤ h) (hQ : 1 ≤ Q) (hx : 1 ≤ x)
    (hM : ∀ y ≤ x, ∑ q ∈ Finset.Icc 1 Q, dispDisc y q ≤ M) :
    ∑ q ∈ Finset.Icc 1 Q, dispDiscMax x q
      ≤ ((x / h + 1 : ℕ) : ℝ) * M
        + (Real.log x * ((h : ℝ) * (1 + Real.log Q) + Q)
          + (h : ℝ) * Real.log x * (4 * (1 + Real.log Q))) := by
  have hLx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have hstep : ∑ q ∈ Finset.Icc 1 Q, dispDiscMax x q
      ≤ ∑ q ∈ Finset.Icc 1 Q, (∑ j ∈ Finset.range (x / h + 1), dispDisc (h * j) q
        + (Real.log x * ((h : ℝ) / q + 1) + (h : ℝ) * Real.log x / q.totient)) :=
    Finset.sum_le_sum (fun q hq => dispDiscMax_le_grid (Finset.mem_Icc.mp hq).1 hh hx)
  refine le_trans hstep ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have hgrid : ∑ j ∈ Finset.range (x / h + 1), ∑ q ∈ Finset.Icc 1 Q, dispDisc (h * j) q
      ≤ ((x / h + 1 : ℕ) : ℝ) * M := by
    have hb := Finset.sum_le_card_nsmul (Finset.range (x / h + 1))
      (fun j => ∑ q ∈ Finset.Icc 1 Q, dispDisc (h * j) q) M (fun j hj => hM _ (by
        have hj' : j ≤ x / h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc h * j ≤ h * (x / h) := Nat.mul_le_mul_left h hj'
          _ ≤ x := Nat.mul_div_le x h))
    rwa [Finset.card_range, nsmul_eq_mul] at hb
  have h1 : ∑ q ∈ Finset.Icc 1 Q, Real.log x * ((h : ℝ) / q + 1)
      ≤ Real.log x * ((h : ℝ) * (1 + Real.log Q) + Q) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hLx
    · calc ∑ q ∈ Finset.Icc 1 Q, (h : ℝ) / q
          = (h : ℝ) * ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / q := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun q _ => by ring)
        _ ≤ (h : ℝ) * (1 + Real.log Q) :=
            mul_le_mul_of_nonneg_left (sum_one_div_Icc_le Q) (Nat.cast_nonneg h)
    · simp
  have h2 : ∑ q ∈ Finset.Icc 1 Q, (h : ℝ) * Real.log x / (q.totient : ℝ)
      ≤ (h : ℝ) * Real.log x * (4 * (1 + Real.log Q)) := by
    calc ∑ q ∈ Finset.Icc 1 Q, (h : ℝ) * Real.log x / (q.totient : ℝ)
        = (h : ℝ) * Real.log x * ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun q _ => by ring)
      _ ≤ (h : ℝ) * Real.log x * (4 * (1 + Real.log Q)) :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_le Q hQ) (by positivity)
  exact add_le_add hgrid (add_le_add h1 h2)

/-- `(log x)^A · (log x)² ≤ (2(A+2))^{A+2} · √x`. -/
lemma log_rpow_mul_sq_le_sqrt {A : ℝ} (hA : 0 < A) {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ A * (Real.log x) ^ 2 ≤ (2 * (A + 2)) ^ (A + 2) * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hε : 0 < 1 / (2 * (A + 2)) := by positivity
  have h1 : Real.log x ≤ (2 * (A + 2)) * x ^ (1 / (2 * (A + 2))) := by
    have h := Real.log_le_rpow_div hx0 hε
    calc Real.log x ≤ x ^ (1 / (2 * (A + 2))) / (1 / (2 * (A + 2))) := h
      _ = (2 * (A + 2)) * x ^ (1 / (2 * (A + 2))) := by rw [div_div_eq_mul_div]; ring
  have h2 : (Real.log x) ^ (A + 2) ≤ ((2 * (A + 2)) * x ^ (1 / (2 * (A + 2)))) ^ (A + 2) :=
    Real.rpow_le_rpow hL h1 (by linarith)
  have h3 : ((2 * (A + 2)) * x ^ (1 / (2 * (A + 2)))) ^ (A + 2)
      = (2 * (A + 2)) ^ (A + 2) * Real.sqrt x := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0 _), ← Real.rpow_mul hx0,
      Real.sqrt_eq_rpow]
    congr 2
    field_simp
  have h4 : (Real.log x) ^ (A + 2) = (Real.log x) ^ A * (Real.log x) ^ 2 := by
    rw [Real.rpow_add_of_nonneg hL hA.le (by norm_num), Real.rpow_two]
  rw [← h4, ← h3]
  exact h2

/-- **Bombieri–Vinogradov with `max_{y ≤ x}` inside the sum, from Siegel–Walfisz.** For every
`A > 0` there are `B, C ≥ 0` such that for all `x ≥ 2` the sum over `q ≤ √x/(log x)^B` of
`max_{y ≤ x} max_{(a,q)=1} |ψ(y;q,a) − ψ(y,χ₀)/φ(q)|` is at most `C·x/(log x)^A`. -/
theorem psi_BV_max_of_siegelWalfisz (hSW : SiegelWalfisz) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, dispDiscMax x q
        ≤ C * x / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨B, C', hB, hC', hBV⟩ := psi_BV_of_siegelWalfisz' hSW (2 * A + 2) (by linarith)
  set c₁ : ℝ := (2 * (A + 2)) ^ (A + 2) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hmaxnn : ∀ x q : ℕ, 0 ≤ dispDiscMax x q := fun x q =>
    le_trans (dispDisc_nonneg 0 q)
      (Finset.le_sup' (fun y => dispDisc y q) (Finset.mem_range.mpr (Nat.succ_pos x)))
  set S₂ : ℝ := ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt (2 : ℕ) / (Real.log (2 : ℕ)) ^ B⌋₊, dispDiscMax 2 q
    with hS₂
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg (fun q _ => hmaxnn 2 q)
  have hlog2 : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
  have hP2 : 0 < (Real.log (2 : ℕ)) ^ A := Real.rpow_pos_of_pos hlog2 A
  set C₀ : ℝ := 2 * C' + 10 + 11 * c₁ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨B, C₀ + S₂ * (Real.log (2 : ℕ)) ^ A, hB, by positivity, ?_⟩
  intro x hx
  rcases Nat.lt_or_ge x 3 with hx3 | hx3
  · obtain rfl : x = 2 := by omega
    rw [le_div_iff₀ hP2, ← hS₂]
    have h0 : 0 ≤ S₂ * (Real.log (2 : ℕ)) ^ A := by positivity
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    nlinarith
  · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
    set L : ℝ := Real.log (x : ℝ) with hLdef
    have hL1 : 1 ≤ L := by
      have h3 : Real.exp 1 ≤ (x : ℝ) :=
        le_trans Real.exp_one_lt_three.le (by exact_mod_cast hx3)
      exact (Real.le_log_iff_exp_le hx0).mpr h3
    have hL0 : 0 < L := by linarith
    set P : ℝ := L ^ A with hPdef
    have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 A
    have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hA.le
    set Q : ℕ := ⌊Real.sqrt (x : ℝ) / L ^ B⌋₊ with hQdef
    have hextra : 0 ≤ S₂ * (Real.log (2 : ℕ)) ^ A := by positivity
    suffices hmain : ∑ q ∈ Finset.Icc 1 Q, dispDiscMax x q ≤ C₀ * x / P by
      refine le_trans hmain (div_le_div_of_nonneg_right ?_ hP0.le)
      exact mul_le_mul_of_nonneg_right (by linarith) hx0.le
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQ1
    · rw [hQ0]
      simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
      positivity
    · set W : ℝ := P * L ^ 2 with hWdef
      have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
      have hW1 : 1 ≤ W := by nlinarith
      have hW0 : 0 < W := by linarith
      set h : ℕ := ⌈(x : ℝ) / W⌉₊ with hhdef
      have hxW : 0 < (x : ℝ) / W := by positivity
      have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hxW).ne'
      have hhle : (h : ℝ) ≤ (x : ℝ) / W + 1 := (Nat.ceil_lt_add_one hxW.le).le
      have hhge : (x : ℝ) / W ≤ h := Nat.le_ceil _
      have hh0 : (0 : ℝ) < h := lt_of_lt_of_le hxW hhge
      -- the number of grid points
      have hN : ((x / h + 1 : ℕ) : ℝ) ≤ 2 * W := by
        have h1 : ((x / h : ℕ) : ℝ) ≤ (x : ℝ) / h := Nat.cast_div_le
        have h2 : (x : ℝ) / h ≤ W := by
          rw [div_le_iff₀ hh0]
          rw [div_le_iff₀ hW0] at hhge
          linarith
        push_cast
        linarith
      -- the range of moduli
      have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = x := Real.mul_self_sqrt hx0.le
      have hs1 : 1 ≤ Real.sqrt (x : ℝ) := Real.one_le_sqrt.mpr hx1
      have hQs : (Q : ℝ) ≤ Real.sqrt (x : ℝ) := by
        refine le_trans (Nat.floor_le (by positivity)) ?_
        exact div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hL1 hB)
      have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      have hlogQ : Real.log Q ≤ L :=
        Real.log_le_log (by linarith) (by nlinarith)
      have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1'
      -- the fixed-`y` bound at the exponent `2A + 2`
      have hexp : L ^ (2 * A + 2) = W * P := by
        rw [show 2 * A + 2 = (A + 2) + A by ring, Real.rpow_add hL0, Real.rpow_add hL0,
          Real.rpow_two]
      have hM : ∀ y ≤ x, ∑ q ∈ Finset.Icc 1 Q, dispDisc y q ≤ C' * x / (W * P) := by
        intro y hy
        have h1 := hBV x y hx hy
        rwa [← hLdef, hexp, ← hQdef] at h1
      refine le_trans (sum_dispDiscMax_le hh1 hQ1 (by omega) hM) ?_
      rw [← hLdef]
      have hlogpow : W ≤ c₁ * Real.sqrt x := log_rpow_mul_sq_le_sqrt hA hx1
      have hWx : W ≤ c₁ * x := by
        refine le_trans hlogpow (mul_le_mul_of_nonneg_left ?_ hc₁0)
        nlinarith
      rw [le_div_iff₀ hP0]
      have hT1 : ((x / h + 1 : ℕ) : ℝ) * (C' * x / (W * P)) * P ≤ 2 * C' * x := by
        have h0 : 0 ≤ C' * x / (W * P) * P := by positivity
        calc ((x / h + 1 : ℕ) : ℝ) * (C' * x / (W * P)) * P
            = ((x / h + 1 : ℕ) : ℝ) * (C' * x / (W * P) * P) := by ring
          _ ≤ 2 * W * (C' * x / (W * P) * P) := mul_le_mul_of_nonneg_right hN h0
          _ = 2 * C' * x := by field_simp
      have hhW : (h : ℝ) * W ≤ x + W := by
        have h1 := mul_le_mul_of_nonneg_right hhle hW0.le
        rwa [add_mul, div_mul_cancel₀ _ hW0.ne', one_mul] at h1
      have hT2 : (L * ((h : ℝ) * (1 + Real.log Q) + Q)
          + (h : ℝ) * L * (4 * (1 + Real.log Q))) * P
            ≤ 10 * ((h : ℝ) * W) + L * Real.sqrt x * P := by
        have h1 : 1 + Real.log Q ≤ 2 * L := by linarith
        have h2 : (h : ℝ) * L * (1 + Real.log Q) ≤ (h : ℝ) * L * (2 * L) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : L * (Q : ℝ) ≤ L * Real.sqrt x := mul_le_mul_of_nonneg_left hQs hL0.le
        have h4 : L * ((h : ℝ) * (1 + Real.log Q) + Q) + (h : ℝ) * L * (4 * (1 + Real.log Q))
            ≤ 10 * ((h : ℝ) * L ^ 2) + L * Real.sqrt x := by nlinarith
        calc _ ≤ (10 * ((h : ℝ) * L ^ 2) + L * Real.sqrt x) * P :=
              mul_le_mul_of_nonneg_right h4 hP0.le
          _ = 10 * ((h : ℝ) * W) + L * Real.sqrt x * P := by rw [hWdef]; ring
      have hT3 : L * Real.sqrt x * P ≤ c₁ * x := by
        have hLL : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
        have h1 : L * P ≤ W := by
          have h0 := mul_le_mul_of_nonneg_right hLL hP0.le
          rw [hWdef]
          linarith
        calc L * Real.sqrt x * P = Real.sqrt x * (L * P) := by ring
          _ ≤ Real.sqrt x * W := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt x * (c₁ * Real.sqrt x) :=
              mul_le_mul_of_nonneg_left hlogpow (Real.sqrt_nonneg _)
          _ = c₁ * (Real.sqrt x * Real.sqrt x) := by ring
          _ = c₁ * x := by rw [hsq]
      rw [add_mul]
      have : C₀ * x = 2 * C' * x + (10 * (x + c₁ * x) + c₁ * x) := by rw [hC₀]; ring
      rw [this]
      refine add_le_add hT1 (le_trans hT2 ?_)
      linarith

/-! ## The textbook form: `y/φ(q)` as the main term -/

/-- `|ψ(y) − y| ≤ K·(1 + x/(log x)^A)` for every `y ≤ x`, `x ≥ 3`: Siegel–Walfisz at `q = 1`, with
the scale moved from `y` to `x` by `sup_div_log_pow_le`. -/
lemma abs_psiTot_sub_le_of_siegelWalfisz (hSW : SiegelWalfisz) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℕ, 3 ≤ x → y ≤ x →
      |psiTot y - y| ≤ K * (1 + x / (Real.log x) ^ A) := by
  obtain ⟨K, hK, hKb⟩ := siegelWalfisz_psiTot hSW hA
  obtain ⟨C, hC, hCb⟩ := sup_div_log_pow_le hA
  refine ⟨3 + K * (C + 1), by positivity, fun x y hx hyx => ?_⟩
  have hLx : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hX : 0 ≤ (x : ℝ) / (Real.log x) ^ A := by positivity
  have hKC : 0 ≤ K * C := mul_nonneg hK hC
  have hKX : 0 ≤ K * ((x : ℝ) / (Real.log x) ^ A) := mul_nonneg hK hX
  have hKCX : 0 ≤ K * C * ((x : ℝ) / (Real.log x) ^ A) := mul_nonneg hKC hX
  rcases Nat.lt_or_ge y 3 with hy | hy
  · have hsmall : |psiTot y - y| ≤ 3 := by
      obtain ⟨h0, h1⟩ := psiAP_sub_mem (x := 2) (y₀ := 0) (h := 2) (q := 1) 0 le_rfl
        (Nat.zero_le y) (by omega) (by omega) (by norm_num)
      have hz : psiAP 0 1 0 = 0 := by simp [psiAP]
      rw [hz, sub_zero, psiAP_one] at h0 h1
      have hl : Real.log (2 : ℕ) ≤ 1 := by
        have := Real.log_two_lt_d9
        push_cast
        linarith
      have hl0 : 0 ≤ Real.log (2 : ℕ) := Real.log_nonneg (by norm_num)
      have h2 : psiTot y ≤ 3 := by
        refine le_trans h1 ?_
        push_cast at hl hl0 ⊢
        nlinarith
      have hy2 : (y : ℝ) ≤ 2 := by exact_mod_cast (by omega : y ≤ 2)
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  · have h1 := hKb y hy
    have h2 := hCb x y (by omega) hyx hx
    have h3 : K * y / (Real.log y) ^ A = K * (y / (Real.log y) ^ A) := by ring
    rw [h3] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hK]

/-- The error against `y/φ(q)` from the error against `ψ(y,χ₀)/φ(q)`. -/
lemma abs_psiAP_sub_div_totient_le {x y q a : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q)
    (hyx : y ≤ x) (hx : 1 ≤ x) :
    |psiAP y q a - (y : ℝ) / q.totient|
      ≤ dispDisc y q + (q.primeFactors.card : ℝ) * Real.log x / q.totient
        + |psiTot y - y| / q.totient := by
  have hLx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  rcases Nat.eq_zero_or_pos y with hy0 | hy1
  · subst hy0
    have hz : psiAP 0 q a = 0 := by simp [psiAP]
    have h1 := dispDisc_nonneg 0 q
    have h2 : 0 ≤ (q.primeFactors.card : ℝ) * Real.log x / q.totient := by positivity
    have h3 : 0 ≤ |psiTot 0 - ((0 : ℕ) : ℝ)| / (q.totient : ℝ) := by positivity
    rw [hz]
    simp only [Nat.cast_zero, zero_div, sub_zero, abs_zero] at h3 ⊢
    linarith
  · haveI : NeZero q := ⟨by omega⟩
    have hcop : Nat.Coprime q (a % q) := by
      show Nat.gcd q (a % q) = 1
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
      exact ha.symm
    have h1 : ‖(psiAP y q a : ℂ) - psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖
        ≤ dispDisc y q := by
      have hap : psiAP y q a = psiAP y q (a % q) := by simp [psiAP]
      rw [hap]
      unfold dispDisc
      split_ifs with hne
      · exact Finset.le_sup' (fun a => ‖(psiAP y q a : ℂ) -
          psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hcop⟩)
      · exact absurd ⟨a % q, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hcop⟩⟩ hne
    have h2 : ‖(psiChi y (1 : DirichletCharacter ℂ q) - (psiTot y : ℂ)) / (q.totient : ℂ)‖
        ≤ (q.primeFactors.card : ℝ) * Real.log x / q.totient := by
      rw [norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right (le_trans (norm_psiChi_one_sub_psiTot_le hy1) ?_)
        (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hy1) (by exact_mod_cast hyx)) (Nat.cast_nonneg _)
    have h3 : ‖((psiTot y - y : ℝ) : ℂ) / (q.totient : ℂ)‖ = |psiTot y - y| / q.totient := by
      rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    have e : ((psiAP y q a - (y : ℝ) / q.totient : ℝ) : ℂ)
        = ((psiAP y q a : ℂ) - psiChi y (1 : DirichletCharacter ℂ q) / (q.totient : ℂ))
          + (psiChi y (1 : DirichletCharacter ℂ q) - (psiTot y : ℂ)) / (q.totient : ℂ)
          + ((psiTot y - y : ℝ) : ℂ) / (q.totient : ℂ) := by
      push_cast; ring
    have h4 : |psiAP y q a - (y : ℝ) / q.totient|
        = ‖((psiAP y q a - (y : ℝ) / q.totient : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h4, e, ← h3]
    refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _) ?_) le_rfl)
    exact add_le_add h1 h2

/-- **The Bombieri–Vinogradov theorem in its textbook form, from Siegel–Walfisz.** For every
`A > 0` there are `B, C ≥ 0` such that for all `x ≥ 2`, and for every choice of a `y_q ≤ x` and of
a residue `a_q` coprime to `q` at each modulus `q`,
`∑_{q ≤ √x/(log x)^B} |ψ(y_q; q, a_q) − y_q/φ(q)| ≤ C·x/(log x)^A`. A bound for every choice is a
bound with `max_{y ≤ x} max_{(a,q)=1}` inside the sum. -/
theorem psi_BV_choice_of_siegelWalfisz (hSW : SiegelWalfisz) :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y a : ℕ → ℕ,
      (∀ q, y q ≤ x) → (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
        |psiAP (y q) q (a q) - (y q : ℝ) / q.totient| ≤ C * x / (Real.log x) ^ A := by
  intro A hA
  obtain ⟨B, C₁, hB, hC₁, hBV⟩ := psi_BV_max_of_siegelWalfisz hSW A hA
  obtain ⟨K, hK, hKb⟩ := abs_psiTot_sub_le_of_siegelWalfisz hSW (show 0 < A + 1 by linarith)
  set c₂ : ℝ := (2 * ((A + 1) + 2)) ^ ((A + 1) + 2) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set N₂ : ℕ := ⌊Real.sqrt (2 : ℕ) / (Real.log (2 : ℕ)) ^ B⌋₊ with hN₂
  have hlog2 : 0 < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
  have hP2 : 0 < (Real.log (2 : ℕ)) ^ A := Real.rpow_pos_of_pos hlog2 A
  set C₀ : ℝ := C₁ + 16 * c₂ + 8 * K * (c₂ + 1) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨B, C₀ + 3 * N₂ * (Real.log (2 : ℕ)) ^ A, hB, by positivity, ?_⟩
  intro x hx y a hy ha
  rcases Nat.lt_or_ge x 3 with hx3 | hx3
  · obtain rfl : x = 2 := by omega
    have hterm : ∀ q ∈ Finset.Icc 1 N₂, |psiAP (y q) q (a q) - (y q : ℝ) / q.totient| ≤ 3 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      obtain ⟨h0, h1⟩ := psiAP_sub_mem (x := 2) (y₀ := 0) (h := 2) (a q) hq1
        (Nat.zero_le (y q)) (by have := hy q; omega) (hy q) (by norm_num)
      have hz : psiAP 0 q (a q) = 0 := by simp [psiAP]
      rw [hz, sub_zero] at h0 h1
      have hl : Real.log (2 : ℕ) ≤ 1 := by
        have := Real.log_two_lt_d9
        push_cast
        linarith
      have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have h2q : ((2 : ℕ) : ℝ) / q ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; push_cast; linarith
      have h2 : psiAP (y q) q (a q) ≤ 3 := by
        refine le_trans h1 ?_
        have h3 : 0 ≤ ((2 : ℕ) : ℝ) / q := by positivity
        have h4 := mul_le_mul_of_nonneg_right hl
          (show (0 : ℝ) ≤ ((2 : ℕ) : ℝ) / q + 1 by linarith)
        linarith
      have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hy2 : (y q : ℝ) ≤ 2 := by exact_mod_cast hy q
      have hy0 : (0 : ℝ) ≤ y q := Nat.cast_nonneg _
      have h4 : (y q : ℝ) / q.totient ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h5 : 0 ≤ (y q : ℝ) / q.totient := by positivity
      rw [abs_le]
      constructor <;> linarith
    have hs := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hs
    rw [le_div_iff₀ hP2]
    have h0 : 0 ≤ (N₂ : ℝ) * (Real.log (2 : ℕ)) ^ A := by positivity
    have h1 := mul_le_mul_of_nonneg_right hs hP2.le
    have h2 : (C₀ + 3 * N₂ * (Real.log (2 : ℕ)) ^ A) * ((2 : ℕ) : ℝ)
        = 2 * C₀ + 6 * ((N₂ : ℝ) * (Real.log (2 : ℕ)) ^ A) := by push_cast; ring
    have h3 : (N₂ : ℝ) * 3 * (Real.log (2 : ℕ)) ^ A
        = 3 * ((N₂ : ℝ) * (Real.log (2 : ℕ)) ^ A) := by ring
    rw [← hN₂, h2]
    refine le_trans h1 ?_
    rw [h3]
    linarith
  · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
    have hx0 : (0 : ℝ) < (x : ℝ) := by linarith
    have hBVx := hBV x hx
    set L : ℝ := Real.log (x : ℝ) with hLdef
    have hL1 : 1 ≤ L :=
      (Real.le_log_iff_exp_le hx0).mpr
        (le_trans Real.exp_one_lt_three.le (by exact_mod_cast hx3))
    have hL0 : 0 < L := by linarith
    set P : ℝ := L ^ A with hPdef
    have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 A
    set Q : ℕ := ⌊Real.sqrt (x : ℝ) / L ^ B⌋₊ with hQdef
    have hextra : 0 ≤ 3 * (N₂ : ℝ) * (Real.log (2 : ℕ)) ^ A := by positivity
    suffices hmain : ∑ q ∈ Finset.Icc 1 Q, |psiAP (y q) q (a q) - (y q : ℝ) / q.totient|
        ≤ C₀ * x / P by
      refine le_trans hmain (div_le_div_of_nonneg_right ?_ hP0.le)
      exact mul_le_mul_of_nonneg_right (by linarith) hx0.le
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQ1
    · rw [hQ0]
      simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
      positivity
    · have hsq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = x := Real.mul_self_sqrt hx0.le
      have hs1 : 1 ≤ Real.sqrt (x : ℝ) := Real.one_le_sqrt.mpr hx1
      have hQs : (Q : ℝ) ≤ Real.sqrt (x : ℝ) :=
        le_trans (Nat.floor_le (by positivity))
          (div_le_self (Real.sqrt_nonneg _) (Real.one_le_rpow hL1 hB))
      have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      have hlogQ : Real.log Q ≤ L := Real.log_le_log (by linarith) (by nlinarith)
      have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1'
      set E : ℝ := K * (1 + x / L ^ (A + 1)) with hEdef
      have hE0 : 0 ≤ E := by positivity
      have hstep : ∑ q ∈ Finset.Icc 1 Q, |psiAP (y q) q (a q) - (y q : ℝ) / q.totient|
          ≤ ∑ q ∈ Finset.Icc 1 Q, (dispDiscMax x q + (q.primeFactors.card : ℝ) * L / q.totient
              + E * (1 / (q.totient : ℝ))) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have h1 := abs_psiAP_sub_div_totient_le hq1 (ha q) (hy q) (by omega : 1 ≤ x)
        have h2 : dispDisc (y q) q ≤ dispDiscMax x q :=
          Finset.le_sup' (fun y => dispDisc y q)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (hy q)))
        have h3 : |psiTot (y q) - (y q : ℝ)| / (q.totient : ℝ) ≤ E * (1 / (q.totient : ℝ)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hKb x (y q) hx3 (hy q)) (Nat.cast_nonneg _)
        linarith
      refine le_trans hstep ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hω := sum_omega_mul_le hQ1 hL0.le
      have hφ := sum_inv_totient_le Q hQ1
      have hlogb : Real.logb 2 Q ≤ 2 * L := by
        have h2 := Real.log_two_gt_d9
        rw [Real.logb, div_le_iff₀ (by linarith)]
        nlinarith
      have hlogb0 : 0 ≤ Real.logb 2 Q := Real.logb_nonneg (by norm_num) hQ1'
      have h8 : 4 * (1 + Real.log Q) ≤ 8 * L := by linarith
      have hpow : L ^ (A + 1) = P * L := by
        rw [Real.rpow_add hL0, Real.rpow_one]
      have hc : P * L ^ 3 ≤ c₂ * x := by
        have h1 := log_rpow_mul_sq_le_sqrt (show 0 < A + 1 by linarith) hx1
        rw [← hLdef, hpow, ← hc₂] at h1
        have h2 : c₂ * Real.sqrt x ≤ c₂ * x :=
          mul_le_mul_of_nonneg_left (by nlinarith) hc₂0
        calc P * L ^ 3 = P * L * L ^ 2 := by ring
          _ ≤ c₂ * x := le_trans h1 h2
      have hω' : Real.logb 2 Q * L * (4 * (1 + Real.log Q)) ≤ 16 * L ^ 3 := by
        calc Real.logb 2 Q * L * (4 * (1 + Real.log Q)) ≤ (2 * L) * L * (8 * L) := by
              gcongr
          _ = 16 * L ^ 3 := by ring
      have hφ' : E * ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) ≤ E * (8 * L) :=
        mul_le_mul_of_nonneg_left (le_trans hφ h8) hE0
      have hEP : E * (8 * L) * P ≤ 8 * K * (c₂ + 1) * x := by
        have h1 : E * (8 * L) * P = 8 * K * (L * P + x) := by
          rw [hEdef, hpow]; field_simp
        have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
        have h2 : L * P ≤ c₂ * x := by
          have h0 := mul_le_mul_of_nonneg_left hL3 hP0.le
          linarith
        rw [h1]
        calc 8 * K * (L * P + x) ≤ 8 * K * (c₂ * x + x) := by gcongr
          _ = 8 * K * (c₂ + 1) * x := by ring
      have hBVP : (∑ q ∈ Finset.Icc 1 Q, dispDiscMax x q) * P ≤ C₁ * x := by
        rwa [← le_div_iff₀ hP0]
      rw [le_div_iff₀ hP0, add_mul, add_mul]
      have hωP := mul_le_mul_of_nonneg_right (le_trans hω hω') hP0.le
      have hφP := mul_le_mul_of_nonneg_right hφ' hP0.le
      calc _ ≤ C₁ * x + 16 * L ^ 3 * P + E * (8 * L) * P :=
            add_le_add (add_le_add hBVP hωP) hφP
        _ ≤ C₁ * x + 16 * (c₂ * x) + 8 * K * (c₂ + 1) * x := by
            refine add_le_add (add_le_add le_rfl ?_) hEP
            calc 16 * L ^ 3 * P = 16 * (P * L ^ 3) := by ring
              _ ≤ 16 * (c₂ * x) := by gcongr
        _ = C₀ * x := by rw [hC₀]; ring

end Salt.BV
