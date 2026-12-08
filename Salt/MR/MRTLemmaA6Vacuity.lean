/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.MRTPropA3
import Salt.Tactic.AuditAxioms

/-!
# ⟦MRT-A6-VACUITY⟧ — `MRTLemmaA6 C` is false at every `C`

`MRTLemmaA6 C` (`MRTPropA3.lean`) quantifies the centre `t₁` of `mrtT0` freely: nothing ties it to
the minimiser of `mrtM`, which is where MRT's Lemma A.6 places it. With `t₁` free, the predicate
fails at every `C`:

* `f ≡ 1`, so `mrtM f X = 0` (`mrtM_one_eq_zero`) and `mrtT0` is its near-`t₁` window;
* `J = 0`, so the signed subset sum is the one empty-set term, `∑_{n ≤ X} 1 = ⌊X⌋₊`;
* `t = 0` and `t₁ = (log X)^{1/16}`, so `t ∈ mrtT0` with `|t − t₁|` at the window's edge.

At `X = exp (K^16)` with `K = 4|C| + 4`, the left side is `⌊X⌋₊ / X > 1/2`, while the right side is
`C·(1/(1 + K) + 1/K) ≤ 2|C|/K < 1/2`.

This is the class of `not_mrtLemmaA4ii` and `not_mrtLemmaA7Statement` in the same file: a statement
whose binders differ from the source's. Its three hypothesis uses in this corpus
(`mrtA6_at_centre`, `mrtA3_T0_bound_of_A6`, `mrtA3_band_bound_of_A6`) held vacuously and are
retired with this record (2026-12-08).
`MRTLemmaA4iiFixed34` (same file) carries the tie `pretDistSq f (costwist t₁) X = mrtM f X`; this
record changes no statement and decides no remedy.
-/

namespace Salt.MR

/-- **`MRTLemmaA6 C` is false at every `C`**: at `f ≡ 1`, `J = 0`, `t = 0`, `t₁ = (log X)^{1/16}`,
`X = exp ((4|C| + 4)^16)`, the left side exceeds `1/2` and the right side is below `1/2`. -/
theorem not_mrtLemmaA6 (C : ℝ) : ¬ MRTLemmaA6 C := by
  intro h
  set K : ℝ := 4 * |C| + 4 with hKdef
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hK4 : (4 : ℝ) ≤ K := by linarith
  have hKpos : (0 : ℝ) < K := by linarith
  set L : ℝ := K ^ (16 : ℕ) with hLdef
  have hLpos : (0 : ℝ) < L := by positivity
  have hL16 : (16 : ℝ) ≤ L := by
    have h4 : (4 : ℝ) ^ (16 : ℕ) ≤ K ^ (16 : ℕ) := pow_le_pow_left₀ (by norm_num) hK4 16
    have h16 : (16 : ℝ) ≤ (4 : ℝ) ^ (16 : ℕ) := by norm_num
    linarith
  set X : ℝ := Real.exp L with hXdef
  have hXpos : (0 : ℝ) < X := Real.exp_pos _
  have hlogX : Real.log X = L := Real.log_exp L
  have hX2 : (2 : ℝ) ≤ X := by
    have := Real.add_one_le_exp L
    linarith
  -- the window radius `(log X)^{1/16}` is exactly `K`
  have hroot : (Real.log X) ^ ((1 : ℝ) / 16) = K := by
    rw [hlogX, hLdef, ← Real.rpow_natCast K 16, ← Real.rpow_mul hKpos.le]
    norm_num
  have hM : mrtM (fun _ => (1 : ℂ)) X = 0 := mrtM_one_eq_zero hXpos.le
  -- `t = 0` lies in `mrtT0` with centre `t₁ = K`
  have hmem : (0 : ℝ) ∈ mrtT0 (mrtM (fun _ => (1 : ℂ)) X) K X X := by
    unfold mrtT0
    have hll : (0 : ℝ) < Real.log (Real.log X) := by
      rw [hlogX]; exact Real.log_pos (by linarith)
    rw [if_neg (by rw [hM]; linarith)]
    refine ⟨by rw [abs_zero]; exact hXpos.le, ?_⟩
    rw [hroot, zero_sub, abs_neg, abs_of_pos hKpos]
  have hf : ∀ n : ℕ, ‖(fun _ => (1 : ℂ)) n‖ ≤ 1 := fun _ => by norm_num
  have hA6 := h (fun _ => (1 : ℂ)) (fun _ => 0) (fun _ => 0) 0 X 0 K hf hXpos hmem
  -- the left side is `⌊X⌋₊ / X`
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
      gJ (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) n * (1 : ℂ) * costwist (-(0 : ℝ)) n = 1 := by
    intro n _
    rw [gJ_empty]
    simp [costwist]
  have hinner : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      gJ (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) n * (1 : ℂ) * costwist (-(0 : ℝ)) n)
      = ((⌊X⌋₊ : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    simp
  have hLHS : ‖(1 / (X : ℂ)) * ∑ 𝒥 ∈ (Finset.Icc 1 0).powerset,
        (-1 : ℂ) ^ 𝒥.card
          * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
              gJ 𝒥 (fun _ => 0) (fun _ => 0) n * (1 : ℂ) * costwist (-(0 : ℝ)) n‖
      = (⌊X⌋₊ : ℝ) / X := by
    have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := by simp
    rw [hIcc, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      hinner]
    have hcast : (1 / (X : ℂ)) * ((⌊X⌋₊ : ℕ) : ℂ) = (((⌊X⌋₊ : ℝ) / X : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_of_nonneg (by positivity)]
  -- the right side is `C·(1/(1+K) + 1/K)`
  have hneg : (Real.log X) ^ (-(1 : ℝ) / 16) = 1 / K := by
    rw [show (-(1 : ℝ) / 16) = -((1 : ℝ) / 16) by ring,
      Real.rpow_neg (by rw [hlogX]; exact hLpos.le), hroot, one_div]
  have hRHS : C * (Real.exp (-(1 / 2) * mrtM (fun _ => (1 : ℂ)) X) / (1 + |(0 : ℝ) - K|)
        + (Real.log X) ^ (-(1 : ℝ) / 16)) = C * (1 / (1 + K) + 1 / K) := by
    rw [hM, hneg, zero_sub, abs_neg, abs_of_pos hKpos]
    simp
  have hA6' : (⌊X⌋₊ : ℝ) / X ≤ C * (1 / (1 + K) + 1 / K) := by
    have := hA6
    simp only [hLHS, hRHS] at this
    exact this
  -- the right side is below `1/2`
  have hA : 0 < 1 / (1 + K) + 1 / K := by positivity
  have hA2 : 1 / (1 + K) + 1 / K ≤ 2 / K := by
    have h1 : 1 / (1 + K) ≤ 1 / K := one_div_le_one_div_of_le hKpos (by linarith)
    have h2 : 1 / K + 1 / K = 2 / K := by ring
    linarith
  have hCle : C * (1 / (1 + K) + 1 / K) ≤ |C| * (2 / K) := by
    calc C * (1 / (1 + K) + 1 / K) ≤ |C| * (1 / (1 + K) + 1 / K) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hA.le
      _ ≤ |C| * (2 / K) := mul_le_mul_of_nonneg_left hA2 hC0
  have hhalf : |C| * (2 / K) < 1 / 2 := by
    rw [show |C| * (2 / K) = (2 * |C|) / K by ring, div_lt_iff₀ hKpos]
    linarith
  -- the left side is above `1/2`
  have hfloor : X - 1 < (⌊X⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one X
    linarith
  have hlow : 1 / 2 < (⌊X⌋₊ : ℝ) / X := by
    rw [lt_div_iff₀ hXpos]
    linarith
  linarith

/-- **A.6 as a statement is false**: no `C > 0` (indeed no `C`) makes `MRTLemmaA6 C` true. -/
theorem not_mrtLemmaA6Statement : ¬ MRTLemmaA6Statement := by
  rintro ⟨C, -, hC⟩
  exact not_mrtLemmaA6 C hC

end Salt.MR

#audit_axioms Salt.MR.not_mrtLemmaA6 Salt.MR.not_mrtLemmaA6Statement
