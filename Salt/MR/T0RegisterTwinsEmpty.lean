/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.M4RowLinear
import Salt.MR.T0RegisterEmpty

/-!
# The three twins of the `T₀`-free door register are empty too (O114)

`doorRowCarriedT0_empty` (`T0RegisterEmpty`) shows that `DoorRowCarriedT0` has no member once
`Kbox ≥ 0` and `Ccc ≥ 10⁻⁸`. The same register exists in three more forms, and each repeats the
four conjuncts that cannot hold together:

* `DoorRowCarriedT0_gk K`: the growth of the ladder is `3072·2^K·M` in the place of `3072·M`;
* `DoorRowCarriedT0_L`: the anchor of the ladder is `2^36·M` in the place of `2^36·(⌊log₂ M⌋ + 1)`;
* `DoorRowCarriedT0_L_gk K`: both changes.

The proof reads the ladder `𝒫ⱼ = 2^(eⱼ)`, `𝒬Kⱼ = 2^(j²M·eⱼ)` only through two facts: the anchor is
at least `70` when it is not `0`, and the growth is `0` at `M = 0`. The two Mertens windows are
worth `log M` and `log 4M` because `log 𝒬Kⱼ / log 𝒫ⱼ = j²M`, whatever the anchor and the growth
are. So a larger lever `K` or a larger anchor does not help. `t0_from_ladder` is
`T0Empty.t0_from_parts` for a general anchor and growth, and the three theorems are its instances.

The pooled and the joined registers (`DoorRowCarriedT0Pool`, `DoorRowCarriedT0Join` and their
twins) are not treated here.
-/

namespace Salt.MR.T0Empty

/-- **THE GLUE AT A GENERAL LADDER.** `t0_from_parts` for the ladder with anchor `A` and growth `G`:
the anchor is at least `70` when it is not `0`, and `M ≥ 1` when the growth is not `0`. -/
theorem t0_from_ladder {A G M : ℕ} (hA0 : 1 ≤ A → 70 ≤ A) (hG0 : 1 ≤ G → 1 ≤ M)
    {X ε Dmask Kbox Ccc a2 : ℝ} {q : ℕ}
    (hlogX : Real.exp 2 ≤ Real.log X)
    (hQ2X : ((calQK A G M 2 : ℕ) : ℝ) ≤ X)
    (hP2 : (1 : ℝ) < ((calP A G 2 : ℕ) : ℝ))
    (hε0 : (0 : ℝ) ≤ ε) (hεθ : ε ≤ theta293 - 1 / 500) (hε : (8640 : ℝ) ≤ (Real.log X) ^ ε)
    (hmask : ∀ 𝒥 ∈ (Finset.Icc 1 2).powerset,
      (∑ i ∈ 𝒥, ∑ p ∈ blockWindowPrimes (calP A G i) (calQK A G M i) X, (1 : ℝ) / (p : ℝ))
        ≤ Dmask)
    (hgate : 700 * ((5 / 4) * Real.log (Real.log (Real.log X)) + (3 / 4) * Real.log (q : ℝ)
        + (q : ℝ) + (Kbox + (Dmask + 4))) ≤ Real.log (Real.log X))
    (hrow : 5760 * (a2 + Ccc * (2 / (M : ℝ))) ≤ (Real.log X) ^ (-(1 : ℝ) / 500))
    (ha2 : 0 ≤ a2) (hK : 0 ≤ Kbox) (hC : 1 / 10 ^ 8 ≤ Ccc) : False := by
  have he1 : calE A G 1 = A := by simp [calE]
  have he2 : calE A G 2 = A * G * 4 := by
    simp only [calE]
    norm_num [Nat.factorial]
  -- `𝒫₂ > 1` forces a positive exponent, so the anchor, the growth and `M` are positive
  have hAG : A * G * 4 ≠ 0 := by
    intro h0
    rw [calP, he2, h0] at hP2
    norm_num at hP2
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · exact absurd (by simp [h0]) hAG
    · exact h0
  have hG1 : 1 ≤ G := by
    rcases Nat.eq_zero_or_pos G with h0 | h0
    · exact absurd (by simp [h0]) hAG
    · exact h0
  have hA : 70 ≤ A := hA0 hA1
  have hM1 : 1 ≤ M := hG0 hG1
  have hAA : A ≤ A * G * 4 := by
    calc A = A * 1 * 1 := by ring
      _ ≤ A * G * 4 := by gcongr; omega
  have he1' : 70 ≤ calE A G 1 := by rw [he1]; exact hA
  have he2' : 70 ≤ calE A G 2 := by rw [he2]; exact le_trans hA hAA
  -- both windows sit below `X`
  have hQ12 : calQK A G M 1 ≤ calQK A G M 2 := by
    unfold calQK
    apply Nat.pow_le_pow_right (by norm_num)
    rw [he1, he2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right M (by norm_num)) hAA
  have hQ1X : ((calQK A G M 1 : ℕ) : ℝ) ≤ X := le_trans (by exact_mod_cast hQ12) hQ2X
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

/-- The logarithmic anchor `Adoor M` is at least `70`, at every `M`. -/
theorem adoor_ge_seventy (M : ℕ) : 70 ≤ Adoor M :=
  le_trans (by norm_num) (Adoor_ge M)

/-- The linear anchor `AdoorL M = 2^36·M` is at least `70` when it is not `0`. -/
theorem adoorL_ge_seventy {M : ℕ} (h : 1 ≤ AdoorL M) : 70 ≤ AdoorL M := by
  unfold AdoorL at h ⊢
  omega

/-- The growth `3072·M` is not `0` only at `M ≥ 1`. -/
theorem one_le_of_growth {M : ℕ} (h : 1 ≤ 3072 * M) : 1 ≤ M := by omega

/-- The levered growth `3072·2^K·M` is not `0` only at `M ≥ 1`. -/
theorem one_le_of_s13GK {K M : ℕ} (h : 1 ≤ s13GK K M) : 1 ≤ M := by
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · simp [s13GK, h0] at h
  · exact h0

/-- `a2RowsSum_L` is a sum of nonnegative terms (`a2RowsSum_nonneg_pub` at the linear door). -/
theorem a2RowsSum_L_nonneg_pub {M Xd : ℕ} (hXd : 1 ≤ Xd) : 0 ≤ a2RowsSum_L M Xd := by
  have hX : (1 : ℝ) ≤ Xd := by exact_mod_cast hXd
  unfold a2RowsSum_L
  apply Finset.sum_nonneg
  intro j _
  have hH : 0 ≤ calH (H1doorL M) j := by
    unfold calH H1doorL
    apply mul_nonneg (by positivity)
    apply div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hlb : 0 ≤ Real.logb 2 (2 * (Xd : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  have h1 : 0 ≤ (Xd : ℝ) * ((2 * Real.exp 1 * (Xd : ℝ) / calH (H1doorL M) j + 1)
      * (Real.exp 1 / (Xd : ℝ) ^ 2)) := by
    apply mul_nonneg (by positivity)
    apply mul_nonneg
    · have := div_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 * Xd) hH
      linarith
    · positivity
  have h2 : 0 ≤ 16 * Real.logb 2 (2 * (Xd : ℝ)) / ((calP (AdoorL M) (3072 * M) j : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) hlb) (Nat.cast_nonneg _)
  have h3 : 0 ≤ 1 / (Xd : ℝ) := by positivity
  linarith

/-- `X_d ≥ 1` from the pin `X_d = X` and the scale floor `e^2 ≤ log X`. -/
theorem one_le_of_pin {Xd : ℕ} {X : ℝ} (hpin : (Xd : ℝ) = X)
    (hX : Real.exp 2 ≤ Real.log X) : 1 ≤ Xd := by
  rcases Nat.eq_zero_or_pos Xd with h0 | h0
  · subst h0
    rw [← hpin] at hX
    have := Real.exp_pos 2
    simp at hX
    linarith
  · exact h0

end Salt.MR.T0Empty

namespace Salt.MR

set_option maxHeartbeats 1600000 in
-- the register is a 98-conjunct existential, destructured whole, as in `doorRowCarriedT0_empty`;
-- no tactic search happens below, every step is a projection
/-- **THE LEVERED REGISTER IS EMPTY** at `Kbox ≥ 0` and `Ccc ≥ 10⁻⁸`, for every lever `K`, every
instance and every other constant. -/
theorem doorRowCarriedT0_gk_empty (K : ℕ)
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    (hK : 0 ≤ Kbox) (hC : 1 / 10 ^ 8 ≤ Ccc) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (M Xd j : ℕ) (B : ℝ) :
    ¬ DoorRowCarriedT0_gk K Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B := by
  rintro ⟨_, _, _, _, _, _, _, X, _, _, _, _, _, _, _, _, ε, _, _, _, _, _, _, Dmask, d1, -, -,
    d4, -, -, -, -, -, -, -, -, -, d14, -, -, -, -, -, -, -, -, -, -, -, d26, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d60, d61, d62,
    -, -, -, -, -, -, d69, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    d93, -, -, d96, -, -⟩
  obtain ⟨-, -, -, -, -, g6, -, -⟩ := d93
  have hQ2X : ((calQK (Adoor M) (s13GK K M) M 2 : ℕ) : ℝ) ≤ X := by
    rw [← d1]; exact_mod_cast d14
  exact T0Empty.t0_from_ladder (fun _ => T0Empty.adoor_ge_seventy M) T0Empty.one_le_of_s13GK
    d4 hQ2X d26 d60 d61 d62 d69 g6 d96
    (T0Empty.a2RowsSum_nonneg_pub (T0Empty.one_le_of_pin d1 d4)) hK hC

set_option maxHeartbeats 1600000 in
-- the register is a 98-conjunct existential, destructured whole, as in `doorRowCarriedT0_empty`;
-- no tactic search happens below, every step is a projection
/-- **THE LINEAR REGISTER IS EMPTY** at `Kbox ≥ 0` and `Ccc ≥ 10⁻⁸`, for every instance and every
other constant. -/
theorem doorRowCarriedT0_L_empty
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    (hK : 0 ≤ Kbox) (hC : 1 / 10 ^ 8 ≤ Ccc) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (M Xd j : ℕ) (B : ℝ) :
    ¬ DoorRowCarriedT0_L Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B := by
  rintro ⟨_, _, _, _, _, _, _, X, _, _, _, _, _, _, _, _, ε, _, _, _, _, _, _, Dmask, d1, -, -,
    d4, -, -, -, -, -, -, -, -, -, d14, -, -, -, -, -, -, -, -, -, -, -, d26, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d60, d61, d62,
    -, -, -, -, -, -, d69, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    d93, -, -, d96, -, -⟩
  obtain ⟨-, -, -, -, -, g6, -, -⟩ := d93
  have hQ2X : ((calQK (AdoorL M) (3072 * M) M 2 : ℕ) : ℝ) ≤ X := by
    rw [← d1]; exact_mod_cast d14
  exact T0Empty.t0_from_ladder T0Empty.adoorL_ge_seventy T0Empty.one_le_of_growth
    d4 hQ2X d26 d60 d61 d62 d69 g6 d96
    (T0Empty.a2RowsSum_L_nonneg_pub (T0Empty.one_le_of_pin d1 d4)) hK hC

set_option maxHeartbeats 1600000 in
-- the register is a 98-conjunct existential, destructured whole, as in `doorRowCarriedT0_empty`;
-- no tactic search happens below, every step is a projection
/-- **THE LINEAR LEVERED REGISTER IS EMPTY** at `Kbox ≥ 0` and `Ccc ≥ 10⁻⁸`, for every lever `K`,
every instance and every other constant. -/
theorem doorRowCarriedT0_L_gk_empty (K : ℕ)
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    (hK : 0 ≤ Kbox) (hC : 1 / 10 ^ 8 ≤ Ccc) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (M Xd j : ℕ) (B : ℝ) :
    ¬ DoorRowCarriedT0_L_gk K Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B := by
  rintro ⟨_, _, _, _, _, _, _, X, _, _, _, _, _, _, _, _, ε, _, _, _, _, _, _, Dmask, d1, -, -,
    d4, -, -, -, -, -, -, -, -, -, d14, -, -, -, -, -, -, -, -, -, -, -, d26, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, d60, d61, d62,
    -, -, -, -, -, -, d69, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    d93, -, -, d96, -, -⟩
  obtain ⟨-, -, -, -, -, g6, -, -⟩ := d93
  have hQ2X : ((calQK (AdoorL M) (s13GK K M) M 2 : ℕ) : ℝ) ≤ X := by
    rw [← d1]; exact_mod_cast d14
  exact T0Empty.t0_from_ladder T0Empty.adoorL_ge_seventy T0Empty.one_le_of_s13GK
    d4 hQ2X d26 d60 d61 d62 d69 g6 d96
    (T0Empty.a2RowsSum_L_nonneg_pub (T0Empty.one_le_of_pin d1 d4)) hK hC

/-- The three emptiness theorems at one concrete point (`Kbox = 0`, `Ccc = 1`, the trivial character
mod `1`): their two hypotheses are met there, so none of the three is vacuous (the O114 witness). -/
theorem doorRowCarriedT0_twins_empty_witness (K : ℕ) :
    ¬ DoorRowCarriedT0_gk K 0 0 0 0 0 0 0 1 0 0 0 0 (1 : DirichletCharacter ℂ 1) 1 1 0 0 ∧
    ¬ DoorRowCarriedT0_L 0 0 0 0 0 0 0 1 0 0 0 0 (1 : DirichletCharacter ℂ 1) 1 1 0 0 ∧
    ¬ DoorRowCarriedT0_L_gk K 0 0 0 0 0 0 0 1 0 0 0 0 (1 : DirichletCharacter ℂ 1) 1 1 0 0 :=
  ⟨doorRowCarriedT0_gk_empty K le_rfl (by norm_num) _ _ _ _ _,
    doorRowCarriedT0_L_empty le_rfl (by norm_num) _ _ _ _ _,
    doorRowCarriedT0_L_gk_empty K le_rfl (by norm_num) _ _ _ _ _⟩

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.doorRowCarriedT0_gk_empty Salt.MR.doorRowCarriedT0_L_empty
  Salt.MR.doorRowCarriedT0_L_gk_empty Salt.MR.doorRowCarriedT0_twins_empty_witness
  Salt.MR.T0Empty.t0_from_ladder Salt.MR.T0Empty.a2RowsSum_L_nonneg_pub
