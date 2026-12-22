/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.BandRiderBounded
import Salt.MR.S16FlatTerminalLinearLH
import Salt.Tactic.AuditAxioms

/-!
# O114 row 502, the linear half: the band-lane riders at the linear door hold

`S16BandLaneCBoundedL K` is the landed theorem `m4_hband_at_door_slot_split_graded_L_gk` (per-`K`,
proof constant `K`-free; `K` bound before `∃`) with one extra conjunct, `Real.log Cband ≤ 40`, on the chain's own constant.
That constant is minted by `MlambdaChi_rate` as `2·C_mu·4^A + 1` and passes UNCHANGED down the
linear links; the hoist then prices the band at `Cband·4^A·(e^52.5·4^1.05) + 1`. `MmuChiRate`'s
witness is opaque, so this file re-runs the four linear links as `_at` twins, each a copy of the
landed proof with its one `obtain … := <previous link> hMmu A hA` replaced by the previous twin's
body at an explicit constant `C`. The first two links are the door half's twins
(`BandRiderBounded`), fed from `mmuChiRate_eps` at `ε = 1`, so `Cband = 2·1·4^3 + 1 = 129`.

The hoist link reads its socket only to apply its own antecedent and to project `0 < q`, which
both `SocketBaseL` and `SocketBaseLH h` carry as their fourth conjunct. Its twin is therefore
stated over an arbitrary socket predicate with that projection as a hypothesis, and it closes
both riders.

* `piece_partial_sum_rate_split_graded_prod_L_at`,
  `m4_hpiece_at_door_split_graded_prod_L_gk_uniform_at`,
  `m4_hT0band_at_door_discharged_split_graded_prod_L_gk_uniform_at` — the linear links, each at
  the SAME `C` as its input;
* `m4_hband_at_door_slot_split_graded_L_gk_uniform_at` — the hoist, over a socket predicate;
* `s16BandLaneCBoundedL_at_socket` — the chain at `C_mu = 1`, `A = s13Aexp`, at any socket;
* `s16BandLaneCBoundedL_holds K : S16BandLaneCBoundedL K`;
* `s16BandLaneCBoundedLH_holds h K : S16BandLaneCBoundedLH h K`, for every `h`.

Nothing landed is edited: every landed theorem keeps its statement and proof.
-/

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-- **Linear link 3, twin** (`piece_partial_sum_rate_split_graded_prod_L_at`) — the landed
`piece_partial_sum_rate_split_graded_prod_L`, fed link 2's body at `C`; the per-block cap reads
the same `C`. -/
theorem piece_partial_sum_rate_split_graded_prod_L_at {A C : ℝ} (hA : 0 < A)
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
    (jMask_mass_le_prod_L _ h₁4 h₁ h₂4 h₂ hblk)
    (jMask_htail_le k A hA hP4 hPQ hk16 hgHalf hgO1 hgWin hP hQ)

/-- **Linear link 4, twin** (`m4_hpiece_at_door_split_graded_prod_L_gk_uniform_at`) — the landed
`K`-uniform piece rate at the linear door, fed linear link 3's body at `C`. -/
theorem m4_hpiece_at_door_split_graded_prod_L_gk_uniform_at {A C : ℝ} (hA : 0 < A)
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
    ∃ x₀ : ℕ, ∀ (K P Q P₁ Q₁ P₂ Q₂ : ℕ), 4 ≤ P → P ≤ Q →
      4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ →
      ∃ C' : ℝ, 0 < C' ∧
        C' ≤ C * (4 : ℝ) ^ A * (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂) + 1 ∧
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M Xd N : ℕ) {X : ℝ},
          ((Xd : ℕ) : ℝ) = X → (400 : ℝ) ≤ X → x₀ ≤ Xd → 16 ≤ Xd →
          (q : ℝ) ≤ (Real.log X) ^ (10 : ℕ) →
          (∀ j ∈ Finset.Icc 1 2, P ≤ calP (AdoorL M) (s13GK K M) j) →
          (∀ j ∈ Finset.Icc 1 2, calQK (AdoorL M) (s13GK K M) M j ≤ Q) →
          (∀ j ∈ Finset.Icc 1 2,
              (P₁ ≤ calP (AdoorL M) (s13GK K M) j
                  ∧ calQK (AdoorL M) (s13GK K M) M j ≤ Q₁)
                ∨ (P₂ ≤ calP (AdoorL M) (s13GK K M) j
                  ∧ calQK (AdoorL M) (s13GK K M) M j ≤ Q₂)) →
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
                  pieceDatum χ 𝒥 (calP (AdoorL M) (s13GK K M)) (calQK (AdoorL M) (s13GK K M) M) n
                    * eIu (-t) n‖
                ≤ (C' / (Real.log X) ^ A) * (k : ℝ) := by
  obtain ⟨x₀, hsplit⟩ := h
  refine ⟨x₀, ?_⟩
  intro K P Q P₁ Q₁ P₂ Q₂ hP4 hPQ h₁4 h₁ h₂4 h₂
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

/-- **Linear link 5, twin** (`m4_hT0band_at_door_discharged_split_graded_prod_L_gk_uniform_at`)
— the landed `K`-uniform `T₀`-band exit at the linear door, fed linear link 4's body at `C`. -/
theorem m4_hT0band_at_door_discharged_split_graded_prod_L_gk_uniform_at {A C : ℝ}
    (h : ∃ x₀ : ℕ, ∀ (K P Q P₁ Q₁ P₂ Q₂ : ℕ), 4 ≤ P → P ≤ Q →
        4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ →
        ∃ C' : ℝ, 0 < C' ∧
          C' ≤ C * (4 : ℝ) ^ A * (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂) + 1 ∧
          ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M Xd N : ℕ) {X : ℝ},
            ((Xd : ℕ) : ℝ) = X → (400 : ℝ) ≤ X → x₀ ≤ Xd → 16 ≤ Xd →
            (q : ℝ) ≤ (Real.log X) ^ (10 : ℕ) →
            (∀ j ∈ Finset.Icc 1 2, P ≤ calP (AdoorL M) (s13GK K M) j) →
            (∀ j ∈ Finset.Icc 1 2, calQK (AdoorL M) (s13GK K M) M j ≤ Q) →
            (∀ j ∈ Finset.Icc 1 2,
                (P₁ ≤ calP (AdoorL M) (s13GK K M) j
                    ∧ calQK (AdoorL M) (s13GK K M) M j ≤ Q₁)
                  ∨ (P₂ ≤ calP (AdoorL M) (s13GK K M) j
                    ∧ calQK (AdoorL M) (s13GK K M) M j ≤ Q₂)) →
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
                    pieceDatum χ 𝒥 (calP (AdoorL M) (s13GK K M))
                      (calQK (AdoorL M) (s13GK K M) M) n * eIu (-t) n‖
                  ≤ (C' / (Real.log X) ^ A) * (k : ℝ)) :
    ∃ x₀ : ℕ, ∀ (K P Q P₁ Q₁ P₂ Q₂ : ℕ), 4 ≤ P → P ≤ Q →
      4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ →
      ∃ C' : ℝ, 0 < C' ∧
        C' ≤ C * (4 : ℝ) ^ A * (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂) + 1 ∧
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M Xd N : ℕ) {X C₁ M₀ : ℝ},
          ((Xd : ℕ) : ℝ) = X → (400 : ℝ) ≤ X → Xd ≤ N → N ≤ 2 * Xd → 1 ≤ C₁ →
          x₀ ≤ Xd → 16 ≤ Xd →
          (q : ℝ) ≤ (Real.log X) ^ (10 : ℕ) →
          (∀ j ∈ Finset.Icc 1 2, P ≤ calP (AdoorL M) (s13GK K M) j) →
          (∀ j ∈ Finset.Icc 1 2, calQK (AdoorL M) (s13GK K M) M j ≤ Q) →
          (∀ j ∈ Finset.Icc 1 2,
              (P₁ ≤ calP (AdoorL M) (s13GK K M) j
                  ∧ calQK (AdoorL M) (s13GK K M) M j ≤ Q₁)
                ∨ (P₂ ≤ calP (AdoorL M) (s13GK K M) j
                  ∧ calQK (AdoorL M) (s13GK K M) M j ≤ Q₂)) →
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
              ‖dpolyA (winCutH Xd (doorChiCoeff_L_gk K χ M)) (seamS0 N X) t‖ ^ 2)
            ≤ t0BandB X (cfbC₁ X C₁) M₀ := by
  obtain ⟨x₀, hsplit⟩ := h
  refine ⟨x₀, ?_⟩
  intro K P Q P₁ Q₁ P₂ Q₂ hP4 hPQ h₁4 h₁ h₂4 h₂
  obtain ⟨C', hC'pos, hC'le, hpiece⟩ := hsplit K P Q P₁ Q₁ P₂ Q₂ hP4 hPQ h₁4 h₁ h₂4 h₂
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
  exact m4_hT0band_at_door_L_gk K χ M hX3 hXd hXdN hN hC₁ hS₀ hSle
    (hpiece q χ M Xd N hXd hX400 hx₀ h16 hq hcovP hcovQ hcovB hgHalf hgO1 hgWin) hErr

/-- **Linear link 6, twin** (`m4_hband_at_door_slot_split_graded_L_gk_uniform_at`) — the landed
`K`-uniform band slot at the linear door, fed linear link 5's body at `C`, and stated over an
arbitrary socket predicate `Sock`. The landed proof reads its socket hypothesis only to apply
the antecedent and to project `0 < q`; that projection is the hypothesis `hSq`. The band price
is the landed `C·4^Aexp·(e^52.5·4^1.05) + 1`, now at the visible `C`. -/
theorem m4_hband_at_door_slot_split_graded_L_gk_uniform_at {Aexp C : ℝ} (hCpos : 0 < C)
    (Sock : ChowlaRegime → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hSq : ∀ (R : ChowlaRegime) (M H L q j A s : ℕ), Sock R M H L q j A s → 0 < q)
    (h : ∃ x₀ : ℕ, ∀ (K P Q P₁ Q₁ P₂ Q₂ : ℕ), 4 ≤ P → P ≤ Q →
        4 ≤ P₁ → P₁ ≤ Q₁ → 4 ≤ P₂ → P₂ ≤ Q₂ →
        ∃ C' : ℝ, 0 < C' ∧
          C' ≤ C * (4 : ℝ) ^ Aexp * (windowMassConst P₁ Q₁ * windowMassConst P₂ Q₂) + 1 ∧
          ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M Xd N : ℕ) {X C₁ M₀ : ℝ},
            ((Xd : ℕ) : ℝ) = X → (400 : ℝ) ≤ X → Xd ≤ N → N ≤ 2 * Xd → 1 ≤ C₁ →
            x₀ ≤ Xd → 16 ≤ Xd →
            (q : ℝ) ≤ (Real.log X) ^ (10 : ℕ) →
            (∀ j ∈ Finset.Icc 1 2, P ≤ calP (AdoorL M) (s13GK K M) j) →
            (∀ j ∈ Finset.Icc 1 2, calQK (AdoorL M) (s13GK K M) M j ≤ Q) →
            (∀ j ∈ Finset.Icc 1 2,
                (P₁ ≤ calP (AdoorL M) (s13GK K M) j
                    ∧ calQK (AdoorL M) (s13GK K M) M j ≤ Q₁)
                  ∨ (P₂ ≤ calP (AdoorL M) (s13GK K M) j
                    ∧ calQK (AdoorL M) (s13GK K M) M j ≤ Q₂)) →
            (∀ k : ℕ, Xd ≤ k → k ≤ N →
              16 * Aexp * Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ)) →
            (∀ k : ℕ, Xd ≤ k → k ≤ N →
              8 * Aexp * Real.log (Real.log (k : ℝ)) * Real.log (Q : ℝ)
                ≤ Real.log (k : ℝ)) →
            (∀ k : ℕ, Xd ≤ k → k ≤ N →
              Real.exp (2 * Real.exp 1
                  * (Real.log (Real.log (Q : ℝ)) - Real.log (Real.log (P : ℝ)) + 25))
                ≤ (Real.log (k : ℝ)) ^ Aexp) →
            8 * C' ≤ (Real.log X) ^ (Aexp + (-(1 : ℝ) / 2 + 1 / 1000)) →
            4 * Real.log X ^ (-(1 : ℝ) / 2 + 1 / 1000)
                ≤ Real.exp (-(1 / (2 * Real.exp 1)) * M₀) →
            (∫ t in (-(seamT0 X))..(seamT0 X),
                ‖dpolyA (winCutH Xd (doorChiCoeff_L_gk K χ M)) (seamS0 N X) t‖ ^ 2)
              ≤ t0BandB X (cfbC₁ X C₁) M₀) :
    ∃ x₀ : ℕ, ∀ (K M : ℕ), 1 ≤ M →
      ∃ C' : ℝ, 0 < C' ∧
        C' ≤ (C * (4 : ℝ) ^ Aexp * (Real.exp 52.5 * (4 : ℝ) ^ (1.05 : ℝ)) + 1)
            * (M : ℝ) ^ (2.1 : ℝ) ∧
        ∀ (R : ChowlaRegime) (C₁ M₀ : ℕ → ℝ),
          ((∀ H L q j A s : ℕ, Sock R M H L q j A s →
              DoorBandBase_L_gk K x₀ C' Aexp M (A + s) q (C₁ (A + s)) (M₀ (A + s))) →
            ∀ H L q j A s : ℕ, Sock R M H L q j A s →
              ∀ χ : DirichletCharacter ℂ q,
                (∫ t in (-(seamT0 (((A + s : ℕ)) : ℝ)))..(seamT0 (((A + s : ℕ)) : ℝ)),
                  ‖dpolyA (winCutH (A + s) (doorChiCoeff_L_gk K χ M))
                    (seamS0 (2 * (A + s)) (((A + s : ℕ)) : ℝ)) t‖ ^ 2)
                  ≤ t0BandB (((A + s : ℕ)) : ℝ)
                      (cfbC₁ (((A + s : ℕ)) : ℝ) (C₁ (A + s))) (M₀ (A + s))) := by
  obtain ⟨x₀, hsplit⟩ := h
  have h4A : (0 : ℝ) < (4 : ℝ) ^ Aexp := Real.rpow_pos_of_pos (by norm_num) Aexp
  refine ⟨x₀, ?_⟩
  intro K M hM
  obtain ⟨hP4, hPQ⟩ := door_window_bounds_L_gk K M hM
  obtain ⟨hP4₁, hPQ₁⟩ := door_block_bounds_L_gk K M hM (j := 1) le_rfl
  obtain ⟨hP4₂, hPQ₂⟩ := door_block_bounds_L_gk K M hM (j := 2) (by norm_num)
  obtain ⟨C', hC'pos, hC'le, hband⟩ := hsplit K
    (calP (AdoorL M) (s13GK K M) 1) (calQK (AdoorL M) (s13GK K M) M 2)
    (calP (AdoorL M) (s13GK K M) 1) (calQK (AdoorL M) (s13GK K M) M 1)
    (calP (AdoorL M) (s13GK K M) 2) (calQK (AdoorL M) (s13GK K M) M 2)
    hP4 hPQ hP4₁ hPQ₁ hP4₂ hPQ₂
  obtain ⟨hcovP, hcovQ⟩ := door_cover_L_gk K M hM
  have hcovB := door_block_cover_L_gk K M
  refine ⟨C', hC'pos, ?_, ?_⟩
  · -- ⟦THE ABSORPTION⟧ the per-block mass, priced in `M` — `K`-FREE
    have hmass := s11_windowMassConst_door_prod_le_L_gk K M hM
    have hone := s11_one_le_rpow_M M hM
    have hstep : C * (4 : ℝ) ^ Aexp
        * (windowMassConst (calP (AdoorL M) (s13GK K M) 1) (calQK (AdoorL M) (s13GK K M) M 1)
            * windowMassConst (calP (AdoorL M) (s13GK K M) 2)
                (calQK (AdoorL M) (s13GK K M) M 2))
        ≤ C * (4 : ℝ) ^ Aexp
            * (Real.exp 52.5 * (4 : ℝ) ^ (1.05 : ℝ) * (M : ℝ) ^ (2.1 : ℝ)) := by
      have hcoef : (0 : ℝ) ≤ C * (4 : ℝ) ^ Aexp := mul_nonneg hCpos.le h4A.le
      exact mul_le_mul_of_nonneg_left hmass hcoef
    have hexp : (C * (4 : ℝ) ^ Aexp * (Real.exp 52.5 * (4 : ℝ) ^ (1.05 : ℝ)) + 1)
        * (M : ℝ) ^ (2.1 : ℝ)
        = C * (4 : ℝ) ^ Aexp * (Real.exp 52.5 * (4 : ℝ) ^ (1.05 : ℝ) * (M : ℝ) ^ (2.1 : ℝ))
          + (M : ℝ) ^ (2.1 : ℝ) := by ring
    linarith
  · intro R C₁ M₀ hgates H L q j A s hb χ
    have hq : 0 < q := hSq R M H L q j A s hb
    haveI : NeZero q := ⟨hq.ne'⟩
    have hD := hgates H L q j A s hb
    have h16 : 16 ≤ A + s := by
      exact_mod_cast (show (16 : ℝ) ≤ (((A + s : ℕ)) : ℝ) by linarith [hD.X400])
    exact hband q χ M (A + s) (2 * (A + s)) rfl hD.X400 (by omega) le_rfl hD.C₁_one
      hD.x₀_le h16 hD.qfit hcovP hcovQ hcovB hD.gHalf hD.gO1 hD.gWin hD.grade hD.err

/-- `log (2·1·4^s13Aexp + 1) ≤ 40` (`bandRiderL_log_const_le_forty`): the chain's constant is
`129`, and `log 129 ≤ log (exp 40) = 40` because `exp 40 = exp 20 · exp 20 ≥ 21 · 21`. The door
half proves the same inequality inline. -/
theorem bandRiderL_log_const_le_forty : Real.log (2 * 1 * (4 : ℝ) ^ s13Aexp + 1) ≤ 40 := by
  have h64 : (4 : ℝ) ^ s13Aexp = 64 := by
    rw [s13Aexp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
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

/-- **The linear rider at any socket** (`s16BandLaneCBoundedL_at_socket`) — the chain at
`C_mu = 1` (`mmuChiRate_eps` at `ε = 1`) and `A = s13Aexp`: the door half's two twins, then the
four linear twins, with `log Cband ≤ 40` (proof: `Cband = 129`). `S16BandLaneCBoundedL K` is
its instance at `SocketBaseL`, and `S16BandLaneCBoundedLH h K` at `SocketBaseLH h`. -/
theorem s16BandLaneCBoundedL_at_socket (K : ℕ)
    (Sock : ChowlaRegime → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hSq : ∀ (R : ChowlaRegime) (M H L q j A s : ℕ), Sock R M H L q j A s → 0 < q) :
    ∃ (x₀ : ℕ) (Cband : ℝ), 0 < Cband ∧ Real.log Cband ≤ 40 ∧ ∀ (M : ℕ), 1 ≤ M →
      ∃ C' : ℝ, 0 < C' ∧
        C' ≤ (Cband * (4 : ℝ) ^ (s13Aexp) * (Real.exp 52.5 * (4 : ℝ) ^ (1.05 : ℝ)) + 1)
            * (M : ℝ) ^ (2.1 : ℝ) ∧
        ∀ (R : ChowlaRegime) (C₁ M₀ : ℕ → ℝ),
          ((∀ H L q j A s : ℕ, Sock R M H L q j A s →
              DoorBandBase_L_gk K x₀ C' s13Aexp M (A + s) q (C₁ (A + s)) (M₀ (A + s))) →
            ∀ H L q j A s : ℕ, Sock R M H L q j A s →
              ∀ χ : DirichletCharacter ℂ q,
                (∫ t in (-(seamT0 (((A + s : ℕ)) : ℝ)))..(seamT0 (((A + s : ℕ)) : ℝ)),
                  ‖dpolyA (winCutH (A + s) (doorChiCoeff_L_gk K χ M))
                    (seamS0 (2 * (A + s)) (((A + s : ℕ)) : ℝ)) t‖ ^ 2)
                  ≤ t0BandB (((A + s : ℕ)) : ℝ)
                      (cfbC₁ (((A + s : ℕ)) : ℝ) (C₁ (A + s))) (M₀ (A + s))) := by
  obtain ⟨x₀mu, hmu⟩ := mmuChiRate_eps mmuChiRate_holds_gated (ε := 1) s13Aexp_pos one_pos
  have hCpos : (0 : ℝ) < 2 * 1 * (4 : ℝ) ^ s13Aexp + 1 := by positivity
  have h1 := MlambdaChi_rate_at (C := 1) s13Aexp_pos one_pos hmu
  have h2 := MlamGrChiMask_rate_split_graded_at s13Aexp_pos hCpos h1
  have h3 := piece_partial_sum_rate_split_graded_prod_L_at s13Aexp_pos h2
  have h4 := m4_hpiece_at_door_split_graded_prod_L_gk_uniform_at s13Aexp_pos h3
  have h5 := m4_hT0band_at_door_discharged_split_graded_prod_L_gk_uniform_at h4
  obtain ⟨x₀, h6⟩ := m4_hband_at_door_slot_split_graded_L_gk_uniform_at hCpos Sock hSq h5
  exact ⟨x₀, 2 * 1 * (4 : ℝ) ^ s13Aexp + 1, hCpos, bandRiderL_log_const_le_forty, h6 K⟩

/-- **⟦THE LINEAR BAND-LANE RIDER HOLDS⟧** (`s16BandLaneCBoundedL_holds`) — the chain at the
landed linear socket `SocketBaseL`, whose fourth conjunct is `0 < q`. -/
theorem s16BandLaneCBoundedL_holds (K : ℕ) : S16BandLaneCBoundedL K :=
  s16BandLaneCBoundedL_at_socket K SocketBaseL (fun _ _ _ _ _ _ _ _ hb => hb.2.2.2.1)

/-- **⟦THE LINEAR BAND-LANE RIDER HOLDS AT EVERY INFLATED SOCKET⟧**
(`s16BandLaneCBoundedLH_holds`) — the chain at `SocketBaseLH h`, whose fourth conjunct is
`0 < q`, for every `h`. -/
theorem s16BandLaneCBoundedLH_holds (h K : ℕ) : S16BandLaneCBoundedLH h K :=
  s16BandLaneCBoundedL_at_socket K (SocketBaseLH h) (fun _ _ _ _ _ _ _ _ hb => hb.2.2.2.1)

open Salt.Tactic in
#audit_axioms Salt.MR.piece_partial_sum_rate_split_graded_prod_L_at
  Salt.MR.m4_hpiece_at_door_split_graded_prod_L_gk_uniform_at
  Salt.MR.m4_hT0band_at_door_discharged_split_graded_prod_L_gk_uniform_at
  Salt.MR.m4_hband_at_door_slot_split_graded_L_gk_uniform_at
  Salt.MR.bandRiderL_log_const_le_forty Salt.MR.s16BandLaneCBoundedL_at_socket
  Salt.MR.s16BandLaneCBoundedL_holds Salt.MR.s16BandLaneCBoundedLH_holds

end Salt.MR
