/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.BandRiderBoundedL
import Salt.MR.S16UniformLH
import Salt.MR.CaseASocket
import Salt.Tactic.AuditAxioms

/-!
# O88 row 667: the band windows hold at a numeral, and the case-A socket at the proved datum

Four riders of the linear band lane carry a window parameter `Awin`: `S16BandLaneCBoundedL_win`,
`S16BandLaneCBoundedL_winU` and their two twins at the inflated socket. The corpus proved each
of them for SOME `Awin ≥ 162`, read off a constant that stands under an `∃`
(`s16_bandLaneWinL_holds`, `s16_bandLaneWinL_holdsU`, and for `0 < h` at the inflated socket
`s16_bandLaneWinLH_holds`, `s16_bandLaneWinLH_holdsU`). `BandRiderBoundedL` has since run the same
chain at the explicit constant `129`, whose logarithm is at most `40`, and
`40 = 0.64 · 93.75 − 20`. So each rider holds at EVERY `Awin ≥ 93.75`, and one constant serves
every `K`.

* `s16BandLaneCBoundedL_uniform_at_socket`: `s16BandLaneCBoundedL_at_socket` with the `∀ K` inside
  the `∃`, as its proof gives it;
* `s16BandLaneCBoundedL_winU_holds`, `s16BandLaneCBoundedLH_winU_holds`,
  `s16BandLaneCBoundedL_win_holds`, `s16BandLaneCBoundedLH_win_holds`: the four riders.

`CaseASocket2` is the one page that `USetGradedPrice` carries as a socket. `caseASocket2_discharged`
proves it from `ShortIntervalDatum Cb`, and `shortIntervalDatum_of_le` proves that datum:
`exists_caseASocket2` is the two together. The gates on the block data stay in the statement.
-/

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The band windows -/

/-- **The linear rider at any socket, one constant for every `K`**
(`s16BandLaneCBoundedL_uniform_at_socket`): `s16BandLaneCBoundedL_at_socket` with the `∀ K` moved
inside the `∃ x₀ Cband`. The proof is that theorem's; its last step takes `K` after both witnesses
are fixed. -/
theorem s16BandLaneCBoundedL_uniform_at_socket
    (Sock : ChowlaRegime → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hSq : ∀ (R : ChowlaRegime) (M H L q j A s : ℕ), Sock R M H L q j A s → 0 < q) :
    ∃ (x₀ : ℕ) (Cband : ℝ), 0 < Cband ∧ Real.log Cband ≤ 40 ∧ ∀ (K M : ℕ), 1 ≤ M →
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
  have h3 := piece_partial_sum_rate_split_graded_prod_at s13Aexp_pos h2
  have h4 := m4_hpiece_at_door_split_graded_prod_L_gk_uniform_at s13Aexp_pos h3
  have h5 := m4_hT0band_at_door_discharged_split_graded_prod_L_gk_uniform_at h4
  obtain ⟨x₀, h6⟩ := m4_hband_at_door_slot_split_graded_L_gk_uniform_at hCpos Sock hSq h5
  exact ⟨x₀, 2 * 1 * (4 : ℝ) ^ s13Aexp + 1, hCpos, bandRiderL_log_const_le_forty, h6⟩

/-- **The uniform window rider holds at every `Awin ≥ 93.75`** (`s16BandLaneCBoundedL_winU_holds`).
`s16_bandLaneWinL_holdsU` gives it at one `Awin` that it picks. -/
theorem s16BandLaneCBoundedL_winU_holds {Awin : ℝ} (hAwin : 93.75 ≤ Awin) :
    S16BandLaneCBoundedL_winU Awin := by
  obtain ⟨x₀, Cband, hC0, hC40, hbody⟩ := s16BandLaneCBoundedL_uniform_at_socket SocketBaseL
    (fun _ _ _ _ _ _ _ _ hb => hb.2.2.2.1)
  exact ⟨x₀, Cband, hC0, by linarith, hbody⟩

/-- **The same at the inflated socket, for every `h`** (`s16BandLaneCBoundedLH_winU_holds`).
`s16_bandLaneWinLH_holdsU` gives it for `0 < h`, at one `Awin` that it picks. -/
theorem s16BandLaneCBoundedLH_winU_holds (h : ℕ) {Awin : ℝ} (hAwin : 93.75 ≤ Awin) :
    S16BandLaneCBoundedLH_winU h Awin := by
  obtain ⟨x₀, Cband, hC0, hC40, hbody⟩ := s16BandLaneCBoundedL_uniform_at_socket (SocketBaseLH h)
    (fun _ _ _ _ _ _ _ _ hb => hb.2.2.2.1)
  exact ⟨x₀, Cband, hC0, by linarith, hbody⟩

/-- **The window rider at one `K` holds at every `Awin ≥ 93.75`**
(`s16BandLaneCBoundedL_win_holds`): `s16_bandLaneWinL_of_bandL` at `s16BandLaneCBoundedL_holds`. -/
theorem s16BandLaneCBoundedL_win_holds (K : ℕ) {Awin : ℝ} (hAwin : 93.75 ≤ Awin) :
    S16BandLaneCBoundedL_win Awin K :=
  s16_bandLaneWinL_of_bandL K hAwin (s16BandLaneCBoundedL_holds K)

/-- **The same at the inflated socket, for every `h`** (`s16BandLaneCBoundedLH_win_holds`). -/
theorem s16BandLaneCBoundedLH_win_holds (h K : ℕ) {Awin : ℝ} (hAwin : 93.75 ≤ Awin) :
    S16BandLaneCBoundedLH_win h Awin K := by
  obtain ⟨x₀, Cband, hC0, hw, hbody⟩ := s16BandLaneCBoundedLH_winU_holds h hAwin
  exact ⟨x₀, Cband, hC0, hw, hbody K⟩

/-- Three of the riders USED at the floor of the window, `Awin = 93.75`, with `K = 0` and `h = 1`.
The use shows that `93.75 ≤ Awin` can be met, and nothing more. -/
theorem s16_bandWindows_at_floor :
    S16BandLaneCBoundedL_winU 93.75 ∧ S16BandLaneCBoundedL_win 93.75 0 ∧
      S16BandLaneCBoundedLH_win 1 93.75 0 :=
  ⟨s16BandLaneCBoundedL_winU_holds le_rfl, s16BandLaneCBoundedL_win_holds 0 le_rfl,
    s16BandLaneCBoundedLH_win_holds 1 0 le_rfl⟩

/-! ## The case-A socket -/

/-- **The case-A socket at the proved datum** (`exists_caseASocket2`): `caseASocket2_discharged`
at the proved short-interval datum, which stays in the statement. The proof takes `Cb = 250`
(`shortIntervalDatum_of_le`); the statement does not say so. What is left
is what that theorem asks for: `‖g p‖ ≤ 1` at the primes, the gates on `c`, on `k₀` and `M`, and
the sign of the floor value. -/
theorem exists_caseASocket2 :
    ∃ Cb X₀ : ℝ, 0 ≤ Cb ∧ ShortIntervalDatum Cb ∧ 0 < X₀ ∧
      ∀ (g : ℕ → ℂ), (∀ p, p.Prime → ‖g p‖ ≤ 1) →
      ∀ (P Q : ℕ) (c X θ : ℝ) (k₀ M : ℕ) (t : ℝ),
        0 < c → c ≤ 1 / Real.exp 1 → 2 * c < 1 →
        X₀ ≤ (k₀ : ℝ) → pin2Gate ≤ (k₀ : ℝ) → k₀ ≤ M → (M : ℝ) ≤ 2 * (k₀ : ℝ) →
        0 ≤ cofactorMfl X θ (k₀ : ℝ) →
        CaseASocket2 g P Q c Cb X θ k₀ M t := by
  have hCb0 : (0 : ℝ) ≤ 250 := by norm_num
  have hCb : ShortIntervalDatum 250 := shortIntervalDatum_of_le le_rfl
  obtain ⟨X₀, hX₀, h⟩ := caseASocket2_discharged
  exact ⟨250, X₀, hCb0, hCb, hX₀, fun g hg P Q c X θ k₀ M t hc hce hc1 =>
    h g hg P Q c 250 X θ k₀ M t hc hce hc1 hCb0 hCb⟩

end Salt.MR

open Salt.Tactic in
#audit_axioms Salt.MR.s16BandLaneCBoundedL_uniform_at_socket
  Salt.MR.s16BandLaneCBoundedL_winU_holds Salt.MR.s16BandLaneCBoundedLH_winU_holds
  Salt.MR.s16BandLaneCBoundedL_win_holds Salt.MR.s16BandLaneCBoundedLH_win_holds
  Salt.MR.s16_bandWindows_at_floor
  Salt.MR.exists_caseASocket2
