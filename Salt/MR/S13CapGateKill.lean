/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib.NumberTheory.Primorial
import Salt.MR.CgPin
import Salt.MR.DoorFuseFrameReach
import Salt.MR.S13FramesB
import Salt.Tactic.AuditAxioms

/-!
# `S13CapGate` has no point where its family asks for it

`S13CapGate` and `S13CapGate_gk` (`S13FramesB`) carry the header's band-width tension and assert
nothing about it. This file decides it at the family's own parameters: with `M ≥ 2·10¹³`,
`H₈₃ X θ₂₉₃ ≥ 700`, `0 ≤ T_ann ≤ X` and `εr ≤ θ₂₉₃`, no choice of the other parameters meets the
fields at `q = 1` (`s13CapGate_one_kill`, `s13CapGate_gk_one_kill`).

* §1 and §2, the count. Of the `n ∈ (X, 2X]`, at most a fifth miss one of the two door blocks (the
  sieve of `CgPin`, its error gate from the field `Q2_reg`), and at most a fiftieth have a prime
  factor in `[P, Q]` when `Q ≤ 4P` (the primorial bound `4 ^ Q`).
* §3 so the sum that `s13Mtail` unfolds to, the coprime tail, is at least `1 / (8X)`.
* §4 `Q ≤ 4P` is forced, for the cause that `S13FramesB` §8 names: `range` and `Mr_sharp` are two
  lines about the one scalar `Mr`, read at the two ends of the band. `KS_gate` plays no part.
* §5 then `E_ge` reads `7 φ(q)/q ≤ 4320 / H₈₃ + 1/4`, for every `q`.
* §6 at `q = 1` that is `7 ≤ 6.43`. A socket base exists at `q = 1` under the regime floor
  (`chowlaRegime_socketBase_of_floor`), so the hypothesis of `doorCapBundle_family` can not be met
  for `2·10¹³ ≤ M ≤ 2 ^ k`, `2k + 36 ≤ 125000` and `epsf ≤ θ₂₉₃` at the socket bases
  (`s13CapGate_hgate_false`, `s13CapGate_gk_hgate_false`). This `k` only bounds `M`, by `2 ^ 62482`;
  it is not the cover count that the capstones call `k`.

NOT here: `εr > θ₂₉₃`, where `EP2_gate` lets `EP2` grow with `X`; `M < 2·10¹³`, and no theorem says
that a consumer's `M` is above it; `M > 2 ^ 62482` or a regime under the floor, where no socket base
is supplied; `T_ann > X`; `H₈₃ < 700`; the moduli whose `φ(q)/q` §5 allows. So this is no statement
about the bundles with every parameter free. The per-block form `S13CapGatePerBlock` carries another
tail and is not touched.
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## §1 — few primes in `[P, 4P]` -/

/-- `π(P, Q) · log P ≤ Q · log 4`: the primes of `[P, Q]` multiply to at least `P ^ π(P, Q)` and
to at most the primorial of `Q`, which is at most `4 ^ Q` (`primorial_le_four_pow`). -/
theorem card_primeBand_mul_log_le {P Q : ℕ} (hP : 1 ≤ P) :
    ((primeBand P Q).card : ℝ) * Real.log (P : ℝ) ≤ (Q : ℝ) * Real.log 4 := by
  have h1 : P ^ (primeBand P Q).card ≤ 4 ^ Q := by
    calc P ^ (primeBand P Q).card = ∏ _p ∈ primeBand P Q, P := (Finset.prod_const P).symm
      _ ≤ ∏ p ∈ primeBand P Q, p := by
          refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => ?_)
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      _ ≤ primorial Q := by
          unfold primorial
          refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
          · intro p hp
            simp only [primeBand, Finset.mem_filter, Finset.mem_Icc] at hp
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hp.2⟩
          · intro p hp _
            exact (Finset.mem_filter.mp hp).2.one_lt.le
      _ ≤ 4 ^ Q := primorial_le_four_pow Q
  have h2 : (P : ℝ) ^ (primeBand P Q).card ≤ (4 : ℝ) ^ Q := by exact_mod_cast h1
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have h3 := Real.log_le_log (pow_pos hP0 _) h2
  rwa [Real.log_pow, Real.log_pow] at h3

/-- The `n ∈ (X, 2X]` with a prime factor in `[P, Q]` number at most `π(P, Q) · (X/P + 1)`. -/
theorem card_blockOmega_ne_zero_le {P Q X : ℕ} (hP : 1 ≤ P) :
    (((Finset.Ioc X (2 * X)).filter (fun n => blockOmega P Q n ≠ 0)).card : ℝ)
      ≤ ((primeBand P Q).card : ℝ) * ((X : ℝ) / (P : ℝ) + 1) := by
  classical
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hsub : (Finset.Ioc X (2 * X)).filter (fun n => blockOmega P Q n ≠ 0)
      ⊆ (primeBand P Q).biUnion (fun p => (Finset.Ioc X (2 * X)).filter (fun n => p ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn.2)
    simp only [BlockPrimeDivs, Finset.mem_filter] at hp
    refine Finset.mem_biUnion.mpr ⟨p, ?_, Finset.mem_filter.mpr
      ⟨hn.1, Nat.dvd_of_mem_primeFactors hp.1⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
  have hone : ∀ p ∈ primeBand P Q,
      (((Finset.Ioc X (2 * X)).filter (fun n => p ∣ n)).card : ℝ) ≤ (X : ℝ) / (P : ℝ) + 1 := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp0 : 0 < p := hp'.2.pos
    have hPp : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp'.1).1
    have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
    have hcard : ((Finset.Ioc X (2 * X)).filter (fun n => p ∣ n)).card
        ≤ (Finset.Ioc (X / p) (2 * X / p)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n / p) ?_ ?_
      · intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hI := Finset.mem_Ioc.mp hn'.1
        obtain ⟨m, rfl⟩ := hn'.2
        simp only [Finset.coe_Ioc, Set.mem_Ioc]
        rw [Nat.mul_div_cancel_left m hp0]
        exact ⟨(Nat.div_lt_iff_lt_mul hp0).mpr (by rw [Nat.mul_comm]; exact hI.1),
          (Nat.le_div_iff_mul_le hp0).mpr (by rw [Nat.mul_comm]; exact hI.2)⟩
      · intro a ha b hb hab
        obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hb).2
        simp only [Nat.mul_div_cancel_left _ hp0] at hab
        rw [hab]
    have hlt : (X : ℝ) / (p : ℝ) < ((X / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp0R]
      have h := Nat.lt_div_mul_add (a := X) hp0
      have h' : (X : ℝ) < ((X / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast h
      linarith
    have hle2 : ((2 * X / p : ℕ) : ℝ) ≤ 2 * ((X : ℝ) / (p : ℝ)) := by
      have h : ((2 * X / p : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
      calc ((2 * X / p : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) / (p : ℝ) := h
        _ = 2 * ((X : ℝ) / (p : ℝ)) := by push_cast; ring
    have hmono : X / p ≤ 2 * X / p := Nat.div_le_div_right (by omega)
    have hXp : (X : ℝ) / (p : ℝ) ≤ (X : ℝ) / (P : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg X) hP0 hPp
    calc (((Finset.Ioc X (2 * X)).filter (fun n => p ∣ n)).card : ℝ)
        ≤ ((Finset.Ioc (X / p) (2 * X / p)).card : ℝ) := by exact_mod_cast hcard
      _ = ((2 * X / p : ℕ) : ℝ) - ((X / p : ℕ) : ℝ) := by
          rw [Nat.card_Ioc, Nat.cast_sub hmono]
      _ ≤ (X : ℝ) / (P : ℝ) + 1 := by linarith
  calc (((Finset.Ioc X (2 * X)).filter (fun n => blockOmega P Q n ≠ 0)).card : ℝ)
      ≤ (((primeBand P Q).biUnion
          (fun p => (Finset.Ioc X (2 * X)).filter (fun n => p ∣ n))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ primeBand P Q, (((Finset.Ioc X (2 * X)).filter (fun n => p ∣ n)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ primeBand P Q, ((X : ℝ) / (P : ℝ) + 1) := Finset.sum_le_sum hone
    _ = ((primeBand P Q).card : ℝ) * ((X : ℝ) / (P : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- For `Q ≤ 4P`, `Q ≤ X` and `log P ≥ 700`, at most `X / 50` of the `n ∈ (X, 2X]` have a prime
factor in `[P, Q]`. -/
theorem card_blockOmega_ne_zero_le_of_narrow {P Q X : ℕ} (hP : 1 ≤ P)
    (hQP : (Q : ℝ) ≤ 4 * (P : ℝ)) (hQX : (Q : ℝ) ≤ (X : ℝ)) (hlogP : 700 ≤ Real.log (P : ℝ)) :
    (((Finset.Ioc X (2 * X)).filter (fun n => blockOmega P Q n ≠ 0)).card : ℝ)
      ≤ (X : ℝ) / 50 := by
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  refine (card_blockOmega_ne_zero_le hP).trans ?_
  rcases Nat.lt_or_ge Q P with hlt | hge
  · have hem : primeBand P Q = ∅ := by
      rw [primeBand, Finset.Icc_eq_empty (by omega), Finset.filter_empty]
    rw [hem, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  · have hPX : (P : ℝ) ≤ (X : ℝ) := le_trans (by exact_mod_cast hge) hQX
    have hlog4 : Real.log 4 ≤ 1.4 := by
      have h : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [h]; linarith [Real.log_two_lt_d9]
    have hc0 : (0 : ℝ) ≤ ((primeBand P Q).card : ℝ) := Nat.cast_nonneg _
    have hcard : ((primeBand P Q).card : ℝ) * 125 ≤ (P : ℝ) := by
      have h1 := card_primeBand_mul_log_le (P := P) (Q := Q) hP
      have h2 : ((primeBand P Q).card : ℝ) * 700
          ≤ ((primeBand P Q).card : ℝ) * Real.log (P : ℝ) := mul_le_mul_of_nonneg_left hlogP hc0
      have h3 : (Q : ℝ) * Real.log 4 ≤ (4 * (P : ℝ)) * 1.4 :=
        mul_le_mul hQP hlog4 (Real.log_nonneg (by norm_num)) (by positivity)
      linarith
    have hfac : (X : ℝ) / (P : ℝ) + 1 ≤ 2 * ((X : ℝ) / (P : ℝ)) := by
      have : (1 : ℝ) ≤ (X : ℝ) / (P : ℝ) := by rwa [one_le_div hP0]
      linarith
    calc ((primeBand P Q).card : ℝ) * ((X : ℝ) / (P : ℝ) + 1)
        ≤ ((P : ℝ) / 125) * (2 * ((X : ℝ) / (P : ℝ))) :=
          mul_le_mul (by linarith) hfac (by positivity) (by positivity)
      _ = (X : ℝ) * (2 / 125) := by field_simp
      _ ≤ (X : ℝ) / 50 := by linarith

/-! ## §2 — the door's own blocks lose at most a fifth -/

/-- `√X = exp (log X / 2)` for `X ≥ 1`. -/
theorem sqrt_natCast_eq_exp_half_log {X : ℕ} (hX : 1 ≤ X) :
    Real.sqrt (X : ℝ) = Real.exp (Real.log (X : ℝ) / 2) := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  rw [Real.exp_half, Real.exp_log hX0]

/-- At the two-level K-ladder with `M ≥ 2·10¹³`, the regularity gate at the top block and
`√(log X) ≥ 100`, at most `X / 5` of the `n ∈ (X, 2X]` fail `MemS`: `hsieve_of_engine_bounded`,
its error gate from `herr_of_floor`. -/
theorem card_not_memS_le_fifth {A G M X : ℕ} (hA : 1 ≤ A) (hG : 1 ≤ G)
    (hM : 2 * 10 ^ 13 ≤ M) (hX : 1 ≤ X) (hbig : (100 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)))
    (hreg : Real.log ((calQK A G M 2 : ℕ) : ℝ) ≤ Real.sqrt (Real.log (X : ℝ))) :
    (((Finset.Ioc X (2 * X)).filter
      (fun n => ¬ MemS (calP A G) (calQK A G M) 2 n)).card : ℝ) ≤ (X : ℝ) / 5 := by
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have hMR : (2 * 10 ^ 13 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hlog2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2 : (0 : ℝ) < Real.log 2 := by linarith
  have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hGR : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have hAG : (1 : ℝ) ≤ (A : ℝ) * (G : ℝ) := one_le_mul_of_one_le_of_one_le hAR hGR
  -- ⟦the regularity gate at both levels⟧
  have hQ2 : Real.log ((calQK A G M 2 : ℕ) : ℝ)
      = 16 * ((M : ℝ) * ((A : ℝ) * (G : ℝ)) * Real.log 2) := by
    rw [log_calQK, calE_two]; push_cast; ring
  have hQ1 : Real.log ((calQK A G M 1 : ℕ) : ℝ) = (M : ℝ) * (A : ℝ) * Real.log 2 := by
    rw [log_calQK, calE_one]; push_cast; ring
  have hMAG : (M : ℝ) ≤ (M : ℝ) * ((A : ℝ) * (G : ℝ)) := le_mul_of_one_le_right hM0.le hAG
  have hMsqrt : (M : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
    refine le_trans ?_ hreg
    rw [hQ2]
    nlinarith
  have hregj : ∀ j ∈ Finset.Icc 1 2,
      Real.log ((calQK A G M j : ℕ) : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hj1, hj2⟩ := hj
    interval_cases j
    · refine le_trans ?_ hreg
      rw [hQ1, hQ2]
      have h1 : (M : ℝ) * (A : ℝ) ≤ (M : ℝ) * ((A : ℝ) * (G : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hGR) hM0.le
      have h2 := mul_le_mul_of_nonneg_right h1 hlog2.le
      have h3 : (0 : ℝ) ≤ (M : ℝ) * (A : ℝ) * Real.log 2 := by positivity
      linarith
    · exact hreg
  -- ⟦the error gate: `√X` is far above every power of `M`⟧
  have hLM : (M : ℝ) ^ 2 ≤ Real.log (X : ℝ) := by
    have h0 : (0 : ℝ) < Real.sqrt (Real.log (X : ℝ)) := by linarith
    have hL0 : (0 : ℝ) < Real.log (X : ℝ) := Real.sqrt_pos.mp h0
    calc (M : ℝ) ^ 2 ≤ (Real.sqrt (Real.log (X : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hM0.le hMsqrt 2
      _ = Real.log (X : ℝ) := Real.sq_sqrt hL0.le
  have hfl : 9 + 4 * (M : ℝ) + 83 ≤ Real.log (X : ℝ) / 2 := by nlinarith
  have herr : ∀ j ∈ Finset.Icc 1 2,
      ((Nat.sqrt X : ℝ) + 1)
          * ∏ p ∈ primeBand (calP A G j) (calQK A G M j), (1 + 3 / (p : ℝ))
        ≤ (X : ℝ) * (Real.log ((calP A G j : ℕ) : ℝ)
            / Real.log ((calQK A G M j : ℕ) : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    refine herr_of_floor hA hG hM1 hj.1 hX ?_
    have hj2 : (j : ℝ) ≤ 2 := by exact_mod_cast hj.2
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hjM : (j : ℝ) ^ 2 * (M : ℝ) ≤ 4 * (M : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hM0.le
    have h4 : ((j : ℝ) ^ 2 * (M : ℝ)) ^ 4 ≤ 256 * (M : ℝ) ^ 4 := by
      calc ((j : ℝ) ^ 2 * (M : ℝ)) ^ 4 ≤ (4 * (M : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hjM 4
        _ = 256 * (M : ℝ) ^ 4 := by ring
    have hMe : (M : ℝ) ^ 4 ≤ Real.exp (4 * (M : ℝ)) := by
      have h := Real.add_one_le_exp (M : ℝ)
      calc (M : ℝ) ^ 4 ≤ (Real.exp (M : ℝ)) ^ 4 := pow_le_pow_left₀ hM0.le (by linarith) 4
        _ = Real.exp (4 * (M : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
    have h4096 : (4096 : ℝ) ≤ Real.exp 9 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (4096 : ℝ) ≤ (2.7 : ℝ) ^ (9 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) h1.le 9
        _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    have hlogP : Real.log 2 ≤ Real.log ((calP A G j : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast two_le_calP hA hG j)
    have he83 : Real.exp (57 / Real.log ((calP A G j : ℕ) : ℝ)) ≤ Real.exp 83 := by
      refine Real.exp_le_exp.mpr ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [sqrt_natCast_eq_exp_half_log hX]
    calc 16 * ((j : ℝ) ^ 2 * (M : ℝ)) ^ 4 * Real.exp (57 / Real.log ((calP A G j : ℕ) : ℝ))
        ≤ (Real.exp 9 * Real.exp (4 * (M : ℝ))) * Real.exp 83 := by
          refine mul_le_mul ?_ he83 (Real.exp_pos _).le (by positivity)
          calc 16 * ((j : ℝ) ^ 2 * (M : ℝ)) ^ 4 ≤ 4096 * (M : ℝ) ^ 4 := by linarith
            _ ≤ Real.exp 9 * Real.exp (4 * (M : ℝ)) :=
                mul_le_mul h4096 hMe (by positivity) (Real.exp_pos _).le
      _ = Real.exp (9 + 4 * (M : ℝ) + 83) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (Real.log (X : ℝ) / 2) := Real.exp_le_exp.mpr hfl
  -- ⟦the count⟧
  obtain ⟨C, hC1, hC2, heng⟩ := hsieve_of_engine_bounded
  have h := heng A G M 2 X (Finset.Ioc X (2 * X)) hA hG hM1 (Finset.Subset.refl _) hX0 hbig
    hregj herr
  have hsum := sum_ratioK_le hA hG hM1 2
  have hC0 : (0 : ℝ) < C := by linarith
  have hCM : C * (2 / (M : ℝ)) ≤ 1 / 5 := by
    rw [← mul_div_assoc, div_le_iff₀ hM0]
    linarith
  have h5 := h.trans ((mul_le_mul_of_nonneg_left hsum hC0.le).trans hCM)
  rw [one_div_mul_eq_div, div_le_iff₀ hX0] at h5
  linarith

/-! ## §3 — the tail keeps half of the window -/

/-- **The coprime tail is at least `1 / (8X)`.**  Under §1's and §2's hypotheses the sum of
`‖1_𝒮 λ‖² / n²` over the `n ∈ (X, 2X]` with no prime factor in `[P, Q]` is at least `1 / (8X)`. -/
theorem winCutH_tail_mass_ge {A G M X P Q : ℕ} (hA : 1 ≤ A) (hG : 1 ≤ G)
    (hM : 2 * 10 ^ 13 ≤ M) (hX : 1 ≤ X) (hbig : (100 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)))
    (hreg : Real.log ((calQK A G M 2 : ℕ) : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)))
    (hP : 1 ≤ P) (hQP : (Q : ℝ) ≤ 4 * (P : ℝ)) (hQX : (Q : ℝ) ≤ (X : ℝ))
    (hlogP : 700 ≤ Real.log (P : ℝ)) :
    1 / (8 * (X : ℝ)) ≤ ∑ n ∈ (Finset.Icc 1 (2 * X)).filter (fun n => blockOmega P Q n = 0),
      ‖winCutH X (memSCoeff (calP A G) (calQK A G M) 2 liouvilleC) n‖ ^ 2 / (n : ℝ) ^ 2 := by
  classical
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set S := (Finset.Ioc X (2 * X)).filter
    (fun n => MemS (calP A G) (calQK A G M) 2 n ∧ blockOmega P Q n = 0) with hS
  have hb1 := card_not_memS_le_fifth hA hG hM hX hbig hreg
  have hb2 := card_blockOmega_ne_zero_le_of_narrow (X := X) hP hQP hQX hlogP
  have hcover : Finset.Ioc X (2 * X)
      ⊆ S ∪ ((Finset.Ioc X (2 * X)).filter (fun n => ¬ MemS (calP A G) (calQK A G M) 2 n)
        ∪ (Finset.Ioc X (2 * X)).filter (fun n => blockOmega P Q n ≠ 0)) := by
    intro n hn
    simp only [hS, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcardN : X ≤ S.card
      + (((Finset.Ioc X (2 * X)).filter (fun n => ¬ MemS (calP A G) (calQK A G M) 2 n)).card
        + ((Finset.Ioc X (2 * X)).filter (fun n => blockOmega P Q n ≠ 0)).card) := by
    calc X = (Finset.Ioc X (2 * X)).card := by rw [Nat.card_Ioc]; omega
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (Finset.card_union_le _ _) _
  have hcard : (X : ℝ) / 2 ≤ (S.card : ℝ) := by
    have h : (X : ℝ) ≤ (S.card : ℝ)
        + ((((Finset.Ioc X (2 * X)).filter
            (fun n => ¬ MemS (calP A G) (calQK A G M) 2 n)).card : ℝ)
          + (((Finset.Ioc X (2 * X)).filter (fun n => blockOmega P Q n ≠ 0)).card : ℝ)) := by
      exact_mod_cast hcardN
    linarith
  have hSsub : S ⊆ (Finset.Icc 1 (2 * X)).filter (fun n => blockOmega P Q n = 0) := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Ioc] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn.1.2⟩, hn.2.2⟩
  have hterm : ∀ n ∈ S, 1 / (2 * (X : ℝ)) ^ 2
      ≤ ‖winCutH X (memSCoeff (calP A G) (calQK A G M) 2 liouvilleC) n‖ ^ 2 / (n : ℝ) ^ 2 := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Ioc] at hn
    have hn0 : n ≠ 0 := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn2 : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn.1.2
    rw [winCutH_of_mem _ hn.1.1 hn.1.2, memSCoeff, if_pos hn.2.1, liouvilleC_norm hn0, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hnR.le hn2 2)
  calc 1 / (8 * (X : ℝ)) = (X : ℝ) / 2 * (1 / (2 * (X : ℝ)) ^ 2) := by field_simp; ring
    _ ≤ (S.card : ℝ) * (1 / (2 * (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _n ∈ S, 1 / (2 * (X : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, ‖winCutH X (memSCoeff (calP A G) (calQK A G M) 2 liouvilleC) n‖ ^ 2
          / (n : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun n _ _ => by positivity)

/-! ## §4 — the band is a point in the log scale -/

/-- **`Q ≤ 4P`**, from the four range fields: `range` at the lowest block bounds `Mr` from
below by `2X e^{-j₀/H} - 1`, `Mr_sharp` and `m0_bot` at the highest bound it from above by
`4X e^{-j₁/H} - 4`, so `e^{(j₁ - j₀)/H} < 2`. -/
theorem band_le_four_mul {H : ℝ} {X P Q Mr : ℕ} {m₀ : ℕ → ℕ} (hH : 2 ≤ H) (hP : 1 ≤ P)
    (hrange : ∀ j ∈ ramI H P Q, ramRrange H (2 * X) X j ⊆ Finset.Icc 1 Mr)
    (htwo : ∀ j ∈ ramI H P Q, 2 ≤ m₀ j)
    (hbot : ∀ j ∈ ramI H P Q, ((m₀ j : ℕ) : ℝ) ≤ ramRbot H X j)
    (hsharp : ∀ j ∈ ramI H P Q, ((Mr : ℕ) : ℝ) ≤ 4 * (((m₀ j : ℕ) : ℝ) - 1)) :
    (Q : ℝ) ≤ 4 * (P : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hH0 : (0 : ℝ) < H := by linarith
  have hlog2lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogQ : 2 * Real.log 2 + Real.log (P : ℝ) < Real.log (Q : ℝ) := by
    have h := Real.log_lt_log (by positivity) hcon
    rwa [Real.log_mul (by norm_num) hP0.ne', show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow, Nat.cast_ofNat] at h
  have hlogP0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP1
  have hle : H * Real.log (P : ℝ) ≤ H * Real.log (Q : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hH0.le
  set j₀ := ⌊H * Real.log (P : ℝ)⌋₊ with hj₀
  set j₁ := ⌊H * Real.log (Q : ℝ)⌋₊ with hj₁
  have hj01 : j₀ ≤ j₁ := Nat.floor_le_floor hle
  have hm0 : j₀ ∈ ramI H P Q := by rw [ramI]; exact Finset.mem_Icc.mpr ⟨le_rfl, hj01⟩
  have hm1 : j₁ ∈ ramI H P Q := by rw [ramI]; exact Finset.mem_Icc.mpr ⟨hj01, le_rfl⟩
  have hj0le : (j₀ : ℝ) ≤ H * Real.log (P : ℝ) := Nat.floor_le (by positivity)
  have hj1gt : H * Real.log (Q : ℝ) < (j₁ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hgap : H * Real.log 2 < (j₁ : ℝ) - (j₀ : ℝ) := by
    have h1 : H * (2 * Real.log 2 + Real.log (P : ℝ)) < H * Real.log (Q : ℝ) :=
      mul_lt_mul_of_pos_left hlogQ hH0
    have h2 : 1 ≤ H * Real.log 2 := by nlinarith
    nlinarith
  -- ⟦the two exponentials⟧
  set E₀ := Real.exp (-(j₀ : ℝ) / H) with hE₀
  set E₁ := Real.exp (-(j₁ : ℝ) / H) with hE₁
  have hE0pos : 0 < E₀ := Real.exp_pos _
  have hE0one : E₀ ≤ 1 := by
    rw [hE₀, Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (by positivity)
  have hE : 2 * E₁ < E₀ := by
    have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    rw [hE₀, hE₁]
    calc 2 * Real.exp (-(j₁ : ℝ) / H) = Real.exp (Real.log 2 + -(j₁ : ℝ) / H) := by
          rw [Real.exp_add, ← h2]
      _ < Real.exp (-(j₀ : ℝ) / H) := by
          refine Real.exp_lt_exp.mpr ?_
          have h3 : Real.log 2 < ((j₁ : ℝ) - (j₀ : ℝ)) / H := by
            rw [lt_div_iff₀ hH0]; linarith
          have h4 : ((j₁ : ℝ) - (j₀ : ℝ)) / H = -(j₀ : ℝ) / H - -(j₁ : ℝ) / H := by ring
          linarith
  have hb1 : ((m₀ j₁ : ℕ) : ℝ) ≤ (X : ℝ) * E₁ := by
    have h := hbot j₁ hm1
    rwa [ramRbot] at h
  have h21 : (2 : ℝ) ≤ ((m₀ j₁ : ℕ) : ℝ) := by exact_mod_cast htwo j₁ hm1
  have hs1 := hsharp j₁ hm1
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    rcases hX0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hb1; linarith
    · exact h
  have hXE : 2 * ((X : ℝ) * E₁) < (X : ℝ) * E₀ := by
    have := mul_lt_mul_of_pos_left hE hXpos
    linarith
  -- ⟦the largest co-factor of the lowest block⟧
  set m := ⌊2 * (X : ℝ) * E₀⌋₊ with hm
  have hmle : (m : ℝ) ≤ 2 * (X : ℝ) * E₀ := Nat.floor_le (by positivity)
  have hmgt : 2 * (X : ℝ) * E₀ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmem : m ∈ ramRrange H (2 * X) X j₀ := by
    rw [ramRrange, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, hmle⟩
    · have : (0 : ℝ) < (m : ℝ) := by nlinarith
      exact_mod_cast this
    · have : (m : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    · change (X : ℝ) * E₀ ≤ (m : ℝ)
      nlinarith
  have hmMr : (m : ℝ) ≤ ((Mr : ℕ) : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp (hrange j₀ hm0 hmem)).2
  linarith

/-! ## §5 — what `E_ge` then costs -/

/-- **The arithmetic core**, for both forms of the bundle: `E_ge` with a tail of at least
`1 / (8X)` gives `7 φ(q)/q ≤ 4320 / H + 1/4`. -/
theorem capGate_totient_le_core {Nd q P : ℕ} {Tann EP2 εr mass : ℝ} (hNd : 1 ≤ Nd)
    (hL1 : 1 ≤ Real.log ((Nd : ℕ) : ℝ)) (hT0 : 0 ≤ Tann) (hTX : Tann ≤ ((Nd : ℕ) : ℝ))
    (hε : εr ≤ theta293) (hmass : 1 / (8 * ((Nd : ℕ) : ℝ)) ≤ mass)
    (hEP2 : 12 * EP2 ≤ (Real.log ((Nd : ℕ) : ℝ)) ^ (-theta293 + εr))
    (hE : 4 * ((q.totient : ℝ)
        * (520 * (Tann / ((Nd : ℕ) : ℝ) + 1) / H83 ((Nd : ℕ) : ℝ) theta293)
      + (2 * (q.totient : ℝ) * Tann + 7 * (q.totient : ℝ) * (((2 * Nd : ℕ)) : ℝ) / q)
          * (16 * Real.logb 2 (2 * ((Nd : ℕ) : ℝ)) / (((Nd : ℕ) : ℝ) * (P : ℝ))
            + endMass Nd)
      + (2 * (q.totient : ℝ) * Tann + 7 * (q.totient : ℝ) * (((2 * Nd : ℕ)) : ℝ) / q)
          * mass) ≤ s13E Nd Tann EP2) :
    7 * ((q.totient : ℝ) / (q : ℝ)) ≤ 4320 / H83 ((Nd : ℕ) : ℝ) theta293 + 1 / 4 := by
  have hX0 : (0 : ℝ) < ((Nd : ℕ) : ℝ) := by exact_mod_cast hNd
  have hX1 : (1 : ℝ) ≤ ((Nd : ℕ) : ℝ) := by exact_mod_cast hNd
  have hH0 : (0 : ℝ) < H83 ((Nd : ℕ) : ℝ) theta293 := by
    rw [H83]; exact Real.rpow_pos_of_pos (by linarith) _
  have hφ : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  -- ⟦the right side⟧
  have hEP : EP2 ≤ 1 / 12 := by
    have h := Real.rpow_le_one_of_one_le_of_nonpos hL1 (show -theta293 + εr ≤ 0 by linarith)
    linarith
  have hR : s13E Nd Tann EP2 ≤ 4320 / H83 ((Nd : ℕ) : ℝ) theta293 + 1 / 4 := by
    rw [s13E]
    have hdiv : Tann / ((Nd : ℕ) : ℝ) ≤ 1 := by rwa [div_le_one hX0]
    have h1 : 720 * (Tann / ((Nd : ℕ) : ℝ) + 1) / H83 ((Nd : ℕ) : ℝ) theta293
        ≤ 1440 / H83 ((Nd : ℕ) : ℝ) theta293 :=
      div_le_div_of_nonneg_right (by linarith) hH0.le
    have h2 : 3 * (1440 / H83 ((Nd : ℕ) : ℝ) theta293)
        = 4320 / H83 ((Nd : ℕ) : ℝ) theta293 := by ring
    linarith
  -- ⟦the left side: only the tail row is kept⟧
  have hlogb : 0 ≤ Real.logb 2 (2 * ((Nd : ℕ) : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hend := endMass_nonneg Nd
  have hb : 14 * ((q.totient : ℝ) / (q : ℝ)) * ((Nd : ℕ) : ℝ)
      ≤ 2 * (q.totient : ℝ) * Tann + 7 * (q.totient : ℝ) * (((2 * Nd : ℕ)) : ℝ) / q := by
    have h1 : 7 * (q.totient : ℝ) * (((2 * Nd : ℕ)) : ℝ) / q
        = 14 * ((q.totient : ℝ) / (q : ℝ)) * ((Nd : ℕ) : ℝ) := by push_cast; ring
    have h2 : 0 ≤ 2 * (q.totient : ℝ) * Tann := by positivity
    linarith
  have hr0 : 0 ≤ (q.totient : ℝ) / (q : ℝ) := div_nonneg hφ hq0
  have hb0 : 0 ≤ 14 * ((q.totient : ℝ) / (q : ℝ)) * ((Nd : ℕ) : ℝ) := by positivity
  have hrow1 : 0 ≤ (q.totient : ℝ)
      * (520 * (Tann / ((Nd : ℕ) : ℝ) + 1) / H83 ((Nd : ℕ) : ℝ) theta293) := by positivity
  have hrow2 : 0 ≤ (2 * (q.totient : ℝ) * Tann
        + 7 * (q.totient : ℝ) * (((2 * Nd : ℕ)) : ℝ) / q)
      * (16 * Real.logb 2 (2 * ((Nd : ℕ) : ℝ)) / (((Nd : ℕ) : ℝ) * (P : ℝ)) + endMass Nd) :=
    mul_nonneg (hb0.trans hb) (add_nonneg (by positivity) hend)
  have hrow3 : 7 / 4 * ((q.totient : ℝ) / (q : ℝ))
      ≤ (2 * (q.totient : ℝ) * Tann + 7 * (q.totient : ℝ) * (((2 * Nd : ℕ)) : ℝ) / q)
        * mass := by
    calc 7 / 4 * ((q.totient : ℝ) / (q : ℝ))
        = 14 * ((q.totient : ℝ) / (q : ℝ)) * ((Nd : ℕ) : ℝ) * (1 / (8 * ((Nd : ℕ) : ℝ))) := by
          rw [mul_assoc, mul_one_div, show ((Nd : ℕ) : ℝ) / (8 * ((Nd : ℕ) : ℝ)) = 1 / 8 by
            field_simp]
          ring
      _ ≤ _ := mul_le_mul hb hmass (by positivity) (hb0.trans hb)
  linarith

/-- The scale facts that both forms read off `700 ≤ H₈₃`: `log X ≥ 700`, `√(log X) ≥ 100`,
`log P ≥ 700` from `P_low`, and `Q ≤ X` from `Q_high`. -/
theorem capGate_scales {Nd P Q : ℕ} (hH : 700 ≤ H83 ((Nd : ℕ) : ℝ) theta293)
    (hlogX : 4 ≤ Real.log ((Nd : ℕ) : ℝ)) (hPlow : P83 ((Nd : ℕ) : ℝ) theta293 ≤ (P : ℝ))
    (hQhigh : (Q : ℝ) ≤ Q83 ((Nd : ℕ) : ℝ)) :
    1 ≤ Nd ∧ (100 : ℝ) ≤ Real.sqrt (Real.log ((Nd : ℕ) : ℝ)) ∧ 1 ≤ P
      ∧ 700 ≤ Real.log (P : ℝ) ∧ (Q : ℝ) ≤ ((Nd : ℕ) : ℝ) := by
  have hθ0 := theta293_pos
  have hθ2 := theta293_lt_half
  have hL1 : (1 : ℝ) ≤ Real.log ((Nd : ℕ) : ℝ) := by linarith
  rw [H83] at hH
  have hNd : 1 ≤ Nd := by
    rcases Nat.eq_zero_or_pos Nd with h | h
    · subst h; norm_num at hlogX
    · exact h
  have hX0 : (0 : ℝ) < ((Nd : ℕ) : ℝ) := by exact_mod_cast hNd
  have hup : ∀ y : ℝ, theta293 ≤ y → 700 ≤ (Real.log ((Nd : ℕ) : ℝ)) ^ y := fun y hy =>
    hH.trans (Real.rpow_le_rpow_of_exponent_le hL1 hy)
  have hPpos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (by rw [P83]; exact Real.exp_pos _) hPlow
  have hlogP : 700 ≤ Real.log (P : ℝ) := by
    refine (hup (1 - theta293) (by linarith)).trans ?_
    rw [Real.le_log_iff_exp_le hPpos]
    rwa [P83] at hPlow
  have hL700 : 700 ≤ Real.log ((Nd : ℕ) : ℝ) := by
    have h := hup 1 (by linarith)
    rwa [Real.rpow_one] at h
  have hLL1 : 1 ≤ Real.log (Real.log ((Nd : ℕ) : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨hNd, ?_, by exact_mod_cast hPpos, hlogP, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact le_trans (by norm_num) (hup (1 / 2) hθ2.le)
  · refine hQhigh.trans ?_
    rw [Q83]
    calc Real.exp (Real.log ((Nd : ℕ) : ℝ) / Real.log (Real.log ((Nd : ℕ) : ℝ)))
        ≤ Real.exp (Real.log ((Nd : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr (div_le_self (by linarith) hLL1)
      _ = ((Nd : ℕ) : ℝ) := Real.exp_log hX0

/-- **What `S13CapGate` costs in `q`.**  With `M ≥ 2·10¹³`, `H₈₃ ≥ 700`, `0 ≤ T_ann ≤ X` and
`εr ≤ θ₂₉₃`, the gate forces `7 φ(q)/q ≤ 4320 / H₈₃ + 1/4`. -/
theorem s13CapGate_totient_le {Cq cs T₀ Kq Ks : ℝ} {M Nd q P Q Mr : ℕ} {m₀ : ℕ → ℕ}
    {Tann Rrad Rbd CR EP2 εr : ℝ} (hM : 2 * 10 ^ 13 ≤ M)
    (hH : 700 ≤ H83 ((Nd : ℕ) : ℝ) theta293) (hT0 : 0 ≤ Tann) (hTX : Tann ≤ ((Nd : ℕ) : ℝ))
    (hε : εr ≤ theta293)
    (hg : S13CapGate Cq cs T₀ Kq Ks M Nd q P Q Mr m₀ Tann Rrad Rbd CR EP2 εr) :
    7 * ((q.totient : ℝ) / (q : ℝ)) ≤ 4320 / H83 ((Nd : ℕ) : ℝ) theta293 + 1 / 4 := by
  obtain ⟨hNd, hbig, hP, hlogP, hQX⟩ := capGate_scales hH hg.logX_four hg.P_low hg.Q_high
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have hQP := band_le_four_mul hg.H83_two hP hg.range hg.m0_two hg.m0_bot hg.Mr_sharp
  have hmass := winCutH_tail_mass_ge (one_le_Adoor M) (show 1 ≤ 3072 * M by omega) hM hNd hbig
    hg.Q2_reg hP hQP hQX hlogP
  exact capGate_totient_le_core hNd (by linarith [hg.logX_four]) hT0 hTX hε hmass hg.EP2_gate
    hg.E_ge

/-- `s13CapGate_totient_le` at the lever, for every `K`. -/
theorem s13CapGate_gk_totient_le {K : ℕ} {Cq cs T₀ Kq Ks : ℝ} {M Nd q P Q Mr : ℕ} {m₀ : ℕ → ℕ}
    {Tann Rrad Rbd CR EP2 εr : ℝ} (hM : 2 * 10 ^ 13 ≤ M)
    (hH : 700 ≤ H83 ((Nd : ℕ) : ℝ) theta293) (hT0 : 0 ≤ Tann) (hTX : Tann ≤ ((Nd : ℕ) : ℝ))
    (hε : εr ≤ theta293)
    (hg : S13CapGate_gk K Cq cs T₀ Kq Ks M Nd q P Q Mr m₀ Tann Rrad Rbd CR EP2 εr) :
    7 * ((q.totient : ℝ) / (q : ℝ)) ≤ 4320 / H83 ((Nd : ℕ) : ℝ) theta293 + 1 / 4 := by
  obtain ⟨hNd, hbig, hP, hlogP, hQX⟩ := capGate_scales hH hg.logX_four hg.P_low hg.Q_high
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have hQP := band_le_four_mul hg.H83_two hP hg.range hg.m0_two hg.m0_bot hg.Mr_sharp
  have hmass := winCutH_tail_mass_ge (one_le_Adoor M) (one_le_s13GK K hM1) hM hNd hbig
    hg.Q2_reg hP hQP hQX hlogP
  exact capGate_totient_le_core hNd (by linarith [hg.logX_four]) hT0 hTX hε hmass hg.EP2_gate
    hg.E_ge

/-! ## §6 — the kill at modulus one, and at the socket -/

/-- `7 φ(1)/1 = 7` is above `4320 / 700 + 1/4`. -/
theorem capGate_one_arith {H : ℝ} (hH : 700 ≤ H)
    (h : 7 * (((1 : ℕ).totient : ℝ) / ((1 : ℕ) : ℝ)) ≤ 4320 / H + 1 / 4) : False := by
  have h1 : 4320 / H ≤ 4320 / 700 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hH
  rw [Nat.totient_one, Nat.cast_one, div_one] at h
  norm_num at h1 h
  linarith

/-- **`S13CapGate` has no point at `q = 1`** when `M ≥ 2·10¹³`, `H₈₃ ≥ 700`, `0 ≤ T_ann ≤ X`
and `εr ≤ θ₂₉₃`. -/
theorem s13CapGate_one_kill {Cq cs T₀ Kq Ks : ℝ} {M Nd P Q Mr : ℕ} {m₀ : ℕ → ℕ}
    {Tann Rrad Rbd CR EP2 εr : ℝ} (hM : 2 * 10 ^ 13 ≤ M)
    (hH : 700 ≤ H83 ((Nd : ℕ) : ℝ) theta293) (hT0 : 0 ≤ Tann) (hTX : Tann ≤ ((Nd : ℕ) : ℝ))
    (hε : εr ≤ theta293) :
    ¬ S13CapGate Cq cs T₀ Kq Ks M Nd 1 P Q Mr m₀ Tann Rrad Rbd CR EP2 εr := fun hg =>
  capGate_one_arith hH (s13CapGate_totient_le hM hH hT0 hTX hε hg)

/-- `s13CapGate_one_kill` at the lever, for every `K`. -/
theorem s13CapGate_gk_one_kill {K : ℕ} {Cq cs T₀ Kq Ks : ℝ} {M Nd P Q Mr : ℕ} {m₀ : ℕ → ℕ}
    {Tann Rrad Rbd CR EP2 εr : ℝ} (hM : 2 * 10 ^ 13 ≤ M)
    (hH : 700 ≤ H83 ((Nd : ℕ) : ℝ) theta293) (hT0 : 0 ≤ Tann) (hTX : Tann ≤ ((Nd : ℕ) : ℝ))
    (hε : εr ≤ theta293) :
    ¬ S13CapGate_gk K Cq cs T₀ Kq Ks M Nd 1 P Q Mr m₀ Tann Rrad Rbd CR EP2 εr := fun hg =>
  capGate_one_arith hH (s13CapGate_gk_totient_le hM hH hT0 hTX hε hg)

/-- At a socket base above `loglogFloor50`: `loglog X ≥ 10²⁰` and `H₈₃ X θ₂₉₃ ≥ 700`. -/
theorem capGate_scale_of_socket {R : ChowlaRegime} {M H L q j A s : ℕ}
    (hfl : loglogFloor50 ≤ R.Hlo) (hb : SocketBase R M H L q j A s) :
    (10 : ℝ) ^ 20 ≤ Real.log (Real.log (((A + s : ℕ)) : ℝ))
      ∧ 700 ≤ H83 (((A + s : ℕ)) : ℝ) theta293 := by
  obtain ⟨-, -, -, -, hexp50⟩ := regime_log_floors R hfl hb.1
  have h1 := s14_loglogX_ge_of_socket hfl hb
  have h2 := s14_exp50_ge
  have hLL : (10 : ℝ) ^ 20 ≤ Real.log (Real.log (((A + s : ℕ)) : ℝ)) := by
    have h3 : (2 : ℝ) * 10 ^ 20 ≤ 10 ^ 21 := by norm_num
    linarith
  refine ⟨hLL, ?_⟩
  have hL0 : 0 < Real.log (((A + s : ℕ)) : ℝ) := by
    by_contra hcon
    have h3 : Real.log (Real.log (((A + s : ℕ)) : ℝ)) ≤ 0 ∨
        Real.log (((A + s : ℕ)) : ℝ) < 0 := by
      rcases (not_lt.mp hcon).lt_or_eq with h | h
      · exact Or.inr h
      · left; rw [h, Real.log_zero]
    rcases h3 with h | h
    · linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
    · exact absurd (Real.log_natCast_nonneg (A + s)) (not_le.mpr h)
  rw [H83, Real.rpow_def_of_pos hL0]
  have hθ := c0_le_theta293
  have h4 : (699 : ℝ) ≤ Real.log (Real.log (((A + s : ℕ)) : ℝ)) * theta293 := by
    calc (699 : ℝ) ≤ (10 : ℝ) ^ 20 * (1 / 500) := by norm_num
      _ ≤ _ := mul_le_mul hLL hθ (by norm_num) (le_trans (by positivity) hLL)
  linarith [Real.add_one_le_exp (Real.log (Real.log (((A + s : ℕ)) : ℝ)) * theta293)]

/-- The height `T = X/2` passes the four side conditions that `doorCapBundle_family` puts on `T`,
at any `X` with `loglog X ≥ 10²⁰` and any `j ≥ 1`. -/
theorem capGate_half_height {n j : ℕ} (hj : 1 ≤ j) (hn : 0 < n)
    (hLL : (10 : ℝ) ^ 20 ≤ Real.log (Real.log ((n : ℕ) : ℝ))) :
    ((n : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) / 2
      ∧ 2 * (((n : ℕ) : ℝ) / 2) = ((n : ℕ) : ℝ) ∧ TannGate ((n : ℕ) : ℝ) ((n : ℕ) : ℝ)
      ∧ 5 ≤ Real.log (Real.log ((n : ℕ) : ℝ)) := by
  have hX0 : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast hn
  have hL0 : (0 : ℝ) ≤ Real.log ((n : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hLbig : (900 : ℝ) ≤ Real.log ((n : ℕ) : ℝ) :=
    le_trans (le_trans (by norm_num) hLL) (Real.log_le_self hL0)
  refine ⟨div_le_div_of_nonneg_left hX0.le (by norm_num) ?_, by ring, ?_,
    le_trans (by norm_num) hLL⟩
  · have h : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    exact_mod_cast h
  · rw [TannGate, ← Real.sqrt_eq_rpow]
    have hs : (30 : ℝ) ≤ Real.sqrt (Real.log ((n : ℕ) : ℝ)) :=
      Real.le_sqrt_of_sq_le (le_trans (by norm_num) hLbig)
    calc Real.exp (30 * Real.sqrt (Real.log ((n : ℕ) : ℝ)))
        ≤ Real.exp (Real.log ((n : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          calc 30 * Real.sqrt (Real.log ((n : ℕ) : ℝ))
              ≤ Real.sqrt (Real.log ((n : ℕ) : ℝ)) * Real.sqrt (Real.log ((n : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
            _ = Real.log ((n : ℕ) : ℝ) := Real.mul_self_sqrt hL0
      _ = ((n : ℕ) : ℝ) := Real.exp_log hX0

/-- The `j`-floor of a socket is positive for `M ≥ 1`. -/
theorem one_le_doorRowFloor {M : ℕ} (hM : 1 ≤ M) : 1 ≤ doorRowFloor M := by
  rw [doorRowFloor]
  exact Nat.mul_pos hM (one_le_Adoor M)

/-- **The hypothesis of `doorCapBundle_family` can not be met** (`s13CapGate_hgate_false`): at every
regime over the floor, for every `2·10¹³ ≤ M ≤ 2 ^ k` with `2k + 36 ≤ 125000`, when
`epsf ≤ θ₂₉₃` at the socket bases, which is weaker than the cap that the final capstones of
`S12Compose` ask there. The base is `chowlaRegime_socketBase_of_floor`, at `q = 1`; the height is
`X/2`. -/
theorem s13CapGate_hgate_false {Cq cs T₀ Kq Ks : ℝ} {R : ChowlaRegime} {M k : ℕ}
    (hfl : loglogFloor50 ≤ R.Hlo) (hM : 2 * 10 ^ 13 ≤ M) (hMk : M ≤ 2 ^ k)
    (hk : 2 * k + 36 ≤ 125000) {epsf : ℕ → ℝ}
    (hcap : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s → epsf (A + s) ≤ theta293)
    (hgate : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
      ∀ T : ℝ, (((A + s : ℕ)) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ T →
        2 * T ≤ (((A + s : ℕ)) : ℝ) → TannGate (((A + s : ℕ)) : ℝ) (2 * T) →
        5 ≤ Real.log (Real.log (2 * T)) →
        ∃ (P Q Mr : ℕ) (m₀ : ℕ → ℕ) (Rrad Rbd CR EP2 : ℝ),
          S13CapGate Cq cs T₀ Kq Ks M (A + s) q P Q Mr m₀ (2 * T) Rrad Rbd CR EP2
            (epsf (A + s))) : False := by
  have hb := chowlaRegime_socketBase_of_floor (R := R) hfl hMk hk
  obtain ⟨hLL, hH⟩ := capGate_scale_of_socket hfl hb
  have hn : 0 < 2 * R.x + 0 := Nat.add_pos_left hb.2.2.2.2.2.2.2.1 0
  obtain ⟨h1, h2, h3, h4⟩ :=
    capGate_half_height (one_le_doorRowFloor (le_trans (by norm_num) hM)) hn hLL
  obtain ⟨P, Q, Mr, m₀, Rrad, Rbd, CR, EP2, hg⟩ :=
    hgate _ _ _ _ _ _ hb _ h1 h2.le (by rw [h2]; exact h3) (by rw [h2]; exact h4)
  rw [h2] at hg
  exact s13CapGate_one_kill hM hH (Nat.cast_nonneg _) le_rfl (hcap _ _ _ _ _ _ hb) hg

/-- `s13CapGate_hgate_false` at the lever (`doorCapBundle_family_gk`), for every `K`. -/
theorem s13CapGate_gk_hgate_false {K : ℕ} {Cq cs T₀ Kq Ks : ℝ} {R : ChowlaRegime} {M k : ℕ}
    (hfl : loglogFloor50 ≤ R.Hlo) (hM : 2 * 10 ^ 13 ≤ M) (hMk : M ≤ 2 ^ k)
    (hk : 2 * k + 36 ≤ 125000) {epsf : ℕ → ℝ}
    (hcap : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s → epsf (A + s) ≤ theta293)
    (hgate : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s →
      ∀ T : ℝ, (((A + s : ℕ)) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ T →
        2 * T ≤ (((A + s : ℕ)) : ℝ) → TannGate (((A + s : ℕ)) : ℝ) (2 * T) →
        5 ≤ Real.log (Real.log (2 * T)) →
        ∃ (P Q Mr : ℕ) (m₀ : ℕ → ℕ) (Rrad Rbd CR EP2 : ℝ),
          S13CapGate_gk K Cq cs T₀ Kq Ks M (A + s) q P Q Mr m₀ (2 * T) Rrad Rbd CR EP2
            (epsf (A + s))) : False := by
  have hb := chowlaRegime_socketBase_of_floor (R := R) hfl hMk hk
  obtain ⟨hLL, hH⟩ := capGate_scale_of_socket hfl hb
  have hn : 0 < 2 * R.x + 0 := Nat.add_pos_left hb.2.2.2.2.2.2.2.1 0
  obtain ⟨h1, h2, h3, h4⟩ :=
    capGate_half_height (one_le_doorRowFloor (le_trans (by norm_num) hM)) hn hLL
  obtain ⟨P, Q, Mr, m₀, Rrad, Rbd, CR, EP2, hg⟩ :=
    hgate _ _ _ _ _ _ hb _ h1 h2.le (by rw [h2]; exact h3) (by rw [h2]; exact h4)
  rw [h2] at hg
  exact s13CapGate_gk_one_kill hM hH (Nat.cast_nonneg _) le_rfl (hcap _ _ _ _ _ _ hb) hg

/-- `s13CapGate_hgate_false` at a point: some regime over the floor, `M = 2·10¹³`, and every
`epsf` with `epsf ≤ θ₂₉₃`. -/
theorem s13CapGate_hgate_false_at :
    ∃ R : ChowlaRegime, loglogFloor50 ≤ R.Hlo ∧
      ∀ (Cq cs T₀ Kq Ks : ℝ) (epsf : ℕ → ℝ), (∀ n, epsf n ≤ theta293) →
        ¬ ∀ H L q j A s : ℕ, SocketBase R (2 * 10 ^ 13) H L q j A s →
          ∀ T : ℝ, (((A + s : ℕ)) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ T →
            2 * T ≤ (((A + s : ℕ)) : ℝ) → TannGate (((A + s : ℕ)) : ℝ) (2 * T) →
            5 ≤ Real.log (Real.log (2 * T)) →
            ∃ (P Q Mr : ℕ) (m₀ : ℕ → ℕ) (Rrad Rbd CR EP2 : ℝ),
              S13CapGate Cq cs T₀ Kq Ks (2 * 10 ^ 13) (A + s) q P Q Mr m₀ (2 * T)
                Rrad Rbd CR EP2 (epsf (A + s)) := by
  obtain ⟨R, -, hfl⟩ :=
    chowlaRegime_exists_param (1 / 2) (by norm_num) le_rfl loglogFloor50
  exact ⟨R, hfl, fun _ _ _ _ _ _ hcap hgate =>
    s13CapGate_hgate_false (k := 45) hfl le_rfl (by norm_num) (by norm_num)
      (fun _ _ _ _ _ _ _ => hcap _) hgate⟩

/-- `s13CapGate_gk_hgate_false` at a point: some regime over the floor, `M = 2·10¹³`, and every
`epsf` with `epsf ≤ θ₂₉₃`, for every `K`. -/
theorem s13CapGate_gk_hgate_false_at :
    ∃ R : ChowlaRegime, loglogFloor50 ≤ R.Hlo ∧
      ∀ (K : ℕ) (Cq cs T₀ Kq Ks : ℝ) (epsf : ℕ → ℝ), (∀ n, epsf n ≤ theta293) →
        ¬ ∀ H L q j A s : ℕ, SocketBase R (2 * 10 ^ 13) H L q j A s →
          ∀ T : ℝ, (((A + s : ℕ)) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ T →
            2 * T ≤ (((A + s : ℕ)) : ℝ) → TannGate (((A + s : ℕ)) : ℝ) (2 * T) →
            5 ≤ Real.log (Real.log (2 * T)) →
            ∃ (P Q Mr : ℕ) (m₀ : ℕ → ℕ) (Rrad Rbd CR EP2 : ℝ),
              S13CapGate_gk K Cq cs T₀ Kq Ks (2 * 10 ^ 13) (A + s) q P Q Mr m₀ (2 * T)
                Rrad Rbd CR EP2 (epsf (A + s)) := by
  obtain ⟨R, -, hfl⟩ :=
    chowlaRegime_exists_param (1 / 2) (by norm_num) le_rfl loglogFloor50
  exact ⟨R, hfl, fun _ _ _ _ _ _ _ hcap hgate =>
    s13CapGate_gk_hgate_false (k := 45) hfl le_rfl (by norm_num) (by norm_num)
      (fun _ _ _ _ _ _ _ => hcap _) hgate⟩

/-! The kernel's word that the premise refuted here is the family's own: one `hgate` is given to
the refutation and to `doorCapBundle_family`, and to the two forms at the lever. -/

example {M k : ℕ} {Cq cs T₀ Kq Ks : ℝ} {R : ChowlaRegime} (hfl : loglogFloor50 ≤ R.Hlo)
    (hM : 2 * 10 ^ 13 ≤ M) (hMk : M ≤ 2 ^ k) (hk : 2 * k + 36 ≤ 125000) {epsf : ℕ → ℝ}
    (hcap : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s → epsf (A + s) ≤ theta293) :=
  fun hgate => And.intro
    (s13CapGate_hgate_false (Cq := Cq) (cs := cs) (T₀ := T₀) (Kq := Kq) (Ks := Ks)
      hfl hM hMk hk hcap hgate)
    (doorCapBundle_family (le_trans (by norm_num) hM) hgate)

example {K M k : ℕ} {Cq cs T₀ Kq Ks : ℝ} {R : ChowlaRegime} (hfl : loglogFloor50 ≤ R.Hlo)
    (hM : 2 * 10 ^ 13 ≤ M) (hMk : M ≤ 2 ^ k) (hk : 2 * k + 36 ≤ 125000) {epsf : ℕ → ℝ}
    (hcap : ∀ H L q j A s : ℕ, SocketBase R M H L q j A s → epsf (A + s) ≤ theta293) :=
  fun hgate => And.intro
    (s13CapGate_gk_hgate_false (K := K) (Cq := Cq) (cs := cs) (T₀ := T₀) (Kq := Kq) (Ks := Ks)
      hfl hM hMk hk hcap hgate)
    (doorCapBundle_family_gk K (le_trans (by norm_num) hM) hgate)

end Salt.MR

#audit_axioms Salt.MR.card_primeBand_mul_log_le Salt.MR.card_blockOmega_ne_zero_le
  Salt.MR.card_blockOmega_ne_zero_le_of_narrow Salt.MR.sqrt_natCast_eq_exp_half_log
  Salt.MR.card_not_memS_le_fifth Salt.MR.winCutH_tail_mass_ge Salt.MR.band_le_four_mul
  Salt.MR.capGate_totient_le_core Salt.MR.capGate_scales Salt.MR.s13CapGate_totient_le
  Salt.MR.s13CapGate_gk_totient_le Salt.MR.capGate_one_arith Salt.MR.s13CapGate_one_kill
  Salt.MR.s13CapGate_gk_one_kill Salt.MR.capGate_scale_of_socket Salt.MR.capGate_half_height
  Salt.MR.one_le_doorRowFloor Salt.MR.s13CapGate_hgate_false Salt.MR.s13CapGate_gk_hgate_false
  Salt.MR.s13CapGate_hgate_false_at Salt.MR.s13CapGate_gk_hgate_false_at
