/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Entropy.Chowla.StrideShell
import Salt.Entropy.Chowla.StrideShellG
import Salt.MR.FlatDoorStandoff
import Salt.MR.StrideDoorSiegelFree
import Salt.MR.StrideGradeReceipt12b
import Salt.MR.StridePairReceiptG12b
import Salt.MR.V7RatedHSiegelFree
import Salt.SW.StandoffCert

/-!
# The odd-`Ω` mass on a residue class under a Siegel standoff (O13)

`zRough_oddOmega_logMass_class` (`Salt/MR/StrideGradeReceipt12b.lean`) has a row in RESULTS and
reaches `Salt.SW.siegel_theorem`, through more declarations that had no standoff twin.

Each declaration below is its landed statement under the three leading binders `{cS} (hcS)
(hSieg)`, and its landed proof verbatim with each reaching child replaced by its twin, inside a
replay of the scope that was active at the landed declaration. A script wrote the text from the
landed sources. No landed proof is edited.

## What this does and does not say

* Each conclusion is the landed statement token for token (`#assert_conclusion_is`), under the open
  hypothesis `NoSiegelZerosAt cS`.
* The certificates below are about the PROOF TERM: each closure contains none of `siegel_theorem`,
  `siegel_L_one_exceptional` and `L1_lower_siegel`, while the landed head's closure contains
  `siegel_theorem` (the positive control). `#print axioms` cannot see this.
* Nothing here makes a constant explicit, and nothing here bears on twin primes.
-/

namespace Salt.Entropy.Chowla
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
/-- **⟦STANDOFF TWIN⟧** `log_chowla_aff_of_door_K` (`Salt/Entropy/Chowla/StrideShell.lean:407`): its
statement under the three standoff binders, its proof verbatim with `hreduce_holds_final_aff` ·
`primeWindow_sum_inv_ge_bounded` replaced by their twins. -/
theorem log_chowla_aff_of_door_K_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (a b h : ℕ) (K : ℝ) (ha : 0 < a) (hh : 0 < h) (hba : b < a)
    (hcm : ∃ C : ℝ, 0 < C ∧ C ≤ (h : ℝ) * (1 + 2 * (2 * Real.log 4)) ∧
      ∀ (eps : ℚ) (H : ℕ) [NeZero H] (x1 : Fin H → ℤ),
      (∀ i, |x1 i| ≤ 1) →
      a ∣ H →
      ((primeWindow eps H).card : ℝ)
          ≤ (2 * Real.log 4) * ((eps : ℝ) ^ 2 * (H : ℝ) / Real.log (H : ℝ)) →
      |∑ p : primeWindow eps H, (1 / (p : ℝ)) * ∑ j ∈ Finset.range H,
          if ((j + 1 : ℕ) : ZMod a) = (((p : ℕ) * b : ℕ) : ZMod a) then
            (windowVal H x1 j : ℝ) * (windowVal H x1 (j + (p : ℕ) * h) : ℝ) else 0|
        ≤ C * ((H : ℝ) / Real.log (H : ℝ))
            * ((eps : ℝ) ^ 2 + ∑ ξ ∈ bigXiAff a b h eps H, (1 / (H : ℝ) ^ 2)
                * ‖(ZMod.dft (fun j : ZMod H => (windowVal H x1 (ZMod.val j) : ℂ))) ξ‖ ^ 2))
    (hcrown : ∀ A₀' : ℝ,
      ∃ (ε : ℚ) (A : ℝ), 0 < ε ∧ 1 / (500 * ((a * h : ℕ) : ℚ)) ≤ ε ∧
        ε = 1 / (500 * ((a * h : ℕ) : ℚ)) ∧ 162 ≤ A ∧ A₀' ≤ A ∧
        ∃ Ra : ChowlaRegimeAff, Ra.a = a ∧ Ra.b = b ∧ Ra.eps = ε ∧
          flatDesignBase A ≤ Ra.Hlo ∧ 3.2 * A ≤ Real.log (Real.log (Ra.Hlo : ℝ)) ∧
          ∃ (ρ Zr E : ℝ), 0 < ρ ∧ ρ ≤ 1 / (K) ∧
            1 ≤ Zr ∧ Zr ≤ 1.02 ∧ 0 ≤ E ∧
            E ≤ 2 ^ 539 * (a : ℝ) / (((a : ℝ) * ((Ra.x / Ra.ω : ℕ) : ℝ) + 1)
                * (Real.log (Ra.ω : ℝ) - 1)) ∧
            MRTUniformityXiL2AffW h Ra ((a : ℝ) * Zr * ρ + E))
    (A₀ : ℝ) :
    ∃ (ε : ℚ) (A : ℝ), 0 < ε ∧ ε = 1 / (500 * ((a * h : ℕ) : ℚ)) ∧ 162 ≤ A ∧ A₀ ≤ A ∧
      ∃ Ra : ChowlaRegimeAff, Ra.a = a ∧ Ra.b = b ∧ Ra.eps = ε ∧
        flatDesignBase A ≤ Ra.Hlo ∧ 3.2 * A ≤ Real.log (Real.log (Ra.Hlo : ℝ)) ∧
        (∃ (ρ Zr E : ℝ), 0 < ρ ∧ ρ ≤ 1 / (K) ∧
          1 ≤ Zr ∧ Zr ≤ 1.02 ∧ 0 ≤ E ∧
          E ≤ 2 ^ 539 * (a : ℝ) / (((a : ℝ) * ((Ra.x / Ra.ω : ℕ) : ℝ) + 1)
              * (Real.log (Ra.ω : ℝ) - 1)) ∧
          MRTUniformityXiL2AffW h Ra ((a : ℝ) * Zr * ρ + E)) ∧
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ 1 / (838400 * ((a * h : ℕ) : ℝ) ^ 2) ≤ δ₀ ∧
          ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ δ₀ → MRTUniformityXiL2AffW h Ra ρ' →
            ¬ logChowlaFailsAff a b h Ra.eps Ra.x Ra.ω := by
  -- ⟦(1) THE LEAVES⟧
  obtain ⟨cE, hcE, hcEge, H₀red, hred⟩ := (hreduce_holds_final_aff_of_standoff hcS hSieg)
  obtain ⟨cD3, hcD3, hcD3ge, H₀D3, hD3⟩ := (primeWindow_sum_inv_ge_bounded_of_standoff hcS hSieg)
  obtain ⟨C, hC, hCcap, hcm'⟩ := hcm
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog4eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hane : (a : ℝ) ≠ 0 := ne_of_gt haR
  have hhne : (h : ℝ) ≠ 0 := ne_of_gt hhR
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hkeq : ((a * h : ℕ) : ℝ) = (a : ℝ) * (h : ℝ) := by push_cast; ring
  have hkpos : (0 : ℝ) < ((a * h : ℕ) : ℝ) := by rw [hkeq]; positivity
  have hkne : ((a * h : ℕ) : ℝ) ≠ 0 := ne_of_gt hkpos
  have hk1 : (1 : ℝ) ≤ ((a * h : ℕ) : ℝ) := by rw [hkeq]; nlinarith
  -- the cap read: `C ≤ 6.55·h` (`log 4 = 2·log 2 < 1.3863`)
  have hCnum : C ≤ (h : ℝ) * (655 / 100) := by
    refine le_trans hCcap ?_
    have hb : (1 : ℝ) + 2 * (2 * Real.log 4) ≤ 655 / 100 := by rw [hlog4eq]; linarith
    exact mul_le_mul_of_nonneg_left hb hhR.le
  -- ⟦(2)–(3) THE PIN, THE DESIGN CONSTANT AND THE HEAD'S OWN FLOORS⟧
  obtain ⟨ε₀, hε₀def⟩ : ∃ q : ℚ, q = 1 / (500 * ((a * h : ℕ) : ℚ)) := ⟨_, rfl⟩
  obtain ⟨β', hβ'def⟩ : ∃ r : ℝ, r = cD3 / (a : ℝ) * (ε₀ : ℝ) / (144 * Real.log 4) := ⟨_, rfl⟩
  have h32 : (3.2 : ℝ) = 16 / 5 := by norm_num
  obtain ⟨A₀', hA₀'def⟩ : ∃ r : ℝ, r = max A₀ (max 162 (max
      (Real.exp (budgetX (ε₀ : ℝ) β'))
      (Real.log (Real.log ((max H₀red H₀D3 : ℕ) : ℝ))))) := ⟨_, rfl⟩
  -- ⟦(4) THE CROWN AT `A₀'`⟧
  obtain ⟨ε, A, hεpos, _hεge, hεeq, hA162, hA₀'A, Ra, hRa, hRb, hReps, hHloB, hdes,
    ρ, Zr, Ecr, hρpos, hρle, hZr1, hZr102, hEcr0, hEcrle, hdoorC⟩ := hcrown A₀'
  have hεε₀ : ε = ε₀ := hεeq.trans hε₀def.symm
  have hA₀le : A₀ ≤ A :=
    le_trans (by rw [hA₀'def]; exact le_max_left _ _) hA₀'A
  have hXA : Real.exp (budgetX (ε₀ : ℝ) β') ≤ 3.2 * A := by
    have h1 : Real.exp (budgetX (ε₀ : ℝ) β') ≤ A := by
      refine le_trans ?_ hA₀'A
      rw [hA₀'def]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [h32]; linarith
  have hnatA : Real.log (Real.log ((max H₀red H₀D3 : ℕ) : ℝ)) ≤ 3.2 * A := by
    have h1 : Real.log (Real.log ((max H₀red H₀D3 : ℕ) : ℝ)) ≤ A := by
      refine le_trans ?_ hA₀'A
      rw [hA₀'def]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [h32]; linarith
  -- ⟦THE PIN'S NUMERALS⟧
  have herR : (ε : ℝ) = 1 / (500 * ((a * h : ℕ) : ℝ)) := by
    rw [hεeq]; push_cast; ring
  have herpos : (0 : ℝ) < (ε : ℝ) := by rw [herR]; positivity
  have herk : (ε : ℝ) * ((a * h : ℕ) : ℝ) = 1 / 500 := by rw [herR]; field_simp
  have herah : (ε : ℝ) * ((a : ℝ) * (h : ℝ)) = 1 / 500 := by rw [← hkeq]; exact herk
  have her500 : (ε : ℝ) ≤ 1 / 500 := by
    rw [herR]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have her32 : (ε : ℝ) ≤ 1 / 32 := by linarith
  have herhalf : (ε : ℝ) ≤ 1 / 2 := by linarith
  have hepsa : (ε : ℝ) * (a : ℝ) ≤ 1 / 500 := by
    nlinarith [herah, mul_nonneg (mul_pos herpos haR).le (by linarith : (0:ℝ) ≤ (h:ℝ) - 1)]
  -- the reduce's GATE, at `64` (not `32`)
  have hεcE : (ε : ℝ) * (a : ℝ) * (h : ℝ) ≤ cE / (64 * Real.log 4) := by
    rw [show (ε : ℝ) * (a : ℝ) * (h : ℝ) = (ε : ℝ) * ((a : ℝ) * (h : ℝ)) by ring, herah,
      le_div_iff₀ (by positivity), hlog4eq]
    linarith
  -- the two `ε`-pin arms of the budget witness
  have hε_D3 : (ε : ℝ) ≤ cD3 / (a : ℝ) / 16 := by
    rw [div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) * 16)]
    have hrw : (ε : ℝ) * ((a : ℝ) * 16) = 16 * ((ε : ℝ) * (a : ℝ)) := by ring
    rw [hrw]; linarith
  have hε_D3C : (ε : ℝ) ≤ cD3 / (a : ℝ) / (16 * C) := by
    rw [div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) * (16 * C))]
    have hrw : (ε : ℝ) * ((a : ℝ) * (16 * C)) = 16 * C * ((ε : ℝ) * (a : ℝ)) := by ring
    rw [hrw]
    have hstep : 16 * C * ((ε : ℝ) * (a : ℝ))
        ≤ 16 * ((h : ℝ) * (655 / 100)) * ((ε : ℝ) * (a : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_pos herpos haR).le
      linarith
    have heq2 : 16 * ((h : ℝ) * (655 / 100)) * ((ε : ℝ) * (a : ℝ))
        = (1048 / 10) * ((ε : ℝ) * ((a : ℝ) * (h : ℝ))) := by ring
    rw [heq2, herah] at hstep
    linarith
  -- ⟦(5) THE `δ₀` FLOOR⟧ the road's re-mint at `k = a·h`, exact at zero slack
  have hc₀pos : (0 : ℝ) < cD3 / (a : ℝ) / (16 * C) :=
    div_pos (div_pos hcD3 haR) (mul_pos (by norm_num) hC)
  have hδ₀pos : (0 : ℝ) < cD3 / (a : ℝ) / (16 * C) * (ε : ℝ) / 4 :=
    div_pos (mul_pos hc₀pos herpos) (by norm_num)
  have hkey : (5 : ℝ) / (2096 * ((a * h : ℕ) : ℝ)) ≤ cD3 / (a : ℝ) / (16 * C) := by
    rw [div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) * (16 * C))]
    have hfac : (0 : ℝ) ≤ (5 : ℝ) / (2096 * ((a * h : ℕ) : ℝ)) := by positivity
    have h1 : (5 : ℝ) / (2096 * ((a * h : ℕ) : ℝ)) * ((a : ℝ) * (16 * C))
        ≤ (5 : ℝ) / (2096 * ((a * h : ℕ) : ℝ))
            * ((a : ℝ) * (16 * ((h : ℝ) * (655 / 100)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hfac
      refine mul_le_mul_of_nonneg_left ?_ haR.le
      linarith
    have h2 : (5 : ℝ) / (2096 * ((a * h : ℕ) : ℝ))
        * ((a : ℝ) * (16 * ((h : ℝ) * (655 / 100)))) = 1 / 4 := by
      rw [hkeq]; field_simp; ring
    linarith
  have hδ₀ge : (1 : ℝ) / (838400 * ((a * h : ℕ) : ℝ) ^ 2)
      ≤ cD3 / (a : ℝ) / (16 * C) * (ε : ℝ) / 4 := by
    have hstep : (1 : ℝ) / (838400 * ((a * h : ℕ) : ℝ) ^ 2)
        = (5 : ℝ) / (2096 * ((a * h : ℕ) : ℝ))
            * (1 / (500 * ((a * h : ℕ) : ℝ))) / 4 := by
      field_simp; ring
    rw [hstep, herR]
    have hpos : (0 : ℝ) < 1 / (500 * ((a * h : ℕ) : ℝ)) := by positivity
    gcongr
  -- ⟦THE PACKAGE⟧ the crown's payload forwarded, the entropy half beside it
  refine ⟨ε, A, hεpos, hεeq, hA162, hA₀le, Ra, hRa, hRb, hReps, hHloB, hdes,
    ⟨ρ, Zr, Ecr, hρpos, hρle, hZr1, hZr102, hEcr0, hEcrle, hdoorC⟩,
    cD3 / (a : ℝ) / (16 * C) * (ε : ℝ) / 4, hδ₀pos, hδ₀ge, ?_⟩
  intro ρ' _hρ'pos hρ' hdoor hfail
  have hRe : Ra.eps = ε := hReps
  have hblt : Ra.b < Ra.a := by rw [hRa, hRb]; exact hba
  -- ⟦(6) THE AFFINE DECREMENT AT TAO'S RANGE⟧
  obtain ⟨H, hlo, hhi, hdvd, hMI⟩ := entropy_decrementAff Ra.toChowlaRegime
  have hlo' : Ra.Hlo ≤ H := le_trans (Nat.le_mul_of_pos_left _ Ra.ha) hlo
  have hH4 : 4000000 ≤ H := le_trans Ra.hHlo_floor hlo'
  haveI : NeZero H := ⟨by omega⟩
  have hI : I[residueWindow Ra.eps H : liouvilleWindow H ; logMeasureAff Ra.a Ra.x Ra.ω]
      ≤ (H : ℝ) / (Real.log H * Real.log (Real.log (Real.log H))) := by
    rw [← mutualInfo_window_comm_aff Ra.toChowlaRegime H]; exact hMI
  have hH₀ : max H₀red H₀D3 ≤ H :=
    le_trans (le_trans (nat_le_flatDesignBase (max H₀red H₀D3) A hnatA) hHloB) hlo'
  have hepscR : (Ra.eps : ℝ) * (Ra.a : ℝ) * (h : ℝ) ≤ cE / (64 * Real.log 4) := by
    rw [hRe, hRa]; exact hεcE
  -- the COUNT slack `64·a ≤ ε·H`, paid by the regime's own coprimality floor and `ε ≤ 1/32`
  have hcopR : ((Ra.a : ℕ) : ℝ) ≤ (Ra.eps : ℝ) ^ 2 * ((Ra.Hlo : ℕ) : ℝ) / 2 := by
    exact_mod_cast Ra.hcoprime
  have hHloRR : ((Ra.Hlo : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hlo'
  have hcountR : (64 : ℝ) * (Ra.a : ℝ) ≤ (Ra.eps : ℝ) * (H : ℝ) := by
    rw [hRe] at hcopR ⊢
    have hEHnn : (0 : ℝ) ≤ (ε : ℝ) * (H : ℝ) := mul_nonneg herpos.le (Nat.cast_nonneg H)
    have h1 : (Ra.a : ℝ) ≤ (ε : ℝ) ^ 2 * (H : ℝ) / 2 := by
      have hmono : (ε : ℝ) ^ 2 * ((Ra.Hlo : ℕ) : ℝ) ≤ (ε : ℝ) ^ 2 * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hHloRR (sq_nonneg _)
      linarith only [hcopR, hmono]
    have h2 : (ε : ℝ) ^ 2 * (H : ℝ) ≤ (1 / 32) * ((ε : ℝ) * (H : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_right her32 hEHnn
      have h4 : (ε : ℝ) ^ 2 * (H : ℝ) = (ε : ℝ) * ((ε : ℝ) * (H : ℝ)) := by ring
      rw [h4]; exact h3
    linarith only [h1, h2]
  have hfailR : logChowlaFailsAff Ra.a Ra.b h Ra.eps Ra.x Ra.ω := by
    rw [hRa, hRb]; exact hfail
  have hredR := fun (eps : ℚ) (H' x' ω' : ℕ) (hc : Nat.Coprime Ra.a (PH eps H')) =>
    hred Ra.a Ra.b h eps H' x' ω' hh Ra.ha hblt hc
  have hcmR := hcm'
  rw [← hRa, ← hRb] at hcmR
  -- ⟦(7) THE PLAIN SPINE-BUDGET WITNESS AT `cD3/a`⟧
  have hεhalfR : (Ra.eps : ℝ) ≤ 1 / 2 := by rw [hRe]; exact herhalf
  have hε_D3R : (Ra.eps : ℝ) ≤ cD3 / (a : ℝ) / 16 := by rw [hRe]; exact hε_D3
  have hε_D3CR : (Ra.eps : ℝ) ≤ cD3 / (a : ℝ) / (16 * C) := by rw [hRe]; exact hε_D3C
  have hfloorH : budgetFloor (Ra.eps : ℝ)
      (cD3 / (a : ℝ) * (Ra.eps : ℝ) / (144 * Real.log 4)) ≤ H := by
    have hX : Real.exp (budgetX (Ra.eps : ℝ)
        (cD3 / (a : ℝ) * (Ra.eps : ℝ) / (144 * Real.log 4))) ≤ 3.2 * A := by
      rw [hRe, hεε₀, ← hβ'def]; exact hXA
    exact le_trans (budgetFloor_le_flatDesignBase _ _ A hX) (le_trans hHloB hlo')
  obtain ⟨t, g, ht, hg, hgle, hbud1⟩ :=
    hbudget1_witness Ra.toChowlaRegime H (cD3 / (a : ℝ)) C (div_pos hcD3 haR) hC
      hεhalfR hε_D3R hε_D3CR hhi hfloorH
  have hbudget1 : C * ((H : ℝ) / Real.log (H : ℝ)) * (cD3 / (a : ℝ) / (16 * C) * (Ra.eps : ℝ))
        + C * ((H : ℝ) / Real.log (H : ℝ)) * (Ra.eps : ℝ) ^ 2
        + shellError Ra.toChowlaRegime H t g
            ((H : ℝ) / (Real.log H * Real.log (Real.log (Real.log H))))
      ≤ cD3 / (4 * (Ra.a : ℝ)) * ((Ra.eps : ℝ) * (H : ℝ) / Real.log (H : ℝ)) := by
    have heq : cD3 / (4 * (Ra.a : ℝ)) = cD3 / (a : ℝ) / 4 := by
      rw [hRa, div_div]; ring
    rw [heq]; exact hbud1
  have hbudget2 : ρ' < cD3 / (a : ℝ) / (16 * C) * (Ra.eps : ℝ) := by
    rw [hRe]
    have hp : (0 : ℝ) < cD3 / (a : ℝ) / (16 * C) * (ε : ℝ) := mul_pos hc₀pos herpos
    linarith only [hρ', hp]
  -- ⟦(8) THE CORE⟧
  exact spine_False_core_xi_sq_aff h hh Ra hblt hdoor cE hcE H₀red hredR cD3 hcD3 H₀D3 hD3
    C hC hcmR H hdvd hlo hhi hH₀ hepscR hcountR t g
    ((H : ℝ) / (Real.log H * Real.log (Real.log (Real.log H)))) (cD3 / (a : ℝ) / (16 * C))
    ht hg hgle hI hbudget1 hbudget2 hfailR
end
end Salt.Entropy.Chowla

namespace Salt.Entropy.Chowla
section
open MeasureTheory
open scoped BigOperators
/-- **⟦STANDOFF TWIN⟧** `log_chowla_aff_of_door_g12b` (`Salt/Entropy/Chowla/StrideShellG.lean:140`):
its statement under the three standoff binders, its proof verbatim with `log_chowla_aff_of_door_K`
replaced by its twin. -/
theorem log_chowla_aff_of_door_g12b_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (a b h : ℕ) (ha : 0 < a) (hh : 0 < h) (hba : b < a)
    (_hah9 : Real.log ((a * h : ℕ) : ℝ) ≤ 9)
    (hcm : ∃ C : ℝ, 0 < C ∧ C ≤ (h : ℝ) * (1 + 2 * (2 * Real.log 4)) ∧
      ∀ (eps : ℚ) (H : ℕ) [NeZero H] (x1 : Fin H → ℤ),
      (∀ i, |x1 i| ≤ 1) →
      a ∣ H →
      ((primeWindow eps H).card : ℝ)
          ≤ (2 * Real.log 4) * ((eps : ℝ) ^ 2 * (H : ℝ) / Real.log (H : ℝ)) →
      |∑ p : primeWindow eps H, (1 / (p : ℝ)) * ∑ j ∈ Finset.range H,
          if ((j + 1 : ℕ) : ZMod a) = (((p : ℕ) * b : ℕ) : ZMod a) then
            (windowVal H x1 j : ℝ) * (windowVal H x1 (j + (p : ℕ) * h) : ℝ) else 0|
        ≤ C * ((H : ℝ) / Real.log (H : ℝ))
            * ((eps : ℝ) ^ 2 + ∑ ξ ∈ bigXiAff a b h eps H, (1 / (H : ℝ) ^ 2)
                * ‖(ZMod.dft (fun j : ZMod H => (windowVal H x1 (ZMod.val j) : ℂ))) ξ‖ ^ 2))
    (hcrown : ∀ A₀' : ℝ,
      ∃ (ε : ℚ) (A : ℝ), 0 < ε ∧ 1 / (500 * ((a * h : ℕ) : ℚ)) ≤ ε ∧
        ε = 1 / (500 * ((a * h : ℕ) : ℚ)) ∧ 162 ≤ A ∧ A₀' ≤ A ∧
        ∃ Ra : ChowlaRegimeAff, Ra.a = a ∧ Ra.b = b ∧ Ra.eps = ε ∧
          flatDesignBase A ≤ Ra.Hlo ∧ 3.2 * A ≤ Real.log (Real.log (Ra.Hlo : ℝ)) ∧
          ∃ (ρ Zr E : ℝ), 0 < ρ ∧ ρ ≤ 1 / (837782 * 2 ^ 12 * ((a * h : ℕ) : ℝ) ^ 2) ∧
            1 ≤ Zr ∧ Zr ≤ 1.02 ∧ 0 ≤ E ∧
            E ≤ 2 ^ 539 * (a : ℝ) / (((a : ℝ) * ((Ra.x / Ra.ω : ℕ) : ℝ) + 1)
                * (Real.log (Ra.ω : ℝ) - 1)) ∧
            MRTUniformityXiL2AffW h Ra ((a : ℝ) * Zr * ρ + E))
    (A₀ : ℝ) :
    ∃ (ε : ℚ) (A : ℝ), 0 < ε ∧ ε = 1 / (500 * ((a * h : ℕ) : ℚ)) ∧ 162 ≤ A ∧ A₀ ≤ A ∧
      ∃ Ra : ChowlaRegimeAff, Ra.a = a ∧ Ra.b = b ∧ Ra.eps = ε ∧
        flatDesignBase A ≤ Ra.Hlo ∧ 3.2 * A ≤ Real.log (Real.log (Ra.Hlo : ℝ)) ∧
        (∃ (ρ Zr E : ℝ), 0 < ρ ∧ ρ ≤ 1 / (837782 * 2 ^ 12 * ((a * h : ℕ) : ℝ) ^ 2) ∧
          1 ≤ Zr ∧ Zr ≤ 1.02 ∧ 0 ≤ E ∧
          E ≤ 2 ^ 539 * (a : ℝ) / (((a : ℝ) * ((Ra.x / Ra.ω : ℕ) : ℝ) + 1)
              * (Real.log (Ra.ω : ℝ) - 1)) ∧
          MRTUniformityXiL2AffW h Ra ((a : ℝ) * Zr * ρ + E)) ∧
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ 1 / (838400 * ((a * h : ℕ) : ℝ) ^ 2) ≤ δ₀ ∧
          ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ δ₀ → MRTUniformityXiL2AffW h Ra ρ' →
            ¬ logChowlaFailsAff a b h Ra.eps Ra.x Ra.ω :=
  (log_chowla_aff_of_door_K_of_standoff hcS hSieg) a b h _ ha hh hba hcm hcrown A₀
end
end Salt.Entropy.Chowla

namespace Salt.Entropy.Chowla
section
open MeasureTheory
open scoped BigOperators
/-- **⟦STANDOFF TWIN⟧** `log_chowla_aff_of_door_unslotted_g12b`
(`Salt/Entropy/Chowla/StrideShellG.lean:184`): its statement under the three standoff binders, its
proof verbatim with `log_chowla_aff_of_door_g12b` replaced by its twin. -/
theorem log_chowla_aff_of_door_unslotted_g12b_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (a b h : ℕ) (ha : 0 < a) (hh : 0 < h) (hba : b < a)
    (hgcd : Nat.gcd (b + h) a ∣ h)
    (hah9 : Real.log ((a * h : ℕ) : ℝ) ≤ 9)
    (hcrown : ∀ A₀' : ℝ,
      ∃ (ε : ℚ) (A : ℝ), 0 < ε ∧ 1 / (500 * ((a * h : ℕ) : ℚ)) ≤ ε ∧
        ε = 1 / (500 * ((a * h : ℕ) : ℚ)) ∧ 162 ≤ A ∧ A₀' ≤ A ∧
        ∃ Ra : ChowlaRegimeAff, Ra.a = a ∧ Ra.b = b ∧ Ra.eps = ε ∧
          flatDesignBase A ≤ Ra.Hlo ∧ 3.2 * A ≤ Real.log (Real.log (Ra.Hlo : ℝ)) ∧
          ∃ (ρ Zr E : ℝ), 0 < ρ ∧ ρ ≤ 1 / (837782 * 2 ^ 12 * ((a * h : ℕ) : ℝ) ^ 2) ∧
            1 ≤ Zr ∧ Zr ≤ 1.02 ∧ 0 ≤ E ∧
            E ≤ 2 ^ 539 * (a : ℝ) / (((a : ℝ) * ((Ra.x / Ra.ω : ℕ) : ℝ) + 1)
                * (Real.log (Ra.ω : ℝ) - 1)) ∧
            MRTUniformityXiL2AffW h Ra ((a : ℝ) * Zr * ρ + E))
    (A₀ : ℝ) :
    ∃ (ε : ℚ) (A : ℝ), 0 < ε ∧ ε = 1 / (500 * ((a * h : ℕ) : ℚ)) ∧ 162 ≤ A ∧ A₀ ≤ A ∧
      ∃ Ra : ChowlaRegimeAff, Ra.a = a ∧ Ra.b = b ∧ Ra.eps = ε ∧
        flatDesignBase A ≤ Ra.Hlo ∧ 3.2 * A ≤ Real.log (Real.log (Ra.Hlo : ℝ)) ∧
        (∃ (ρ Zr E : ℝ), 0 < ρ ∧ ρ ≤ 1 / (837782 * 2 ^ 12 * ((a * h : ℕ) : ℝ) ^ 2) ∧
          1 ≤ Zr ∧ Zr ≤ 1.02 ∧ 0 ≤ E ∧
          E ≤ 2 ^ 539 * (a : ℝ) / (((a : ℝ) * ((Ra.x / Ra.ω : ℕ) : ℝ) + 1)
              * (Real.log (Ra.ω : ℝ) - 1)) ∧
          MRTUniformityXiL2AffW h Ra ((a : ℝ) * Zr * ρ + E)) ∧
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ 1 / (838400 * ((a * h : ℕ) : ℝ) ^ 2) ≤ δ₀ ∧
          ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ δ₀ → MRTUniformityXiL2AffW h Ra ρ' →
            ¬ logChowlaFailsAff a b h Ra.eps Ra.x Ra.ω := by
  exact (log_chowla_aff_of_door_g12b_of_standoff hcS hSieg) a b h ha hh hba hah9
    (circle_method_estimate_sq_bounded_aff a b h ha hh hgcd (2 * Real.log 4) (by positivity))
    hcrown A₀
end
end Salt.Entropy.Chowla

namespace Salt.MR
noncomputable section
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `flat_v7_generic_h_g12b` (`Salt/MR/StridePairReceiptG12b.lean:758`): its
statement under the three standoff binders, its proof verbatim with `s16_bandLaneWinLH_holdsU`
replaced by its twin. -/
theorem flat_v7_generic_h_g12b_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (h : ℕ) (hh : 0 < h) (hh9 : Real.log (h : ℝ) ≤ 9)
    (P : ChowlaRegime → Prop)
    (hk : ∀ Awin : ℝ, S16BandLaneCBoundedLH_winU h Awin → FlatKswinFormHG_g12b h Awin P)
    (A₀ : ℝ) :
    V7RatedFormHG_g12b h P A₀ := by
  obtain ⟨Xsk, Y0, Kvt, Cb, hXsk0, hY0pin, hKvt0, hCb0, hcofR⟩ :=
    cofkR_cofactorSupply_L_gk_rated_h_b9 h hh hh9
  obtain ⟨Awin, -, hband⟩ := (s16_bandLaneWinLH_holdsU_of_standoff hcS hSieg) h hh
  -- ⟦THE cs-FREE, Ks-WINDOWED FLAT TERMINAL⟧ V7Ks §5
  obtain ⟨ε, Cg, Kc, δ₀, β, x₀, Hopq, Mfl, Cq, cs, T₀, Kq, Ks, C, hε, hCg, hKc, hδ₀, hMfl1,
    hCgle, hεpin, hδpin, hMflb, hβ, hCq, hcs0, hcsf, hT₀3, hKq0, hKs0, hC0, hC40,
    hmainU⟩ := hk Awin hband
  -- ⟦THE DESIGN CONSTANT, EIGHT ARMS⟧ as in the source
  obtain ⟨A', hA'def⟩ : ∃ a : ℝ, a = max (16 * Real.log (1 / Ks) / 3) (max T₀
      (max (max (max (max A₀ 162) Awin) (cofkRThr Cq Cb Xsk Y0))
        (max (budgetAFlat (ε : ℝ) β) (max (4 * (x₀ : ℝ)) ((Hopq : ℕ) : ℝ))))) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ a : ℝ, a = max (armVt Kvt) A' := ⟨_, rfl⟩
  obtain ⟨harmA, hKsA, hT₀A, hA162, hA₀A, hAwinA, hthrA, hAge, hx0A, hopqA⟩ :=
    Salt.MR.designEightArms_facts hA'def hAdef
  have hx0nn : (0 : ℝ) ≤ (x₀ : ℝ) := Nat.cast_nonneg _
  have hexp1 : 3.2 * A + 1 ≤ Real.exp (3.2 * A) := Real.add_one_le_exp _
  -- ⟦THE `Ks` WINDOW, AT THE SEVENTH ARM⟧ as in the parent
  have hKswin : Real.log (1 / Ks) ≤ 3 * Real.exp (3.2 * A) / 16 := by linarith
  have hx0win : (x₀ : ℝ) ≤ Real.exp (Real.exp (3.2 * A) / 10) :=
    Salt.MR.x0_le_exp_exp_of_four_le hx0nn hx0A
  have hopq : Hopq ≤ flatDesignBase A := le_flatDesignBase_of_le hopqA
  have hA26 : (26 : ℝ) ≤ A := by linarith
  have hKw : KlevF A ≤ 170000000 * flatDoorM A := KlevF_le_wideCeiling hA26
  obtain ⟨Ct, hCt, hmain⟩ := hmainU (KlevF A)
  obtain ⟨hbase, hfire⟩ := hmain A hA162 hAwinA hAge hKw
  -- ⟦THE `T₀` ARM⟧ V7-C's discharge, as in the parent
  have hT₀ : T₀ ≤ Real.exp (Real.sqrt ((flatDesignBase A : ℕ) : ℝ) / 2) :=
    t0_arm_le_tolerance hA162 hT₀A
  refine ⟨ε, Cg, Kc, δ₀, Ct, A, β, Mfl, Cq, cs, T₀, Kq, Ks, C,
    hε, hCg, hKc, hδ₀, hCt, hMfl1, hCq, hcs0, hcsf, hT₀3, hKq0, hKs0, hC0, hC40,
    hCgle, hεpin, hδpin, hMflb A hA162 hAwinA, hβ, hA162, hA₀A, ?_⟩
  -- ⟦Δ3⟧ the caller's floor and ceiling, forwarded into the kswin form
  intro U1floor a g hU hUceil ha ha8103 hg
  obtain ⟨R, hReps, hHlo, hRg, hstride, hRx, hRtow, hdes, hwin, hfire2⟩ :=
    hfire hx0win hopq (by rw [hbase hopq]; exact hT₀) hKswin U1floor
      (by rw [hbase hopq]; exact hU) hUceil a g ha ha8103 hg
  -- ⟦THE BASE-SCALE CAP⟧ at `K = KlevF A`, as in the parent
  have heps500 : (1 : ℚ) / (500 * (h : ℚ)) ≤ R.eps := by rw [hReps]; exact hεpin
  have hxceil : Real.log ((R.x : ℕ) : ℝ) ≤ 31 / (R.eps : ℝ) * ((R.Hhi : ℕ) : ℝ) := by
    rw [hReps]; exact hRx
  -- ⟦THE RATED SUPPLY, WITH THE CUSHION PAID BY THE EIGHTH ARM⟧
  have hM1 : 1 ≤ flatDoorM A := flatDoorM_one_le hA26
  have heps500R : (1 : ℝ) / (500 * (h : ℝ)) ≤ (R.eps : ℝ) := by
    rw [hReps]
    simpa using (Rat.cast_le (K := ℝ)).mpr hεpin
  have h518 : (518 : ℝ) ≤ Real.log (Real.log (R.Hlo : ℝ)) := by nlinarith [hdes, hA162]
  have hfl : loglogFloor50 ≤ R.Hlo := by
    rw [hHlo]
    refine le_trans ?_ hU
    have hw := flatWitFloor_ll ε β A Hopq
    rwa [hbase hopq] at hw
  have hllreg := regime_Hfloor_of_loglogFloor50 hfl
  have hlogpos : (1 : ℝ) < Real.log ((R.Hlo : ℕ) : ℝ) :=
    one_lt_log_of_loglog_ge hllreg.1 (by norm_num : (0 : ℝ) < 50) hllreg.2
  have hlo : Real.exp (3.2 * A) ≤ Real.log ((R.Hlo : ℕ) : ℝ) := by
    have h1 := Real.exp_le_exp.mpr hdes
    rwa [Real.exp_log (by linarith)] at h1
  have hthrgate : cofkRThr Cq Cb Xsk Y0 ≤ Real.log ((R.Hlo : ℕ) : ℝ) := by
    linarith [hthrA, hlo, hexp1]
  have hKvtcush : 32 * Kvt
      + 32 * (2 * Real.log ((flatDoorM A : ℕ) : ℝ) + Real.log 4 + 50)
      ≤ Real.log (R.Hhi : ℝ) / 4 :=
    cofkR_cushion_of_armVt R hKvt0 harmA hlo
  have hcofsupply : S16CofactorSupply_LH_gk h (KlevF A) Cq R (flatDoorM A) :=
    hcofR (KlevF A) Cq R (flatDoorM A) hM1 hCq heps500R h518 hfl hthrgate hKvtcush
  have hfireR : P R :=
    hfire2 hcofsupply
      (s16_baseScaleCap96_LH_at_klevF_b9 hh hh9 hA26 (flatDoorM_one_le hA26) heps500 hxceil hwin)
  exact ⟨R, hReps, hHlo, hRg, hstride, hRtow, hdes, hwin, hfireR⟩
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `flat_kswin_generic_h_g12b` (`Salt/MR/StridePairReceiptG12b.lean:665`): its
statement under the three standoff binders, its proof verbatim with
`s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_b9` replaced by its twin. -/
theorem flat_kswin_generic_h_g12b_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (h : ℕ) (hh : 0 < h) (hh9 : Real.log (h : ℝ) ≤ 9)
        (Awin : ℝ)
    (_hband : S16BandLaneCBoundedLH_winU h Awin) (P : ChowlaRegime → Prop)
    (hcond : FlatConditionalFormHG_g12b h Awin P) :
    FlatKswinFormHG_g12b h Awin P := by
  obtain ⟨ε, Cg, Kc, δ₀, β, x₀, Hopq, Mfl, hε, hCg, hKc, hδ₀, hMfl1,
    hCgle, hεpin, hδpin, hKcb, hMflb, hβ, hcondU⟩ := hcond
  obtain ⟨_Ct0, -, -, hcond0⟩ := hcondU 0
  -- ⟦THE CROSSING CONSTANTS, HOISTED ABOVE THE LEVER⟧ — §11.4's windowed twin
  obtain ⟨Cq, cs, T₀, Kq, Ks, C, hCq, hcs0, hcsf, hT₀3, hKq0, hKqb, hKs0, hC0, hC40,
    hsupplyU⟩ := (s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_b9_of_standoff hcS
        hSieg) hh hh9
  -- ⟦THE `ε`-CEILING⟧ read off ONE regime's own `heps1`, at ONE admissible design constant
  obtain ⟨Hcap0, -, hbody0⟩ :=
    hcond0 (max 162 (budgetAFlat (ε : ℝ) β)) (le_max_left _ _) (le_max_right _ _)
  -- the `ε`-probe's own `g ≡ 0` obeys the strict rider trivially
  have hzero : XCeilRiderStrict ε (fun _ _ : ℕ => 0) := xceilRiderStrict_zero ε
  obtain ⟨R0, hR0eps, -, -, -, -, -, -⟩ :=
    hbody0 1 (max Hcap0 (max arcFloor36 loglogFloor50)) (fun _ _ => 0) le_rfl (by norm_num)
      hzero le_rfl
  have hε2 : (ε : ℝ) ≤ 1 / 2 := by simpa [hR0eps] using (Rat.cast_le (K := ℝ)).mpr R0.heps1
  have hεR : (1 : ℝ) / (500 * (h : ℝ)) ≤ (ε : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hεpin
  refine ⟨ε, Cg, Kc, δ₀, β, x₀, Hopq, Mfl, Cq, cs, T₀, Kq, Ks, C, hε, hCg, hKc, hδ₀, hMfl1,
    hCgle, hεpin, hδpin, hMflb, hβ, hCq, hcs0, hcsf, hT₀3, hKq0, hKs0, hC0, hC40, ?_⟩
  intro K
  obtain ⟨Ct, hCt, hCtb, hcond⟩ := hcondU K
  have hsupply := hsupplyU K
  refine ⟨Ct, hCt, ?_⟩
  intro A hA26 hAwin hAge hKw
  obtain ⟨Hcap, hCapLe, hbody⟩ := hcond A hA26 hAge
  refine ⟨fun hopq => flat_witFloor_eq_designBase_h_b9 hh hh9 hA26 hβ hεR hε2 hε hεpin hAge hopq,
    ?_⟩
  intro hx0win hopq hT₀ hKsw U1floor hU hUceil a g ha ha8103 hg
  -- ⟦Δ3⟧ the caller's floor, and the three monotone lifts off `hU`
  have hWpos : (0 : ℝ) < Real.log ((flatWitFloor ε β A Hopq : ℕ) : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) (flatWitFloor_log_ge hA26)
  have hWposN : (0 : ℝ) < ((flatWitFloor ε β A Hopq : ℕ) : ℝ) := by
    rcases (Nat.cast_nonneg (flatWitFloor ε β A Hopq) : (0 : ℝ) ≤ _).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at hWpos
      simp at hWpos
  have hUR : ((flatWitFloor ε β A Hopq : ℕ) : ℝ) ≤ ((U1floor : ℕ) : ℝ) := by exact_mod_cast hU
  have hUlog : Real.log ((flatWitFloor ε β A Hopq : ℕ) : ℝ)
      ≤ Real.log ((U1floor : ℕ) : ℝ) := Real.log_le_log hWposN hUR
  have hUll : Real.log (Real.log ((flatWitFloor ε β A Hopq : ℕ) : ℝ))
      ≤ Real.log (Real.log ((U1floor : ℕ) : ℝ)) := Real.log_le_log hWpos hUlog
  obtain ⟨R, hReps, hHlo, hRg, hstride, hRx, hRtow, hfire⟩ :=
    hbody a U1floor g ha ha8103 hg (le_trans (flatCap_le_flatWitFloor hCapLe) hU)
  have hdes : 3.2 * A ≤ Real.log (Real.log (R.Hlo : ℝ)) := by
    rw [hHlo]
    exact le_trans (flatWitFloor_design ε β A Hopq) hUll
  have hbaseceil : Real.log (Real.log ((R.Hlo : ℕ) : ℝ)) ≤ 3.2 * A + Real.log 2 := by
    rw [hHlo]; exact hUceil
  have hwin : Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * A / 2) :=
    flat_L_width_priced hA26 hbaseceil hdes hRtow
  refine ⟨R, hReps, hHlo, hRg, hstride, hRx, hRtow, hdes, hwin, ?_⟩
  intro hcof hcapsc
  -- ⟦THE REGISTER, SUPPLIED⟧ at the flat design modulus
  have hM1 : 1 ≤ flatDoorM A := flatDoorM_one_le (flat162_ge_26 hA26)
  have hhQ : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh
  have heps : (1 : ℚ) / (2 ^ 9 * (h : ℚ)) ≤ R.eps := by
    rw [hReps]
    have hle : (1 : ℚ) / (2 ^ 9 * (h : ℚ)) ≤ 1 / (500 * (h : ℚ)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [hhQ]
    linarith [hεpin]
  have hlo : Real.exp (3.2 * A) ≤ Real.log ((R.Hlo : ℕ) : ℝ) := by
    rw [hHlo]; exact le_trans (flatWitFloor_log_ge hA26) hUlog
  -- ⟦THE BRIDGE⟧ the `A`-scoped window becomes §11.4's regime-scoped one at the flat floor
  have hKswR : Real.log (1 / Ks) ≤ 3 * Real.log ((R.Hlo : ℕ) : ℝ) / 16 := by linarith
  have hsel := s15_sel''_L_gk_witness_flat_bumped_win_h_g12b hA26 K hKw hh hh9 hδ₀ hδpin
    hKc hKcb hCt hCtb hCgle (hMflb A hA26 hAwin) hx0win heps hlo hwin
  -- ⟦THE CROSSING, SUPPLIED⟧ the block floor off the register's own `blk` line
  have hfl : loglogFloor50 ≤ R.Hlo := by
    rw [hHlo]; exact le_trans (flatWitFloor_ll _ _ _ _) hU
  have hblk : ∀ H L q j Aw s : ℕ, SocketBaseLH h R (flatDoorM A) H L q j Aw s →
      s13BlockFloor_L_gk K (flatDoorM A) ≤ Aw + s := by
    intro H L q j Aw s hb
    exact s15_block_at_socketH_L_gk_b9 K hh hh9 hb
      (regime_Hfloor_of_loglogFloor50 (le_trans hfl hb.1)) hsel.blk
  exact hfire (flatDoorM A) hKw hsel
    (hsupply hKqb R (flatDoorM A) hM1 hfl hKswR
      (by
        rw [hHlo]
        refine le_trans hT₀ (Real.exp_le_exp.mpr ?_)
        have hs : Real.sqrt ((flatWitFloor ε β A Hopq : ℕ) : ℝ)
            ≤ Real.sqrt ((U1floor : ℕ) : ℝ) := Real.sqrt_le_sqrt hUR
        linarith)
      hblk hcof hcapsc)
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `flat_chain_generic_h_g12b` (`Salt/MR/StridePairReceiptG12b.lean:931`): its
statement under the three standoff binders, its proof verbatim with `flat_v7_generic_h_g12b` ·
`flat_kswin_generic_h_g12b` replaced by their twins. -/
theorem flat_chain_generic_h_g12b_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (h : ℕ) (hh : 0 < h) (hh9 : Real.log (h : ℝ) ≤ 9)
        (Xi : XiFamily)
    (harcXi : ∀ eps : ℚ, 0 < eps → ∃ H₀ : ℕ, ∀ H : ℕ, ∀ [NeZero H], H₀ ≤ H →
      ∀ ξ ∈ Xi eps H, NearRatTight ((h : ℝ) * arcDen 12 H) H (-(ξ.val : ℝ) / (H : ℝ)))
    (P : ChowlaRegime → Prop) (hhead : FlatHeadFormHG_g12b h Xi P) (A₀ : ℝ) :
    V7RatedFormHG_g12b h P A₀ := by
  exact (flat_v7_generic_h_g12b_of_standoff hcS hSieg) h hh hh9 P
    (fun Awin hband => (flat_kswin_generic_h_g12b_of_standoff hcS hSieg) h hh hh9 Awin hband P
      (flat_conditional_generic_h_g12b h hh hh9 Awin hband P
        (flat_capstone_generic_h_g12b h hh hh9 Awin hband P
          (flat_roadExit_generic_h_g12b h hh hh9 Xi harcXi P hhead)))) A₀
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `mrtUniformityXiL2Set_holds_flat_floor_g12b`
(`Salt/MR/StridePairReceiptG12b.lean:947`): its statement under the three standoff binders, its
proof verbatim with `flat_chain_generic_h_g12b` replaced by its twin. -/
theorem mrtUniformityXiL2Set_holds_flat_floor_g12b_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (h : ℕ) (hh : 0 < h)
    (hh9 : Real.log (h : ℝ) ≤ 9)
    (Xi : XiFamily)
    (harcXi : ∀ eps : ℚ, 0 < eps → ∃ H₀ : ℕ, ∀ H : ℕ, ∀ [NeZero H], H₀ ≤ H →
      ∀ ξ ∈ Xi eps H, NearRatTight ((h : ℝ) * arcDen 12 H) H (-(ξ.val : ℝ) / (H : ℝ)))
    (hcount : ∃ C : ℝ, 0 < C ∧ C ≤ 2 ^ 539 ∧ ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ (H : ℕ) [NeZero H], H₀ ≤ H →
      ((Xi (1 / (500 * (h : ℚ))) H).card : ℝ) ≤ C)
    (A₀ : ℝ) :
    ∃ (ε : ℚ) (A : ℝ), 0 < ε ∧ 1 / (500 * (h : ℚ)) ≤ ε ∧ ε = 1 / (500 * (h : ℚ)) ∧
      162 ≤ A ∧ A₀ ≤ A ∧
      ∀ (U1floor a : ℕ) (g : ℕ → ℕ → ℕ), flatDesignBase A ≤ U1floor →
        Real.log (Real.log ((U1floor : ℕ) : ℝ)) ≤ 3.2 * A + Real.log 2 →
        1 ≤ a → a ≤ 8103 → XCeilRiderStrict ε g →
      ∃ R : ChowlaRegime,
        R.eps = ε ∧ R.Hlo = U1floor ∧ a * g R.Hhi R.ω ≤ R.x ∧ StrideScale a R ∧
        3.2 * A ≤ Real.log (Real.log (R.Hlo : ℝ)) ∧
        Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * A / 2) ∧
        (∃ K : ℝ, 0 < K ∧ K ≤ 2 ^ 539 ∧ ∀ (H : ℕ) [NeZero H], R.Hlo ≤ H → H ≤ R.Hhi →
          ((Xi R.eps H).card : ℝ) ≤ K) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / (837782 * 2 ^ 12 * (h : ℝ) ^ 2) ∧ MRTUniformityXiL2Set Xi R ρ := by
  obtain ⟨ε, Cg, Kc, δ₀, Ct, A, β, Mfl, Cq, cs, T₀, Kq, Ks, C, hε, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hεpin, -, -, -, hA162, hA₀A, hbody⟩ :=
    (flat_chain_generic_h_g12b_of_standoff hcS hSieg) h hh hh9 Xi harcXi
        (MRTDoorReceiptSetG_g12b h Xi)
      (flat_door_head_xceil_h_g12b h hh hh9 Xi hcount) A₀
  -- ⟦THE ε-PIN EQUALITY⟧ read off `P R` at the TRIVIAL instantiation
  have hεeq : ε = 1 / (500 * (h : ℚ)) := by
    obtain ⟨R0, hR0eps, -, -, -, -, -, -, hP0⟩ :=
      hbody (flatDesignBase A) 1 (fun _ _ => 0) le_rfl (flatDesignBase_loglog_le hA162)
        le_rfl (by norm_num) (xceilRiderStrict_zero ε)
    rw [← hR0eps]
    exact hP0.1
  refine ⟨ε, A, hε, hεpin, hεeq, hA162, hA₀A, ?_⟩
  intro U1floor a g hU hUceil ha ha8103 hg
  obtain ⟨R, hReps, hHlo, hRg, hstride, -, hdes, hwin, hP⟩ :=
    hbody U1floor a g hU hUceil ha ha8103 hg
  obtain ⟨-, hcountR, ρ, hρpos, hρle, hdoor⟩ := hP
  exact ⟨R, hReps, hHlo, hRg, hstride, hdes, hwin, hcountR, ρ, hρpos, hρle, hdoor⟩
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `mrtUniformityXiL2AffSet_holds_flat_floor_g12b`
(`Salt/MR/StridePairReceiptG12b.lean:991`): its statement under the three standoff binders, its
proof verbatim with `mrtUniformityXiL2Set_holds_flat_floor_g12b` replaced by its twin. -/
theorem mrtUniformityXiL2AffSet_holds_flat_floor_g12b_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (a b h : ℕ) (ha : 0 < a) (hh : 0 < h)
    (hah9 : Real.log ((a * h : ℕ) : ℝ) ≤ 9) (A₀ : ℝ) :
    ∃ (ε : ℚ) (A : ℝ), 0 < ε ∧ 1 / (500 * ((a * h : ℕ) : ℚ)) ≤ ε ∧
      ε = 1 / (500 * ((a * h : ℕ) : ℚ)) ∧ 162 ≤ A ∧ A₀ ≤ A ∧
      ∀ (U1floor a' : ℕ) (g : ℕ → ℕ → ℕ), flatDesignBase A ≤ U1floor →
        Real.log (Real.log ((U1floor : ℕ) : ℝ)) ≤ 3.2 * A + Real.log 2 →
        1 ≤ a' → a' ≤ 8103 → XCeilRiderStrict ε g →
      ∃ R : ChowlaRegime,
        R.eps = ε ∧ R.Hlo = U1floor ∧ a' * g R.Hhi R.ω ≤ R.x ∧ StrideScale a' R ∧
        3.2 * A ≤ Real.log (Real.log (R.Hlo : ℝ)) ∧
        Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * A / 2) ∧
        (∃ K : ℝ, 0 < K ∧ K ≤ 2 ^ 539 ∧ ∀ (H : ℕ) [NeZero H], R.Hlo ≤ H → H ≤ R.Hhi →
          ((bigXiAffD a b h R.eps H).card : ℝ) ≤ K) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / (837782 * 2 ^ 12 * ((a * h : ℕ) : ℝ) ^ 2) ∧
          MRTUniformityXiL2Set (fun eps H _ => bigXiAffD a b h eps H) R ρ := by
  have hkpos : 0 < a * h := Nat.mul_pos ha hh
  refine (mrtUniformityXiL2Set_holds_flat_floor_g12b_of_standoff hcS hSieg) (a * h) hkpos hah9
    (fun eps H _ => bigXiAffD a b h eps H)
    (fun eps heps => nearRatTight_of_bigXiAffD bigXiArcTight_twelve heps ha hh) ?_ A₀
  obtain ⟨Cc, hCc, hCcb, H₀, hH₀2, hcard⟩ :=
    bigXiAff_bounded_ceiling_of_pin_b9 a b h ha hh hah9 _ rfl
  refine ⟨Cc, hCc, hCcb, H₀, hH₀2, ?_⟩
  intro H _ hH
  refine le_trans ?_ (hcard H hH)
  exact_mod_cast bigXiAffD_card_le a b h _ H
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `mrtUniformityXiL2AffW_holds_flat_stride_g12b`
(`Salt/MR/StridePairReceiptG12b.lean:1026`): its statement under the three standoff binders, its
proof verbatim with `mrtUniformityXiL2AffSet_holds_flat_floor_g12b` replaced by its twin. -/
theorem mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (a b h : ℕ) (ha : 0 < a) (hh : 0 < h)
    (hba : b < a) (hah9 : Real.log ((a * h : ℕ) : ℝ) ≤ 9) (A₀ : ℝ) :
    ∃ (ε : ℚ) (A : ℝ), 0 < ε ∧ 1 / (500 * ((a * h : ℕ) : ℚ)) ≤ ε ∧
      ε = 1 / (500 * ((a * h : ℕ) : ℚ)) ∧ 162 ≤ A ∧ A₀ ≤ A ∧
      ∃ Ra : ChowlaRegimeAff, Ra.a = a ∧ Ra.b = b ∧ Ra.eps = ε ∧
        flatDesignBase A ≤ Ra.Hlo ∧ 3.2 * A ≤ Real.log (Real.log (Ra.Hlo : ℝ)) ∧
        ∃ (ρ Zr E : ℝ), 0 < ρ ∧ ρ ≤ 1 / (837782 * 2 ^ 12 * ((a * h : ℕ) : ℝ) ^ 2) ∧
          1 ≤ Zr ∧ Zr ≤ 1.02 ∧ 0 ≤ E ∧
          E ≤ 2 ^ 539 * (a : ℝ) / (((a : ℝ) * ((Ra.x / Ra.ω : ℕ) : ℝ) + 1)
              * (Real.log (Ra.ω : ℝ) - 1)) ∧
          MRTUniformityXiL2AffW h Ra ((a : ℝ) * Zr * ρ + E) := by
  have hapos : 0 < a := ha
  have hkpos : 0 < a * h := Nat.mul_pos ha hh
  have hah8103 : a * h ≤ 8103 :=
    Salt.Entropy.Chowla.h_le_8103_of_log_le_nine hkpos hah9
  have haah : a ≤ a * h := Nat.le_mul_of_pos_right a hh
  have ha8103 : a ≤ 8103 := le_trans haah hah8103
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hapos
  have hloga9 : Real.log ((a : ℕ) : ℝ) ≤ 9 := by
    refine le_trans (Real.log_le_log haR (by exact_mod_cast haah)) hah9
  -- ⟦THE RECEIPT AT THE AFFINE SET⟧ at the caller's floor `a · flatDesignBase A`
  obtain ⟨ε, A, hε, hεpin, hεeq, hA162, hA₀A, hbody⟩ :=
    (mrtUniformityXiL2AffSet_holds_flat_floor_g12b_of_standoff hcS hSieg) a b h ha hh hah9 A₀
  have hU : flatDesignBase A ≤ a * flatDesignBase A := Nat.le_mul_of_pos_left _ hapos
  have hUceil := loglog_mul_flatDesignBase_le_b9 hA162 ha hloga9
  obtain ⟨Rd, hReps, hHlo, -, hstride, -, -, hcountD, ρ, hρpos, hρle, hdoor⟩ :=
    hbody (a * flatDesignBase A) a (fun _ _ => 0) hU hUceil ha ha8103
      (xceilRiderStrict_zero ε)
  obtain ⟨Kc, hKc0, hKcb, hKcount⟩ := hcountD
  -- ⟦THE ε PINS⟧ the receipt's own EQUALITY, read both ways
  obtain ⟨heps500, heps4051500, hdiv, hquot, hBle⟩ :=
    stride_shrink_facts (L := 4051500) Rd hReps hεeq hkpos hah8103 (by norm_num) hHlo hapos
  -- ⟦THE SHRINK'S THREE FLOORS⟧ off `flatDesignBase_clears_stride_floors_b9`
  obtain ⟨hf1, hf2⟩ := flatDesignBase_clears_stride_floors_b9 hA162 heps4051500
  have hlo4 : 4 * ⌈(1 / Rd.eps : ℚ)⌉₊ ^ 4 ≤ Rd.a * Rd.Hlo / a := le_trans hf1 hBle
  have hloM : 4000000 ≤ Rd.a * Rd.Hlo / a := le_trans hf2 hBle
  have hb : b ≤ (regimeShrinkX_stride_b9 Rd a ha ha8103 heps500 hstride hdiv hlo4 hloM).Hlo := by
    rw [regimeShrinkX_stride_Hlo_b9]
    omega
  -- ⟦THE WIDTH NUMERAL⟧ `log ω ≥ 32001` off `hωbig` at `ε ≤ 1/500`
  have hepsR0 : (0 : ℝ) < (Rd.eps : ℝ) := by exact_mod_cast Rd.heps
  have heps500R : (Rd.eps : ℝ) ≤ 1 / 500 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr heps500
    rw [show (((1 : ℚ) / 500 : ℚ) : ℝ) = 1 / 500 by norm_num] at hq
    exact hq
  have hcop : (2 : ℝ) ≤ (Rd.eps : ℝ) ^ 2 * ((Rd.Hlo : ℕ) : ℝ) := by
    have hQ : ((Rd.a : ℕ) : ℚ) ≤ Rd.eps ^ 2 * ((Rd.Hlo : ℕ) : ℚ) / 2 := Rd.hcoprime
    have ha1 : (1 : ℚ) ≤ ((Rd.a : ℕ) : ℚ) := by exact_mod_cast Rd.ha
    have hQ2 : (2 : ℚ) ≤ Rd.eps ^ 2 * ((Rd.Hlo : ℕ) : ℚ) := by linarith
    exact_mod_cast hQ2
  have hHmono : (Rd.eps : ℝ) ^ 2 * ((Rd.Hlo : ℕ) : ℝ)
      ≤ (Rd.eps : ℝ) ^ 2 * ((Rd.Hhi : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Rd.hHlohi) (sq_nonneg _)
  have hlognn : (0 : ℝ) ≤ Real.log ((Rd.eps : ℝ) ^ 2 * ((Rd.Hhi : ℕ) : ℝ)) :=
    Real.log_nonneg (by linarith)
  obtain ⟨hlogω, hω8⟩ := regime_log_omega_ge_of_eps_le hepsR0 heps500R hlognn
  have hω2N : 2 ≤ Rd.ω := Rd.hω
  -- ⟦THE TRANSPORT⟧ F3-P16 at the shrunk regime
  have htrans := mrtUniformityXiL2AffW_of_set_b9 h Rd a b ha ha8103 heps500 hstride hdiv hlo4
    hloM hb hω8 Kc ρ hKcount hdoor
  -- ⟦THE TWO MEASUREMENTS⟧ F3-P17 on the ratio, F3-P18 on the endpoint
  have hx2 : 2 ≤ Rd.x / a := hstride.2.1
  have hωx2 : Rd.ω ≤ Rd.x / a := hstride.2.2.1
  have hratio := strideZRatio_le Rd.x (Rd.x / a) Rd.ω Rd.hx hx2 hω2N Rd.hωx hωx2
    (by linarith)
  have hZlo := (harmonic_window_bounds hx2 hω2N hωx2).1
  have hDpos : (0 : ℝ) < (a : ℝ) * ((Rd.x / a / Rd.ω : ℕ) : ℝ) + 1 := by positivity
  have hLpos : (0 : ℝ) < Real.log ((Rd.ω : ℕ) : ℝ) - 1 := by linarith
  have hEnd0 := strideEndpoint_le Kc (a : ℝ)
    (∑ n ∈ Finset.Ioc (Rd.x / a / Rd.ω) (Rd.x / a), (n : ℝ)⁻¹) (Rd.x / a / Rd.ω) Rd.ω
    hKc0.le (Nat.cast_nonneg a) (by linarith) hZlo
  have hnum : Kc * (a : ℝ) ≤ 2 ^ 539 * (a : ℝ) :=
    mul_le_mul_of_nonneg_right hKcb (Nat.cast_nonneg a)
  have hEnd1 : Kc * (a : ℝ)
        / (((a : ℝ) * ((Rd.x / a / Rd.ω : ℕ) : ℝ) + 1) * (Real.log ((Rd.ω : ℕ) : ℝ) - 1))
      ≤ 2 ^ 539 * (a : ℝ)
        / (((a : ℝ) * ((Rd.x / a / Rd.ω : ℕ) : ℝ) + 1) * (Real.log ((Rd.ω : ℕ) : ℝ) - 1)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (mul_pos hDpos hLpos).le)
  -- ⟦THE PACKAGE⟧ the grade at the slack binder, the endpoint NAMED
  refine ⟨ε, A, hε, hεpin, hεeq, hA162, hA₀A,
    ChowlaRegimeAff.ofRegime
      (regimeShrinkX_stride_b9 Rd a ha ha8103 heps500 hstride hdiv hlo4 hloM) b hb,
    rfl, rfl, hReps, ?_, ?_, ρ, 1.02,
    2 ^ 539 * (a : ℝ)
      / (((a : ℝ) * ((Rd.x / a / Rd.ω : ℕ) : ℝ) + 1) * (Real.log ((Rd.ω : ℕ) : ℝ) - 1)),
    hρpos, hρle, by norm_num, by norm_num, by positivity, le_rfl, ?_⟩
  · exact hBle
  · -- ⟦THE DESIGN LAW AT THE SHRUNK BASE⟧ off `flatDesignBase`'s own ceiling
    have hDge : Real.exp (Real.exp (3.2 * A)) ≤ ((flatDesignBase A : ℕ) : ℝ) := by
      rw [flatDesignBase]; exact Nat.le_ceil _
    have hRaR : ((flatDesignBase A : ℕ) : ℝ) ≤ ((Rd.a * Rd.Hlo / a : ℕ) : ℝ) := by
      exact_mod_cast hBle
    have h1 : Real.exp (Real.exp (3.2 * A)) ≤ ((Rd.a * Rd.Hlo / a : ℕ) : ℝ) :=
      le_trans hDge hRaR
    have h2 : Real.exp (3.2 * A) ≤ Real.log ((Rd.a * Rd.Hlo / a : ℕ) : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h
    have h3 : 3.2 * A ≤ Real.log (Real.log ((Rd.a * Rd.Hlo / a : ℕ) : ℝ)) := by
      have h := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h
    exact h3
  · -- ⟦THE GRADE⟧ the transport's literal grade, monotone up to the binder's
    refine mrtUniformityXiL2AffW_mono h _ htrans ?_
    have hρ0 : (0 : ℝ) ≤ ρ := hρpos.le
    have hratmul : (a : ℝ)
        * ((∑ n ∈ Finset.Ioc (Rd.x / Rd.ω) Rd.x, (n : ℝ)⁻¹)
            / (∑ n ∈ Finset.Ioc (Rd.x / a / Rd.ω) (Rd.x / a), (n : ℝ)⁻¹)) * ρ
        ≤ (a : ℝ) * 1.02 * ρ := by
      have hmul := mul_le_mul_of_nonneg_left hratio haR.le
      nlinarith [hmul, hρ0, haR]
    linarith [hratmul, hEnd0, hEnd1]
end
end Salt.MR

namespace Salt.MR
section
open MeasureTheory
open scoped BigOperators
open Salt.Entropy.Chowla
/-- **⟦STANDOFF TWIN⟧** `log_chowla_aff_of_door_crowned_unslotted_g12b`
(`Salt/MR/StrideGradeReceipt12b.lean:40`): its statement under the three standoff binders, its proof
verbatim with `log_chowla_aff_of_door_unslotted_g12b` ·
`mrtUniformityXiL2AffW_holds_flat_stride_g12b` replaced by their twins. -/
theorem log_chowla_aff_of_door_crowned_unslotted_g12b_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (a b h : ℕ) (ha : 0 < a) (hh : 0 < h)
    (hba : b < a) (hgcd : Nat.gcd (b + h) a ∣ h)
    (hah9 : Real.log ((a * h : ℕ) : ℝ) ≤ 9) (A₀ : ℝ) :
    GradedAffHeadAt_g12b a b h A₀ := by
  unfold GradedAffHeadAt_g12b
  exact (log_chowla_aff_of_door_unslotted_g12b_of_standoff hcS hSieg) a b h ha hh hba hgcd hah9
    (fun A₀' => (mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_standoff hcS hSieg) a b h ha hh hba
        hah9 A₀') A₀
end
end Salt.MR

namespace Salt.MR
section
open MeasureTheory
open scoped BigOperators
open Salt.Entropy.Chowla
/-- **⟦STANDOFF TWIN⟧** `zRough_oddOmega_logMass_class` (`Salt/MR/StrideGradeReceipt12b.lean:130`):
its statement under the three standoff binders, its proof verbatim with
`log_chowla_aff_of_door_crowned_unslotted_g12b` replaced by its twin. -/
theorem zRough_oddOmega_logMass_class_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) {z r : ℕ} (hz : primorial z ≤ 2310) (hr : r < primorial z)
    (hcop : Nat.Coprime (r * (r + 2)) (primorial z)) :
    ∀ M : ℕ, ∃ x ω : ℕ, M < x / ω ∧ 64000 * (primorial z : ℝ) + 1 ≤ Real.log (ω : ℝ) ∧
      (1 - 1 / (1000 * (primorial z : ℝ))) / 2 * Real.log (ω : ℝ) - 1 / 2 ≤
        ∑ k ∈ (Finset.Ioc (x / ω) x).filter
            (fun k => (∀ p ∈ ((primorial z * k + r) * (primorial z * k + r + 2)).primeFactors,
                z < p)
              ∧ Odd (ArithmeticFunction.cardFactors
                ((primorial z * k + r) * (primorial z * k + r + 2)))), (1 : ℝ) / (k : ℝ) := by
  intro M
  have hpz : 0 < primorial z := primorial_pos z
  have hah9 := hah9_of_primorial_le_2310 hz
  obtain ⟨A₀, hA₀⟩ := flatDesignBase_unbounded (M : ℝ)
  have hhead := (log_chowla_aff_of_door_crowned_unslotted_g12b_of_standoff hcS hSieg) (primorial z)
      r 2 hpz two_pos hr
    (gcd_dvd_two_of_coprime hcop) hah9 A₀
  obtain ⟨ε, A, -, hεeq, -, hA₀A, Ra, -, -, hRaeps, hHlo, -, hnf⟩ :=
    log_chowla_aff_composed_of_headG_g12b (primorial z) r 2 hpz two_pos hah9 hz A₀ hhead
  have heps : ((Ra.eps : ℚ) : ℝ) = 1 / (1000 * (primorial z : ℝ)) := by
    rw [hRaeps, hεeq]; push_cast; ring
  have hPR : (0 : ℝ) < (primorial z : ℝ) := by exact_mod_cast hpz
  refine ⟨Ra.x, Ra.ω, ?_, ?_, ?_⟩
  · have hbaseR : (M : ℝ) < ((flatDesignBase A : ℕ) : ℝ) := hA₀ A hA₀A
    have hbase : M < flatDesignBase A := by exact_mod_cast hbaseR
    exact lt_of_lt_of_le hbase (le_trans hHlo (le_trans Ra.hHlohi Ra.hheadroom))
  · -- ⟦the floor, from `hωbig` exactly as `regime_logOmega_ge` runs it, keeping `64/ε`⟧
    have hεpos : (0 : ℝ) < ((Ra.eps : ℚ) : ℝ) := by exact_mod_cast Ra.heps
    have hHloR : (4000000 : ℝ) ≤ (Ra.Hlo : ℝ) := by exact_mod_cast Ra.hHlo_floor
    have hsqrt : (2000 : ℝ) ≤ Real.sqrt (Ra.Hlo : ℝ) := by
      have h : Real.sqrt (4000000 : ℝ) ≤ Real.sqrt (Ra.Hlo : ℝ) := Real.sqrt_le_sqrt hHloR
      rwa [show (4000000 : ℝ) = 2000 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2000)] at h
    have hw := Ra.hPNTwindow
    have h4000 : (4000 : ℝ) ≤ ((Ra.eps : ℚ) : ℝ) ^ 2 * (Ra.Hlo : ℝ) := by linarith
    have hHle : (Ra.Hlo : ℝ) ≤ (Ra.Hhi : ℝ) := by exact_mod_cast Ra.hHlohi
    have hmono : ((Ra.eps : ℚ) : ℝ) ^ 2 * (Ra.Hlo : ℝ) ≤ ((Ra.eps : ℚ) : ℝ) ^ 2 * (Ra.Hhi : ℝ) :=
      mul_le_mul_of_nonneg_left hHle (sq_nonneg _)
    have hlogpos : (0 : ℝ) ≤ Real.log (((Ra.eps : ℚ) : ℝ) ^ 2 * (Ra.Hhi : ℝ)) :=
      Real.log_nonneg (by linarith)
    have h16 : (0 : ℝ) ≤
        16 / ((Ra.eps : ℚ) : ℝ) * Real.log (((Ra.eps : ℚ) : ℝ) ^ 2 * (Ra.Hhi : ℝ)) :=
      mul_nonneg (by positivity) hlogpos
    have h64 : 64 / ((Ra.eps : ℚ) : ℝ) = 64000 * (primorial z : ℝ) := by
      rw [heps]; field_simp; ring
    have hwb := Ra.hωbig
    linarith [hwb]
  · rw [roughOdd_filter_eq_odd_filter hcop]
    have hmass := affWindow_survivorMass_ge Ra.hx Ra.hω Ra.hωx hnf
    have hdpos : 0 < Ra.x / Ra.ω := Nat.div_pos Ra.hωx (by have := Ra.hω; omega)
    have hsplit : ∑ k ∈ Finset.Ioc (Ra.x / Ra.ω) Ra.x,
        (1 - (ArithmeticFunction.liouville (primorial z * k + r) : ℝ)
          * (ArithmeticFunction.liouville (primorial z * k + r + 2) : ℝ)) / (k : ℝ)
        = 2 * ∑ k ∈ (Finset.Ioc (Ra.x / Ra.ω) Ra.x).filter
            (fun k => Odd (ArithmeticFunction.cardFactors
              ((primorial z * k + r) * (primorial z * k + r + 2)))), (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ioc] at hk
      have hkpos : 0 < k := lt_trans hdpos hk.1
      have hmpos : 0 < primorial z * k + r :=
        lt_of_lt_of_le (Nat.mul_pos hpz hkpos) (Nat.le_add_right _ _)
      rw [one_sub_liouville_shift_two hmpos]
      split_ifs <;> ring
    rw [hsplit, heps] at hmass
    linarith
end
end Salt.MR

open Salt.SW.StandoffCert

-- T: the targets must exist here, or every NOT-REACHED below is vacuous.
#assert_targets_exist

-- P+ (the instrument must see the reach it exists to see).
#assert_reaches Salt.MR.zRough_oddOmega_logMass_class Salt.SW.siegel_theorem

-- THE CERTIFICATES.
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_K_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_K_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_K_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_g12b_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_g12b_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_g12b_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_unslotted_g12b_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_unslotted_g12b_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_unslotted_g12b_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.flat_v7_generic_h_g12b_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.flat_v7_generic_h_g12b_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.flat_v7_generic_h_g12b_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.flat_kswin_generic_h_g12b_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.flat_kswin_generic_h_g12b_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.flat_kswin_generic_h_g12b_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.flat_chain_generic_h_g12b_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.flat_chain_generic_h_g12b_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.flat_chain_generic_h_g12b_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.mrtUniformityXiL2Set_holds_flat_floor_g12b_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.mrtUniformityXiL2Set_holds_flat_floor_g12b_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.mrtUniformityXiL2Set_holds_flat_floor_g12b_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.mrtUniformityXiL2AffSet_holds_flat_floor_g12b_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.mrtUniformityXiL2AffSet_holds_flat_floor_g12b_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.mrtUniformityXiL2AffSet_holds_flat_floor_g12b_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.log_chowla_aff_of_door_crowned_unslotted_g12b_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.log_chowla_aff_of_door_crowned_unslotted_g12b_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.log_chowla_aff_of_door_crowned_unslotted_g12b_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.zRough_oddOmega_logMass_class_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.zRough_oddOmega_logMass_class_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.zRough_oddOmega_logMass_class_of_standoff Salt.SW.L1_lower_siegel

-- TOKEN CHECK: each conclusion is the landed statement.
#assert_conclusion_is Salt.Entropy.Chowla.log_chowla_aff_of_door_K_of_standoff 3
  Salt.Entropy.Chowla.log_chowla_aff_of_door_K
#assert_conclusion_is Salt.Entropy.Chowla.log_chowla_aff_of_door_g12b_of_standoff 3
  Salt.Entropy.Chowla.log_chowla_aff_of_door_g12b
#assert_conclusion_is Salt.Entropy.Chowla.log_chowla_aff_of_door_unslotted_g12b_of_standoff 3
  Salt.Entropy.Chowla.log_chowla_aff_of_door_unslotted_g12b
#assert_conclusion_is Salt.MR.flat_v7_generic_h_g12b_of_standoff 3 Salt.MR.flat_v7_generic_h_g12b
#assert_conclusion_is Salt.MR.flat_kswin_generic_h_g12b_of_standoff 3
  Salt.MR.flat_kswin_generic_h_g12b
#assert_conclusion_is Salt.MR.flat_chain_generic_h_g12b_of_standoff 3
  Salt.MR.flat_chain_generic_h_g12b
#assert_conclusion_is Salt.MR.mrtUniformityXiL2Set_holds_flat_floor_g12b_of_standoff 3
  Salt.MR.mrtUniformityXiL2Set_holds_flat_floor_g12b
#assert_conclusion_is Salt.MR.mrtUniformityXiL2AffSet_holds_flat_floor_g12b_of_standoff 3
  Salt.MR.mrtUniformityXiL2AffSet_holds_flat_floor_g12b
#assert_conclusion_is Salt.MR.mrtUniformityXiL2AffW_holds_flat_stride_g12b_of_standoff 3
  Salt.MR.mrtUniformityXiL2AffW_holds_flat_stride_g12b
#assert_conclusion_is Salt.MR.log_chowla_aff_of_door_crowned_unslotted_g12b_of_standoff 3
  Salt.MR.log_chowla_aff_of_door_crowned_unslotted_g12b
#assert_conclusion_is Salt.MR.zRough_oddOmega_logMass_class_of_standoff 3
  Salt.MR.zRough_oddOmega_logMass_class
