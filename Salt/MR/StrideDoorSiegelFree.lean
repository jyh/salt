/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Entropy.Chowla.StrideReduce
import Salt.MR.FlatDoorStandoff
import Salt.MR.StrideDoorAllGrades
import Salt.MR.StrideSupplyAllStrides
import Salt.MR.V7RatedHSiegelFree
import Salt.SW.StandoffCert

/-!
# The stride door and the stride supply at every grade under a Siegel standoff (O13)

`strideDoorAllGradesW_holds` (`Salt/MR/StrideDoorAllGrades.lean`), `strideSupplyAllStridesW_holds`
and `twinLogWeight_support_infinite_all_P` (`Salt/MR/StrideSupplyAllStrides.lean`) have rows in
RESULTS and reach `Salt.SW.siegel_theorem`, through more declarations that had no standoff twin.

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

namespace Salt.MR
noncomputable section
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open private norm_windowExpSum_trivial from Salt.Entropy.Chowla.MRTDoor
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `flat_v7_generic_h_Z` (`Salt/MR/StrideDoorAllGrades.lean:2397`): its
statement under the three standoff binders, its proof verbatim with `s16_bandLaneWinLH_holdsU`
replaced by its twin. -/
theorem flat_v7_generic_h_Z_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (h : ℕ) (hh : 0 < h) (ε : ℚ) (c : ℕ) (L : ℝ)
    (P : ChowlaRegime → Prop)
    (hk : ∀ Awin : ℝ, S16BandLaneCBoundedLH_winU h Awin → FlatKswinFormHG_Z h ε c L Awin P)
    (A₀ : ℝ) :
    V7RatedFormHG_Z h ε c L P A₀ := by
  obtain ⟨Awin, -, hband⟩ := (s16_bandLaneWinLH_holdsU_of_standoff hcS hSieg) h hh
  -- ⟦THE cs-FREE, Ks-WINDOWED FLAT TERMINAL⟧ V7Ks §5
  obtain ⟨Cg, Kc, δ₀, β, x₀, Hopq, Mfl, Cq, cs, T₀, Kq, Ks, C, hε, hCg, hKc, hδ₀, hMfl1,
    hCgle, hc1, hL0, hhL, hεpin, hcε, hδpin, hMflb, hβ, hCq, hcs0, hcsf, hT₀3, hKq0, hKs0, hC0,
    hC40, hmainU⟩ := hk Awin hband
  -- ⟦THE CHARGE⟧ `Lc := log c + L` carries the twist
  have hc0 : 0 ≤ Real.log (c : ℝ) := Real.log_natCast_nonneg c
  have hLc0 : 0 ≤ Real.log (c : ℝ) + L := by linarith
  have hhLc : Real.log (h : ℝ) ≤ Real.log (c : ℝ) + L := by linarith
  -- ⟦THE RATED CO-FACTOR SUPPLY⟧ at the TRUE `h` (rule (i)); still minted BEFORE the lever
  obtain ⟨Xsk, Y0, Kvt, Cb, hXsk0, hY0pin, hKvt0, hCb0, hcofR⟩ :=
    cofkR_cofactorSupply_L_gk_rated_L h hh hLc0 hhLc
  -- ⟦THE DESIGN CONSTANT, EIGHT ARMS⟧ as in the source
  obtain ⟨A', hA'def⟩ : ∃ a : ℝ, a = max (16 * Real.log (1 / Ks) / 3) (max T₀
      (max (max (max (max A₀ 162) Awin) (cofkRThr Cq Cb Xsk Y0))
        (max (budgetAFlat (ε : ℝ) β) (max (4 * (x₀ : ℝ)) ((Hopq : ℕ) : ℝ))))) := ⟨_, rfl⟩
  -- ⟦THE NINTH ARM⟧ `162 + 2·Lc`, OUTERMOST (rung 2's re-mint, `FlatDoorEpsRung2.lean:5210`)
  obtain ⟨A, hAdef⟩ : ∃ a : ℝ,
      a = max (162 + 2 * (Real.log (c : ℝ) + L)) (max (armVt Kvt) A') := ⟨_, rfl⟩
  have hA162b : 162 + 2 * (Real.log (c : ℝ) + L) ≤ A := by rw [hAdef]; exact le_max_left _ _
  have hAL : 10 + 2 * (Real.log (c : ℝ) + L) ≤ A := by linarith
  have harmA : armVt Kvt ≤ A := by
    rw [hAdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hlift : A' ≤ A := by
    rw [hAdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hKsA : 16 * Real.log (1 / Ks) / 3 ≤ A := by
    refine le_trans ?_ hlift; rw [hA'def]; exact le_max_left _ _
  have hT₀A : T₀ ≤ A := by
    refine le_trans ?_ hlift; rw [hA'def]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hA162 : (162 : ℝ) ≤ A := by
    refine le_trans ?_ hlift; rw [hA'def]
    exact le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right A₀ 162)
      (le_max_left (max A₀ 162) Awin)) (le_max_left _ (cofkRThr Cq Cb Xsk Y0)))
      (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hA₀A : A₀ ≤ A := by
    refine le_trans ?_ hlift; rw [hA'def]
    exact le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left A₀ 162)
      (le_max_left (max A₀ 162) Awin)) (le_max_left _ (cofkRThr Cq Cb Xsk Y0)))
      (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hAwinA : Awin ≤ A := by
    refine le_trans ?_ hlift; rw [hA'def]
    exact le_trans (le_trans (le_trans (le_trans (le_max_right (max A₀ 162) Awin)
      (le_max_left _ (cofkRThr Cq Cb Xsk Y0))) (le_max_left _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hthrA : cofkRThr Cq Cb Xsk Y0 ≤ A := by
    refine le_trans ?_ hlift; rw [hA'def]
    exact le_trans (le_trans (le_trans (le_max_right (max (max A₀ 162) Awin)
      (cofkRThr Cq Cb Xsk Y0)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hAge : budgetAFlat (ε : ℝ) β ≤ A := by
    refine le_trans ?_ hlift; rw [hA'def]
    exact le_trans (le_trans (le_trans (le_max_left (budgetAFlat (ε : ℝ) β) _)
      (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
  have hx0A : 4 * (x₀ : ℝ) ≤ A := by
    refine le_trans ?_ hlift; rw [hA'def]
    exact le_trans (le_trans (le_trans (le_trans (le_max_left (4 * (x₀ : ℝ)) ((Hopq : ℕ) : ℝ))
      (le_max_right (budgetAFlat (ε : ℝ) β) _)) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hopqA : ((Hopq : ℕ) : ℝ) ≤ A := by
    refine le_trans ?_ hlift; rw [hA'def]
    exact le_trans (le_trans (le_trans (le_trans (le_max_right (4 * (x₀ : ℝ)) ((Hopq : ℕ) : ℝ))
      (le_max_right (budgetAFlat (ε : ℝ) β) _)) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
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
  obtain ⟨hbase, hfire⟩ := hmain A hA162 hAwinA hAge hAL hKw
  -- ⟦THE `T₀` ARM⟧ V7-C's discharge, as in the parent
  have hT₀ : T₀ ≤ Real.exp (Real.sqrt ((flatDesignBase A : ℕ) : ℝ) / 2) :=
    t0_arm_le_tolerance hA162 hT₀A
  refine ⟨Cg, Kc, δ₀, Ct, A, β, Mfl, Cq, cs, T₀, Kq, Ks, C,
    hε, hCg, hKc, hδ₀, hCt, hMfl1, hCq, hcs0, hcsf, hT₀3, hKq0, hKs0, hC0, hC40,
    hCgle, hc1, hL0, hhL, hεpin, hcε, hδpin, hMflb A hA162 hAwinA, hβ, hA162, hA₀A, ?_⟩
  -- ⟦Δ3⟧ the caller's floor and ceiling, forwarded into the kswin form
  intro U1floor a g hU hUceil ha haL hg
  obtain ⟨R, hReps, hHlo, hRg, hstride, hRx, hRtow, hdes, hwin, hfire2⟩ :=
    hfire hx0win hopq (by rw [hbase hopq]; exact hT₀) hKswin U1floor
      (by rw [hbase hopq]; exact hU) hUceil a g ha haL hg
  -- ⟦THE BASE-SCALE CAP⟧ at `K = KlevF A`, as in the parent
  have heps500 : (1 : ℚ) / (500 * (h : ℚ)) ≤ R.eps := by rw [hReps]; exact hεpin
  have hxceil : Real.log ((R.x : ℕ) : ℝ) ≤ 31 / (R.eps : ℝ) * ((R.Hhi : ℕ) : ℝ) := by
    rw [hReps]; exact hRx
  -- ⟦THE RATED SUPPLY, WITH THE CUSHION PAID BY THE EIGHTH ARM⟧
  have hM1 : 1 ≤ flatDoorM A := flatDoorM_one_le hA26
  have heps500R : (1 : ℝ) / (500 * (h : ℝ)) ≤ (R.eps : ℝ) := by
    rw [hReps]
    simpa using (Rat.cast_le (K := ℝ)).mpr hεpin
  -- ⟦THE NINTH ARM, FIRST READER⟧ `3.2·(162 + 2·Lc) = 518.4 + 6.4·Lc ≥ 518 + 6·Lc`
  have h518 : (518 : ℝ) + 6 * (Real.log (c : ℝ) + L) ≤ Real.log (Real.log (R.Hlo : ℝ)) := by
    linarith [hdes, hA162b, hLc0]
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
  -- ⟦THE NINTH ARM, SECOND READER⟧ `cofkRThr ≤ A`, `2·Lc ≤ A`, `2·A ≤ 3.2·A + 1 ≤ e^(3.2A)`
  have hthrgate : cofkRThr Cq Cb Xsk Y0 + 2 * (Real.log (c : ℝ) + L)
      ≤ Real.log ((R.Hlo : ℕ) : ℝ) := by
    linarith [hthrA, hlo, hexp1, hAL, hA162]
  have hKvtcush : 32 * Kvt
      + 32 * (2 * Real.log ((flatDoorM A : ℕ) : ℝ) + Real.log 4 + 50)
      ≤ Real.log (R.Hhi : ℝ) / 4 :=
    cofkR_cushion_of_armVt R hKvt0 harmA hlo
  have hcofsupply : S16CofactorSupply_LH_gk h (KlevF A) Cq R (flatDoorM A) :=
    hcofR (KlevF A) Cq R (flatDoorM A) hM1 hCq heps500R h518 hfl hthrgate hKvtcush
  -- ⟦THE NINTH ARM, THIRD READER⟧ `Lc ≤ A ≤ 1.6·A + 1 ≤ e^(1.6·A)`
  have hexp16 : 3.2 * A / 2 + 1 ≤ Real.exp (3.2 * A / 2) := Real.add_one_le_exp _
  have hLt : Real.log (c : ℝ) + L ≤ Real.exp (3.2 * A / 2) := by linarith
  have hfireR : P R :=
    hfire2 hcofsupply
      (s16_baseScaleCap96_LH_at_klevF_L (h := h) hh hLc0 hhLc hA26 hLt (flatDoorM_one_le hA26)
        heps500 hxceil hwin)
  exact ⟨R, hReps, hHlo, hRg, hstride, hRtow, hdes, hwin, hfireR⟩
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open private norm_windowExpSum_trivial from Salt.Entropy.Chowla.MRTDoor
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `m4_hcap_at_door_perBlock_LH_gk_bounded_khoist_cs_L`
(`Salt/MR/StrideDoorAllGrades.lean:3674`): its statement under the three standoff binders, its proof
verbatim with `m4_rowChi_capstone_perBlock_bounded_cs` replaced by its twin. -/
theorem m4_hcap_at_door_perBlock_LH_gk_bounded_khoist_cs_L_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) {h : ℕ} (_hh : 0 < h)
    {Lc : ℝ} (_hL0 : 0 ≤ Lc)
    (_hhL : Real.log (h : ℝ) ≤ Lc) :
    ∃ Cq cs T₀ Kq Ks : ℝ, 0 < Cq ∧ 0 < cs ∧ Real.exp (-100) ≤ cs ∧ 3 ≤ T₀ ∧ 0 < Kq ∧
      Kq ≤ 126848 / 10 ^ 8 ∧ 0 < Ks ∧
      ∀ (K : ℕ) (R : ChowlaRegime) (M : ℕ) (cU : ℕ → ℂ) (ε : ℕ → ℝ),
        (∀ p : ℕ, ‖cU p‖ ≤ 1) →
        (∀ H L q j A s : ℕ, SocketBaseLH h R M H L q j A s →
          ∀ T : ℝ, (((A + s : ℕ)) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ T →
            2 * T ≤ (((A + s : ℕ)) : ℝ) → TannGate (((A + s : ℕ)) : ℝ) (2 * T) →
            5 ≤ Real.log (Real.log (2 * T)) →
            ∃ (Xd P Q : ℕ) (Mr : ℕ → ℕ) (Jb : ℕ) (b cf : ℕ → ℂ)
              (VJ V Lr η εd Rbd CR KS E EP2 : ℝ),
              DoorCapBasePerBlock_L_gk K Cq cs T₀ Kq Ks M (A + s) q Xd P Q Mr Jb b cf (2 * T)
                VJ V Lr η εd (ε (A + s)) Rbd CR KS E EP2) →
        ∀ H L q j A s : ℕ, SocketBaseLH h R M H L q j A s →
          ∀ χ : DirichletCharacter ℂ q, ∀ T : ℝ,
            (((A + s : ℕ)) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ T → 2 * T ≤ (((A + s : ℕ)) : ℝ) →
            TannGate (((A + s : ℕ)) : ℝ) (2 * T) → 5 ≤ Real.log (Real.log (2 * T)) →
            (∫ t in seamAnn (((A + s : ℕ)) : ℝ) (2 * T),
                ‖spoly (2 * (A + s)) (winCutH (A + s) (doorChiCoeff_L_gk K χ M)) t‖ ^ 2)
              ≤ 8 * (0 : ℝ) ^ 2
                + (∫ t in (seamAnn (((A + s : ℕ)) : ℝ) (2 * T)
                      \ seamBall (((A + s : ℕ)) : ℝ) 0)
                    ∩ seamTtotG (chiBarCoeff q χ cU) (calP (AdoorL M) (s13GK K M))
                        (calQK (AdoorL M) (s13GK K M) M) (calH (H1doorL M))
                        (mrAlpha (1 / 12)) 2,
                    ‖spoly (2 * (A + s)) (winCutH (A + s) (doorChiCoeff_L_gk K χ M)) t‖ ^ 2)
                + 2 * ((2 * T / (((A + s : ℕ)) : ℝ) + 1)
                    * (Real.log (((A + s : ℕ)) : ℝ)) ^ (-theta293 + ε (A + s))) := by
  obtain ⟨Cq, cs, T₀, Kq, Ks, hCq, hcs, hcsf, hT₀, hKq, hKqb, hKs, hcapstone⟩ :=
    (m4_rowChi_capstone_perBlock_bounded_cs_of_standoff hcS hSieg)
  refine ⟨Cq, cs, T₀, Kq, Ks, hCq, hcs, hcsf, hT₀, hKq, hKqb, hKs, ?_⟩
  intro K R M cU ε hcU hfam H L q j A s hb χ T hTlo hThi hTgate hTll
  obtain ⟨Xd, P, Q, Mr, Jb, b, cf, VJ, V, Lr, η, εd, Rbd, CR, KS, E, EP2, hd⟩ :=
    hfam H L q j A s hb T hTlo hThi hTgate hTll
  haveI : NeZero q := ⟨hb.2.2.2.1.ne'⟩
  have hlogX1 : (1 : ℝ) < Real.log (((A + s : ℕ)) : ℝ) := by
    have := hd.logX_four
    linarith
  have hres := hcapstone q cU hcU (calP (AdoorL M) (s13GK K M))
    (calQK (AdoorL M) (s13GK K M) M) (calH (H1doorL M)) (mrAlpha (1 / 12)) 2 Jb
    hd.Jb_lo hd.Jb_hi hd.Hseq_two hd.alpha_nonneg
    (2 * T) VJ V Lr (((A + s : ℕ)) : ℝ) hd.Tann_one hd.qTann_one hd.P_three hd.PQ hd.QTann
    hd.kappa30Q hd.loglog5 hd.VJ_bound η εd hd.alpha_eta hd.eta_half hd.Tann_X hd.X_pos
    hd.debit hd.logX_pos hd.q_logX hd.V_one hd.V_inv hd.T0_Tann hd.floor1 hd.floor2
    hd.floor3 hd.floor4 hd.logqT_one hd.logqT_L hd.L_exp hd.logV_L
    hd.H83_two hd.logX_exp hd.logX_four hTgate
    (2 * (A + s)) Xd P Q Mr (winCutH (A + s) (doorCoeffU_L_gk K M)) b cf hd.cf_one hd.P_low
    hd.Q_pos hd.Q_high hd.range hd.budget hd.Hj hd.B3 hd.BT hd.kappa30 hd.BT10 hd.WL hd.gate
    Rbd CR hd.Rbd_nonneg hd.Rbd_grade hd.Cq_gate
    (fun _ : DirichletCharacter ℂ q => (0 : ℝ)) hd.Rbd_binder
    KS hd.KS_nonneg hd.KS_binder hd.KS_gate E EP2 (ε (A + s)) hd.epsr_nonneg hd.abs8640
    hd.EP2_gate hd.E_row hd.E_binder (doorCap_hXN (A + s)) (doorCap_hN2 (A + s))
    (fun n hn => doorRowDatumU_supp0_L_gk K M (A + s) hn)
    (fun _ : DirichletCharacter ℂ q => (0 : ℝ))
    (m4_hSup_door_at_zero q (winCutH (A + s) (doorCoeffU_L_gk K M)) (2 * (A + s)) hlogX1) χ
  rw [chiBarCoeff_doorRowDatum_L_gk] at hres
  simpa using hres
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open private norm_windowExpSum_trivial from Salt.Entropy.Chowla.MRTDoor
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_cs_L`
(`Salt/MR/StrideDoorAllGrades.lean:3739`): its statement under the three standoff binders, its proof
verbatim with `m4_hcap_at_door_perBlock_LH_gk_bounded_khoist_cs_L` replaced by its twin. -/
theorem m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_cs_L_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) {h : ℕ} (hh : 0 < h)
    {Lc : ℝ} (hL0 : 0 ≤ Lc)
    (hhL : Real.log (h : ℝ) ≤ Lc) :
    ∃ Cq cs T₀ Kq Ks : ℝ, 0 < Cq ∧ 0 < cs ∧ Real.exp (-100) ≤ cs ∧ 3 ≤ T₀ ∧ 0 < Kq ∧
      Kq ≤ Real.exp 100 ∧ 0 < Ks ∧
      ∀ (K : ℕ) (R : ChowlaRegime) (M : ℕ) (cU : ℕ → ℂ) (ε : ℕ → ℝ),
        (∀ p : ℕ, ‖cU p‖ ≤ 1) →
        (∀ H L q j A s : ℕ, SocketBaseLH h R M H L q j A s →
          ∀ T : ℝ, (((A + s : ℕ)) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ T →
            2 * T ≤ (((A + s : ℕ)) : ℝ) → TannGate (((A + s : ℕ)) : ℝ) (2 * T) →
            5 ≤ Real.log (Real.log (2 * T)) →
            ∃ (Xd P Q : ℕ) (Mr : ℕ → ℕ) (Jb : ℕ) (b cf : ℕ → ℂ)
              (VJ V Lr η εd Rbd CR KS E EP2 Mtail : ℝ),
              G2Scaffold.DoorCapErrWS_L_gk K M (A + s) q Xd P Q b cf (2 * T) E Mtail
                ∧ ((∑ χ : DirichletCharacter ℂ q, ∫ t in (-(2 * T))..(2 * T),
                      ‖ramErr (H83 (((A + s : ℕ)) : ℝ) theta293) (2 * (A + s)) Xd P Q
                        (chiBarCoeff q χ (winCutH (A + s) (doorCoeffU_L_gk K M)))
                        (chiBarCoeff q χ b) (chiBarCoeff q χ cf) t‖ ^ 2) ≤ E
                    → DoorCapBasePerBlock_L_gk K Cq cs T₀ Kq Ks M (A + s) q Xd P Q Mr Jb b cf
                        (2 * T) VJ V Lr η εd (ε (A + s)) Rbd CR KS E EP2)) →
        ∀ H L q j A s : ℕ, SocketBaseLH h R M H L q j A s →
          ∀ χ : DirichletCharacter ℂ q, ∀ T : ℝ,
            (((A + s : ℕ)) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ T → 2 * T ≤ (((A + s : ℕ)) : ℝ) →
            TannGate (((A + s : ℕ)) : ℝ) (2 * T) → 5 ≤ Real.log (Real.log (2 * T)) →
            (∫ t in seamAnn (((A + s : ℕ)) : ℝ) (2 * T),
                ‖spoly (2 * (A + s)) (winCutH (A + s) (doorChiCoeff_L_gk K χ M)) t‖ ^ 2)
              ≤ 8 * (0 : ℝ) ^ 2
                + (∫ t in (seamAnn (((A + s : ℕ)) : ℝ) (2 * T)
                      \ seamBall (((A + s : ℕ)) : ℝ) 0)
                    ∩ seamTtotG (chiBarCoeff q χ cU) (calP (AdoorL M) (s13GK K M))
                        (calQK (AdoorL M) (s13GK K M) M) (calH (H1doorL M))
                        (mrAlpha (1 / 12)) 2,
                    ‖spoly (2 * (A + s)) (winCutH (A + s) (doorChiCoeff_L_gk K χ M)) t‖ ^ 2)
                + 2 * ((2 * T / (((A + s : ℕ)) : ℝ) + 1)
                    * (Real.log (((A + s : ℕ)) : ℝ)) ^ (-theta293 + ε (A + s))) := by
  obtain ⟨Cq, cs, T₀, Kq, Ks, hCq, hcs, hcsf, hT₀, hKq, hKqb, hKs, hwire⟩ :=
    (m4_hcap_at_door_perBlock_LH_gk_bounded_khoist_cs_L_of_standoff hcS hSieg) hh hL0 hhL
  refine ⟨Cq, cs, T₀, Kq, Ks, hCq, hcs, hcsf, hT₀, hKq,
    le_trans hKqb kq_closed_form_le_exp_hundred, hKs, ?_⟩
  intro K R M cU ε hc1 hcapWS
  refine hwire K R M cU ε hc1 ?_
  intro H L q j A s hsb T hTlo hThi hTgate hTll
  obtain ⟨Xd, P, Q, Mr, Jb, b, cf, VJ, V, Lr, η, εd, Rbd, CR, KS, E, EP2, Mtail, hws, hrest⟩ :=
    hcapWS H L q j A s hsb T hTlo hThi hTgate hTll
  haveI : NeZero q := ⟨hsb.2.2.2.1.ne'⟩
  exact ⟨Xd, P, Q, Mr, Jb, b, cf, VJ, V, Lr, η, εd, Rbd, CR, KS, E, EP2,
    hrest (G2Scaffold.m4_capE_at_door_L_gk K hws)⟩
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open private norm_windowExpSum_trivial from Salt.Entropy.Chowla.MRTDoor
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_L`
(`Salt/MR/StrideDoorAllGrades.lean:4416`): its statement under the three standoff binders, its proof
verbatim with `m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_cs_L` replaced by its twin. -/
theorem s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_L_of_standoff {cS : ℝ}
    (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) {h : ℕ} (hh : 0 < h)
    {Lc : ℝ} (hL0 : 0 ≤ Lc)
    (hhL : Real.log (h : ℝ) ≤ Lc) :
    ∃ Cq cs T₀ Kq Ks C : ℝ, 0 < Cq ∧ 0 < cs ∧ Real.exp (-100) ≤ cs ∧ 3 ≤ T₀ ∧ 0 < Kq ∧
      Kq ≤ Real.exp 100 ∧ 0 < Ks ∧ 0 < C ∧ Real.log C ≤ 40 ∧
      ∀ K : ℕ,
        (Kq ≤ Real.exp 100 →
        ∀ (R : ChowlaRegime) (M : ℕ), 1 ≤ M → loglogFloor50 ≤ R.Hlo →
          (50 : ℝ) + Lc ≤ Real.log (Real.log (R.Hlo : ℝ)) →
          Real.log (1 / Ks) ≤ 3 * Real.log ((R.Hlo : ℕ) : ℝ) / 16 →
          T₀ ≤ Real.exp (Real.sqrt ((R.Hlo : ℕ) : ℝ) / 2) →
          (∀ H L q j A s : ℕ, SocketBaseLH h R M H L q j A s → s13BlockFloor_L_gk K M ≤ A + s) →
          S16CofactorSupply_LH_gk h K Cq R M → S16BaseScaleCap96_LH_gk h K R M →
          S15CrossingBound_LH_gk h K R M) := by
  obtain ⟨Cq, cs, T₀, Kq, Ks, hCq, hcs0, hcsf, hT₀3, hKq0, hKqb, hKs0, hwire⟩ :=
    (m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_cs_L_of_standoff hcS hSieg) hh hL0 hhL
  obtain ⟨C, hC0, hC40, hband⟩ := m4_tail_mass_at_band_bounded
  refine ⟨Cq, cs, T₀, Kq, Ks, C, hCq, hcs0, hcsf, hT₀3, hKq0, hKqb, hKs0, hC0, hC40, ?_⟩
  intro K hKq R M hM hfl hflL hKsw hT₀ hblk hcof hcap
  -- ⟦THE cs RIDER, SPENT FROM THE PREFIX⟧ `hcsf` is a carried conjunct, not an antecedent;
  -- ⟦THE Ks RIDER, SPENT AS A WINDOW⟧ `hKs0` is the prefix's own positivity
  have hgate := s16_capGate_supply_LH_gk_sharpT0_kswin_L hh hL0 hhL K hM hfl hflL hcsf hblk hT₀ hKq
    hKs0 hKsw hC0 hC40
    (fun _ => le_rfl) hcap hcof
  refine hwire K R M liouvilleC (fun _ => theta293 - 1 / 500) liouvilleC_norm_le_one ?_
  intro H L q j A s hsb T hTlo hThi hTgate hTll
  obtain ⟨P, Q, Rrad, Rbd, CR, EP2, hg⟩ := hgate H L q j A s hsb T hTlo hThi hTgate hTll
  obtain ⟨hq, hA, hNd, hlogX0, hpow, hexp⟩ := socketLogFrame_facts s hsb hg.logX_eight
  have hgate2 : Real.exp (30 * (Real.log (((A + s : ℕ)) : ℝ)) ^ ((1 : ℝ) / 2)) ≤ 2 * T := hTgate
  have hT1 : (1 : ℝ) < 2 * T := by linarith
  exact doorCapBundle_at_workingPoint_perBlock_L_gk K hband hM hNd hq hg hT1 hThi hTll
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open private norm_windowExpSum_trivial from Salt.Entropy.Chowla.MRTDoor
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `flat_kswin_generic_h_Z` (`Salt/MR/StrideDoorAllGrades.lean:4467`): its
statement under the three standoff binders, its proof verbatim with
`s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_L` replaced by its twin. -/
theorem flat_kswin_generic_h_Z_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (h : ℕ) (hh : 0 < h) (ε : ℚ) (c : ℕ) (L : ℝ)
    (Awin : ℝ) (_hband : S16BandLaneCBoundedLH_winU h Awin) (P : ChowlaRegime → Prop)
    (hcond : FlatConditionalFormHG_Z h ε c L Awin P) :
    FlatKswinFormHG_Z h ε c L Awin P := by
  obtain ⟨Cg, Kc, δ₀, β, x₀, Hopq, Mfl, hε, hCg, hKc, hδ₀, hMfl1,
    hCgle, hc1, hL0, hhL, hεpin, hcε, hδpin, hKcb, hMflb, hβ, hcondU⟩ := hcond
  -- ⟦THE CHARGE⟧ `Lc := log c + L`
  have hc0 : 0 < c := by omega
  have hlogc0 : (0 : ℝ) ≤ Real.log (c : ℝ) := Real.log_natCast_nonneg c
  have hLc0 : (0 : ℝ) ≤ Real.log (c : ℝ) + L := by linarith
  have hhLc : Real.log (h : ℝ) ≤ Real.log (c : ℝ) + L := by linarith
  have hLcc : Real.log (c : ℝ) ≤ Real.log (c : ℝ) + L := by linarith
  -- ⟦THE CROSSING CONSTANTS, HOISTED ABOVE THE LEVER⟧ — the spine head at the charge
  obtain ⟨Cq, cs, T₀, Kq, Ks, C, hCq, hcs0, hcsf, hT₀3, hKq0, hKqb, hKs0, hC0, hC40,
    hsupplyU⟩ :=
    (s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_L_of_standoff hcS hSieg) hh
        hLc0 hhLc
  -- ⟦THE `ε`-CEILING⟧ read off ONE regime's own `heps1`, at ONE admissible design constant:
  -- rung 2's re-minted arm `162 + 2·Lc`, which pays `162 ≤ A` and `10 + 2·Lc ≤ A` at `0 ≤ Lc`
  obtain ⟨_Ct0, -, -, hcond0⟩ := hcondU 0
  set A0 : ℝ := max (162 + 2 * (Real.log (c : ℝ) + L)) (budgetAFlat (ε : ℝ) β) with hA0
  obtain ⟨Hcap0, -, hbody0⟩ :=
    hcond0 A0 (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _)
      (le_trans (by linarith) (le_max_left _ _))
  have hzero : XCeilRiderStrictAt (50 + (Real.log (c : ℝ) + L)) ε (fun _ _ : ℕ => 0) :=
    xceilRiderStrictAt_zero _ ε
  -- the `a := 1` probe: `log 1 ≤ L` from `0 ≤ L` (G12b: `1 ≤ 8103`)
  obtain ⟨R0, hR0eps, -, -, -, -, -, -⟩ :=
    hbody0 1 (max Hcap0 (max (flatDesignBase A0) loglogFloor50)) (fun _ _ => 0) le_rfl
      (by simpa using hL0) hzero le_rfl
  have hε2 : (ε : ℝ) ≤ 1 / 2 := by simpa [hR0eps] using (Rat.cast_le (K := ℝ)).mpr R0.heps1
  -- ⟦THE CHARGE PIN AT `c`, IN THE REAL SPELLING⟧ (rung 2's cast)
  have hcQ1 : (1 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc1
  have hcR1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hεRc : (1 : ℝ) / (500 * (c : ℝ)) ≤ (ε : ℝ) := by
    have hq := hcε
    rw [div_le_iff₀ (by linarith)] at hq
    have h1R : (1 : ℝ) ≤ (ε : ℝ) * (500 * (c : ℝ)) := by exact_mod_cast hq
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨Cg, Kc, δ₀, β, x₀, Hopq, Mfl, Cq, cs, T₀, Kq, Ks, C, hε, hCg, hKc, hδ₀, hMfl1,
    hCgle, hc1, hL0, hhL, hεpin, hcε, hδpin, hMflb, hβ, hCq, hcs0, hcsf, hT₀3, hKq0, hKs0, hC0,
    hC40, ?_⟩
  intro K
  obtain ⟨Ct, hCt, hCtb, hcond⟩ := hcondU K
  have hsupply := hsupplyU K
  refine ⟨Ct, hCt, ?_⟩
  intro A hA26 hAwin hAge hAL hKw
  obtain ⟨Hcap, hCapLe, hbody⟩ := hcond A hA26 hAge hAL
  refine ⟨fun hopq => flat_witFloor_eq_designBase_L (h := c) hc0 hLc0 hLcc hA26 hAL hβ hεRc
    hε2 hε hcε hAge hopq, ?_⟩
  intro hx0win hopq hT₀ hKsw U1floor hU hUceil a g ha haL hg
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
  -- ⟦THE CONDITIONAL'S DESIGN FLOOR⟧ `flatDesignBase A ≤ flatDesignFloor A ≤ flatWitFloor`,
  -- and `flatWitFloor ≤ U1floor`
  have hDB : flatDesignBase A ≤ flatWitFloor ε β A Hopq := by
    unfold flatWitFloor flatDesignFloor
    exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  have hcapW := flatCap_le_flatWitFloor hCapLe
  have hU' : max Hcap (max (flatDesignBase A) loglogFloor50) ≤ U1floor := by
    refine max_le (le_trans (le_trans (le_max_left _ _) hcapW) hU)
      (max_le (le_trans hDB hU) (le_trans (le_trans ?_ hcapW) hU))
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨R, hReps, hHlo, hRg, hstride, hRx, hRtow, hfire⟩ :=
    hbody a U1floor g ha haL hg hU'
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
  -- `1/(2^9·c) ≤ 1/(500·c) ≤ ε` (rule (ii), at `c`): `500 ≤ 512 = 2^9`
  have heps : (1 : ℚ) / (2 ^ 9 * (c : ℚ)) ≤ R.eps := by
    rw [hReps]
    have h512 : (500 : ℚ) * (c : ℚ) ≤ 2 ^ 9 * (c : ℚ) := by
      have h9 : (2 : ℚ) ^ 9 = 512 := by norm_num
      rw [h9]; linarith
    have hb : (1 : ℚ) / (2 ^ 9 * (c : ℚ)) ≤ 1 / (500 * (c : ℚ)) :=
      one_div_le_one_div_of_le (by linarith) h512
    linarith [hcε]
  have hlo : Real.exp (3.2 * A) ≤ Real.log ((R.Hlo : ℕ) : ℝ) := by
    rw [hHlo]; exact le_trans (flatWitFloor_log_ge hA26) hUlog
  -- ⟦THE BRIDGE⟧ the `A`-scoped window becomes the regime-scoped one at the flat floor
  have hKswR : Real.log (1 / Ks) ≤ 3 * Real.log ((R.Hlo : ℕ) : ℝ) / 16 := by linarith
  -- the witness's `δ₀`-binder at `h := c`: `1/(838400·2^12·c²) ≤ 1/(838400·c) ≤ δ₀`, from
  -- `c ≤ 4096·c²` at `c ≥ 1`.  The `2^12` is the landed witness's own binder, read at `h := c`
  -- (not a cap on anything this hop carries), so its TYPE is taken from the witness below by
  -- unification rather than restated here.
  have hcc : (c : ℝ) ≤ (c : ℝ) ^ 2 := le_self_pow₀ hcR1 (by norm_num)
  have hc2 : (0 : ℝ) ≤ (c : ℝ) ^ 2 := sq_nonneg _
  -- the count ceiling `Kb := 2^283·c^20·h`, `log Kb ≤ 197 + 20·Lc` (§C)
  have hh1R : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hKb1 : (1 : ℝ) ≤ 2 ^ 283 * (c : ℝ) ^ 20 * (h : ℝ) := by
    have h1 := epsRung2_one_le_Kb hc1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 2 ^ 283 * (c : ℝ) ^ 20 * (h : ℝ) := mul_le_mul h1 hh1R zero_le_one (by linarith)
  have hKbL : Real.log (2 ^ 283 * (c : ℝ) ^ 20 * (h : ℝ)) ≤ 197 + 20 * (Real.log (c : ℝ) + L) :=
    zCount_form (by linarith) le_rfl hc1 hh hhL hL0
  have hsel := s15_sel''_L_gk_witness_flat_bumped_win_L hA26 K hKw (h := c) hc0 hLc0 hLcc hAL
    hδ₀ (le_trans (one_div_le_one_div_of_le (by linarith) (by norm_num; linarith)) hδpin)
    hKc hKb1 hKcb hKbL hCt hCtb hCgle (hMflb A hA26 hAwin) hx0win heps hlo hwin
  -- ⟦THE CROSSING, SUPPLIED⟧ the block floor off the register's own `blk` line
  have hfl : loglogFloor50 ≤ R.Hlo := by
    rw [hHlo]; exact le_trans (flatWitFloor_ll _ _ _ _) hU
  -- ⟦THE SPINE'S TOWER FLOOR⟧ `50 + Lc ≤ 3.2·A ≤ loglog R.Hlo`, from `10 + 2·Lc ≤ A`, `162 ≤ A`
  have hflL : (50 : ℝ) + (Real.log (c : ℝ) + L) ≤ Real.log (Real.log (R.Hlo : ℝ)) := by
    linarith [hdes]
  -- the block's floor, as §J: `flatDesignBase A ≤ R.Hlo` gives `3.2·A ≤ loglog H` on the window
  have hdesR : flatDesignBase A ≤ R.Hlo := by rw [hHlo]; exact le_trans hDB hU
  have hdesH : ∀ H : ℕ, R.Hlo ≤ H → 3.2 * A ≤ Real.log (Real.log (H : ℝ)) := by
    intro H hlo
    have hDge : Real.exp (Real.exp (3.2 * A)) ≤ ((flatDesignBase A : ℕ) : ℝ) := by
      rw [flatDesignBase]; exact Nat.le_ceil _
    have hBH : ((flatDesignBase A : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast le_trans hdesR hlo
    have h1 : Real.exp (Real.exp (3.2 * A)) ≤ (H : ℝ) := le_trans hDge hBH
    have h2 : Real.exp (3.2 * A) ≤ Real.log (H : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h
    have h := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h
  -- `3·Lc ≤ 3.2·(10 + 2·Lc)/2 ≤ 3.2·A` at `0 ≤ Lc`
  have hfloor3 : ∀ H : ℕ, R.Hlo ≤ H →
      3 * (Real.log (c : ℝ) + L) ≤ Real.log (Real.log (H : ℝ)) :=
    fun H hlo => by linarith [hdesH H hlo]
  have hblk : ∀ H L' q j Aw s : ℕ, SocketBaseLH h R (flatDoorM A) H L' q j Aw s →
      s13BlockFloor_L_gk K (flatDoorM A) ≤ Aw + s := by
    intro H L' q j Aw s hb
    exact s15_block_at_socketH_L_gk_L K hh hLc0 hhLc hb
      (regime_Hfloor_of_loglogFloor50 (le_trans hfl hb.1)) (hfloor3 H hb.1) hsel.blk
  exact hfire (flatDoorM A) hKw hsel
    (hsupply hKqb R (flatDoorM A) hM1 hfl hflL hKswR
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
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open private norm_windowExpSum_trivial from Salt.Entropy.Chowla.MRTDoor
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `flat_chain_generic_h_Z` (`Salt/MR/StrideDoorAllGrades.lean:5179`): its
statement under the three standoff binders, its proof verbatim with `flat_v7_generic_h_Z` ·
`flat_kswin_generic_h_Z` replaced by their twins. -/
theorem flat_chain_generic_h_Z_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (h : ℕ) (hh : 0 < h) (ε : ℚ) (c : ℕ) (L : ℝ)
        (Xi : XiFamily)
    (harcXi : ∀ eps : ℚ, 0 < eps → ∃ H₀ : ℕ, ∀ H : ℕ, ∀ [NeZero H], H₀ ≤ H →
      ∀ ξ ∈ Xi eps H, NearRatTight ((h : ℝ) * arcDen 12 H) H (-(ξ.val : ℝ) / (H : ℝ)))
    (P : ChowlaRegime → Prop) (hhead : FlatHeadFormHG_Z h ε c L Xi P) (A₀ : ℝ) :
    V7RatedFormHG_Z h ε c L P A₀ :=
  (flat_v7_generic_h_Z_of_standoff hcS hSieg) h hh ε c L P
    (fun Awin hband => (flat_kswin_generic_h_Z_of_standoff hcS hSieg) h hh ε c L Awin hband P
      (flat_conditional_generic_h_Z h hh ε c L Awin hband P
        (flat_capstone_generic_h_Z h hh ε c L Awin hband P
          (flat_roadExit_generic_h_Z h hh ε c L Xi harcXi P hhead)))) A₀
end
end Salt.MR

namespace Salt.MR
noncomputable section
open private xceil_flat_P xceil_flat_step from Salt.MR.XCeil
open private flatCapH_shuffle from Salt.Entropy.Chowla.HloExportFlatH
open private flatRootCapH_arc_k from Salt.MR.S16ComposeLH
open private norm_windowExpSum_trivial from Salt.Entropy.Chowla.MRTDoor
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
set_option exponentiation.threshold 4000
/-- **⟦STANDOFF TWIN⟧** `strideDoorAllGradesW_holds` (`Salt/MR/StrideDoorAllGrades.lean:5233`): its
statement under the three standoff binders, its proof verbatim with `flat_chain_generic_h_Z`
replaced by its twin. -/
theorem strideDoorAllGradesW_holds_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) : StrideDoorAllGradesW := by
  intro a b h ha hba hh ε hεk hε500 ρ hρ A₀
  -- ⟦THE MULTIPLIER⟧ `k := a·h`; the charge `L := log k`; `0 < ε` off the pin
  have hapos : 0 < a := ha
  have hkpos : 0 < a * h := Nat.mul_pos ha hh
  have hkQ : (0 : ℚ) < ((a * h : ℕ) : ℚ) := by exact_mod_cast hkpos
  have hε0 : (0 : ℚ) < ε := lt_of_lt_of_le (div_pos one_pos (mul_pos (by norm_num) hkQ)) hεk
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hapos
  have haah : a ≤ a * h := Nat.le_mul_of_pos_right a hh
  obtain ⟨c, hc1, hcε, hpin⟩ := zCharge_exists a ha ε hε0 ρ hρ
  have hkR1 : (1 : ℝ) ≤ ((a * h : ℕ) : ℝ) := by exact_mod_cast hkpos
  set L : ℝ := Real.log ((a * h : ℕ) : ℝ) with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg hkR1
  have haL : Real.log (a : ℝ) ≤ L := Real.log_le_log haR (by exact_mod_cast haah)
  set ρt : ℝ := ρ / (2.04 * (a : ℝ)) with hρtdef
  have hρt : 0 < ρt := div_pos hρ (mul_pos (by norm_num) haR)
  have hlogc : 0 ≤ Real.log (c : ℝ) := Real.log_natCast_nonneg c
  -- ⟦THE DESIGN FLOOR FOR E⟧ (cell 23) and the raise of `A₀` by the charge
  obtain ⟨AE, hAEdef⟩ : ∃ x : ℝ, x = Real.log (max 1 (Real.log (max 1
      (2 ^ 283 * (c : ℝ) ^ 20 * ((a * h : ℕ) : ℝ) / (128000 * ρ))))) / 3.2 := ⟨_, rfl⟩
  obtain ⟨A₀', hA₀'def⟩ : ∃ x : ℝ,
      x = max (max A₀ AE) (162 + 2 * (Real.log (c : ℝ) + L)) := ⟨_, rfl⟩
  -- ⟦THE HEAD AT THE TRIVIAL PAYLOAD, AT `h := k`⟧ (§E), with the count floor (row K)
  have hhead := flat_door_head_xceil_h_Z (a * h) hkpos ε hε0 hε500 hεk hc1 hcε hL0 le_rfl
    (fun eps H _ => bigXiAffD a b h eps H) (zCount_affine a b h ha hh ε hε0 hε500 hc1 hcε)
  -- ⟦THE SHRINK AT `ρt`⟧ (§E)
  have hhead' := flatHeadFormHG_Z_at_grade hhead hρt hpin
  -- ⟦THE CHAIN⟧ at the affine arc supply
  have hV := (flat_chain_generic_h_Z_of_standoff hcS hSieg) (a * h) hkpos ε c L _ (fun eps heps =>
    nearRatTight_of_bigXiAffD bigXiArcTight_twelve heps ha hh) _ hhead' A₀'
  obtain ⟨Cg, Kc0, δ₀, Ct, A, β, Mfl, Cq, cs, T₀, Kq, Ks, C, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, hA162, hA₀'A, hbody⟩ := hV
  have hA₀'A' : max (max A₀ AE) (162 + 2 * (Real.log (c : ℝ) + L)) ≤ A := by
    rw [← hA₀'def]; exact hA₀'A
  have hA₀A : A₀ ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA₀'A'
  have hAEA : AE ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA₀'A'
  have hLA : L ≤ A := by
    have h1 := le_trans (le_max_right _ _) hA₀'A'
    linarith
  -- ⟦FIRE THE BODY⟧ at `U1floor := a · flatDesignBase A`, stride `a`, `g := 0`
  have hU : flatDesignBase A ≤ a * flatDesignBase A := Nat.le_mul_of_pos_left _ hapos
  have hUceil := loglog_mul_flatDesignBase_le_L hA162 ha haL hLA
  obtain ⟨Rd, hReps, hHlo, -, hstride, -, -, -, hP⟩ :=
    hbody (a * flatDesignBase A) a (fun _ _ => 0) hU hUceil ha haL
      (xceilRiderStrictAt_zero (50 + (Real.log (c : ℝ) + L)) ε)
  obtain ⟨⟨Kc, hKc0, hKcb, hKcount⟩, hdoor⟩ := hP
  -- ⟦THE ε PINS⟧ `Rd.eps ≤ 1/500` and the multiplier pin, at `Rd.eps`
  have heps500 : Rd.eps ≤ 1 / 500 := by rw [hReps]; exact hε500
  have hεk' : (1 : ℚ) / (500 * ((a * h : ℕ) : ℚ)) ≤ Rd.eps := by rw [hReps]; exact hεk
  -- ⟦THE SHRINK'S FLOORS⟧ off `flatDesignBase_clears_stride_floors_L`
  have hdiv : a ∣ Rd.a * Rd.Hlo := by
    rw [hHlo]
    exact (dvd_mul_right a (flatDesignBase A)).mul_left Rd.a
  have hquot : Rd.a * Rd.Hlo / a = Rd.a * flatDesignBase A := by
    rw [hHlo, show Rd.a * (a * flatDesignBase A) = a * (Rd.a * flatDesignBase A) by ring]
    exact Nat.mul_div_cancel_left _ hapos
  have hBle : flatDesignBase A ≤ Rd.a * Rd.Hlo / a := by
    rw [hquot]
    exact Nat.le_mul_of_pos_left _ Rd.ha
  obtain ⟨hf1, hf2, hf3⟩ := flatDesignBase_clears_stride_floors_L hA162 hkpos le_rfl hLA hεk'
  have hlo4 : 4 * ⌈(1 / Rd.eps : ℚ)⌉₊ ^ 4 ≤ Rd.a * Rd.Hlo / a := le_trans hf1 hBle
  have hloM : 4000000 ≤ Rd.a * Rd.Hlo / a := le_trans hf2 hBle
  -- ⟦THE FORMER CAP SITE `hcop`⟧ `ε²·Hlo'/2 ≥ (1/(500k))²·500000·k³/2 = k ≥ a`
  have hcop : (a : ℚ) ≤ Rd.eps ^ 2 * ((Rd.a * Rd.Hlo / a : ℕ) : ℚ) / 2 := by
    have hk500 : (0 : ℚ) < 500 * ((a * h : ℕ) : ℚ) := by linarith
    have hpin1 : (1 : ℚ) ≤ 500 * ((a * h : ℕ) : ℚ) * Rd.eps := by
      have h1 := (div_le_iff₀ hk500).mp hεk'
      linarith
    have hsq : (1 : ℚ) ≤ 250000 * ((a * h : ℕ) : ℚ) ^ 2 * Rd.eps ^ 2 := by
      have h1 := one_le_pow₀ (n := 2) hpin1
      calc (1 : ℚ) ≤ (500 * ((a * h : ℕ) : ℚ) * Rd.eps) ^ 2 := h1
        _ = 250000 * ((a * h : ℕ) : ℚ) ^ 2 * Rd.eps ^ 2 := by ring
    have hf3Q : (500000 : ℚ) * ((a * h : ℕ) : ℚ) ^ 3 ≤ ((Rd.a * Rd.Hlo / a : ℕ) : ℚ) := by
      have h1 := le_trans hf3 hBle
      exact_mod_cast h1
    have hakQ : (a : ℚ) ≤ ((a * h : ℕ) : ℚ) := by exact_mod_cast haah
    have hstep : Rd.eps ^ 2 * (500000 * ((a * h : ℕ) : ℚ) ^ 3)
        ≤ Rd.eps ^ 2 * ((Rd.a * Rd.Hlo / a : ℕ) : ℚ) :=
      mul_le_mul_of_nonneg_left hf3Q (sq_nonneg _)
    have heq : Rd.eps ^ 2 * (500000 * ((a * h : ℕ) : ℚ) ^ 3)
        = 2 * ((a * h : ℕ) : ℚ) * (250000 * ((a * h : ℕ) : ℚ) ^ 2 * Rd.eps ^ 2) := by ring
    have h2k : 2 * ((a * h : ℕ) : ℚ)
        ≤ 2 * ((a * h : ℕ) : ℚ) * (250000 * ((a * h : ℕ) : ℚ) ^ 2 * Rd.eps ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℚ) ≤ 2 * ((a * h : ℕ) : ℚ))
      linarith
    linarith
  -- ⟦THE FORMER CAP SITE `hHlo`⟧ `a ≤ k ≤ k³ ≤ 500000·k³ ≤ flatDesignBase A ≤ Hlo'`
  have hHloS : a ≤ Rd.a * Rd.Hlo / a := by
    have h2 : a * h ≤ (a * h) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h3 : (a * h) ^ 3 ≤ 500000 * (a * h) ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
    exact le_trans haah (le_trans h2 (le_trans h3 (le_trans hf3 hBle)))
  have hb : b ≤ (regimeShrinkX_stride_L Rd a ha heps500 hstride hdiv hlo4 hloM hcop hHloS).Hlo := by
    rw [regimeShrinkX_stride_Hlo_L]
    exact le_trans hba.le hHloS
  -- ⟦THE WIDTH NUMERAL⟧ `log ω ≥ 32001` off `hωbig` at `ε ≤ 1/500` (G12b :1185–1216, verbatim)
  have hepsR0 : (0 : ℝ) < (Rd.eps : ℝ) := by exact_mod_cast Rd.heps
  have heps500R : (Rd.eps : ℝ) ≤ 1 / 500 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr heps500
  have hcop2 : (2 : ℝ) ≤ (Rd.eps : ℝ) ^ 2 * ((Rd.Hlo : ℕ) : ℝ) := by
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
  -- ⟦THE TRANSPORT⟧ F3-P16 at the shrunk regime, at the target grade `ρt`
  have htrans := mrtUniformityXiL2AffW_of_set_L h Rd a b ha heps500 hstride hdiv hlo4 hloM hcop
    hHloS hb hω8 Kc ρt hKcount hdoor
  -- ⟦THE TWO MEASUREMENTS⟧ F3-P17 on the ratio, F3-P18 on the endpoint (verbatim)
  have hx2 : 2 ≤ Rd.x / a := hstride.2.1
  have hωx2 : Rd.ω ≤ Rd.x / a := hstride.2.2.1
  have hratio := strideZRatio_le Rd.x (Rd.x / a) Rd.ω Rd.hx hx2 hω2N Rd.hωx hωx2
    (by linarith)
  have hZlo := (harmonic_window_bounds hx2 hω2N hωx2).1
  have hEnd0 := strideEndpoint_le Kc (a : ℝ)
    (∑ n ∈ Finset.Ioc (Rd.x / a / Rd.ω) (Rd.x / a), (n : ℝ)⁻¹) (Rd.x / a / Rd.ω) Rd.ω
    hKc0.le (Nat.cast_nonneg a) (by linarith) hZlo
  -- ⟦THE E-BEATING⟧ (cell 23) at the shrunk regime's fields
  have hAE : Real.log (max 1 (Real.log (max 1
      (2 ^ 283 * (c : ℝ) ^ 20 * ((a * h : ℕ) : ℝ) / (128000 * ρ))))) / 3.2 ≤ A := by
    rw [← hAEdef]; exact hAEA
  have hDRd : flatDesignBase A ≤ Rd.Hhi :=
    le_trans hU (le_trans (le_of_eq hHlo.symm) Rd.hHlohi)
  have hHhi : ((flatDesignBase A : ℕ) : ℝ) ≤ ((Rd.Hhi : ℕ) : ℝ) := by exact_mod_cast hDRd
  have hE := zE_beaten hKc0 hKcb hc1 hkpos ha hρ hA162 hAE hHhi hstride.2.2.2.2.1 hlogω
    (le_trans hf2 hDRd)
  -- ⟦THE PACKAGE⟧
  refine ⟨A, hA162, hA₀A,
    ChowlaRegimeAff.ofRegime
      (regimeShrinkX_stride_L Rd a ha heps500 hstride hdiv hlo4 hloM hcop hHloS) b hb,
    rfl, rfl, hReps, hBle, ?_, ?_⟩
  · -- ⟦THE DESIGN LAW AT THE SHRUNK BASE⟧ off `flatDesignBase`'s own ceiling (verbatim)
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
  · -- ⟦THE GRADE⟧ `a·Zr·ρt + E ≤ a·1.02·ρt + ρ/2 = ρ/2 + ρ/2 = ρ`
    refine mrtUniformityXiL2AffW_mono h _ htrans ?_
    have hρ0 : (0 : ℝ) ≤ ρt := hρt.le
    have hratmul : (a : ℝ)
        * ((∑ n ∈ Finset.Ioc (Rd.x / Rd.ω) Rd.x, (n : ℝ)⁻¹)
            / (∑ n ∈ Finset.Ioc (Rd.x / a / Rd.ω) (Rd.x / a), (n : ℝ)⁻¹)) * ρt
        ≤ (a : ℝ) * 1.02 * ρt := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio haR.le) hρ0
    have hid : (a : ℝ) * 1.02 * ρt = ρ / 2 := by
      rw [hρtdef]
      field_simp
      ring
    linarith only [hratmul, hEnd0, hE, hid]
end
end Salt.MR

namespace Salt.MR
noncomputable section
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
open Salt.TwinBar
/-- **⟦STANDOFF TWIN⟧** `strideSupplyAllStridesW_of_arrow`
(`Salt/MR/StrideSupplyAllStrides.lean:306`): its statement under the three standoff binders, its
proof verbatim with `strideDoorAllGradesW_holds` replaced by its twin. -/
theorem strideSupplyAllStridesW_of_arrow_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (hS4 : S4ArrowUncapped) : StrideSupplyAllStridesW := by
  intro a b h ha hh hba hgcd A₀
  obtain ⟨A₁, _hA₁, harrow⟩ := hS4 a h ha hh
  have hkpos : 0 < a * h := Nat.mul_pos ha hh
  have hkQ1 : (1 : ℚ) ≤ ((a * h : ℕ) : ℚ) := by exact_mod_cast hkpos
  have hεle : (1 : ℚ) / (500 * ((a * h : ℕ) : ℚ)) ≤ 1 / 500 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  obtain ⟨A, hA162, hA₀A, Ra, hRa, hRb, hReps, hHlo, _hdes, hdoor⟩ :=
    (strideDoorAllGradesW_holds_of_standoff hcS hSieg) a b h ha hba hh
        (1 / (500 * ((a * h : ℕ) : ℚ))) le_rfl hεle
      (1 / (838400 * ((a * h : ℕ) : ℝ) ^ 2)) (by positivity) (max A₀ A₁)
  refine ⟨A, hA162, le_trans (le_max_left _ _) hA₀A, Ra.toChowlaRegime, hHlo, ?_⟩
  have hfloor : flatDesignBase A₁ ≤ Ra.Hlo :=
    le_trans (flatDesignBase_mono (le_trans (le_max_right _ _) hA₀A)) hHlo
  exact harrow b hba hgcd Ra hRa hRb hReps hfloor _ (by positivity) le_rfl hdoor
end
end Salt.MR

namespace Salt.Entropy.Chowla
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
set_option maxHeartbeats 1600000 in
-- The twin re-elaborates the landed proof, so it keeps the landed declaration's heartbeat room.
/-- **⟦STANDOFF TWIN⟧** `hbudget_holds_aff` (`Salt/Entropy/Chowla/StrideReduce.lean:759`): its
statement under the three standoff binders, its proof verbatim with `primeWindow_sum_inv_ge_bounded`
replaced by its twin. -/
theorem hbudget_holds_aff_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) :
    ∃ c : ℝ, 0 < c ∧ 1 / 4 ≤ c ∧ ∃ H₀ : ℕ, ∀ (a b h : ℕ) (eps : ℚ) (H x ω : ℕ),
      0 < h → 1 ≤ a → b < a → Nat.Coprime a (PH eps H) →
      2 ≤ x → 2 ≤ ω → ω ≤ x → 0 < eps → (eps : ℝ) ^ 2 ≤ 1 →
      3 ≤ H → 1 ≤ Real.log H → (4 : ℝ) ≤ (eps : ℝ) ^ 2 * (H : ℝ) →
      Real.sqrt (H : ℝ) ≤ (eps : ℝ) ^ 2 * (H : ℝ) / 2 →
      H₀ ≤ H →
      (eps : ℝ) * (a : ℝ) * (h : ℝ) ≤ c / (64 * Real.log 4) →
      (64 : ℝ) * (a : ℝ) ≤ (eps : ℝ) * (H : ℝ) →
      (16 / (eps : ℝ)) * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 64 / (eps : ℝ) + 1 ≤ Real.log ω →
      (ω : ℝ) * (H : ℝ) + 48 * (ω : ℝ) * (1 + 2 / (eps : ℝ) ^ 2) / (eps : ℝ) ≤ (x : ℝ) →
      |(∫ m, fBridgeF_aff eps H a b h (liouvilleWindow H m) (residueWindow eps H m)
            ∂(logMeasureAff a x ω))
          - (∑ p ∈ primeWindow eps H, ((H : ℝ) / (a : ℝ)) / (p : ℝ)
              * (∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
                  * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)))|
        ≤ (1 / 4) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * ((H : ℝ) / (a : ℝ)) * (eps : ℝ) := by
  obtain ⟨c, hc, hcge, H₀, hD3⟩ := (primeWindow_sum_inv_ge_bounded_of_standoff hcS hSieg)
  refine ⟨c, hc, hcge, H₀, ?_⟩
  intro a b h eps H x ω hh ha hblt hcopPH hx hω hωx heps hepssq hH3 hlogH hH4 hsqrt hH0
    hgate hcount hωbig hxbig
  have hcop : ∀ p ∈ primeWindow eps H, Nat.Coprime a p := by
    rw [PH, Nat.coprime_prod_right_iff] at hcopPH
    exact hcopPH
  have hepsR : (0 : ℝ) < (eps : ℝ) := by exact_mod_cast heps
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haPos : (0 : ℝ) < (a : ℝ) := by linarith
  have haNe : (a : ℝ) ≠ 0 := haPos.ne'
  have hZpos : 0 < ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹ := strideWindow_Z_pos hx hω
  have hZlb : Real.log ω - 1 ≤ ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹ :=
    (harmonic_window_bounds hx hω hωx).1
  have hlogH0 : (0 : ℝ) < Real.log H := by linarith
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hε2H0 : (0 : ℝ) < (eps : ℝ) ^ 2 * (H : ℝ) := by linarith
  have hSP_lb : c / Real.log H ≤ ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)) :=
    hD3 eps H hH0 hsqrt hepssq
  have hSPpos : (0 : ℝ) < ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)) :=
    lt_of_lt_of_le (by positivity) hSP_lb
  have habsX : |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
      * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)| ≤ 1 :=
    absXaff_le_one a b h hx hω
  have hcard : ((primeWindow eps H).card : ℝ)
      ≤ (2 * Real.log 4) * ((eps : ℝ) ^ 2 * (H : ℝ) / Real.log (H : ℝ)) :=
    primeWindow_card_le_of_regime eps H hsqrt hH3
  have hxωH : H ≤ x / ω := by
    have hpos : (0 : ℝ) ≤ 48 * (ω : ℝ) * (1 + 2 / (eps : ℝ) ^ 2) / (eps : ℝ) := by positivity
    have h2 : ω * H ≤ x := by
      have h3 : (ω : ℝ) * (H : ℝ) ≤ (x : ℝ) := by linarith
      exact_mod_cast h3
    rw [Nat.le_div_iff_mul_le (by omega : 0 < ω), Nat.mul_comm]; exact h2
  have hωR : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast (by omega : 0 < ω)
  have hε_le1 : (eps : ℝ) ≤ 1 := by nlinarith [hepssq, hepsR]
  have hlogε2H : (0 : ℝ) ≤ Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have hple : ∀ p ∈ primeWindow eps H, (p : ℝ) ≤ (eps : ℝ) ^ 2 * (H : ℝ) := by
    intro p hp
    have h3 : (p : ℚ) ≤ eps ^ 2 * (H : ℚ) :=
      le_trans (by exact_mod_cast (mem_primeWindow.mp hp).1) (Nat.floor_le (by positivity))
    exact_mod_cast h3
  have hZbig' : 16 * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 64
      ≤ (eps : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹) := by
    have h2 : (16 / (eps : ℝ)) * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 64 / (eps : ℝ)
        ≤ ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hepsR.le
    have hlhs : (eps : ℝ)
        * ((16 / (eps : ℝ)) * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 64 / (eps : ℝ))
        = 16 * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 64 := by field_simp
    rw [hlhs] at h3; exact h3
  have hZ1 : (1 : ℝ) ≤ ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹ := by
    linarith only [hZbig', hlogε2H, hZpos, mul_le_mul_of_nonneg_right hε_le1 hZpos.le]
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    have hle : (ω : ℝ) * (H : ℝ) ≤ (x : ℝ) := by
      linarith only [hxbig,
          (show (0 : ℝ) ≤ 48 * (ω : ℝ) * (1 + 2 / (eps : ℝ) ^ 2) / (eps : ℝ) by positivity)]
    linarith only [hle, mul_pos hωR hHR]
  -- === slice 1 (dilation + swap) ===
  have hZεbound : (2 * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 8)
      / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹) ≤ (eps : ℝ) / 8 := by
    rw [div_le_div_iff₀ hZpos (by norm_num)]
    linarith only [hZbig']
  have hsum1 : ∑ p ∈ primeWindow eps H, (2 * Real.log (p : ℕ) + 8) / (((p : ℕ) : ℝ)
        * ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
      ≤ (1 / 8) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ) := by
    have hle : ∑ p ∈ primeWindow eps H, (2 * Real.log (p : ℕ) + 8) / (((p : ℕ) : ℝ)
          * ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
        ≤ ∑ p ∈ primeWindow eps H, (2 * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 8) / (((p : ℕ) : ℝ)
          * ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpR : (0 : ℝ) < ((p : ℕ) : ℝ) := by
        exact_mod_cast (by have := (prime_of_mem_primeWindow hp).two_le; omega : 0 < (p : ℕ))
      have hlogle : Real.log (p : ℕ) ≤ Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) :=
        Real.log_le_log hpR (hple p hp)
      gcongr
    have heq : ∑ p ∈ primeWindow eps H, (2 * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 8)
          / (((p : ℕ) : ℝ) * ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
        = (2 * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 8)
            / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
          * ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [div_mul_eq_mul_div, mul_one_div, div_div]
    have hfin : (2 * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 8)
          / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
        * ∑ p ∈ primeWindow eps H, (1 / (p : ℝ))
        ≤ ((eps : ℝ) / 8) * ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hZεbound hSPpos.le
    have hgoal : ((eps : ℝ) / 8) * ∑ p ∈ primeWindow eps H, (1 / (p : ℝ))
        = (1 / 8) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ) := by ring
    linarith [hle, heq.le, heq.ge, hfin, hgoal.le, hgoal.ge]
  -- === slice 2 (shift) ===
  have key2 : ∑ p ∈ primeWindow eps H, (1 / ((p : ℕ) : ℝ) + (H : ℝ) / ((p : ℕ) : ℝ) ^ 2)
        * (3 * (ω : ℝ) / (x : ℝ) / ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
      = ((∑ p ∈ primeWindow eps H, (1 / (p : ℝ)))
          + (H : ℝ) * ∑ p ∈ primeWindow eps H, (1 / ((p : ℕ) : ℝ) ^ 2))
        * (3 * (ω : ℝ) / (x : ℝ) / ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹) := by
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun p _ => (mul_one_div _ _).symm)
  have hHsq : (H : ℝ) * ∑ p ∈ primeWindow eps H, (1 / ((p : ℕ) : ℝ) ^ 2)
      ≤ (2 / (eps : ℝ) ^ 2) * ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (strideWindow_sum_inv_sq eps H) hHR.le
    have h2 : (H : ℝ) * ((2 / ((eps : ℝ) ^ 2 * (H : ℝ))) * ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)))
        = (2 / (eps : ℝ) ^ 2) * ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)) := by field_simp
    linarith [h1, h2.le, h2.ge]
  have hSpos2 : (0 : ℝ) ≤ 3 * (ω : ℝ) / (x : ℝ) / ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹ := by
    positivity
  have hxbound : 3 * (ω : ℝ) / (x : ℝ) / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
      ≤ (eps : ℝ) / (16 * (1 + 2 / (eps : ℝ) ^ 2)) := by
    have hxZ : 48 * (ω : ℝ) * (1 + 2 / (eps : ℝ) ^ 2) / (eps : ℝ)
        ≤ (x : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹) := by
      have hx1 : 48 * (ω : ℝ) * (1 + 2 / (eps : ℝ) ^ 2) / (eps : ℝ) ≤ (x : ℝ) := by
        linarith only [hxbig, (show (0 : ℝ) ≤ (ω : ℝ) * (H : ℝ) by positivity)]
      calc 48 * (ω : ℝ) * (1 + 2 / (eps : ℝ) ^ 2) / (eps : ℝ) ≤ (x : ℝ) := hx1
        _ = (x : ℝ) * 1 := (mul_one _).symm
        _ ≤ (x : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hZ1 hxpos.le
    rw [div_le_iff₀ hepsR] at hxZ
    rw [div_div, div_le_div_iff₀ (mul_pos hxpos hZpos) (by positivity)]
    linarith only [hxZ]
  have hsum2 : ∑ p ∈ primeWindow eps H, (1 / ((p : ℕ) : ℝ) + (H : ℝ) / ((p : ℕ) : ℝ) ^ 2)
        * (3 * (ω : ℝ) / (x : ℝ) / ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
      ≤ (1 / 16) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ) := by
    rw [key2]
    have hfac : ((∑ p ∈ primeWindow eps H, (1 / (p : ℝ)))
          + (H : ℝ) * ∑ p ∈ primeWindow eps H, (1 / ((p : ℕ) : ℝ) ^ 2))
        * (3 * (ω : ℝ) / (x : ℝ) / ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
        ≤ ((1 + 2 / (eps : ℝ) ^ 2) * ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)))
          * (3 * (ω : ℝ) / (x : ℝ) / ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith only [hHsq]) hSpos2
    have hmul : ((1 + 2 / (eps : ℝ) ^ 2) * ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)))
          * (3 * (ω : ℝ) / (x : ℝ) / ∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)
        ≤ (1 / 16) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ) := by
      have hCbound := hxbound
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (1 + 2 / (eps : ℝ) ^ 2))] at hCbound
      linarith only [mul_le_mul_of_nonneg_left hCbound
          (by positivity : (0 : ℝ) ≤ (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) / 16)]
    linarith [hfac, hmul]
  -- === slice 3 (boundary), the gate at 64 ===
  have hT3 : ((primeWindow eps H).card : ℝ) * ((h : ℝ) * |∫ m,
        (ArithmeticFunction.liouville (m + b) : ℝ)
          * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|)
      ≤ (1 / 32) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * ((H : ℝ) / (a : ℝ)) * (eps : ℝ) := by
    have hhR : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    have h64 : (eps : ℝ) * (a : ℝ) * (h : ℝ) * (64 * Real.log 4) ≤ c :=
      (le_div_iff₀ (by positivity)).mp hgate
    have hexp : (eps : ℝ) * (a : ℝ) * (h : ℝ) * (64 * Real.log 4)
          * (((H : ℝ) / (a : ℝ)) * (eps : ℝ) / 32)
        = 2 * Real.log 4 * ((eps : ℝ) ^ 2 * (H : ℝ)) * (h : ℝ) := by
      field_simp
      ring
    have hmul := mul_le_mul_of_nonneg_right h64
      (by positivity : (0 : ℝ) ≤ ((H : ℝ) / (a : ℝ)) * (eps : ℝ) / 32)
    rw [hexp] at hmul
    have hkey3' : 2 * Real.log 4 * ((eps : ℝ) ^ 2 * (H : ℝ)) * (h : ℝ)
        ≤ (1 / 32) * c * ((H : ℝ) / (a : ℝ)) * (eps : ℝ) := by linarith [hmul]
    calc ((primeWindow eps H).card : ℝ) * ((h : ℝ) * |∫ m,
            (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|)
        ≤ ((primeWindow eps H).card : ℝ) * ((h : ℝ) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habsX hhR) (Nat.cast_nonneg _)
      _ = ((primeWindow eps H).card : ℝ) * (h : ℝ) := by rw [mul_one]
      _ ≤ ((2 * Real.log 4) * ((eps : ℝ) ^ 2 * (H : ℝ) / Real.log (H : ℝ))) * (h : ℝ) :=
          mul_le_mul_of_nonneg_right hcard hhR
      _ = (2 * Real.log 4 * ((eps : ℝ) ^ 2 * (H : ℝ)) * (h : ℝ)) / Real.log H := by ring
      _ ≤ ((1 / 32) * c * ((H : ℝ) / (a : ℝ)) * (eps : ℝ)) / Real.log H := by gcongr
      _ = (1 / 32) * (c / Real.log H) * ((H : ℝ) / (a : ℝ)) * (eps : ℝ) := by ring
      _ ≤ (1 / 32) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * ((H : ℝ) / (a : ℝ))
            * (eps : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSP_lb (by norm_num)) (by positivity)) hepsR.le
  -- === slices 4 and 5 (the ±1 count and the two `+1` leftovers) ===
  have hHA_ge : (64 : ℝ) ≤ ((H : ℝ) / (a : ℝ)) * (eps : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ haPos]
    linarith [hcount]
  have hHA_12 : (12 : ℝ) ≤ (H : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ haPos]
    linarith only [haR, hcount, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (eps : ℝ)) hHR.le]
  have hslice4 : (∑ p ∈ primeWindow eps H, (1 / (p : ℝ)))
      ≤ (1 / 64) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * ((H : ℝ) / (a : ℝ)) * (eps : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hHA_ge hSPpos.le]
  have hslice5 : (3 / 16) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ)
      ≤ (1 / 64) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * ((H : ℝ) / (a : ℝ)) * (eps : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hHA_12
        (by positivity : (0 : ℝ) ≤ (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ) / 64)]
  -- === the div/floor comparisons for the class count ===
  have hdivR : ((H / a : ℕ) : ℝ) ≤ (H : ℝ) / (a : ℝ) := Nat.cast_div_le
  have hdivR2 : (H : ℝ) / (a : ℝ) < ((H / a : ℕ) : ℝ) + 1 := by
    have h1 : H < a * (H / a) + a := by
      have h2 : a * (H / a) + H % a = H := Nat.div_add_mod H a
      have h3 : H % a < a := Nat.mod_lt _ (by omega)
      omega
    have h4 : (H : ℝ) < (a : ℝ) * ((H / a : ℕ) : ℝ) + (a : ℝ) := by exact_mod_cast h1
    rw [div_lt_iff₀ haPos]
    linarith
  -- === the unfold and the assembly ===
  have hIF : (∫ m, fBridgeF_aff eps H a b h (liouvilleWindow H m) (residueWindow eps H m)
        ∂(logMeasureAff a x ω))
      = ∑ p ∈ primeWindow eps H, ∑ j ∈ Finset.range H,
          ∫ m, (if ((m + j + 1 : ℕ) : ZMod p) = 0
                  ∧ ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
            (ArithmeticFunction.liouville (m + j + 1) : ℝ)
              * (windowVal H (liouvilleWindow H m) (j + p * h) : ℝ)
            else 0) ∂(logMeasureAff a x ω) := by
    rw [IF_unfold_aff a b h eps H]
    exact Finset.sum_coe_sort (primeWindow eps H)
      (fun p => ∑ j ∈ Finset.range H, ∫ m, (if ((m + j + 1 : ℕ) : ZMod (p : ℕ)) = 0
        ∧ ((j + 1 : ℕ) : ZMod a) = (((p : ℕ) * b : ℕ) : ZMod a) then
        (ArithmeticFunction.liouville (m + j + 1) : ℝ)
          * (windowVal H (liouvilleWindow H m) (j + (p : ℕ) * h) : ℝ) else 0)
        ∂(logMeasureAff a x ω))
  have hMAINsplit : (∑ p ∈ primeWindow eps H, ((H : ℝ) / (a : ℝ)) / (p : ℝ)
        * (∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
            * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)))
      = (∑ p ∈ primeWindow eps H, ∑ j ∈ Finset.range H,
          (if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
            (1 / (p : ℝ)) * (∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)) else 0))
        + (∑ p ∈ primeWindow eps H,
            (((H : ℝ) / (a : ℝ))
              - (((Finset.range H).filter
                    (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a))).card : ℝ))
              * ((1 / (p : ℝ)) * (∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
                  * (ArithmeticFunction.liouville (m + b + h) : ℝ)
                    ∂(logMeasureAff a x ω)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have habs3 : ∀ u v w : ℝ, |u - (v + w)| ≤ |u - v| + |w| := by
    intro u v w
    have h1 := abs_sub_le u v (v + w)
    have h2 : |v - (v + w)| = |w| := by
      rw [show v - (v + w) = -w from by ring, abs_neg]
    linarith [h1, h2.le, h2.ge]
  have hterm : ∀ p ∈ primeWindow eps H, ∀ j ∈ Finset.range H,
      |(∫ m, (if ((m + j + 1 : ℕ) : ZMod p) = 0
                ∧ ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
          (ArithmeticFunction.liouville (m + j + 1) : ℝ)
            * (windowVal H (liouvilleWindow H m) (j + p * h) : ℝ) else 0)
          ∂(logMeasureAff a x ω))
        - (if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
            (1 / (p : ℝ)) * (∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)) else 0)|
      ≤ if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
          ((2 * Real.log p + 8) / ((p : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))
            + (1 / (p : ℝ) + (H : ℝ) / (p : ℝ) ^ 2)
                * (3 * (ω : ℝ) / (x : ℝ) / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)))
          + (if H ≤ j + p * h then (1 / (p : ℝ)) * |∫ m,
              (ArithmeticFunction.liouville (m + b) : ℝ)
                * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)| else 0)
        else 0 :=
    fun p hp j hj => per_term_aff a b h hh ha hblt eps H hx hω hωx hxωH p hp (hcop p hp) j
      (Finset.mem_range.mp hj)
  rw [hIF, hMAINsplit]
  refine le_trans (habs3 _ _ _) ?_
  have hE : |∑ p ∈ primeWindow eps H,
        (((H : ℝ) / (a : ℝ))
          - (((Finset.range H).filter
                (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a))).card : ℝ))
          * ((1 / (p : ℝ)) * (∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)))|
      ≤ ∑ p ∈ primeWindow eps H, (1 / (p : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp2 : 2 ≤ p := (prime_of_mem_primeWindow hp).two_le
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hge : ((H / a : ℕ) : ℝ)
        ≤ ((((Finset.range H).filter
              (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a))).card : ℕ) : ℝ) := by
      exact_mod_cast card_class_range_ge H a ha (((p * b : ℕ) : ZMod a))
    have hle : ((((Finset.range H).filter
              (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a))).card : ℕ) : ℝ)
        ≤ ((H / a : ℕ) : ℝ) + 1 := by
      exact_mod_cast card_class_range_le H a (((p * b : ℕ) : ZMod a))
    have hd1 : |((H : ℝ) / (a : ℝ))
        - ((((Finset.range H).filter
              (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a))).card : ℕ) : ℝ)|
        ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hdivR, hdivR2, hge, hle]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))]
    have hinvnn : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hinner : (1 / (p : ℝ)) * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
          * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|
        ≤ (1 / (p : ℝ)) * 1 := mul_le_mul_of_nonneg_left habsX hinvnn
    have hfin := mul_le_mul hd1 hinner (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
    calc |(H : ℝ) / (a : ℝ)
            - ((((Finset.range H).filter
                  (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a))).card : ℕ) : ℝ)|
          * ((1 / (p : ℝ)) * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|)
        ≤ 1 * ((1 / (p : ℝ)) * 1) := hfin
      _ = 1 / (p : ℝ) := by ring
  have hD : |(∑ p ∈ primeWindow eps H, ∑ j ∈ Finset.range H,
        ∫ m, (if ((m + j + 1 : ℕ) : ZMod p) = 0
                ∧ ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
          (ArithmeticFunction.liouville (m + j + 1) : ℝ)
            * (windowVal H (liouvilleWindow H m) (j + p * h) : ℝ)
          else 0) ∂(logMeasureAff a x ω))
      - (∑ p ∈ primeWindow eps H, ∑ j ∈ Finset.range H,
          (if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
            (1 / (p : ℝ)) * (∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω))
            else 0))|
      ≤ ((H : ℝ) / (a : ℝ) + 1)
          * ((1 / 8) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ)
            + (1 / 16) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ))
        + ((primeWindow eps H).card : ℝ) * ((h : ℝ) * |∫ m,
            (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|) := by
    rw [← Finset.sum_sub_distrib]
    have hcombine : ∀ p ∈ primeWindow eps H,
        (∑ j ∈ Finset.range H, ∫ m, (if ((m + j + 1 : ℕ) : ZMod p) = 0
              ∧ ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
            (ArithmeticFunction.liouville (m + j + 1) : ℝ)
              * (windowVal H (liouvilleWindow H m) (j + p * h) : ℝ)
            else 0) ∂(logMeasureAff a x ω))
          - (∑ j ∈ Finset.range H,
              (if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
                (1 / (p : ℝ)) * (∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
                  * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω))
                else 0))
        = ∑ j ∈ Finset.range H,
            ((∫ m, (if ((m + j + 1 : ℕ) : ZMod p) = 0
                  ∧ ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
                (ArithmeticFunction.liouville (m + j + 1) : ℝ)
                  * (windowVal H (liouvilleWindow H m) (j + p * h) : ℝ)
                else 0) ∂(logMeasureAff a x ω))
              - (if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
                  (1 / (p : ℝ)) * (∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
                    * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω))
                  else 0)) :=
      fun p _ => by rw [Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hcombine]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun p hp => Finset.abs_sum_le_sum_abs _ _)).trans ?_
    refine (Finset.sum_le_sum (fun p hp => Finset.sum_le_sum
      (fun j hj => hterm p hp j hj))).trans ?_
    have hper : ∀ p ∈ primeWindow eps H,
        (∑ j ∈ Finset.range H,
          (if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
            ((2 * Real.log p + 8) / ((p : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))
              + (1 / (p : ℝ) + (H : ℝ) / (p : ℝ) ^ 2)
                  * (3 * (ω : ℝ) / (x : ℝ) / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)))
            + (if H ≤ j + p * h then (1 / (p : ℝ)) * |∫ m,
                (ArithmeticFunction.liouville (m + b) : ℝ)
                  * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|
              else 0)
          else 0))
        ≤ ((H : ℝ) / (a : ℝ) + 1)
            * ((2 * Real.log p + 8) / ((p : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))
              + (1 / (p : ℝ) + (H : ℝ) / (p : ℝ) ^ 2)
                  * (3 * (ω : ℝ) / (x : ℝ) / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)))
          + (h : ℝ) * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)| := by
      intro p hp
      have hp2 : 2 ≤ p := (prime_of_mem_primeWindow hp).two_le
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hBnn : (0 : ℝ)
          ≤ (2 * Real.log p + 8) / ((p : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))
            + (1 / (p : ℝ) + (H : ℝ) / (p : ℝ) ^ 2)
                * (3 * (ω : ℝ) / (x : ℝ) / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)) := by
        apply add_nonneg
        · exact div_nonneg (by linarith) (by positivity)
        · exact mul_nonneg (by positivity) (by positivity)
      have hsp : ∀ j : ℕ,
          (if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
            ((2 * Real.log p + 8) / ((p : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))
              + (1 / (p : ℝ) + (H : ℝ) / (p : ℝ) ^ 2)
                  * (3 * (ω : ℝ) / (x : ℝ) / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)))
            + (if H ≤ j + p * h then (1 / (p : ℝ)) * |∫ m,
                (ArithmeticFunction.liouville (m + b) : ℝ)
                  * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|
              else 0)
          else 0)
          = (if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
              ((2 * Real.log p + 8) / ((p : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))
                + (1 / (p : ℝ) + (H : ℝ) / (p : ℝ) ^ 2)
                    * (3 * (ω : ℝ) / (x : ℝ) / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)))
            else 0)
            + (if (((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) ∧ H ≤ j + p * h) then
                (1 / (p : ℝ)) * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
                  * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|
              else 0) := by
        intro j
        by_cases hF : ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a)
        · by_cases hQ : H ≤ j + p * h
          · rw [if_pos hF, if_pos hQ, if_pos hF, if_pos (And.intro hF hQ)]
          · rw [if_pos hF, if_neg hQ, if_pos hF, if_neg (fun hc => hQ hc.2)]
        · rw [if_neg hF, if_neg hF, if_neg (fun hc => hF hc.1), add_zero]
      rw [Finset.sum_congr rfl (fun j _ => hsp j), Finset.sum_add_distrib]
      have hA1 : (∑ j ∈ Finset.range H,
            (if ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) then
              ((2 * Real.log p + 8) / ((p : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))
                + (1 / (p : ℝ) + (H : ℝ) / (p : ℝ) ^ 2)
                    * (3 * (ω : ℝ) / (x : ℝ) / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹)))
            else 0))
          ≤ ((H : ℝ) / (a : ℝ) + 1)
              * ((2 * Real.log p + 8) / ((p : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))
                + (1 / (p : ℝ) + (H : ℝ) / (p : ℝ) ^ 2)
                    * (3 * (ω : ℝ) / (x : ℝ)
                        / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hBnn
        have hcle : ((((Finset.range H).filter
              (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a))).card : ℕ) : ℝ)
            ≤ ((H / a : ℕ) : ℝ) + 1 := by
          exact_mod_cast card_class_range_le H a (((p * b : ℕ) : ZMod a))
        linarith [hdivR, hcle]
      have hA2 : (∑ j ∈ Finset.range H,
            (if (((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a) ∧ H ≤ j + p * h) then
              (1 / (p : ℝ)) * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
                * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|
            else 0))
          ≤ (h : ℝ) * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)| := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcb : ((((Finset.range H).filter
              (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a)
                ∧ H ≤ j + p * h)).card : ℕ) : ℝ) ≤ (p : ℝ) * (h : ℝ) := by
          have hnat := card_class_boundary_le H a (p * h) (((p * b : ℕ) : ZMod a))
          calc ((((Finset.range H).filter
                (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a)
                  ∧ H ≤ j + p * h)).card : ℕ) : ℝ)
              ≤ ((p * h : ℕ) : ℝ) := by exact_mod_cast hnat
            _ = (p : ℝ) * (h : ℝ) := by push_cast; ring
        calc ((((Finset.range H).filter
                (fun j : ℕ => ((j + 1 : ℕ) : ZMod a) = ((p * b : ℕ) : ZMod a)
                  ∧ H ≤ j + p * h)).card : ℕ) : ℝ)
              * ((1 / (p : ℝ)) * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
                  * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|)
            ≤ ((p : ℝ) * (h : ℝ))
              * ((1 / (p : ℝ)) * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
                  * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|) :=
              mul_le_mul_of_nonneg_right hcb (by positivity)
          _ = (h : ℝ) * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
                * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)| := by
              field_simp
      linarith [hA1, hA2]
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hBsum : (∑ p ∈ primeWindow eps H,
          ((2 * Real.log p + 8) / ((p : ℝ) * (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))
            + (1 / (p : ℝ) + (H : ℝ) / (p : ℝ) ^ 2)
                * (3 * (ω : ℝ) / (x : ℝ) / (∑ n ∈ Finset.Ioc (x / ω) x, (n : ℝ)⁻¹))))
        ≤ (1 / 8) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ)
          + (1 / 16) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * (eps : ℝ) := by
      rw [Finset.sum_add_distrib]
      linarith [hsum1, hsum2]
    have hHA1 : (0 : ℝ) ≤ (H : ℝ) / (a : ℝ) + 1 := by positivity
    linarith [mul_le_mul_of_nonneg_left hBsum hHA1]
  linarith [hD, hE, hT3, hslice4, hslice5]
end
end Salt.Entropy.Chowla

namespace Salt.Entropy.Chowla
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
/-- **⟦STANDOFF TWIN⟧** `hreduce_holds_final_aff` (`Salt/Entropy/Chowla/StrideReduce.lean:1340`):
its statement under the three standoff binders, its proof verbatim with `hbudget_holds_aff` replaced
by its twin. -/
theorem hreduce_holds_final_aff_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) :
    ∃ c : ℝ, 0 < c ∧ 1 / 4 ≤ c ∧ ∃ H₀ : ℕ, ∀ (a b h : ℕ) (eps : ℚ) (H x ω : ℕ),
      0 < h → 1 ≤ a → b < a → Nat.Coprime a (PH eps H) →
      2 ≤ x → 2 ≤ ω → ω ≤ x → 0 < eps → (eps : ℝ) ^ 2 ≤ 1 →
      3 ≤ H → 1 ≤ Real.log H → (4 : ℝ) ≤ (eps : ℝ) ^ 2 * (H : ℝ) →
      Real.sqrt (H : ℝ) ≤ (eps : ℝ) ^ 2 * (H : ℝ) / 2 →
      H₀ ≤ H →
      (eps : ℝ) * (a : ℝ) * (h : ℝ) ≤ c / (64 * Real.log 4) →
      (64 : ℝ) * (a : ℝ) ≤ (eps : ℝ) * (H : ℝ) →
      (16 / (eps : ℝ)) * Real.log ((eps : ℝ) ^ 2 * (H : ℝ)) + 64 / (eps : ℝ) + 1 ≤ Real.log ω →
      (ω : ℝ) * (H : ℝ) + 48 * (ω : ℝ) * (1 + 2 / (eps : ℝ) ^ 2) / (eps : ℝ) ≤ (x : ℝ) →
      (eps : ℝ) / 2 ≤ |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
          * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)| →
      (1 / 2) * (∑ p ∈ primeWindow eps H, (1 / (p : ℝ))) * ((H : ℝ) / (a : ℝ))
          * |∫ m, (ArithmeticFunction.liouville (m + b) : ℝ)
              * (ArithmeticFunction.liouville (m + b + h) : ℝ) ∂(logMeasureAff a x ω)|
        ≤ |∫ m, fBridgeF_aff eps H a b h (liouvilleWindow H m) (residueWindow eps H m)
            ∂(logMeasureAff a x ω)| := by
  obtain ⟨c, hc, hcge, H₀, hbud⟩ := (hbudget_holds_aff_of_standoff hcS hSieg)
  refine ⟨c, hc, hcge, H₀, ?_⟩
  intro a b h eps H x ω hh ha hblt hcop hx hω hωx heps hepssq hH3 hlogH hH4 hsqrt hH0
    hgate hcount hωbig hxbig hseed
  exact hreduce_holds_aff a b h eps H hseed
    (hbud a b h eps H x ω hh ha hblt hcop hx hω hωx heps hepssq hH3 hlogH hH4 hsqrt hH0
      hgate hcount hωbig hxbig)
end
end Salt.Entropy.Chowla

namespace Salt.Entropy.Chowla
noncomputable section
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
open Salt.TwinBar
/-- **⟦STANDOFF TWIN⟧** `log_chowla_aff_of_door_at_regime_uncapped`
(`Salt/MR/StrideSupplyAllStrides.lean:100`): its statement under the three standoff binders, its
proof verbatim with `hreduce_holds_final_aff` · `primeWindow_sum_inv_ge_bounded` replaced by their
twins. -/
theorem log_chowla_aff_of_door_at_regime_uncapped_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (a h : ℕ) (ha : 0 < a) (hh : 0 < h) :
    ∃ A₁ : ℝ, 162 ≤ A₁ ∧
      ∀ b : ℕ, b < a → Nat.gcd (b + h) a ∣ h →
      ∀ Ra : ChowlaRegimeAff, Ra.a = a → Ra.b = b →
        Ra.eps = 1 / (500 * ((a * h : ℕ) : ℚ)) → flatDesignBase A₁ ≤ Ra.Hlo →
        ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ 1 / (838400 * ((a * h : ℕ) : ℝ) ^ 2) →
          MRTUniformityXiL2AffW h Ra ρ' → ¬ logChowlaFailsAff a b h Ra.eps Ra.x Ra.ω := by
  -- ⟦(1) THE LEAVES⟧ both are `b`-free by their statements, so they are obtained before the
  -- class; the circle slot depends on `b` and `hgcd` and is obtained after `intro b`
  obtain ⟨cE, hcE, hcEge, H₀red, hred⟩ := (hreduce_holds_final_aff_of_standoff hcS hSieg)
  obtain ⟨cD3, hcD3, hcD3ge, H₀D3, hD3⟩ := (primeWindow_sum_inv_ge_bounded_of_standoff hcS hSieg)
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
  -- ⟦(2)–(3) THE PIN, THE DESIGN CONSTANT AND THE ONE `b`-FREE THRESHOLD `A₁`⟧
  obtain ⟨ε₀, hε₀def⟩ : ∃ q : ℚ, q = 1 / (500 * ((a * h : ℕ) : ℚ)) := ⟨_, rfl⟩
  obtain ⟨β', hβ'def⟩ : ∃ r : ℝ, r = cD3 / (a : ℝ) * (ε₀ : ℝ) / (144 * Real.log 4) := ⟨_, rfl⟩
  have h32 : (3.2 : ℝ) = 16 / 5 := by norm_num
  obtain ⟨A₁, hA₁def⟩ : ∃ r : ℝ, r = max 162 (max
      (Real.exp (budgetX (ε₀ : ℝ) β'))
      (Real.log (Real.log ((max H₀red H₀D3 : ℕ) : ℝ)))) := ⟨_, rfl⟩
  have hA₁162 : (162 : ℝ) ≤ A₁ := by rw [hA₁def]; exact le_max_left _ _
  -- ⟦(4) ⟦REPLACED⟧ the crown call is DELETED — the regime arrives through the binders, and the
  -- two facts that step produced are read off `A₁`'s own `max`
  have hXA₁ : Real.exp (budgetX (ε₀ : ℝ) β') ≤ 3.2 * A₁ := by
    have h1 : Real.exp (budgetX (ε₀ : ℝ) β') ≤ A₁ := by
      rw [hA₁def]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [h32]; linarith
  have hnatA₁ : Real.log (Real.log ((max H₀red H₀D3 : ℕ) : ℝ)) ≤ 3.2 * A₁ := by
    have h1 : Real.log (Real.log ((max H₀red H₀D3 : ℕ) : ℝ)) ≤ A₁ := by
      rw [hA₁def]; exact (le_max_right _ _).trans (le_max_right _ _)
    rw [h32]; linarith
  -- ⟦THE PIN'S NUMERALS⟧ the `b`-free and circle-free half
  have herR : (ε₀ : ℝ) = 1 / (500 * ((a * h : ℕ) : ℝ)) := by
    rw [hε₀def]; push_cast; ring
  have herpos : (0 : ℝ) < (ε₀ : ℝ) := by rw [herR]; positivity
  have herk : (ε₀ : ℝ) * ((a * h : ℕ) : ℝ) = 1 / 500 := by rw [herR]; field_simp
  have herah : (ε₀ : ℝ) * ((a : ℝ) * (h : ℝ)) = 1 / 500 := by rw [← hkeq]; exact herk
  have her500 : (ε₀ : ℝ) ≤ 1 / 500 := by
    rw [herR]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have her32 : (ε₀ : ℝ) ≤ 1 / 32 := by linarith
  have herhalf : (ε₀ : ℝ) ≤ 1 / 2 := by linarith
  have hepsa : (ε₀ : ℝ) * (a : ℝ) ≤ 1 / 500 := by
    nlinarith [herah, mul_nonneg (mul_pos herpos haR).le (by linarith : (0:ℝ) ≤ (h:ℝ) - 1)]
  -- the reduce's GATE, at `64` (not `32`)
  have hεcE : (ε₀ : ℝ) * (a : ℝ) * (h : ℝ) ≤ cE / (64 * Real.log 4) := by
    rw [show (ε₀ : ℝ) * (a : ℝ) * (h : ℝ) = (ε₀ : ℝ) * ((a : ℝ) * (h : ℝ)) by ring, herah,
      le_div_iff₀ (by positivity), hlog4eq]
    linarith
  have hε_D3 : (ε₀ : ℝ) ≤ cD3 / (a : ℝ) / 16 := by
    rw [div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) * 16)]
    have hrw : (ε₀ : ℝ) * ((a : ℝ) * 16) = 16 * ((ε₀ : ℝ) * (a : ℝ)) := by ring
    rw [hrw]; linarith
  refine ⟨A₁, hA₁162, ?_⟩
  -- ⟦THE CLASS⟧ and the circle slot at it (the only `b`-dependent leaf)
  intro b hba hgcd Ra hRa hRb hReps hHloB
  obtain ⟨C, hC, hCcap, hcm'⟩ :=
    circle_method_estimate_sq_bounded_aff a b h ha hh hgcd (2 * Real.log 4) (by positivity)
  -- the cap read: `C ≤ 6.55·h` (`log 4 = 2·log 2 < 1.3863`)
  have hCnum : C ≤ (h : ℝ) * (655 / 100) := by
    refine le_trans hCcap ?_
    have hb : (1 : ℝ) + 2 * (2 * Real.log 4) ≤ 655 / 100 := by rw [hlog4eq]; linarith
    exact mul_le_mul_of_nonneg_left hb hhR.le
  have hε_D3C : (ε₀ : ℝ) ≤ cD3 / (a : ℝ) / (16 * C) := by
    rw [div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) * (16 * C))]
    have hrw : (ε₀ : ℝ) * ((a : ℝ) * (16 * C)) = 16 * C * ((ε₀ : ℝ) * (a : ℝ)) := by ring
    rw [hrw]
    have hstep : 16 * C * ((ε₀ : ℝ) * (a : ℝ))
        ≤ 16 * ((h : ℝ) * (655 / 100)) * ((ε₀ : ℝ) * (a : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_pos herpos haR).le
      linarith
    have heq2 : 16 * ((h : ℝ) * (655 / 100)) * ((ε₀ : ℝ) * (a : ℝ))
        = (1048 / 10) * ((ε₀ : ℝ) * ((a : ℝ) * (h : ℝ))) := by ring
    rw [heq2, herah] at hstep
    linarith
  -- ⟦(5) THE GRADE FLOOR⟧ the road's re-mint at `k = a·h`, exact at zero slack; here it turns
  -- the statement's own floor `ρ' ≤ 1/(838400·k²)` into the budget's strict cap
  have hc₀pos : (0 : ℝ) < cD3 / (a : ℝ) / (16 * C) :=
    div_pos (div_pos hcD3 haR) (mul_pos (by norm_num) hC)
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
      ≤ cD3 / (a : ℝ) / (16 * C) * (ε₀ : ℝ) / 4 := by
    have hstep : (1 : ℝ) / (838400 * ((a * h : ℕ) : ℝ) ^ 2)
        = (5 : ℝ) / (2096 * ((a * h : ℕ) : ℝ))
            * (1 / (500 * ((a * h : ℕ) : ℝ))) / 4 := by
      field_simp; ring
    rw [hstep, herR]
    have hpos : (0 : ℝ) < 1 / (500 * ((a * h : ℕ) : ℝ)) := by positivity
    gcongr
  intro ρ' _hρ'pos hρ' hdoor hfail
  have hRe : Ra.eps = ε₀ := hReps.trans hε₀def.symm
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
    le_trans (le_trans (nat_le_flatDesignBase (max H₀red H₀D3) A₁ hnatA₁) hHloB) hlo'
  have hepscR : (Ra.eps : ℝ) * (Ra.a : ℝ) * (h : ℝ) ≤ cE / (64 * Real.log 4) := by
    rw [hRe, hRa]; exact hεcE
  -- the COUNT slack `64·a ≤ ε·H`, paid by the regime's own coprimality floor and `ε ≤ 1/32`
  have hcopR : ((Ra.a : ℕ) : ℝ) ≤ (Ra.eps : ℝ) ^ 2 * ((Ra.Hlo : ℕ) : ℝ) / 2 := by
    exact_mod_cast Ra.hcoprime
  have hHloRR : ((Ra.Hlo : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hlo'
  have hcountR : (64 : ℝ) * (Ra.a : ℝ) ≤ (Ra.eps : ℝ) * (H : ℝ) := by
    rw [hRe] at hcopR ⊢
    have hEHnn : (0 : ℝ) ≤ (ε₀ : ℝ) * (H : ℝ) := mul_nonneg herpos.le (Nat.cast_nonneg H)
    have h1 : (Ra.a : ℝ) ≤ (ε₀ : ℝ) ^ 2 * (H : ℝ) / 2 := by
      have hmono : (ε₀ : ℝ) ^ 2 * ((Ra.Hlo : ℕ) : ℝ) ≤ (ε₀ : ℝ) ^ 2 * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hHloRR (sq_nonneg _)
      linarith only [hcopR, hmono]
    have h2 : (ε₀ : ℝ) ^ 2 * (H : ℝ) ≤ (1 / 32) * ((ε₀ : ℝ) * (H : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_right her32 hEHnn
      have h4 : (ε₀ : ℝ) ^ 2 * (H : ℝ) = (ε₀ : ℝ) * ((ε₀ : ℝ) * (H : ℝ)) := by ring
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
        (cD3 / (a : ℝ) * (Ra.eps : ℝ) / (144 * Real.log 4))) ≤ 3.2 * A₁ := by
      rw [hRe, ← hβ'def]; exact hXA₁
    exact le_trans (budgetFloor_le_flatDesignBase _ _ A₁ hX) (le_trans hHloB hlo')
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
    have hp : (0 : ℝ) < cD3 / (a : ℝ) / (16 * C) * (ε₀ : ℝ) := mul_pos hc₀pos herpos
    linarith only [hρ', hδ₀ge, hp]
  -- ⟦(8) THE CORE⟧
  exact spine_False_core_xi_sq_aff h hh Ra hblt hdoor cE hcE H₀red hredR cD3 hcD3 H₀D3 hD3
    C hC hcmR H hdvd hlo hhi hH₀ hepscR hcountR t g
    ((H : ℝ) / (Real.log H * Real.log (Real.log (Real.log H)))) (cD3 / (a : ℝ) / (16 * C))
    ht hg hgle hI hbudget1 hbudget2 hfailR
end
end Salt.Entropy.Chowla

namespace Salt.MR
noncomputable section
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
open Salt.TwinBar
/-- **⟦STANDOFF TWIN⟧** `s4ArrowUncapped_holds` (`Salt/MR/StrideSupplyAllStrides.lean:323`): its
statement under the three standoff binders, its proof verbatim with
`log_chowla_aff_of_door_at_regime_uncapped` replaced by its twin. -/
theorem s4ArrowUncapped_holds_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) : S4ArrowUncapped :=
  fun a h ha hh => (log_chowla_aff_of_door_at_regime_uncapped_of_standoff hcS hSieg) a h ha hh
end
end Salt.MR

namespace Salt.MR
noncomputable section
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
open Salt.TwinBar
/-- **⟦STANDOFF TWIN⟧** `strideSupplyAllStridesW_holds` (`Salt/MR/StrideSupplyAllStrides.lean:327`):
its statement under the three standoff binders, its proof verbatim with
`strideSupplyAllStridesW_of_arrow` · `s4ArrowUncapped_holds` replaced by their twins. -/
theorem strideSupplyAllStridesW_holds_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) : StrideSupplyAllStridesW :=
  (strideSupplyAllStridesW_of_arrow_of_standoff hcS hSieg)
      (s4ArrowUncapped_holds_of_standoff hcS hSieg)
end
end Salt.MR

namespace Salt.MR
noncomputable section
open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla
open Salt.TwinBar
/-- **⟦STANDOFF TWIN⟧** `twinLogWeight_support_infinite_all_P`
(`Salt/MR/StrideSupplyAllStrides.lean:359`): its statement under the three standoff binders, its
proof verbatim with `strideSupplyAllStridesW_holds` replaced by its twin. -/
theorem twinLogWeight_support_infinite_all_P_of_standoff {cS : ℝ} (hcS : 0 < cS)
    (hSieg : Salt.SW.NoSiegelZerosAt cS) (P : ℕ) (hP : 0 < P) :
    {n : ℕ | twinLogWeight P n ≠ 0}.Infinite :=
  twinLogWeight_support_infinite_of_supply (strideSupplyAllStridesW_holds_of_standoff hcS hSieg) P
      hP
end
end Salt.MR

open Salt.SW.StandoffCert

-- T: the targets must exist here, or every NOT-REACHED below is vacuous.
#assert_targets_exist

-- P+ (the instrument must see the reach it exists to see).
#assert_reaches Salt.MR.strideDoorAllGradesW_holds Salt.SW.siegel_theorem
#assert_reaches Salt.MR.strideSupplyAllStridesW_holds Salt.SW.siegel_theorem
#assert_reaches Salt.MR.twinLogWeight_support_infinite_all_P Salt.SW.siegel_theorem

-- THE CERTIFICATES.
#assert_not_reaches Salt.MR.flat_v7_generic_h_Z_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.flat_v7_generic_h_Z_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.flat_v7_generic_h_Z_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.m4_hcap_at_door_perBlock_LH_gk_bounded_khoist_cs_L_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.m4_hcap_at_door_perBlock_LH_gk_bounded_khoist_cs_L_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.m4_hcap_at_door_perBlock_LH_gk_bounded_khoist_cs_L_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_cs_L_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_cs_L_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_cs_L_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches
    Salt.MR.s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_L_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches
    Salt.MR.s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_L_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches
    Salt.MR.s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_L_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.flat_kswin_generic_h_Z_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.flat_kswin_generic_h_Z_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.flat_kswin_generic_h_Z_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.flat_chain_generic_h_Z_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.flat_chain_generic_h_Z_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.flat_chain_generic_h_Z_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.strideDoorAllGradesW_holds_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.strideDoorAllGradesW_holds_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.strideDoorAllGradesW_holds_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.strideSupplyAllStridesW_of_arrow_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.strideSupplyAllStridesW_of_arrow_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.strideSupplyAllStridesW_of_arrow_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.Entropy.Chowla.hbudget_holds_aff_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.Entropy.Chowla.hbudget_holds_aff_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.Entropy.Chowla.hbudget_holds_aff_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.Entropy.Chowla.hreduce_holds_final_aff_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.Entropy.Chowla.hreduce_holds_final_aff_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.Entropy.Chowla.hreduce_holds_final_aff_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_at_regime_uncapped_of_standoff
  Salt.SW.siegel_theorem
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_at_regime_uncapped_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.Entropy.Chowla.log_chowla_aff_of_door_at_regime_uncapped_of_standoff
  Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.s4ArrowUncapped_holds_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.s4ArrowUncapped_holds_of_standoff Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.s4ArrowUncapped_holds_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.strideSupplyAllStridesW_holds_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.strideSupplyAllStridesW_holds_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.strideSupplyAllStridesW_holds_of_standoff Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.MR.twinLogWeight_support_infinite_all_P_of_standoff Salt.SW.siegel_theorem
#assert_not_reaches Salt.MR.twinLogWeight_support_infinite_all_P_of_standoff
  Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.MR.twinLogWeight_support_infinite_all_P_of_standoff Salt.SW.L1_lower_siegel

-- TOKEN CHECK: each conclusion is the landed statement.
#assert_conclusion_is Salt.MR.flat_v7_generic_h_Z_of_standoff 3 Salt.MR.flat_v7_generic_h_Z
#assert_conclusion_is Salt.MR.m4_hcap_at_door_perBlock_LH_gk_bounded_khoist_cs_L_of_standoff 3
  Salt.MR.m4_hcap_at_door_perBlock_LH_gk_bounded_khoist_cs_L
#assert_conclusion_is Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_cs_L_of_standoff 3
  Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist_cs_L
#assert_conclusion_is
    Salt.MR.s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_L_of_standoff 3
  Salt.MR.s15_crossing_supplied_LH_gk_ceiling_sharpT0_khoist_csfree_kswin_L
#assert_conclusion_is Salt.MR.flat_kswin_generic_h_Z_of_standoff 3 Salt.MR.flat_kswin_generic_h_Z
#assert_conclusion_is Salt.MR.flat_chain_generic_h_Z_of_standoff 3 Salt.MR.flat_chain_generic_h_Z
#assert_conclusion_is Salt.MR.strideDoorAllGradesW_holds_of_standoff 3
  Salt.MR.strideDoorAllGradesW_holds
#assert_conclusion_is Salt.MR.strideSupplyAllStridesW_of_arrow_of_standoff 3
  Salt.MR.strideSupplyAllStridesW_of_arrow
#assert_conclusion_is Salt.Entropy.Chowla.hbudget_holds_aff_of_standoff 3
  Salt.Entropy.Chowla.hbudget_holds_aff
#assert_conclusion_is Salt.Entropy.Chowla.hreduce_holds_final_aff_of_standoff 3
  Salt.Entropy.Chowla.hreduce_holds_final_aff
#assert_conclusion_is Salt.Entropy.Chowla.log_chowla_aff_of_door_at_regime_uncapped_of_standoff 3
  Salt.Entropy.Chowla.log_chowla_aff_of_door_at_regime_uncapped
#assert_conclusion_is Salt.MR.s4ArrowUncapped_holds_of_standoff 3 Salt.MR.s4ArrowUncapped_holds
#assert_conclusion_is Salt.MR.strideSupplyAllStridesW_holds_of_standoff 3
  Salt.MR.strideSupplyAllStridesW_holds
#assert_conclusion_is Salt.MR.twinLogWeight_support_infinite_all_P_of_standoff 3
  Salt.MR.twinLogWeight_support_infinite_all_P
