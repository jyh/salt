/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Goldbach.Base
import Salt.Goldbach.WeightWindow
import Salt.Goldbach.Residue
import Salt.Goldbach.Density
import Salt.Goldbach.A1
import Salt.Goldbach.A1W
import Salt.Goldbach.A2W
import Salt.Goldbach.Switch
import Salt.Goldbach.SwitchBV
import Salt.Goldbach.Band
import Salt.Goldbach.Count
import Salt.Goldbach.WindowSW
import Salt.Goldbach.PiUpper
import Salt.Goldbach.BandIdent
import Salt.Goldbach.CountFinal
import Salt.Goldbach.SW2
import Salt.Goldbach.PDiag
import Salt.Goldbach.Op
import Salt.Goldbach.Omega
import Salt.Goldbach.Op2
import Salt.Goldbach.Price
import Salt.Goldbach.PriceClose
import Salt.Goldbach.Agg
import Salt.Goldbach.Agg2
import Salt.Goldbach.BoxRows
import Salt.Goldbach.D0Win
import Salt.Goldbach.BoxRows2
import Salt.Goldbach.D0Win2
import Salt.Goldbach.BoxRows3
import Salt.Goldbach.BandEng
import Salt.Goldbach.RowsLive
import Salt.Goldbach.DSplit
import Salt.Goldbach.RowsWide
import Salt.Goldbach.GeoSum
import Salt.Goldbach.GeoSum2
import Salt.Goldbach.OpPlumb
import Salt.Goldbach.Tail
import Salt.Goldbach.Tail2
import Salt.Goldbach.Glue
import Salt.Goldbach.Final
import Salt.Goldbach.Final2
import Salt.Goldbach.BandPrice
import Salt.Goldbach.BandPrice2
import Salt.Goldbach.BandWin
import Salt.Goldbach.BandWin2
import Salt.Goldbach.KerrY
import Salt.Goldbach.Surv
import Salt.Goldbach.BandClose
import Salt.Goldbach.BandClose2
import Salt.Goldbach.BandRows
import Salt.Goldbach.BandRows2
import Salt.Goldbach.Close
import Salt.Goldbach.KerrY2
import Salt.Goldbach.Asm
import Salt.Goldbach.Asm2
import Salt.Goldbach.Asm3
import Salt.Goldbach.Asm4
import Salt.Goldbach.Asm5
import Salt.Goldbach.Asm6
import Salt.Goldbach.Ledger
import Salt.Goldbach.Ledger2
import Salt.Goldbach.Ledger3
import Salt.Goldbach.ChenGoldbach
import Salt.Goldbach.SiegelFree
import Salt.Goldbach.FreeWitnesses
import Salt.Tactic.AuditAxioms

/-!
# The Goldbach rung (`chen_goldbach`) — aggregate import

Sprint Q1 (full in-sprint, JYH-ratified 29a9a68): Chen's second theorem —
every sufficiently large even `N` is `p + P₂`. Design:
`docs/exploration/q1-design.md` (frozen statement D0, waves W0–W4,
post-gate corrections). The reuse contract (D1): the 2A backbone imports
unchanged; wave files are new siblings under `Salt/Goldbach/`. This
aggregator is HOUSE-OWNED: executors never edit it; each wave landing is
wired here at its ceremony.
-/

-- Build-time axiom audit: a stray axiom in the Goldbach rung fails
-- `lake build` here.
open Salt.Tactic in
#audit_axioms Salt.Goldbach.window_two_thirds_lt
  Salt.Goldbach.card_window_dvd_le Salt.Goldbach.stripSum_le
  Salt.Goldbach.exists_crt_finset Salt.Goldbach.goldbach_residue_witness
  Salt.Goldbach.crtClassG_modEq_left Salt.Goldbach.crtClassG_modEq_right
  Salt.Goldbach.crtClassG_coprime Salt.Goldbach.crt_class_coprimeG
  Salt.Goldbach.goldPs_squarefree Salt.Goldbach.goldPs_primeFactors
  Salt.Goldbach.goldPs_coprime_N Salt.Goldbach.coprime_of_dvd_goldPs
  Salt.Goldbach.goldPs_odd Salt.Goldbach.goldPs_primeFactors_facts
  Salt.Goldbach.coprime_mod_of_coprime Salt.Goldbach.crtClass_coprime_gold
  Salt.Goldbach.card_primesInWindow_dvd_le
  Salt.Goldbach.punctured_correction_le
  Salt.Goldbach.window_prod_upper_punctured
  Salt.Goldbach.exp_correction_le Salt.Goldbach.exp_correction_le_op
  Salt.Goldbach.window_prod_upper_punctured_folded
  Salt.Goldbach.goldPs_nu_eq Salt.Goldbach.goldPs_hnu
  Salt.Goldbach.gold_A1_lower Salt.Goldbach.gold_A1_lower_B
  Salt.Goldbach.goldBVSum Salt.Goldbach.W_goldA1_ge
  Salt.Goldbach.gold_A1_lower_W Salt.Goldbach.gold_A1_lower_B_W
  Salt.Goldbach.goldRosserRemainderW_le_split Salt.Goldbach.goldBVSum_W
  Salt.Goldbach.gold_A2_per_prime_W
  Salt.Goldbach.goldRosserRemainderW2_le_split
  Salt.Goldbach.goldA2_hBVagg_W Salt.Goldbach.goldA2W_rem_eq
  Salt.Goldbach.goldApSumW_eq_psiAP
  Salt.Goldbach.goldTripleSum_eq_card Salt.Goldbach.gold_switch_upper_B
  Salt.Goldbach.gold_block_switch_upper_B_W
  Salt.Goldbach.gold_mainA3_of_hBVswitch
  Salt.Goldbach.goldSwitchSieveW_W_eq
  Salt.Goldbach.goldBlockSwitchSieveW_maxDepth_eq
  Salt.Goldbach.goldSwitchSieve_multSum_eq_apCount
  Salt.Goldbach.goldSwitchSieve_rem_split
  Salt.Goldbach.gold_hBVswitch_of_generalBV Salt.Goldbach.gold_memClassG
  Salt.Goldbach.goldBlockMultSumW_eq_apCount
  Salt.Goldbach.goldBlockSwitchSieveW_rem_split
  Salt.Goldbach.gold_hBVblocksW_of_generalBV
  Salt.Goldbach.gold_nonunit_forces_fst_dvd Salt.Goldbach.gold_hCE_at_op
  Salt.Goldbach.norm_goldSemiprimeBlockInd_le_one
  Salt.Goldbach.gold_switch_coprime_N
  Salt.Goldbach.gold_dvd_sub_of_resG Salt.Goldbach.gold_diag_residue_crumb
  Salt.Goldbach.goldCard_le_pairSum Salt.Goldbach.goldTripleSum_le_pairSum
  Salt.Goldbach.goldBlockBox_windowed_pair_card
  Salt.Goldbach.goldBlockBox_windowDisc_eq_res
  Salt.Goldbach.goldBlockBox_windowDisc_eq_res_annulus
  Salt.Goldbach.goldWindowDisc_le_annulus_sum
  Salt.Goldbach.goldBlockBoxHonestDisc_eq_carrier
  Salt.Goldbach.goldBoxHonestDisc_le_annulus_sum
  Salt.Goldbach.goldPerPair_pi_upper
  Salt.Goldbach.goldLowRect_eq Salt.Goldbach.goldSymRect_eq
  Salt.Goldbach.goldLowRect_windowDisc_eq
  Salt.Goldbach.goldSymRect_windowDisc_eq
  Salt.Goldbach.goldBandCard_split Salt.Goldbach.goldSymCard_two_mul
  Salt.Goldbach.goldBandDiagCount_le Salt.Goldbach.goldBandDiscW_eq_three
  Salt.Goldbach.goldBandLowDisc_le_annulus_sum
  Salt.Goldbach.goldBandSymRectDisc_le_annulus_sum
  Salt.Goldbach.goldBandLowDisc_eq_carrier
  Salt.Goldbach.goldTripleSum_le_cbar_final
  Salt.Goldbach.goldCount_bound_uniformK
  Salt.Goldbach.gold_hBlockW_of_window_prices Salt.Goldbach.gold_hNum_at_opW
  Salt.Goldbach.gold_PloW_sym_of_box_disc
  Salt.Goldbach.gold_PloW_low_of_box_disc
  Salt.Goldbach.gold_bandDiscW_le_three_pieces_diag
  Salt.Goldbach.goldBlockHonestDiscW_eq_sum_pieces
  Salt.Goldbach.goldBlockBoxHonestDisc_split_m
  Salt.Goldbach.goldBlockResCountM_eq_sum_pieces
  Salt.Goldbach.gold_hBVblocksW_discharge'
  Salt.Goldbach.gold_diagAggW_le_honest Salt.Goldbach.gold_PloW_honest
  Salt.Goldbach.goldDiagPairSet_card_le
  Salt.Goldbach.sum_goldDiagTotal_le_goldDiagPairSet
  Salt.Goldbach.gold_op_Zpow9 Salt.Goldbach.gold_op_residue
  Salt.Goldbach.gold_a12_hBV_A1 Salt.Goldbach.gold_a12_hA1
  Salt.Goldbach.gold_op_count_rows Salt.Goldbach.gold_op_hCE
  Salt.Goldbach.gold_opQ_squarefree Salt.Goldbach.gold_opQ_even
  Salt.Goldbach.gold_opQ_coprime_P
  Salt.Goldbach.goldOmegaPrimeSum_decomp Salt.Goldbach.goldA2W_hcoef
  Salt.Goldbach.gold_a12_hBV_A2 Salt.Goldbach.gold_a12_hA2
  Salt.Goldbach.gold_op_Yhalf Salt.Goldbach.gold_factors_ge_z_of_sift
  Salt.Goldbach.goldOpP_pfull
  Salt.Goldbach.gold_hcount_seam
  Salt.Goldbach.gold_crtClassG_coprime_of_mem
  Salt.Goldbach.gold_box_price_engine
  Salt.Goldbach.gold_hNum_close_of_tower Salt.Goldbach.gold_tower_budget
  Salt.Goldbach.gold_mainA3_at_op
  Salt.Goldbach.gold_hSum_at_op
  Salt.Goldbach.gold_mainA3_of_block_remainders_W
  Salt.Goldbach.gold_log_absorb
  Salt.Goldbach.gold_box_carrier_vanish Salt.Goldbach.gold_box_price_vanish
  Salt.Goldbach.gold_box_XM_scale Salt.Goldbach.gold_box_XMhi
  Salt.Goldbach.gold_box_hcoupG
  Salt.Goldbach.gold_d0_window_annulus
  Salt.Goldbach.gold_kfloor_live_annulus
  Salt.Goldbach.gold_box_price_engine_at_live_annulus
  Salt.Goldbach.gold_box_price_row_dead
  Salt.Goldbach.gold_live_annulus_lower Salt.Goldbach.gold_kfloor_live_z
  Salt.Goldbach.gold_d0_window_z
  Salt.Goldbach.gold_box_price_engine_at_live_z
  Salt.Goldbach.gold_box_price_live_kerr
  Salt.Goldbach.gold_box_price_dead_kerr
  Salt.Goldbach.gold_hSum_discharged
  Salt.Goldbach.gold_band_price_sym Salt.Goldbach.gold_band_price_low
  Salt.Goldbach.gold_hdiffK_sym_discharge
  Salt.Goldbach.gold_hdiffK_low_discharge
  Salt.Goldbach.gold_band_annulus_absorb Salt.Goldbach.gold_band_hsym_slot
  Salt.Goldbach.gold_op_scales Salt.Goldbach.gold_box_zx_rows
  Salt.Goldbach.gold_box_wge Salt.Goldbach.gold_box_Mfloor
  Salt.Goldbach.gold_box_Xfloor Salt.Goldbach.gold_box_rows_at_op
  Salt.Goldbach.gold_dsplit_head_cap_below_conductor
  Salt.Goldbach.gold_box_rows_wide
  Salt.Goldbach.gold_boxPriceKerr_geo Salt.Goldbach.gold_goldCut_geosum
  Salt.Goldbach.gold_hSum_geo Salt.Goldbach.gold_boxPriceKerr_geoN
  Salt.Goldbach.gold_box_live_ratios Salt.Goldbach.gold_box_hbox_geoN
  Salt.Goldbach.gold_box_price_wide_or_dead Salt.Goldbach.gold_box_hprice_op
  Salt.Goldbach.gold_box_disc_trivial Salt.Goldbach.gold_box_tail_le
  Salt.Goldbach.gold_box_carrier_tail Salt.Goldbach.gold_box_price_tail
  Salt.Goldbach.gold_box_hprice_at Salt.Goldbach.gold_box_hbox_at
  Salt.Goldbach.apDiscBilinCutoff_symm Salt.Goldbach.gold_box_disc_trivial_min
  Salt.Goldbach.gold_box_tail_min Salt.Goldbach.gold_box_price_tail_min
  Salt.Goldbach.min_le_sqrt_mul Salt.Goldbach.gold_box_hprice_at_min
  Salt.Goldbach.gold_box_hbox_at_min Salt.Goldbach.gold_hBVblocksW_at_op
  Salt.Goldbach.gold_band_geo_absorb Salt.Goldbach.gold_band_hpriceLow
  Salt.Goldbach.gold_band_hpriceSym Salt.Goldbach.gold_band_hlow
  Salt.Goldbach.gold_band_hsym Salt.Goldbach.gold_band_sym_hiX
  Salt.Goldbach.gold_hBVblocksW_at_op_band
  Salt.Goldbach.gold_btail_slot_firing_le
  Salt.Goldbach.gold_d0_window_band Salt.Goldbach.gold_box_price_engine_at_band
  Salt.Goldbach.gold_band_box_kerr Salt.Goldbach.gold_band_survsum_geoN
  Salt.Goldbach.gold_band_hlow_tail Salt.Goldbach.gold_band_hsym_tail
  Salt.Goldbach.gold_band_geo_absorb_tail
  Salt.Goldbach.gold_kerrY_engine Salt.Goldbach.gold_boxPriceKerrY_geoN
  Salt.Goldbach.gold_kerrY_hbox_geoN
  Salt.Goldbach.gold_band_low_survsum_discharge
  Salt.Goldbach.gold_band_sym_survsum_discharge
  Salt.Goldbach.gold_band_btail_slot_firing_le
  Salt.Goldbach.gold_band_hlow_tail_discharge
  Salt.Goldbach.gold_band_hsym_tail_discharge
  Salt.Goldbach.gold_band_low_vanish Salt.Goldbach.gold_band_sym_vanish
  Salt.Goldbach.gold_band_low_kp_floor Salt.Goldbach.gold_band_sym_kp_floor
  Salt.Goldbach.gold_band_geoN_inputs
  Salt.Goldbach.gold_band_survsum_geoN_floored
  Salt.Goldbach.gold_hSum_geo_band
  Salt.Goldbach.gold_band_wide_price_at_op
  Salt.Goldbach.gold_crumb_triple_tower Salt.Goldbach.gold_box_crumb_tower
  Salt.Goldbach.gold_band_crumb_tower Salt.Goldbach.gold_crumb_tower_close
  Salt.Goldbach.gold_band_hlow_wide_at_op
  Salt.Goldbach.gold_band_hsym_wide_at_op
  Salt.Goldbach.gold_band_hlow_slot_at_op
  Salt.Goldbach.gold_kerrY2_engine Salt.Goldbach.gold_kerrY2_geoN
  Salt.Goldbach.gold_hmid_discharge
  Salt.Goldbach.gold_band_hsym_slot_full Salt.Goldbach.gold_hBVblocksW_final
  Salt.Goldbach.gold_hBVblocksW_at_op_closed
  Salt.Goldbach.goldbach_of_hypotheses_W
  Salt.Goldbach.goldTriplePrimeSumW_le_sifted
  Salt.Goldbach.gold_hA3_bundle Salt.Goldbach.gold_hA2_bundle
  Salt.Goldbach.gold_hA1_bundle Salt.Goldbach.chen_goldbach_of_ledger
  Salt.Goldbach.gold_W_ge_twin Salt.Goldbach.gold_hWy_at_op
  Salt.Goldbach.gold_hcertA1_at_op Salt.Goldbach.gold_hcertA2_at_op
  Salt.Goldbach.gold_hcertA3_at_op Salt.Goldbach.gold_hL_bundle
  Salt.Goldbach.chen_goldbach

-- From a Siegel standoff (SiegelFree), by a proof term that does not use Siegel's theorem.
open Salt.Tactic in
#audit_axioms Salt.Goldbach.chen_goldbach_of_standoff
