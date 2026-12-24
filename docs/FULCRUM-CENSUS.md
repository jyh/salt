# THE FULCRUM-SHAPE CENSUS — by machine (O13 item 3, first cut)

> **GENERATED — do not edit by hand.** Regenerate: `python3 scripts/fulcrum_census.py` · staleness gate: `python3 scripts/fulcrum_census.py --check` · self-test: `python3 scripts/fulcrum_census.py --self-test`.
> Base: last commit touching `Salt/` = `45798c6e` · source digest `a5c2a2a5c3ba3a7e` (item 1's digest: sha256 over every `Salt/**/*.lean`, sorted by path). Built on `scripts/results_catalogue.py` + `scripts/methods_catalogue.py` (imported).

⚠️ **Nothing here bears on twin primes until it does.** This is a CENSUS of candidates for the fulcrum sweep (QUEUE item 15 lane (a)); the seat prices each by class (A–D) before any Lean. A shape is not a result.

## LIMITS — read these before any count below

- **Source-level parse, no elaboration** (item 1's limits all apply: macros, `alias`, `to_additive`, notation are invisible; implicit `{}`/`⦃⦄` binders are NOT walked; section `variable`s count only when named in the statement or `include`d).
- **Polarity is SYNTACTIC.** `¬`, `Not`, and `… → False` flip; nothing else does. A P reached only through an unfolded definition, `↔`, `≠`-style sugar or `∨` inside a binder is NOT counted; `h : ∃ c, P c` is a direct use, of P at some c. `P x → False` in a BINDER is a ¬F-consumer; a declaration whose CONCLUSION is `False` is a refutation (¬F-producer `via False`) of the conjunction of its corpus premises, and its premises are not F-consumers.
- **Where a type is cut.** A premise is what stands before an arrow, below a quantifier too: the conclusion `∃ c, 0 < c ∧ ∀ x, A x → ¬ P x` asks `A` and concludes `¬ P`. What stands beside that `∀` (`0 < c`) is given by the theorem and is no use of it, unless it is an implication itself: `∃ c, (Q c → R c) ∧ …` asks Q. Such a ¬F-producer is `conditional` whenever `A` is a corpus Prop, though the result proves the `∃` outright. There is no cut beside a `↔`, in the type of a bound function (`∃ F : ℕ → ℝ, …`), in the body of a `fun`, or below a quantifier that stands under a `¬`: as a conclusion, `¬ ∀ w, P w → Q w` uses nothing and is a ¬F-producer of Q, which fails at some w; as a hypothesis it gives P and `¬ Q` at some w, and counts for both.
- **`engine` occurrences** are premises of a hypothesised implication (`hEngine : P → Q`), recorded as uses of P, under a `¬` too (`¬ (P → Q)` gives P). Nested implications deeper than one level are walked with the same rule and are imprecise (the polarity of `((P → Q) → R)` is not flipped).
- **Consumers are counted over EVERY declaration in `Salt/`** (theorem/lemma/def/abbrev/instance/opaque, not Prop-valued definitions themselves), not only audited results. Item 2's `hang` column (audited conditional results only) is carried beside it.
- **F-producers are item 2's, verbatim** (no named hypothesis found, or `RiemannHypothesis` alone, which is guarded; `!g` guarded: P is DISCHARGED if one of them is not guarded, else GUARDED; conditional, at P's own arguments or under an `∃`; witness = a conclusion that gives P under an `∃` or an inhabitant in item 2's INHABITANT files, never a discharge). ¬F-producers are this script's: `¬ P` conclusions (one level of `∧` under the `¬`; a `¬ P` in a conjunct, `… ∧ (Q → ¬ P)`, is left out: 105 theorems on 2026-12-22, 91 of them `¬ logChowla2Fails`), counted as `no hypothesis found` unless another corpus Prop sits as a direct positive binder.
- **Disjunction sites are VISIBLE ONLY:** a theorem conclusion that is a top-level `∨`, or a Prop-def body that is one. A theorem concluding a NAMED disjunction (e.g. `HeathBrownDichotomy`) is not unfolded — the Prop-def row carries it.
- **Case splits are a TOKEN SCAN** of proof bodies: `by_cases [h :] P`, `em P`, `Classical.em P`, `Decidable.em P`, `Classical.byCases P`, with P's head resolved against the corpus Prop set in the declaration's namespace/open context. A split on an unfolded or `have`-named proposition is invisible.
- **The classes are SHAPES, not verdicts.** FULCRUM-SHAPED says both polarities are consumed somewhere; it does not say the two horns are the SAME instance of P (arguments are not compared) nor that either horn is unconditional.
- **Regression guard on item 1's `¬`-binder walk:** 77 declarations see a corpus Prop ONLY under `¬` in their binders; **5 of them are AUDITED results that item 1 classes `no-hypothesis-found`** (this census found 31 on 2026-09-26, when item 1's walk read `¬ P` as head `Not`; item 1 now records such a binder as the hypothesis `¬P`). The residue listed at the foot is expected to be binders whose `¬P` sits in the binder's ANTECEDENT while the hypothesis is on some Q, in three shapes: `¬ P → Q`; `(∀ x, ¬ P x) → Q`; and a continuation `(… → ¬ P) → Q`, where `¬P` concludes a premise of the binder. Item 1 reads all three correctly and this census's positional polarity scan over-counts them (5 at 2026-09-26; 5 at 2026-10-27, each read at source: 1, 2 and 2 of the three shapes); a name whose `¬P` is NOT in its binder's antecedent is a regression.

## Population receipt

| declarations indexed | corpus Prop-valued names | consumer declarations scanned | audited results | FULCRUM-SHAPED | HALF-SHAPED SOCKETS | HALF-SHAPED FRAMES | neither | disjunction/case-split sites |
|---|---|---|---|---|---|---|---|---|
| 25179 | 703 | 24465 | 9334 | 13 | 283 | 40 | 367 | 85 |

Per-polarity totals over the 703 Props: with F-consumers 551 · with ¬F-consumers 21 · with F-producers (any kind) 569 · with ¬F-producers (any kind) 82.

`neither` holds 164 GUARDED and 14 AT-SOME-PARAMETER Props with an F-consumer and no ¬F-consumer. Every theorem that gives one of them asks for more, or shows it at chosen arguments or at a parameter that the theorem picks, so they are not proved as stated; HALF-SHAPED asks for status OPEN, and no table on this page lists them.

## FULCRUM-SHAPED (13) — both polarities consumed

Counts: F-cons = F-consumers (direct/engine) · ¬F-cons = ¬F-consumers (direct/engine) · F-prod = no hypothesis found/conditional/witness · ¬F-prod = no hypothesis found/conditional/via False · sites = disjunction/case-split.

| P | defined at | status | F-cons | ¬F-cons | F-prod | ¬F-prod | sites | ¬F-consumer examples | F-consumer examples |
|---|---|---|---|---|---|---|---|---|---|
| `Salt.MR.NearRatTight` | Salt/MR/BigXiArc.lean:558 | GUARDED | 77 (53/35) | 4 (4/0) | 2/9/1 | 0/0/0 | 0/0 | `Salt.MR.approx_reduced` (Salt/MR/MinorArcExit.lean:333), `Salt.MR.exists_large_den_of_minorTight` (Salt/MR/BigXiArc.lean:704), `Salt.MR.exists_large_den_of_not_nearRatTight` (Salt/MR/BigXiArc.lean:676) +1 | `Salt.MR.G2Scaffold.m4_hbd_of_live_L` (Salt/MR/M4RowLinear.lean:2131), `Salt.MR.G2Scaffold.m4_hbd_of_live_L_gk` (Salt/MR/M4RowLinear.lean:2233), `Salt.MR.G2Scaffold.m4_hbd_of_live_split_L` (Salt/MR/M4RowLinear.lean:1549) +74 |
| `Salt.MR.CapFreeFloor` | Salt/MR/CapFreeArm.lean:111 | GUARDED | 9 (9/0) | 6 (6/0) | 1/2/5 | 0/0/0 | 0/4 | `Salt.MR.a2Rows_of_cap` (Salt/MR/ThmA2Rows.lean:431), `Salt.MR.a2Rows_of_cap_L` (Salt/MR/ThmA2Linear.lean:941), `Salt.MR.a2Rows_of_cap_L_gk` (Salt/MR/ThmA2Linear.lean:2176) +3 | `Salt.MR.a2Rows_of_capfree` (Salt/MR/ThmA2Rows.lean:283), `Salt.MR.a2Rows_of_capfree_L` (Salt/MR/ThmA2Linear.lean:799), `Salt.MR.a2Rows_of_capfree_L_gk` (Salt/MR/ThmA2Linear.lean:2096) +6 |
| `Salt.BrunLower.chi` | Salt/BrunLower/Defs.lean:153 | GUARDED | 10 (9/1) | 3 (3/0) | 2/2/1 | 0/0/0 | 0/8 | `Salt.BrunLower.forcing` (Salt/BrunLower/Lemma3.lean:472), `Salt.HB.exists_firstFailure` (Salt/HB/RosserDim4FL.lean:576), `Salt.HB.failSet_forced_count` (Salt/HB/RosserDim4FL.lean:729) | `Salt.BrunLower.chi_add_smaller_prime` (Salt/BrunLower/Defs.lean:239), `Salt.BrunLower.chi_dvd_closed` (Salt/BrunLower/Defs.lean:206), `Salt.BrunLower.chi_imp_windowed` (Salt/BrunLower/Defs.lean:181) +7 |
| `Salt.Entropy.Chowla.logChowla2Fails` | Salt/Entropy/Chowla/ChowlaFailure.lean:59 | OPEN | 4 (4/0) | 7 (4/3) | 0/0/1 | 0/201/23 | 0/0 | `Salt.Entropy.Chowla.sign_split_fifth` (Salt/Entropy/Chowla/SignSplit.lean:278), `Salt.Entropy.Chowla.sign_split_of_not_fails` (Salt/Entropy/Chowla/SignSplit.lean:209), `Salt.Entropy.Chowla.sign_split_quarter_log` (Salt/Entropy/Chowla/SignSplit.lean:252) +4 | `Salt.Entropy.Chowla.h211_of_logChowla2Fails` (Salt/Entropy/Chowla/ChowlaFailure.lean:120), `Salt.Entropy.Chowla.singleCorr_of_fails` (Salt/Entropy/Chowla/ChowlaFailure.lean:81), `Salt.Entropy.Chowla.singleCorr_of_fails_h_one` (Salt/Entropy/Chowla/ChowlaFailure.lean:239) +1 |
| `Salt.Entropy.Chowla.logChowlaFailsAff` | Salt/Entropy/Chowla/AffineFork.lean:69 | OPEN | 3 (3/0) | 5 (5/0) | 0/0/1 | 3/15/1 | 0/0 | `Salt.Entropy.Chowla.affWindow_survivorMass_ge` (Salt/Entropy/Chowla/AffineFork.lean:107), `Salt.Entropy.Chowla.exists_affSurvivor_of_not_failsAff` (Salt/Entropy/Chowla/AffineFork.lean:153), `Salt.Entropy.Chowla.gradedAffHeadAt_g12b_of_at_regime` (Salt/Entropy/Chowla/StrideShellBand.lean:369) +2 | `Salt.Entropy.Chowla.h211_aff` (Salt/Entropy/Chowla/StrideBridge.lean:665), `Salt.Entropy.Chowla.singleCorr_of_failsAff` (Salt/Entropy/Chowla/StrideFork.lean:138), `Salt.Entropy.Chowla.singleCorr_of_failsAff'` (Salt/Entropy/Chowla/StrideFork.lean:176) |
| `Salt.Fulcrum.FulcrumQualityMin` | Salt/Fulcrum/Basic.lean:61 | OPEN | 3 (2/1) | 2 (2/0) | 0/2/0 | 0/0/0 | 0/1 | `Salt.Fulcrum.not_fulcrum_implies_noSiegelZeros` (Salt/Fulcrum/Dichotomy.lean:82), `Salt.SW.not_fulcrum_siegelFree_SW` (Salt/SW/StandoffGate.lean:713) | `Salt.Fulcrum.fulcrum_dichotomy` (Salt/Fulcrum/Dichotomy.lean:102), `Salt.HB.crown_handover_k1` (Salt/HB/CrownTheorem1.lean:6546), `Salt.HB.hEngine_of_N7` (Salt/HB/CrownTheorem1.lean:6894) |
| `Salt.HB.FulcrumQualityPoly` | Salt/HB/CrownTheorem1.lean:6307 | OPEN | 4 (3/1) | 1 (1/0) | 0/0/0 | 0/0/0 | 0/1 | `Salt.HB.not_fulcrumPoly_implies_noSiegelZerosPoly` (Salt/HB/CrownTheorem1.lean:6383) | `Salt.HB.crown_handover` (Salt/HB/CrownTheorem1.lean:6871), `Salt.HB.fulcrumQualityMin_of_poly` (Salt/HB/CrownTheorem1.lean:6488), `Salt.HB.fulcrum_dichotomy_poly` (Salt/HB/CrownTheorem1.lean:6432) +1 |
| `Salt.MR.WindowSmooth` | Salt/MR/MobiusChiRamare.lean:180 | GUARDED | 3 (3/0) | 2 (2/0) | 3/0/0 | 0/0/0 | 0/1 | `Salt.MR.lamTailWeight_eq_zero_of_not_smooth` (Salt/MR/LambdaChiRamare.lean:198), `Salt.MR.ramTailWeight_eq_zero_of_not_smooth` (Salt/MR/MobiusChiRamare.lean:216) | `Salt.MR.lamTailWeight_apply_of` (Salt/MR/LambdaChiRamare.lean:177), `Salt.MR.ramTailWeight_apply_of` (Salt/MR/MobiusChiRamare.lean:210), `Salt.MR.windowSmooth_dvd_bandPow` (Salt/MR/RamareMassTail.lean:219) |
| `Salt.Chen.IsP2` | Salt/Chen/WeightTrivia.lean:270 | AT-SOME-PARAMETER | 1 (1/0) | 3 (2/1) | 0/5/7 | 1/0/0 | 0/2 | `Salt.Chen.chen_weight_le_indicator` (Salt/Chen/WeightTrivia.lean:373), `Salt.Chen.chen_weight_struct` (Salt/Chen/WeightTrivia.lean:391), `Salt.Chen.not_isP2_cardFactors_ge_three` (Salt/Chen/WeightTrivia.lean:353) | `Salt.Chen.isP2_mono` (Salt/Chen/Assembly.lean:384) |
| `Salt.MR.MaskSmooth` | Salt/MR/MobiusChiRamareUnion.lean:116 | GUARDED | 2 (2/0) | 2 (2/0) | 3/0/0 | 0/0/0 | 0/1 | `Salt.MR.lamTailWeightMask_eq_zero_of_not_smooth` (Salt/MR/LambdaChiMask.lean:162), `Salt.MR.maskTailWeight_eq_zero_of_not_smooth` (Salt/MR/MobiusChiRamareUnion.lean:219) | `Salt.MR.lamTailWeightMask_apply_of` (Salt/MR/LambdaChiMask.lean:139), `Salt.MR.maskTailWeight_apply_of` (Salt/MR/MobiusChiRamareUnion.lean:213) |
| `Salt.MR.Squarefull` | Salt/MR/HalaszSeam.lean:154 | GUARDED | 3 (3/0) | 1 (1/0) | 3/0/0 | 1/0/0 | 0/0 | `Salt.MR.sPart_eq_zero_of_not_squarefull` (Salt/MR/SPartCore.lean:170) | `Salt.MR.cubePartOf_le` (Salt/MR/SPartCore.lean:724), `Salt.MR.sqPartOf_le` (Salt/MR/SPartCore.lean:713), `Salt.MR.sqPartOf_sq_mul_cubePartOf_cube` (Salt/MR/SPartCore.lean:686) |
| `Salt.MR.NearRat` | Salt/MR/BigXiArc.lean:144 | GUARDED | 1 (1/0) | 2 (2/0) | 3/3/1 | 0/0/0 | 0/0 | `Salt.MR.exists_large_den_of_minor` (Salt/MR/BigXiArc.lean:331), `Salt.MR.exists_large_den_of_not_nearRat` (Salt/MR/BigXiArc.lean:274) | `Salt.MR.nearRat_mono` (Salt/MR/BigXiArc.lean:188) |
| `Salt.MR.MemS` | Salt/MR/Sec9Glue.lean:118 | OPEN | 1 (1/0) | 1 (1/0) | 0/0/1 | 5/0/0 | 0/6 | `Salt.MR.memSCoeff_eq_zero_of_not_memS` (Salt/MR/M4Band.lean:359) | `Salt.MR.memSPunct_of_memS` (Salt/MR/M4Puncture.lean:69) |

## HALF-SHAPED SOCKETS — top 40 of 283 by F-consumer count (status OPEN, not FRAME, no ¬F-consumer: *what would ¬P give?*)

| # | P | defined at | status | F-cons (direct/engine) | audited hang (item 2) | witnesses (∃ / inhabitant) | cond. producers | ¬F-prod | sites | F-consumer examples |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `Salt.SW.NoSiegelZerosAt` | Salt/SW/StandoffGate.lean:88 | OPEN | 132 (132/0) | 132 | - | 2 | 2 | 0 | `Salt.Chen.chen_headline_of_standoff` (Salt/Chen/SiegelFree.lean:40), `Salt.Entropy.Chowla.hbudget_holds_aff_of_standoff` (Salt/MR/StrideDoorSiegelFree.lean:792), `Salt.Entropy.Chowla.hbudget_holds_bounded_of_standoff` (Salt/MR/FlatDoorStandoff.lean:1171) +129 |
| 2 | `Salt.MR.CofactorSocket` | Salt/MR/CapFreeArm3.lean:258 | OPEN | 76 (76/0) | 47 | `Salt.MR.cofactorSocket_trivial` (Salt/MR/VacuityWitnesses.lean:847), `Salt.MR.capw_socket` (Salt/MR/DoorCapBasePerBlockW.lean:313) | 19 | 0 | 0 | `Salt.MR.CofactorSocket.mono` (Salt/MR/CapFreeArm3.lean:264), `Salt.MR.a2Rows_of_capfree3` (Salt/MR/ThmA2Rows.lean:848), `Salt.MR.a2Rows_of_capfree3'` (Salt/MR/A3Middle.lean:755) +73 |
| 3 | `Salt.MR.DoorRowZeroBase_L_gk` | Salt/MR/M4RowSpineLinear.lean:1170 | OPEN | 44 (44/0) | 35 | `Salt.MR.doorRowZeroBase_L_gk_witness` (Salt/MR/GatedWitnesses.lean:119) | 0 | 0 | 0 | `Salt.MR.m4_chiSummedFreeRow_of_doorArith_zero_L_gk` (Salt/MR/M4ArithZeroLinear.lean:1046), `Salt.MR.m4_chiSummedFreeRow_of_doorArith_zero_L_gk_kwide` (Salt/MR/M4ArithZeroLinear.lean:997), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool_zero'_L_gk` (Salt/MR/M4RowsChiPrimeLinear.lean:979) +41 |
| 4 | `Salt.HB.N9Regime` | Salt/HB/CrownTheorem1.lean:442 | OPEN | 39 (39/0) | 19 | - | 0 | 0 | 0 | `Salt.HB.chiOne_kill_at_hb_point` (Salt/HB/CrownTheorem1.lean:2176), `Salt.HB.dh_ceiling_box` (Salt/HB/CrownTheorem1.lean:1145), `Salt.HB.dh_floor_ball` (Salt/HB/CrownTheorem1.lean:1278) +36 |
| 5 | `Salt.MR.DoorFuseFrame` | Salt/MR/M4Assembly.lean:440 | OPEN | 31 (31/0) | 21 | - | 1 | 4 | 0 | `Salt.MR.doorFuseFrame_gRows_p1` (Salt/MR/DoorFuseFrameKill.lean:81), `Salt.MR.doorFuseFrame_reEps` (Salt/MR/S12Compose.lean:649), `Salt.MR.logChowla2_capstone_conditional` (Salt/MR/S12Compose.lean:301) +28 |
| 6 | `Salt.MR.DoorFuseFrame_gk` | Salt/MR/M4Assembly.lean:656 | OPEN | 31 (31/0) | 0 | - | 1 | 4 | 0 | `Salt.MR.doorFuseFrame_gk_gRows_p1` (Salt/MR/DoorFuseFrameKill.lean:103), `Salt.MR.doorFuseFrame_reEps_gk` (Salt/MR/S12Compose.lean:876), `Salt.MR.logChowla2_capstone_conditional_gk` (Salt/MR/S12Compose.lean:893) +28 |
| 7 | `Salt.MR.DoorFuseFrame_L_gk` | Salt/MR/M4RowAssemblyLinear.lean:283 | OPEN | 29 (29/0) | 18 | `Salt.MR.doorFuseFrame_L_gk_witness` (Salt/MR/GatedWitnesses.lean:700) | 1 | 2 | 0 | `Salt.MR.doorFuseFrame_L_gk_gRows_p1` (Salt/MR/DoorFuseFrameKillL.lean:62), `Salt.MR.m4_arith_door_exit_of_delta_L_gk` (Salt/MR/M4ArithRhoLinear.lean:255), `Salt.MR.m4_arith_door_exit_rho_L_gk` (Salt/MR/M4ArithRhoLinear.lean:219) +26 |
| 8 | `Salt.MR.M4DoorGates_L` | Salt/MR/M4LadderLinear.lean:1643 | OPEN | 28 (28/0) | 8 | `Salt.MR.m4DoorGates_L_witness` (Salt/MR/VacuityWitnesses.lean:1634), `Salt.MR.m4DoorGates_L_of_arm` (Salt/MR/VacuityWitnesses.lean:1558) | 0 | 2 | 0 | `Salt.MR.G2Scaffold.m4_cover_assembly_L` (Salt/MR/M4RowLinear.lean:1460), `Salt.MR.G2Scaffold.m4_cover_assembly_blk_L` (Salt/MR/M4RowLinear.lean:1482), `Salt.MR.G2Scaffold.m4_cover_assembly_supQ_L` (Salt/MR/M4RowLinear.lean:2007) +25 |
| 9 | `Salt.MR.DoorCapBasePerBlock_L_gk` | Salt/MR/M4CapWireLinear.lean:811 | OPEN | 27 (27/0) | 26 | `Salt.MR.doorCapBasePerBlock_L_gk_witness` (Salt/MR/DoorCapBasePerBlockW.lean:647) | 2 | 0 | 0 | `Salt.MR.capw_L_of_L_gk` (Salt/MR/DoorCapBasePerBlockW.lean:600), `Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling` (Salt/MR/S13CapGateLinearLH.lean:1447), `Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist` (Salt/MR/S16ComposeLH.lean:2648) +24 |
| 10 | `Salt.MR.A2Frame3` | Salt/MR/CapFreeArm3.lean:1416 | OPEN | 25 (25/0) | 15 | `Salt.MR.a2Frame3_w474_witness` (Salt/MR/A2Frame3W.lean:154) | 3 | 0 | 0 | `Salt.MR.A2Frame3.box_at` (Salt/MR/CapFreeArm3.lean:1459), `Salt.MR.A2Frame3.ksGate_at` (Salt/MR/CapFreeArm3.lean:1467), `Salt.MR.a2Rows_of_capfree3` (Salt/MR/ThmA2Rows.lean:848) +22 |
| 11 | `Salt.MR.DoorRowZeroBase_gk` | Salt/MR/M4RowsChiZero.lean:905 | OPEN | 25 (25/0) | 0 | `Salt.MR.doorRowZeroBase_gk_witness` (Salt/MR/GatedWitnesses.lean:97) | 3 | 0 | 0 | `Salt.MR.m4_chiSummedFreeRow_of_doorArith_zero_gk` (Salt/MR/M4ArithZero.lean:982), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool_zero'_gated_gk` (Salt/MR/M4ClosureRepair.lean:1383), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool_zero'_gk` (Salt/MR/M4RowsChiZeroPrime.lean:853) +22 |
| 12 | `Salt.MR.DoorRowZeroBase` | Salt/MR/M4RowsChiZero.lean:698 | OPEN | 24 (24/0) | 12 | `Salt.MR.doorRowZeroBase_witness` (Salt/MR/GatedWitnesses.lean:87) | 3 | 0 | 0 | `Salt.MR.m4_chiSummedFreeRow_of_doorArith_zero` (Salt/MR/M4ArithZero.lean:140), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool_zero'` (Salt/MR/M4RowsChiZeroPrime.lean:690), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool_zero'_gated` (Salt/MR/M4ClosureRepair.lean:536) +21 |
| 13 | `Salt.TwinBar.DirichletSevenEighths` | Salt/TwinBar/SevenEighthsClaim.lean:37 | OPEN | 21 (21/0) | 21 | - | 1 | 0 | 0 | `Salt.Entropy.Chowla.log_chowla_two_budget_head_of_sevenEighths` (Salt/Entropy/Chowla/SiegelFree.lean:185), `Salt.Entropy.Chowla.log_chowla_two_door_only_of_sevenEighths` (Salt/Entropy/Chowla/SiegelFree.lean:194), `Salt.Entropy.Chowla.spine_eps_constant_floor_of_sevenEighths` (Salt/Entropy/Chowla/SiegelFree.lean:202) +18 |
| 14 | `Salt.MR.DoorRowEndBase_L_gk` | Salt/MR/M4RowAssemblyLinear.lean:4248 | OPEN | 20 (20/0) | 13 | `Salt.MR.doorRowEndBase_L_gk_witness` (Salt/MR/GatedWitnesses.lean:326) | 0 | 0 | 0 | `Salt.MR.m4_chiSummedFreeRow_of_doorArith_end_L_gk` (Salt/MR/M4SocketLinear.lean:587), `Salt.MR.m4_chiSummedFreeRow_of_doorArith_end_L_gk_kwide` (Salt/MR/M4SocketLinear.lean:538), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_end_L_gk` (Salt/MR/M4RowAssemblyLinear.lean:4407) +17 |
| 15 | `Salt.MR.DoorFuseFrame_L` | Salt/MR/M4RowLinear.lean:171 | OPEN | 18 (18/0) | 8 | `Salt.MR.doorFuseFrame_L_witness` (Salt/MR/GatedWitnesses.lean:677), `Salt.MR.doorFuseFrame_L_pow` (Salt/MR/GatedWitnesses.lean:527) | 0 | 2 | 0 | `Salt.MR.doorFuseFrame_L_gRows_p1` (Salt/MR/DoorFuseFrameKillL.lean:40), `Salt.MR.doorFuseFrame_L_gk_of_L` (Salt/MR/GatedWitnesses.lean:684), `Salt.MR.m4_arith_door_exit_of_delta_L` (Salt/MR/M4ArithRhoLinear.lean:132) +15 |
| 16 | `Salt.MR.A2Frame` | Salt/MR/ThmA2.lean:708 | OPEN | 17 (17/0) | 9 | - | 1 | 3 | 0 | `Salt.MR.A2Frame.box_at` (Salt/MR/ThmA2.lean:749), `Salt.MR.A2Frame.ksGate_at` (Salt/MR/ThmA2.lean:757), `Salt.MR.a2Rows_of_cap` (Salt/MR/ThmA2Rows.lean:431) +14 |
| 17 | `Salt.RH.GRHDirichlet` | Salt/RH/Targets.lean:39 | OPEN | 16 (16/0) | 10 | - | 0 | 0 | 0 | `Salt.RH.LFunction_logDeriv_near_half` (Salt/RH/GRHLogDeriv.lean:130), `Salt.RH.LFunction_ne_zero_of_half_lt` (Salt/RH/GRHLogDeriv.lean:119), `Salt.RH.LFunction_zero_re_half` (Salt/RH/GRHLogDeriv.lean:111) +13 |
| 18 | `Salt.MR.DoorCapBasePerBlock_gk` | Salt/MR/M4CapWire.lean:1300 | OPEN | 15 (15/0) | 4 | `Salt.MR.doorCapBasePerBlock_gk_witness` (Salt/MR/DoorCapBasePerBlockW.lean:635) | 3 | 0 | 0 | `Salt.MR.logChowla2_capstone_conditional_perBlock_gk` (Salt/MR/S12Compose.lean:1023), `Salt.MR.logChowla2_capstone_final'_gk` (Salt/MR/S12FuseCompose.lean:775), `Salt.MR.logChowla2_capstone_final_gk` (Salt/MR/S12Compose.lean:1153) +12 |
| 19 | `Salt.MR.DoorCapErrWS_gk` | Salt/MR/RamErrWS.lean:733 | OPEN | 15 (15/0) | 3 | `Salt.MR.doorCapErrWS_gk_w474_freeSlot_witness` (Salt/MR/StandaloneWitnessesB43.lean:121) | 6 | 0 | 0 | `Salt.MR.logChowla2_capstone_conditional_gk` (Salt/MR/S12Compose.lean:893), `Salt.MR.logChowla2_capstone_conditional_perBlock_gk` (Salt/MR/S12Compose.lean:1023), `Salt.MR.logChowla2_capstone_final'_gk` (Salt/MR/S12FuseCompose.lean:775) +12 |
| 20 | `Salt.MR.DoorRowZeroBase_L` | Salt/MR/M4RowLinear.lean:355 | OPEN | 14 (14/0) | 7 | `Salt.MR.doorRowZeroBase_L_witness` (Salt/MR/GatedWitnesses.lean:107) | 0 | 0 | 0 | `Salt.MR.m4_chiSummedFreeRow_of_doorArith_zero_L` (Salt/MR/M4ArithZeroLinear.lean:402), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool_zero'_L` (Salt/MR/M4RowsChiPrimeLinear.lean:361), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool_zero'_gated_L` (Salt/MR/M4ClosureRepairLinear.lean:335) +11 |
| 21 | `Salt.MR.G2Scaffold.DoorCapErrWS_L_gk` | Salt/MR/M4RowLinear.lean:803 | OPEN | 14 (14/0) | 13 | `Salt.MR.doorCapErrWS_L_gk_w474_freeSlot_witness` (Salt/MR/StandaloneWitnessesB43.lean:183) | 2 | 0 | 0 | `Salt.MR.G2Scaffold.m4_capE_at_door_L_gk` (Salt/MR/M4RowLinear.lean:2408), `Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling` (Salt/MR/S13CapGateLinearLH.lean:1447), `Salt.MR.m4_fuse_hcap_of_capWS_LH_gk_ceiling_khoist` (Salt/MR/S16ComposeLH.lean:2648) +11 |
| 22 | `Salt.MR.S15CrossingBound_gk` | Salt/MR/S15Compose.lean:1956 | OPEN | 14 (14/0) | 1 | - | 3 | 0 | 0 | `Salt.MR.logChowla2_conditional_gk` (Salt/MR/S15Compose.lean:1982), `Salt.MR.logChowla2_conditional_graded_gk` (Salt/MR/S15Compose.lean:2136), `Salt.MR.logChowla2_conditional_sharp2_atK_gk` (Salt/MR/S15Compose.lean:2545) +11 |
| 23 | `Salt.HB.IsTsw` | Salt/HB/L2cELTsw.lean:83 | OPEN | 13 (13/0) | 0 | `Salt.MR.isTsw_witness` (Salt/MR/StandaloneWitnessesB37.lean:270) | 0 | 0 | 0 | `Salt.HB.tsw_P_gt` (Salt/HB/L2cELTsw.lean:364), `Salt.HB.tsw_P_rough` (Salt/HB/L2cELTsw.lean:449), `Salt.HB.tsw_U_ge` (Salt/HB/L2cELTsw.lean:391) +10 |
| 24 | `Salt.MR.S15CrossingBound_L_gk` | Salt/MR/S16FlatTerminalLinear.lean:1067 | OPEN | 13 (13/0) | 13 | - | 10 | 0 | 0 | `Salt.MR.flat_conditional_uniform` (Salt/MR/S16Uniform.lean:927), `Salt.MR.flat_conditional_uniform_kwide` (Salt/MR/S16Uniform.lean:722), `Salt.MR.flat_conditional_uniform_win` (Salt/MR/S16Uniform.lean:1670) +10 |
| 25 | `Salt.MR.DoorCapErrWS` | Salt/MR/RamErrWS.lean:424 | OPEN | 12 (12/0) | 6 | `Salt.MR.doorCapErrWS_w474_freeSlot_witness` (Salt/MR/StandaloneWitnessesB43.lean:85) | 6 | 0 | 0 | `Salt.MR.logChowla2_capstone_conditional` (Salt/MR/S12Compose.lean:301), `Salt.MR.logChowla2_capstone_conditional_perBlock` (Salt/MR/S12Compose.lean:459), `Salt.MR.logChowla2_capstone_final` (Salt/MR/S12Compose.lean:668) +9 |
| 26 | `Salt.MR.DoorRowEndBase_gk` | Salt/MR/M4RowsChiEnd.lean:989 | OPEN | 12 (12/0) | 0 | `Salt.MR.doorRowEndBase_gk_witness` (Salt/MR/StandaloneWitnesses.lean:340) | 2 | 0 | 0 | `Salt.MR.doorRowZeroBase_of_doorRowEndBase_gk` (Salt/MR/M4RowsChiZero.lean:923), `Salt.MR.m4_chiSummedFreeRow_of_doorArith_end_gk` (Salt/MR/M4SocketDischarge.lean:643), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_end_gk` (Salt/MR/M4RowsChiEnd.lean:1074) +9 |
| 27 | `Salt.HB.IsAdditiveOn` | Salt/HB/CrownAssembly.lean:175 | OPEN | 11 (11/0) | 8 | `Salt.MR.isAdditiveOn_witness` (Salt/MR/VacuityWitnesses.lean:232) | 0 | 0 | 0 | `Salt.HB.abs_A_sub_sum_ratio_le` (Salt/HB/CrownAssembly.lean:724), `Salt.HB.additive_prod` (Salt/HB/CrownAssembly.lean:299), `Salt.HB.deltaSum_nuG_mul_additive` (Salt/HB/CrownAssembly.lean:381) +8 |
| 28 | `Salt.MR.DoorFuseFrame_pool'_L_gk` | Salt/MR/M4RowSpineLinear.lean:887 | OPEN | 11 (11/0) | 7 | `Salt.MR.doorFuseFrame_pool'_L_gk_witness` (Salt/MR/GatedWitnesses.lean:179), `Salt.MR.doorFuseFrame_pool'_of_gates_decay_L_gk_at` (Salt/MR/JointWitnesses.lean:264) | 7 | 0 | 0 | `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool'_L_gk` (Salt/MR/M4RowSpineLinear.lean:962), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool'_gatedH_L_gk` (Salt/MR/S16ProducersH.lean:1250), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool'_gated_L_gk` (Salt/MR/M4ClosureRepairLinear.lean:853) +8 |
| 29 | `Salt.MR.M4SievedDoorSq_L_gk` | Salt/MR/M4LadderLinear.lean:1665 | OPEN | 11 (11/0) | 7 | `Salt.MR.m4_sievedDoorSq_trivial_L_gk_witness` (Salt/MR/SievedDoorSqLW.lean:68), `Salt.MR.m4_sievedDoorSq_trivial_L_gk` (Salt/MR/SievedDoorSqLW.lean:48) | 8 | 0 | 0 | `Salt.MR.G2Scaffold.m4_door_contradiction_of_live_L_gk` (Salt/MR/M4RowLinear.lean:2711), `Salt.MR.G2Scaffold.m4_door_contradiction_of_live_split_L_gk` (Salt/MR/M4RowLinear.lean:2465), `Salt.MR.G2Scaffold.m4_hbd_of_live_L_gk` (Salt/MR/M4RowLinear.lean:2233) +8 |
| 30 | `Salt.MR.S16CofactorSupply_gk` | Salt/MR/S16Budget.lean:565 | OPEN | 11 (11/0) | 1 | `Salt.MR.s16CofactorSupply_gk_witness` (Salt/MR/StandaloneWitnessesB38.lean:110) | 0 | 0 | 0 | `Salt.MR.logChowla2_witnessed_scale_final` (Salt/MR/S16Budget.lean:724), `Salt.MR.logChowla2_witnessed_scale_final'` (Salt/MR/S16Budget.lean:891), `Salt.MR.logChowla2_witnessed_scale_final'_Cproven` (Salt/MR/S16Budget.lean:1396) +8 |
| 31 | `GEH_min` | Salt/Maynard/GehDoor.lean:160 | OPEN | 10 (10/0) | 2 | `Salt.MR.GEH_min_zero` (Salt/MR/JointWitnesses.lean:98) | 1 | 0 | 0 | `GEH_min_antitone` (Salt/Maynard/GehDoor.lean:193), `GEH_min_implies_pointwise` (Salt/Maynard/GehDoor.lean:219), `GehAnchor.pieceObligationU_of_anchored_multiblock` (Salt/Maynard/GehAnchor.lean:500) +7 |
| 32 | `Salt.MR.DoorCapBasePerBlock` | Salt/MR/M4CapWire.lean:606 | OPEN | 10 (10/0) | 2 | `Salt.MR.doorCapBasePerBlock_witness` (Salt/MR/DoorCapBasePerBlockW.lean:624) | 3 | 0 | 0 | `Salt.MR.logChowla2_capstone_conditional_perBlock` (Salt/MR/S12Compose.lean:459), `Salt.MR.logChowla2_capstone_final` (Salt/MR/S12Compose.lean:668), `Salt.MR.logChowla2_capstone_final'` (Salt/MR/S12FuseCompose.lean:292) +7 |
| 33 | `Salt.MR.DoorRowEndBase` | Salt/MR/M4RowsChiEnd.lean:692 | OPEN | 10 (10/0) | 5 | `Salt.MR.doorRowEndBase_witness` (Salt/MR/StandaloneWitnesses.lean:329) | 2 | 0 | 0 | `Salt.MR.doorRowZeroBase_of_doorRowEndBase` (Salt/MR/M4RowsChiZero.lean:717), `Salt.MR.m4_chiSummedFreeRow_of_doorArith_end` (Salt/MR/M4SocketDischarge.lean:196), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_end` (Salt/MR/M4RowsChiEnd.lean:794) +7 |
| 34 | `Salt.MR.DoorRowEndBase_L` | Salt/MR/M4RowLinear.lean:309 | OPEN | 10 (10/0) | 5 | `Salt.MR.doorRowEndBase_L_witness` (Salt/MR/GatedWitnesses.lean:313) | 0 | 0 | 0 | `Salt.MR.m4_chiSummedFreeRow_of_doorArith_end_L` (Salt/MR/M4SocketLinear.lean:155), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_end_L` (Salt/MR/M4RowAssemblyLinear.lean:4036), `Salt.MR.m4_chiSummedFreeRow_of_doorAssembly_pool_end'_L` (Salt/MR/M4RowsChiPrimeLinear.lean:217) +7 |
| 35 | `Salt.Entropy.Chowla.MRTUniformity` | Salt/Entropy/Chowla/MRTDoor.lean:53 | OPEN | 9 (9/0) | 11 | `Salt.MR.mrtUniformity_one` (Salt/MR/DoorFailsWitnesses.lean:108) | 0 | 5 | 0 | `Salt.Entropy.Chowla.log_chowla_two_door_only` (Salt/Entropy/Chowla/SpineFinal.lean:950), `Salt.Entropy.Chowla.log_chowla_two_door_only_of_sevenEighths` (Salt/Entropy/Chowla/SiegelFree.lean:194), `Salt.Entropy.Chowla.log_chowla_two_door_only_of_standoff` (Salt/Entropy/Chowla/SiegelFree.lean:163) +6 |
| 36 | `Salt.HB.N7Exit` | Salt/HB/CrownTheorem1.lean:512 | OPEN | 9 (9/0) | 9 | - | 0 | 0 | 0 | `Salt.HB.crown_handover` (Salt/HB/CrownTheorem1.lean:6871), `Salt.HB.crown_handover_k1` (Salt/HB/CrownTheorem1.lean:6546), `Salt.HB.hEngine_of_N7` (Salt/HB/CrownTheorem1.lean:6894) +6 |
| 37 | `Salt.MR.DoorRowCarriedT0_L_gk` | Salt/MR/M4RowLinear.lean:7250 | OPEN | 9 (9/0) | 5 | `Salt.MR.doorRowCarriedT0_L_gk_witness` (Salt/MR/DoorRowCarriedT0W.lean:733) | 0 | 2 | 0 | `Salt.MR.doorRowCarriedT0_endpoint_L_gk` (Salt/MR/M4RowSpineLinear.lean:1519), `Salt.MR.doorRowCarried_of_t0free_L_gk` (Salt/MR/M4RowLinear.lean:7494), `Salt.MR.m4_register_forces_endpoint_interval_L_gk` (Salt/MR/M4RowSpineLinear.lean:1529) +6 |
| 38 | `Salt.Maynard.S1InnerBound` | Salt/Maynard/CollisionQuant.lean:2337 | OPEN | 9 (9/0) | 0 | `Salt.MR.s1InnerBound_witness` (Salt/MR/StandaloneWitnessesB36.lean:68) | 0 | 0 | 0 | `Salt.Maynard.S1_le_of` (Salt/Maynard/CollisionQuantW.lean:89), `Salt.Maynard.S1_upper_of` (Salt/Maynard/CollisionQuantW.lean:122), `Salt.Maynard.collision_lower_orderW_of` (Salt/Maynard/CollisionQuant.lean:2357) +6 |
| 39 | `Salt.MR.PocketSocket` | Salt/MR/CapFreeArm.lean:195 | OPEN | 8 (8/0) | 8 | `Salt.MR.pocketSocket_witness` (Salt/MR/StandaloneWitnessesB37.lean:419) | 2 | 0 | 0 | `Salt.MR.cofactor_Rbd34_local_nocap` (Salt/MR/CapFreeArm.lean:281), `Salt.MR.hUG34_fully_priced_nocap` (Salt/MR/CapFreeArm.lean:517), `Salt.MR.hUG34_supplied_nocap` (Salt/MR/CapFreeArm.lean:413) +5 |
| 40 | `EH` | Salt/Maynard.lean:117 | OPEN | 7 (7/0) | 0 | `Salt.MR.EH_zero` (Salt/MR/JointWitnesses.lean:76) | 2 | 0 | 0 | `EH_antitone` (Salt/Maynard.lean:124), `EH_hasLevel` (Salt/Maynard/Level.lean:35), `Salt.Maynard.S2m_ge_compatMain_eh` (Salt/Maynard/S2CompatEHFinal.lean:295) +4 |

## HALF-SHAPED FRAMES (40) — status FRAME (item 2's parameter-frame rule), no ¬F-consumer

A FRAME is a bundle of order relations over its own parameters; ¬P is 'the parameters are out of range', never a fulcrum horn, so these are listed and not ranked. Name (F-consumers):

`Salt.MR.DoorBaseFrame` (100), `Salt.MR.DoorArithFrameRho_L` (94), `Salt.MR.DoorArithFrameRho` (91), `Salt.MR.DoorArithFrame` (45), `Salt.MR.DoorBandBase_L_gk` (41), `Salt.MR.DoorBandBase_gk` (32), `Salt.MR.DoorBandBase` (26), `Salt.MR.GRowsZeroGate'''_gk` (26), `Salt.MR.GRowsZeroGate'''` (20), `Salt.Entropy.Chowla.XCeilRider` (19), `Salt.MR.DoorBandBase_L` (10), `Salt.MR.S16BaseScaleCap_gk` (9), `Salt.MR.CellGates` (7), `Salt.MR.MRTBands` (6), `Salt.MR.S15Sel` (6), `Salt.MR.S15Sel_gk` (6), `Salt.MR.S16BaseScaleCap96_gk` (5), `Salt.MR.GRowsZeroGate''` (4), `Salt.MR.GRowsZeroGate''_L` (4), `Salt.MR.GRowsZeroGate''_L_gk` (4), `Salt.MR.GRowsZeroGate''_gk` (4), `Salt.MR.XCeilRiderAt` (4), `Salt.TwinBar.CorrWindow` (3), `Salt.MR.GRowsZeroGate'_L_gk` (2), `Salt.MR.GRowsZeroGate'_gk` (2), `Salt.MR.GRowsZeroGate_L_gk` (2), `Salt.MR.GRowsZeroGate_gk` (2), `Salt.MR.S13BandGate` (2), `Salt.MR.S13BandGate_gk` (2), `Salt.MR.GRowsZeroGate` (1), `Salt.MR.GRowsZeroGate'` (1), `Salt.MR.GRowsZeroGate'_L` (1), `Salt.MR.GRowsZeroGate_L` (1), `Salt.MR.Lemma4Datum` (1), `Salt.MR.MRTPropA3Ambient` (1), `Salt.MR.S13BandGate'` (1), `Salt.MR.S13BandGate'_gk` (1), `Salt.MR.S16BaseScaleCapL_gk` (1), `Salt.MR.XCeilGateAt` (1), `Salt.TwinBar.CorrWindowStrong` (1)

## ¬F-PRODUCED, NOT FULCRUM-SHAPED (77; first 77) — a ¬P is proved somewhere but nothing consumes it as a binder

| P | status | class | F-cons | ¬F-prod (no hypothesis found/conditional/via False) | examples |
|---|---|---|---|---|---|
| `Salt.Entropy.Chowla.logChowlaFails` | OPEN | HALF | 1 | 0/21/1 | `Salt.Entropy.Chowla.flat_head_uniform_h` (Salt/Entropy/Chowla/HloExportFlatH.lean:411), `Salt.Entropy.Chowla.log_chowla_two_budget_head_g_sq_count_hloCap_pinned_flat_h` (Salt/Entropy/Chowla/HloExportFlatH.lean:221) +20 |
| `Salt.Entropy.Chowla.MRTUniformityXiL2` | AT-SOME-PARAMETER | - | 29 | 1/0/6 | `Salt.MR.crownK6_not_every_grade` (Salt/MR/FlatDoorParityFloor.lean:177), `Salt.Entropy.Chowla.contradiction_of_mrtDoorXiL2` (Salt/Entropy/Chowla/MRTDoor.lean:205) +5 |
| `Salt.MR.M4DoorGates` | GUARDED | - | 63 | 0/0/6 | `Salt.MR.m4_door_False_of_blockMeanSq` (Salt/MR/M4BridgeCover.lean:495), `Salt.MR.m4_door_False_of_live` (Salt/MR/M4Close.lean:552) +4 |
| `Salt.MR.SocketBase` | GUARDED | - | 295 | 0/2/4 | `Salt.MR.s14_socket_empty_of_gRows` (Salt/MR/S14Compose.lean:274), `Salt.MR.s14_socket_empty_of_gRows_gk` (Salt/MR/S14Compose.lean:538) +4 |
| `Salt.Entropy.Chowla.MRTUniformity` | OPEN | HALF | 9 | 0/0/5 | `Salt.Entropy.Chowla.contradiction_of_mrtDoor` (Salt/Entropy/Chowla/MRTDoor.lean:62), `Salt.Entropy.Chowla.log_chowla_two_conditional` (Salt/Entropy/Chowla/SpineClose.lean:58) +3 |
| `Salt.Entropy.Chowla.TwinDetecting` | GUARDED | - | 0 | 4/0/1 | `Salt.Entropy.Chowla.const_twin_blind` (Salt/Entropy/Chowla/TransportWall.lean:131), `Salt.Entropy.Chowla.corr_zero_blind` (Salt/Entropy/Chowla/PinDichotomy.lean:348) +3 |
| `Salt.MR.M4DoorGates_gk` | GUARDED | - | 51 | 0/0/5 | `Salt.MR.m4_door_False_of_blockMeanSq_gk` (Salt/MR/M4BridgeCover.lean:652), `Salt.MR.m4_door_False_of_live_gk` (Salt/MR/M4Close.lean:946) +3 |
| `Salt.Entropy.Chowla.MRTUniformityXi` | AT-SOME-PARAMETER | - | 21 | 0/0/4 | `Salt.Entropy.Chowla.contradiction_of_mrtDoorXi` (Salt/Entropy/Chowla/MRTDoor.lean:132), `Salt.Entropy.Chowla.log_chowla_two_shell_xi` (Salt/Entropy/Chowla/Theorem23Shell.lean:243) +2 |
| `Salt.Entropy.Chowla.MRTUniformityXiL2AffW` | AT-SOME-PARAMETER | - | 19 | 0/0/4 | `Salt.Entropy.Chowla.contradiction_of_mrtDoorXiL2AffW` (Salt/Entropy/Chowla/StridePair.lean:388), `Salt.Entropy.Chowla.log_chowla_two_shell_xi_sq_aff` (Salt/Entropy/Chowla/StrideShell.lean:125) +2 |
| `Salt.MR.DoorFuseFrame` | OPEN | HALF | 31 | 0/1/3 | `Salt.MR.doorFuseFrame_hframe_false` (Salt/MR/S12CapstoneVacuity.lean:141), `Salt.MR.doorFuseFrame_gRows_kill` (Salt/MR/DoorFuseFrameKill.lean:160) +2 |
| `Salt.MR.DoorFuseFrame_gk` | OPEN | HALF | 31 | 0/1/3 | `Salt.MR.doorFuseFrame_gk_hframe_false` (Salt/MR/S12CapstoneVacuity.lean:152), `Salt.MR.doorFuseFrame_gk_gRows_kill` (Salt/MR/DoorFuseFrameKill.lean:170) +2 |
| `Salt.MR.DoorRowCarriedT0` | OPEN | HALF | 7 | 2/0/2 | `Salt.MR.doorRowCarriedT0_empty` (Salt/MR/T0RegisterEmpty.lean:298), `Salt.MR.doorRowCarriedT0_empty_witness` (Salt/MR/T0RegisterEmpty.lean:321) +2 |
| `Salt.MR.M4GradeGate` | GUARDED | - | 15 | 0/0/4 | `Salt.MR.m4_door_False_of_blockMeanSq` (Salt/MR/M4BridgeCover.lean:495), `Salt.MR.m4_door_False_of_blockMeanSq_gk` (Salt/MR/M4BridgeCover.lean:652) +2 |
| `Salt.Chen.TripleP` | OPEN | HALF | 3 | 3/0/0 | `Salt.Chen.not_tripleP_30` (Salt/Chen/WeightFamily.lean:155), `Salt.Chen.not_tripleP_of_heavy` (Salt/Chen/TwinDeficit.lean:218) +1 |
| `Salt.Entropy.Chowla.MRTUniformityXiL2H` | AT-SOME-PARAMETER | - | 5 | 0/0/3 | `Salt.Entropy.Chowla.contradiction_of_mrtDoorXiL2H` (Salt/Entropy/Chowla/ShiftFork.lean:579), `Salt.Entropy.Chowla.log_chowla_two_shell_xi_sq_h` (Salt/Entropy/Chowla/Theorem23Shell.lean:388) +1 |
| `Salt.MR.A2Frame` | OPEN | HALF | 17 | 3/0/0 | `Salt.MR.not_a2Frame_of_nonneg` (Salt/MR/A2FrameVacuity.lean:56), `Salt.MR.not_a2Frame_of_thmA2Side` (Salt/MR/A2FrameVacuity.lean:78) +1 |
| `Salt.MR.CofactorBulkL` | OPEN | HALF | 3 | 2/1/0 | `Salt.MR.cofkL_bulk_infeasible` (Salt/MR/RegisterInhabit.lean:209), `Salt.MR.cofkL_bulk_infeasible_loglog` (Salt/MR/RegisterInhabit.lean:229) +1 |
| `Salt.MR.S15SupplyGraded` | OPEN | HALF | 1 | 3/0/0 | `Salt.MR.S15SupplyGraded_forall_false` (Salt/MR/S15SupplyVacuity.lean:110), `Salt.MR.S15SupplyGraded_not_forall` (Salt/MR/S15SupplyVacuity.lean:73) +1 |
| `Salt.MR.S15SupplyGraded_gk` | OPEN | HALF | 1 | 3/0/0 | `Salt.MR.S15SupplyGraded_gk_forall_false` (Salt/MR/S15SupplyVacuity.lean:122), `Salt.MR.S15SupplyGraded_gk_not_forall` (Salt/MR/S15SupplyVacuity.lean:89) +1 |
| `Salt.MR.TannGate` | GUARDED | - | 493 | 3/0/0 | `Salt.MR.TannGate_fails_polylog` (Salt/MR/USetPins.lean:380), `Salt.MR.TannGate_fails_polylog_deg` (Salt/MR/USetPins.lean:394) +1 |
| `Salt.Parity.ParityInv` | GUARDED | - | 0 | 1/2/0 | `Salt.Certs.cert_parity_gap_witness` (Salt/Certs/ParityGap.lean:97), `Salt.Certs.cert_parity_gap` (Salt/Certs/ParityGap.lean:74) +1 |
| `Salt.Chen.ProductInWindow` | GUARDED | - | 0 | 2/0/0 | `Salt.Chen.not_productInWindow_of_above` (Salt/Chen/SwitchStrip.lean:275), `Salt.Chen.not_productInWindow_of_below` (Salt/Chen/SwitchStrip.lean:268) |
| `Salt.Entropy.Chowla.MRTUniformityXiH` | OPEN | - | 0 | 0/0/2 | `Salt.Entropy.Chowla.contradiction_of_mrtDoorXiH` (Salt/Entropy/Chowla/ShiftFork.lean:345), `Salt.Entropy.Chowla.log_chowla_two_shell_xi_h` (Salt/Entropy/Chowla/Theorem23Shell.lean:595) |
| `Salt.MR.DoorFuseFrame_L` | OPEN | HALF | 18 | 0/0/2 | `Salt.MR.doorFuseFrame_L_gRows_kill` (Salt/MR/DoorFuseFrameKillL.lean:137), `Salt.MR.doorFuseFrame_L_hframe_false_of_hHreg` (Salt/MR/DoorFuseFrameReach.lean:246) |
| `Salt.MR.DoorFuseFrame_L_gk` | OPEN | HALF | 29 | 0/0/2 | `Salt.MR.doorFuseFrame_L_gk_gRows_kill` (Salt/MR/DoorFuseFrameKillL.lean:148), `Salt.MR.doorFuseFrame_L_gk_hframe_false_of_hHreg` (Salt/MR/DoorFuseFrameReach.lean:258) |
| `Salt.MR.DoorRowCarriedT0_L` | OPEN | HALF | 7 | 0/0/2 | `Salt.MR.m4_wave_closed_coprime_discharged_False_L` (Salt/MR/M4RowAssemblyLinear.lean:516), `Salt.MR.m4_wave_collapsed_False_L` (Salt/MR/M4RowAssemblyLinear.lean:3666) |
| `Salt.MR.DoorRowCarriedT0_L_gk` | OPEN | HALF | 9 | 0/0/2 | `Salt.MR.m4_wave_closed_coprime_discharged_False_L_gk` (Salt/MR/M4RowAssemblyLinear.lean:760), `Salt.MR.m4_wave_closed_coprime_discharged_False_L_gk_kwide` (Salt/MR/M4RowAssemblyLinear.lean:660) |
| `Salt.MR.GRowsZeroGate'''` | FRAME | FRAME | 20 | 0/0/2 | `Salt.MR.s14_compose_stops_of_MSelect'` (Salt/MR/S14Compose.lean:379), `Salt.MR.s14_gRows_kill` (Salt/MR/S14Compose.lean:226) |
| `Salt.MR.GRowsZeroGate'''_gk` | FRAME | FRAME | 26 | 0/0/2 | `Salt.MR.s14_compose_stops_of_MSelect'_gk` (Salt/MR/S14Compose.lean:553), `Salt.MR.s14_gRows_kill_gk` (Salt/MR/S14Compose.lean:495) |
| `Salt.MR.M4ChiFreeRowMeanSq_L_gk` | OPEN | HALF | 4 | 0/0/2 | `Salt.MR.m4_wave_closed_coprime_discharged_False_L_gk` (Salt/MR/M4RowAssemblyLinear.lean:760), `Salt.MR.m4_wave_closed_coprime_discharged_False_L_gk_kwide` (Salt/MR/M4RowAssemblyLinear.lean:660) |
| `Salt.MR.M4DoorGates_L` | OPEN | HALF | 28 | 0/0/2 | `Salt.MR.m4_wave_closed_coprime_discharged_False_L` (Salt/MR/M4RowAssemblyLinear.lean:516), `Salt.MR.m4_wave_collapsed_False_L` (Salt/MR/M4RowAssemblyLinear.lean:3666) |
| `Salt.MR.M4DoorGates_L_gk` | GUARDED | - | 65 | 0/0/2 | `Salt.MR.m4_wave_closed_coprime_discharged_False_L_gk` (Salt/MR/M4RowAssemblyLinear.lean:760), `Salt.MR.m4_wave_closed_coprime_discharged_False_L_gk_kwide` (Salt/MR/M4RowAssemblyLinear.lean:660) |
| `Salt.MR.S13BandGate` | FRAME | FRAME | 2 | 2/0/0 | `Salt.MR.s13BandGate_doorRho_empty` (Salt/MR/WidthRegisterVacuity.lean:127), `Salt.MR.s13BandGate_empty_of_floor` (Salt/MR/WidthRegisterVacuity.lean:66) |
| `Salt.MR.S13BandGate_gk` | FRAME | FRAME | 2 | 2/0/0 | `Salt.MR.s13BandGate_gk_doorRho_empty` (Salt/MR/WidthRegisterVacuity.lean:133), `Salt.MR.s13BandGate_gk_empty_of_floor` (Salt/MR/WidthRegisterVacuity.lean:77) |
| `Salt.MR.S13CapGate` | OPEN | HALF | 5 | 1/0/1 | `Salt.MR.s13CapGate_one_kill` (Salt/MR/S13CapGateKill.lean:575), `Salt.MR.s13CapGate_hgate_false` (Salt/MR/S13CapGateKill.lean:656) |
| `Salt.MR.S13CapGate_gk` | OPEN | HALF | 5 | 1/0/1 | `Salt.MR.s13CapGate_gk_one_kill` (Salt/MR/S13CapGateKill.lean:583), `Salt.MR.s13CapGate_gk_hgate_false` (Salt/MR/S13CapGateKill.lean:678) |
| `Salt.MR.S15Sel` | FRAME | FRAME | 6 | 2/0/0 | `Salt.MR.s15Sel_doorRho_empty` (Salt/MR/WidthRegisterVacuity.lean:141), `Salt.MR.s15Sel_empty_of_floor` (Salt/MR/WidthRegisterVacuity.lean:89) |
| `Salt.MR.S15Sel_gk` | FRAME | FRAME | 6 | 2/0/0 | `Salt.MR.s15Sel_gk_doorRho_empty` (Salt/MR/WidthRegisterVacuity.lean:147), `Salt.MR.s15Sel_gk_empty_of_floor` (Salt/MR/WidthRegisterVacuity.lean:99) |
| `Salt.MR.S15Supply` | OPEN | HALF | 1 | 2/0/0 | `Salt.MR.S15Supply_empty` (Salt/MR/S15Compose.lean:1002), `Salt.MR.S15Supply_not_forall` (Salt/MR/S15Compose.lean:1015) |
| `Salt.MR.S15SupplySharp` | OPEN | HALF | 1 | 2/0/0 | `Salt.MR.S15SupplySharp_forall_false` (Salt/MR/S15SupplyVacuity.lean:116), `Salt.MR.S15SupplySharp_not_forall` (Salt/MR/S15SupplyVacuity.lean:81) |
| `Salt.MR.S15SupplySharp_gk` | OPEN | HALF | 1 | 2/0/0 | `Salt.MR.S15SupplySharp_gk_forall_false` (Salt/MR/S15SupplyVacuity.lean:128), `Salt.MR.S15SupplySharp_gk_not_forall` (Salt/MR/S15SupplyVacuity.lean:97) |
| `Salt.MR.S15Supply_gk` | OPEN | HALF | 1 | 2/0/0 | `Salt.MR.S15Supply_gk_empty` (Salt/MR/S15Compose.lean:2067), `Salt.MR.S15Supply_gk_not_forall` (Salt/MR/S15Compose.lean:2074) |
| `Salt.MR.SocketBaseL` | GUARDED | - | 201 | 0/0/2 | `Salt.MR.doorFuseFrame_L_gRows_kill` (Salt/MR/DoorFuseFrameKillL.lean:137), `Salt.MR.doorFuseFrame_L_gk_gRows_kill` (Salt/MR/DoorFuseFrameKillL.lean:148) |
| `Salt.MR.m4SmallGradeFits` | GUARDED | - | 43 | 0/0/2 | `Salt.MR.logChowla2_capstone_antecedents_false` (Salt/MR/S12CapstoneVacuity.lean:165), `Salt.MR.logChowla2_capstone_gk_antecedents_false` (Salt/MR/S12CapstoneVacuity.lean:178) |
| `Salt.SW.NoSiegelZerosAt` | OPEN | HALF | 132 | 2/0/0 | `Salt.SW.not_noSiegelZerosAt_of_log_five_lt` (Salt/SW/StandoffRange.lean:53), `Salt.SW.not_noSiegelZerosAt_two` (Salt/SW/StandoffRange.lean:83) |
| `Salt.Chen.windowDisjoint` | STRUCTURAL | - | 2 | 0/0/1 | `Salt.Chen.tripleSet_box_windowDisjoint` (Salt/Chen/SwitchDyadic.lean:206) |
| `Salt.Entropy.Chowla.MRTUniformityXiAff` | OPEN | - | 0 | 0/0/1 | `Salt.Entropy.Chowla.contradiction_of_mrtDoorXiAff` (Salt/Entropy/Chowla/StrideFork.lean:651) |
| `Salt.Entropy.Chowla.MRTUniformityXiL2Aff` | OPEN | HALF | 1 | 0/0/1 | `Salt.Entropy.Chowla.contradiction_of_mrtDoorXiL2Aff` (Salt/Entropy/Chowla/StrideFork.lean:685) |
| `Salt.Entropy.Chowla.PmNormalized` | GUARDED | - | 9 | 1/0/0 | `Salt.Entropy.Chowla.delta1w_not_pmNormalized` (Salt/Entropy/Chowla/PinDichotomy.lean:378) |
| `Salt.Entropy.Chowla.TwinDetecting'` | GUARDED | - | 2 | 1/0/0 | `Salt.Entropy.Chowla.slack_witness_not_twinDetecting'` (Salt/Entropy/Chowla/PinDichotomy.lean:114) |
| `Salt.MR.BlockSmallG` | GUARDED | - | 0 | 1/0/0 | `Salt.MR.not_blockSmallG_pred_of_mem_TsetG` (Salt/MR/TLegCover.lean:99) |
| `Salt.MR.DoorRowCarriedT0_gk` | OPEN | HALF | 6 | 0/0/1 | `Salt.MR.m4_wave_closed_coprime_discharged_False_gk` (Salt/MR/M4Collapse.lean:432) |
| `Salt.MR.M4BlockMeanSq` | GUARDED | - | 3 | 0/0/1 | `Salt.MR.m4_door_False_of_blockMeanSq` (Salt/MR/M4BridgeCover.lean:495) |
| `Salt.MR.M4BlockMeanSq_gk` | GUARDED | - | 3 | 0/0/1 | `Salt.MR.m4_door_False_of_blockMeanSq_gk` (Salt/MR/M4BridgeCover.lean:652) |
| `Salt.MR.M4ChiFreeRowMeanSq` | OPEN | HALF | 3 | 0/0/1 | `Salt.MR.m4_wave_closed_coprime_discharged_False` (Salt/MR/M4Collapse.lean:254) |
| `Salt.MR.M4ChiFreeRowMeanSq_L` | OPEN | HALF | 3 | 0/0/1 | `Salt.MR.m4_wave_closed_coprime_discharged_False_L` (Salt/MR/M4RowAssemblyLinear.lean:516) |
| `Salt.MR.M4ChiFreeRowMeanSq_gk` | OPEN | HALF | 3 | 0/0/1 | `Salt.MR.m4_wave_closed_coprime_discharged_False_gk` (Salt/MR/M4Collapse.lean:432) |
| `Salt.MR.M4ClassBlockMeanSq` | GUARDED | - | 4 | 0/0/1 | `Salt.MR.m4_wave_closed_False` (Salt/MR/M4WaveClosed.lean:604) |
| `Salt.MR.M4ClassBlockMeanSq_gk` | GUARDED | - | 4 | 0/0/1 | `Salt.MR.m4_wave_closed_False_gk` (Salt/MR/M4WaveClosed.lean:1107) |
| `Salt.MR.M4RowMeanSq` | OPEN | HALF | 3 | 0/0/1 | `Salt.MR.m4_wave_False` (Salt/MR/M4Join.lean:449) |
| `Salt.MR.M4RowMeanSq_gk` | OPEN | HALF | 2 | 0/0/1 | `Salt.MR.m4_wave_False_gk` (Salt/MR/M4Join.lean:717) |
| `Salt.MR.M4SievedDoorSq` | GUARDED | - | 14 | 0/0/1 | `Salt.MR.m4_door_False_of_live` (Salt/MR/M4Close.lean:552) |
| `Salt.MR.M4SievedDoorSq_gk` | GUARDED | - | 11 | 0/0/1 | `Salt.MR.m4_door_False_of_live_gk` (Salt/MR/M4Close.lean:946) |
| `Salt.MR.MRTBandCount` | OPEN | HALF | 1 | 0/0/1 | `Salt.MR.mrtBands_bandCount_incompatible_at_one` (Salt/MR/MRTPropA3.lean:601) |
| `Salt.MR.MRTBands` | FRAME | FRAME | 6 | 0/0/1 | `Salt.MR.mrtBands_bandCount_incompatible_at_one` (Salt/MR/MRTPropA3.lean:601) |
| `Salt.MR.MRTLargeRangeEquidistribution` | OPEN | - | 0 | 1/0/0 | `Salt.MR.not_mrtLargeRangeEquidistribution` (Salt/MR/MRTPropA3.lean:4395) |
| `Salt.MR.MRTLemmaA4ii` | OPEN | - | 0 | 1/0/0 | `Salt.MR.not_mrtLemmaA4ii` (Salt/MR/MRTPropA3.lean:1482) |
| `Salt.MR.MRTLemmaA6` | OPEN | - | 0 | 1/0/0 | `Salt.MR.not_mrtLemmaA6` (Salt/MR/MRTLemmaA6Vacuity.lean:35) |
| `Salt.MR.MRTLemmaA6Statement` | OPEN | - | 0 | 1/0/0 | `Salt.MR.not_mrtLemmaA6Statement` (Salt/MR/MRTLemmaA6Vacuity.lean:125) |
| `Salt.MR.MRTLemmaA7Statement` | OPEN | - | 0 | 1/0/0 | `Salt.MR.not_mrtLemmaA7Statement` (Salt/MR/MRTPropA3.lean:3931) |
| `Salt.MR.MRTPropA3` | OPEN | - | 0 | 1/0/0 | `Salt.MR.not_mrtPropA3` (Salt/MR/MRTPropA3Vacuity.lean:581) |
| `Salt.MR.MRTPropA3Statement` | OPEN | - | 0 | 1/0/0 | `Salt.MR.not_mrtPropA3Statement` (Salt/MR/MRTPropA3Vacuity.lean:705) |
| `Salt.MR.MSelect'` | GUARDED | - | 5 | 0/0/1 | `Salt.MR.s14_compose_stops_of_MSelect'` (Salt/MR/S14Compose.lean:379) |
| `Salt.MR.MSelect'_gk` | GUARDED | - | 4 | 0/0/1 | `Salt.MR.s14_compose_stops_of_MSelect'_gk` (Salt/MR/S14Compose.lean:553) |
| `Salt.MR.S15Sel'` | GUARDED | - | 8 | 0/0/1 | `Salt.MR.s15_sel'_empty_at_closed_forms` (Salt/MR/S15Witness.lean:755) |
| `Salt.MR.SocketBaseLH` | GUARDED | - | 186 | 1/0/0 | `Salt.MR.socketBaseLH_at_zero_false` (Salt/MR/TierSSocket.lean:140) |
| `Salt.TwinBar.BadHyp` | OPEN | - | 0 | 1/0/0 | `Salt.TwinBar.badHyp_false` (Salt/TwinBar/SiegelTwin.lean:153) |

## DISJUNCTION AND CASE-SPLIT SITES (85; first 85, ordered by path)

By kind: case split `by_cases` 82 · prop-def body 2 · theorem conclusion 1.

| kind | declaration | file:line | P (polarity) |
|---|---|---|---|
| case split `by_cases` | `Salt.BrunLower.peel_term_eq` | Salt/BrunLower/Lemma3.lean:283 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.BrunLower.peel_term_eq` | Salt/BrunLower/Lemma3.lean:288 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.BrunLower.overcount` | Salt/BrunLower/Lemma3.lean:587 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.BrunLower.overcount` | Salt/BrunLower/Lemma3.lean:588 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.BrunLower.errSum_le_remainder_prod` | Salt/BrunLower/Pair.lean:84 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.BrunLower.peel_term_nonneg` | Salt/BrunLower/Pointwise.lean:116 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.BrunLower.peel_term_nonneg` | Salt/BrunLower/Pointwise.lean:122 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.BrunLower.remainder_prod_bound_of_R` | Salt/BrunLower/Remainder.lean:580 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.Certs.lamStar_eq` | Salt/Certs/HeathBrownLemma5.lean:90 | `Salt.HB.Admissible` |
| case split `by_cases` | `Salt.Chen.triplePrimeSum_le` | Salt/Chen/Assembly.lean:337 | `Salt.Chen.TripleP` |
| case split `by_cases` | `Salt.Chen.diagSum_le_bandDiagCount` | Salt/Chen/BandClose.lean:264 | `Salt.Chen.cwin` |
| case split `by_cases` | `Salt.Chen.symRectCount_eq_card` | Salt/Chen/BandIdent.lean:399 | `Salt.Chen.cwin` |
| case split `by_cases` | `Salt.Chen.diagSum_eq_card` | Salt/Chen/PDiag.lean:97 | `Salt.Chen.cwin` |
| case split `by_cases` | `Salt.Chen.diagSum_le_diagSum_true` | Salt/Chen/PDiag.lean:106 | `Salt.Chen.cwin` |
| case split `by_cases` | `Salt.Chen.diagAggW_le_honest` | Salt/Chen/PDiag.lean:447 | `Salt.Chen.cwin` |
| case split `by_cases` | `Salt.Chen.triplePrimeSum_le_sifted` | Salt/Chen/SwitchSieve.lean:250 | `Salt.Chen.TripleP` |
| case split `by_cases` | `Salt.Chen.triplePrimeSumW_le_sifted` | Salt/Chen/SwitchW.lean:260 | `Salt.Chen.TripleP` |
| case split `by_cases` | `Salt.Chen.buchstab_defect` | Salt/Chen/TnInduction.lean:617 | `Salt.Chen.rosserCond` |
| case split `by_cases` | `Salt.Chen.p2Ind_split` | Salt/Chen/TwinDeficit.lean:166 | `Salt.Chen.IsE2` |
| case split `by_cases` | `Salt.Chen.chenWeightA_le_indicator_of_sifted` | Salt/Chen/WeightFamily.lean:123 | `Salt.Chen.IsP2` |
| case split `by_cases` | `Salt.Chen.chen_weight_le_indicator` | Salt/Chen/WeightTrivia.lean:378 | `Salt.Chen.IsP2` |
| case split `by_cases` | `Salt.Fulcrum.fulcrum_dichotomy` | Salt/Fulcrum/Dichotomy.lean:105 | `Salt.Fulcrum.FulcrumQualityMin` |
| case split `by_cases` | `Salt.Goldbach.goldTriplePrimeSumW_le_sifted` | Salt/Goldbach/Asm5.lean:64 | `Salt.Chen.TripleP` |
| case split `by_cases` | `Salt.Goldbach.goldSymRectCount_eq_card` | Salt/Goldbach/BandIdent.lean:707 | `Salt.Goldbach.goldCwin` |
| case split `by_cases` | `Salt.Goldbach.gold_diagSum_eq_card` | Salt/Goldbach/PDiag.lean:70 | `Salt.Goldbach.goldCwin` |
| case split `by_cases` | `Salt.Goldbach.gold_diagSum_le_diagSum_true` | Salt/Goldbach/PDiag.lean:79 | `Salt.Goldbach.goldCwin` |
| case split `by_cases` | `Salt.Goldbach.gold_diagAggW_le_honest` | Salt/Goldbach/PDiag.lean:283 | `Salt.Goldbach.goldCwin` |
| case split `by_cases` | `Salt.HB.lamSum_S_decomp` | Salt/HB/CrownAssembly.lean:1342 | `Salt.BrunLower.chi` |
| prop-def body | `Salt.HB.HeathBrownDichotomyPoly` | Salt/HB/CrownTheorem1.lean:6330 | `TwinPrimeConjecture`, `Salt.HB.NoSiegelZerosPoly` |
| case split `by_cases` | `Salt.HB.fulcrum_dichotomy_poly` | Salt/HB/CrownTheorem1.lean:6435 | `Salt.HB.FulcrumQualityPoly` |
| case split `by_cases` | `Salt.HB.uncov_mem_cover` | Salt/HB/L2cMop.lean:398 | `Salt.HB.T2JunkBlock` |
| case split `by_cases` | `Salt.HB.uncov_mem_cover` | Salt/HB/L2cMop.lean:424 | `Salt.HB.T3FJunkBlock` |
| case split `by_cases` | `Salt.HB.uncov_mem_cover` | Salt/HB/L2cMop.lean:468 | `Salt.HB.TswJunkV` |
| case split `by_cases` | `Salt.N7.moebius_step` | Salt/HB/Lemma5Bilinear.lean:704 | `Salt.HB.Admissible` |
| case split `by_cases` | `Salt.N7.LamStar_eq_moebius_hbQ` | Salt/HB/Lemma5Bilinear.lean:748 | `Salt.HB.Admissible` |
| case split `by_cases` | `Salt.HB.exists_firstFailure` | Salt/HB/RosserDim4FL.lean:602 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.HB.firstFailure_decomposition` | Salt/HB/RosserDim4FL.lean:657 | `Salt.BrunLower.chi` |
| case split `by_cases` | `Salt.HB.LamStar_sub_LamTilde_eq_starDiff` | Salt/HB/StarStep.lean:100 | `Salt.HB.Admissible` |
| case split `by_cases` | `Salt.HB.starErrBound_nonneg` | Salt/HB/StarStep.lean:199 | `Salt.HB.HasExcSq` |
| case split `by_cases` | `Salt.HB.abs_starDiff_le_starErrBound` | Salt/HB/StarStep.lean:209 | `Salt.HB.HasExcSq` |
| case split `by_cases` | `Salt.HB.hChiArith_mult` | Salt/HB/TwistChain.lean:210 | `Salt.HB.Admissible` |
| case split `by_cases` | `Salt.MR.indicator_mul_shift_up` | Salt/MR/M4Band.lean:126 | `Salt.MR.MemS` |
| case split `by_cases` | `Salt.MR.errC_normSq_le` | Salt/MR/M4ParsevalStone.lean:75 | `Salt.MR.MemS` |
| case split `by_cases` | `Salt.MR.indicator_mul_punct` | Salt/MR/M4Puncture.lean:144 | `Salt.MR.MemSPunct` |
| case split `by_cases` | `Salt.MR.indicator_mul_dilate` | Salt/MR/M4Residue.lean:220 | `Salt.MR.MemS` |
| case split `by_cases` | `Salt.MR.sum_memS_dilate` | Salt/MR/M4Residue.lean:242 | `Salt.MR.MemS` |
| case split `by_cases` | `Salt.MR.ramTailWeight_isMultiplicative` | Salt/MR/MobiusChiRamare.lean:281 | `Salt.MR.WindowSmooth` |
| case split `by_cases` | `Salt.MR.ramTailWeight_isMultiplicative` | Salt/MR/MobiusChiRamare.lean:282 | `Salt.MR.WindowSmooth` |
| case split `by_cases` | `Salt.MR.maskTailWeight_isMultiplicative` | Salt/MR/MobiusChiRamareUnion.lean:272 | `Salt.MR.MaskSmooth` |
| case split `by_cases` | `Salt.MR.maskTailWeight_isMultiplicative` | Salt/MR/MobiusChiRamareUnion.lean:273 | `Salt.MR.MaskSmooth` |
| case split `by_cases` | `Salt.MR.prod_one_sub_gJ` | Salt/MR/Sec9Glue.lean:234 | `Salt.MR.MemS` |
| case split `by_cases` | `Salt.MR.lemma5_middle` | Salt/MR/Sec9Glue.lean:256 | `Salt.MR.MemS` |
| case split `by_cases` | `Salt.MR.wt_mul` | Salt/MR/ShiuMoment.lean:181 | `Salt.MR.BlockSmooth` |
| case split `by_cases` | `Salt.MR.thm_a2'_L` | Salt/MR/ThmA2Linear.lean:1193 | `Salt.MR.CapFreeFloor` |
| case split `by_cases` | `Salt.MR.thm_a2'_L_gk_kwide` | Salt/MR/ThmA2Linear.lean:1851 | `Salt.MR.CapFreeFloor` |
| case split `by_cases` | `Salt.MR.thm_a2'` | Salt/MR/ThmA2Rows.lean:692 | `Salt.MR.CapFreeFloor` |
| case split `by_cases` | `Salt.MR.thm_a2'_gk` | Salt/MR/ThmA2Rows.lean:1546 | `Salt.MR.CapFreeFloor` |
| case split `by_cases` | `Salt.Maynard.compat_moebius_expansion` | Salt/Maynard/CollisionQuant.lean:1664 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.S2m_ge_compatMain_lod_uniform` | Salt/Maynard/LevelConsume.lean:451 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.classSum_pp2_le` | Salt/Maynard/PpFold.lean:227 | `Salt.Maynard.isPrimeSq` |
| case split `by_cases` | `Salt.Maynard.pp2Term_le_ppTerm` | Salt/Maynard/PpFold.lean:332 | `Salt.Maynard.isPrimeSq` |
| case split `by_cases` | `Salt.Maynard.S1_le_main_add_error` | Salt/Maynard/S1Bound.lean:170 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.S1_le_main_add_errorW` | Salt/Maynard/S1Bound.lean:480 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.compat_moebius_expansion_M` | Salt/Maynard/S2Collision.lean:294 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.abs_S2m_sub_compatMain_le` | Salt/Maynard/S2CompatEH.lean:111 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.abs_S2m_sub_compatMain_le` | Salt/Maynard/S2CompatEH.lean:133 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.abs_S2m_sub_compatMain_le` | Salt/Maynard/S2CompatEH.lean:140 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.abs_S2m_sub_compatMain_le_disc` | Salt/Maynard/S2CompatEH.lean:175 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.abs_S2m_sub_compatMain_le_disc_R_uniform` | Salt/Maynard/S2CompatEHFinal.lean:81 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.S2m_ge_compatMain_eh_uniform` | Salt/Maynard/S2CompatEHFinal.lean:252 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.abs_S2mW_sub_compatMainW_le` | Salt/Maynard/S2CompatEHW.lean:75 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.abs_S2mW_sub_compatMainW_le` | Salt/Maynard/S2CompatEHW.lean:97 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.abs_S2mW_sub_compatMainW_le` | Salt/Maynard/S2CompatEHW.lean:104 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.compat_pair_fiber_leW` | Salt/Maynard/S2CompatEHW.lean:466 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.abs_S2mW_sub_compatMainW_le_disc_R_uniform` | Salt/Maynard/S2CompatEHW.lean:539 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.s2CompatMain_eq` | Salt/Maynard/S2Eh.lean:240 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.s2CompatMainW_eq` | Salt/Maynard/S2Eh.lean:822 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Maynard.compat_pair_fiber_le` | Salt/Maynard/S2FiberCount.lean:434 | `Salt.Maynard.IsCollisionPair` |
| theorem conclusion | `Salt.Maynard.shiu_class_cover` | Salt/Maynard/ShiuDecomp.lean:393 | `Salt.Maynard.shiuClassDeg`, `Salt.Maynard.shiuClassI`, `Salt.Maynard.shiuClassII`, `Salt.Maynard.shiuClassIIIIV` |
| case split `by_cases` | `Salt.MaynardK.S2mW_ge_compatMain_half_uniform` | Salt/MaynardK/S2Half.lean:157 | `Salt.Maynard.IsCollisionPair` |
| case split `by_cases` | `Salt.Twelve.powerful_sum_bounded` | Salt/Twelve/PhiUpper.lean:443 | `Salt.Twelve.IsPowerful` |
| case split `by_cases` | `Salt.Twelve.windowWeight_col_le` | Salt/Twelve/PhiUpperReindex.lean:247 | `Salt.Twelve.IsPowerful` |
| case split `by_cases` | `Salt.Twelve.S2mW_ge_compatMain_theta_uniform` | Salt/Twelve/WinCore.lean:405 | `Salt.Maynard.IsCollisionPair` |
| prop-def body | `Salt.TwinBar.HeathBrownDichotomy` | Salt/TwinBar/SiegelTwin.lean:97 | `TwinPrimeConjecture`, `Salt.TwinBar.NoSiegelZeros` |
| case split `by_cases` | `Salt.TwinBar.heathBrown_iff_dichotomy` | Salt/TwinBar/SiegelTwin.lean:142 | `Salt.TwinBar.NoSiegelZeros` |

## Audited results item 1 classes `no-hypothesis-found` whose only corpus-Prop binder is under ¬ (5)

- `Salt.Chen.chen_weight_le_indicator` (Salt/Chen/WeightTrivia.lean:373)
- `Salt.Entropy.Chowla.decrement_exists_of_tower` (Salt/Entropy/Chowla/Endpoints.lean:98)
- `Salt.Entropy.Chowla.decrement_exists_of_tower_aff` (Salt/Entropy/Chowla/StrideDecrement.lean:684)
- `Salt.MR.flat_head_uniform_xceil_eps` (Salt/MR/FlatDoorEpsChain.lean:561)
- `Salt.MR.flat_head_uniform_xceil_epsW` (Salt/MR/FlatDoorEpsRung2.lean:4740)

