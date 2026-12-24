/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Certs.Vaughan
import Salt.Certs.ParityGap
import Salt.Certs.ZetaPowRegion
import Salt.Certs.ChowlaSpine
import Salt.Certs.BoundedGaps
import Salt.Certs.Chen
import Salt.Certs.Vmvt
import Salt.Tactic.AuditAxioms
import Salt.Certs.Kloosterman
import Salt.Certs.SiegelWalfisz
import Salt.Certs.LargeSieve
import Salt.Certs.ChenGoldbach
import Salt.Certs.TwinBar
import Salt.Certs.ChowlaSingleScale
import Salt.Certs.SignTransfer
import Salt.Certs.TwistedTwinSum
import Salt.Certs.PrimesInProgressions
import Salt.Certs.Standoff
import Salt.Certs.ParityWall
import Salt.Certs.TwinRatio
import Salt.Certs.NotPretentious
import Salt.Certs.FlatTower
import Salt.Certs.TwinPrimes
import Salt.Certs.Dichotomy
import Salt.Certs.HeathBrownLemma5
import Salt.Certs.LeastK
import Salt.Certs.BlindWeights
import Salt.Certs.Repulsion
import Salt.Certs.TwinCount
import Salt.Certs.LinearSieve
import Salt.Certs.FundamentalLemma
import Salt.Certs.Moebius
import Salt.Certs.HilbertInequality
import Salt.Certs.WeightNoGo
import Salt.Certs.ArithmeticLargeSieve
import Salt.Certs.SeparatedLargeSieve
import Salt.Certs.KloostermanSums
import Salt.Certs.TwinFreeIntegers
import Salt.Certs.LiouvilleWindows
import Salt.Certs.TwinConstant
import Salt.Certs.Witnesses

/-!
# `Salt/Certs/` — the comprehensibility-certificate layer, roll-call

Campaign: `saltworks/docs/cert-layer-design-0811.md`, opened at the Captain's word
2026-08-11 as the workflow's **fifth deliverable** (implementation · specification ·
proof · tests · **certificates**).

A certificate file restates one paper-cited headline claim in simplified, primitive
vocabulary and carries a **kernel proof linking the restatement to the landed
theorem** — the proof is what separates a certificate from documentation. Each file
declares its DIRECTION (`iff` where true, `←`-implication otherwise) and states in
its docstring exactly what, if anything, was traded for readability.

## LANDED
* `Salt/Certs/Vaughan.lean` — `cert_vaughan`, certifying `Salt.LS.vaughan`.
  Direction: **equality**, no generality traded. Names the three summands
  (`typeI`, `cross`, `typeII`) so the shape `Λ = TypeI − Cross + TypeII` is legible
  from the certificate alone. Its docstring also records that this corpus claims
  **no priority** on Vaughan's identity (independently and publicly formalized
  earlier — see the file).

* `Salt/Certs/ParityGap.lean` — `cert_parity_gap`, certifying
  `Salt.Parity.sufficient_true_not_parityInv` (Pi `thm:gap`). Direction:
  **same proposition**, nothing traded. Carries the mechanism in one line (the witness
  is `twinFree`, whose twin mass is identically `0`) and **reports that TWO of the four
  stated hypotheses were unused** in the landed proof — `1 ≤ A₀` and
  `E oneWeight` — and were DROPPED at the 2026-08-11 re-cut (`f4188dfd`); the cert now
  certifies the stronger, re-cut statement.

* `Salt/Certs/ZetaPowRegion.lean` — `cert_zeta_zero_free_pow`, certifying
  `Salt.Vk.zeta_zero_free_region_pow` (Pi `thm:pow`). Direction: **contrapositive**,
  logically equivalent, nothing traded. States the result as *a region containing no
  zeros* rather than as an inequality satisfied by every zero — which is what the phrase
  "zero-free region" means — and records that **the `∃ c T₀` in the landed statement is
  not evidence of inexplicitness**: the chain bottoms out in `K = 8104`,
  `t₀ = exp (exp 100)`, so Pi's word "effective" is earned by the proof.

* `Salt/Certs/ChowlaSpine.lean` — `cert_log_chowla_door_only`, certifying
  `Salt.Entropy.Chowla.log_chowla_two_door_only` (Pi `thm:spine`). Direction: **same
  proposition**, nothing traded. Both opaque predicates are **unfolded in place**:
  `MRTUniformity` becomes the explicit log-averaged bound over every window length and
  every frequency, and `¬ logChowla2Fails` becomes the Chowla bound
  `|∑ λ(n)λ(n+1)/n| ≤ ε·log ω` itself. *That the unfolded form closes by `exact` is the
  proof the unfolding is definitional, not merely plausible.* **TWO certs in this file** —
  `thm:spine` names two declarations under one label, and evidence's adequacy arm caught
  that the first version covered only one. ⚠️ **The first carries no content as stated**: its
  `δ₀` may depend on the regime, and for a small `δ₀` its hypothesis is false
  (`Salt.MR.cert_log_chowla_door_only_isFree`). The one to cite is the second,
  `cert_log_chowla_budget_head`, where `ε` and `δ₀` are fixed before the regime.

* `Salt/Certs/BoundedGaps.lean` — `cert_bounded_gaps` (+ `_iff`,
  `_infinitely_many`, `_infinitely_many_iff`), certifying
  `Salt.SW.bounded_gaps_unconditional`. Direction: **implication from the landed
  theorem, with the no-trade claim KERNEL-PROVED** — `cert_bounded_gaps_iff` states
  the landed matrix verbatim as its LHS, so the type-check itself certifies the
  paraphrase; the `Set.Infinite` rendering is likewise tied by a proved iff (the
  executor's own first draft called it "genuinely weaker" — false, caught by rule 2,
  repaired by proof rather than rewording). Zero hypotheses, stated as such.
  (W-CERT-1 executor draft; landed at the helm.)

* `Salt/Certs/Chen.lean` — `cert_chen` + `cert_chen_omega`, certifying
  `Salt.Chen.chen_headline` and `Salt.Fulcrum.chen_omega_prod_le_three` (one paper
  phrase, three declarations — the header carries the phrase→declaration map;
  the Goldbach half is row 6, NOT certified here). Direction: **same proposition**
  both (set equality; Ω rendered as `primeFactorsList.length`, bridged by mathlib's
  `cardFactors_apply`). The `IsP2 2` threshold clauses are vacuous and their
  omission is kernel-checked (the reverse inclusion rebuilds them from primality).
  The one-directional superset transport behind the Ω-corollary is FENCED in the
  docstring: the `Ω(p+2) ≤ 2` reading is a reader's gloss, its converse unproved
  in this corpus. (W-CERT-1 executor draft; landed at the helm.)

* `Salt/Certs/Vmvt.lean` — `cert_vmvt` (+ `_iff`), certifying `Salt.Vmvt.vmvt`
  (Pi `thm:vmvt`; the Appendix A decode finished to primitive vocabulary).
  Direction: **same proposition, kernel-tied by an UNCONDITIONAL iff** — the solution
  count becomes a literal set-builder count (`Set.ncard`, no `Salt.*` name survives),
  the constant collapses to the single power `k^(24k²r)` (⚠️ house-RE-GRADED, generous
  by design — the header forbids reading it as sharp), and the exponent
  `2rk − k(k+1)/2 + (k²/2)(1−1/k)^r` is inlined (the load-bearing half; matches
  Vaughan 24.5 exactly). **First hypothesis-carrying cert**, so rule 6's vacuity
  control debuts: satisfiability witnessed in-file at `(k,r,x) = (2,1,1)`.
  (Maestro's row, landed at the helm.)

* `Salt/Certs/TwinBar.lean` — `cert_twin_bar`, `cert_no_twin_weight`, `cert_least_k`
  (+ `cert_twin_bar_witness` and its two carrier lemmas), certifying
  `Salt.TwinBar.twin_bar`, `no_twin_weight` and `least_k_theorem` — **THE WALL**, row 11,
  three declarations in one file because they are one story. Direction: **same
  proposition** for all three, each proved by `exact`. The `k = 2` pair is unfolded to
  primitive vocabulary — **no `Salt.*` name survives in `cert_twin_bar` or
  `cert_no_twin_weight`**, only `∫`, `^`, `+`, `<`, `≤` and `Real.log`.
  ⭐ **THE CARRIER ASYMMETRY IS THE RULE-2 TRAP HERE and the header states it rather
  than smoothing it:** the three no-gos are about continuous real weights on the real
  simplices, while the `k = 5` conjunct is an exact `ℚ` certificate at one explicit
  polynomial — *"the least `k` is 5"* as plain English claims a single object the theorem
  does not provide; `Salt/Certs/LeastK.lean` has the statement with one object.
  ⚠️ **Rule 1 is applied BY DOCSTRING for the `k = 3`/`k = 4` conjuncts** (unfolding them
  yields fifteen nested integrals with no gain); declared in the header, not silent.
  Rule 6: `cert_twin_bar` carries hypotheses ⇒ **NON-DEGENERACY witness**, and the
  degenerate one it rejects is named — `F ≡ 0` is continuous, satisfies every hypothesis,
  and makes the bound read `0 ≤ 0`. The witness is `F ≡ 1`, where the mass is `1/2 > 0`
  and the bar reads `2/3 ≤ log 2` — **non-vacuous AND near-sharp, a 3.9 % margin.**
  The other two certs are hypothesis-free ⇒ EXEMPT.

The files below certify or open names cited in `docs/RESULTS.md` that neither paper pins by name, so
they have no row in the anchor table. Each says in its header what its theorem does not say.

* `Salt/Certs/ChowlaSingleScale.lean` — `cert_log_chowla_windows`, `cert_log_chowla_along_sequence`,
  `cert_log_chowla_rated_iff`, `cert_log_chowla_rated`, certifying
  `Salt.MR.logChowla2_epsFamily_flatDoor_floor_holds` (the first two: an implication, no `Salt.*`
  name left) and `Salt.MR.logChowla2_v7_rated` (an equivalence: twelve of its fifteen existential
  variables say nothing about the sum). The windows are ones that the proof chooses, so this is not
  Tao's theorem.

* `Salt/Certs/SignTransfer.lean` — `cert_sign_function_iff`, `cert_sign_transfer`,
  `cert_sign_transfer_liouville`, certifying `Salt.HB.S1_le_S2Gen` and
  `Salt.HB.LamTildeGen_lamR_eq_vonMangoldt`. Direction: **same statements**, written out.
  `cert_sign_transfer_strict` is the witness: the inequality can be strict.

* `Salt/Certs/TwistedTwinSum.lean` — `cert_twisted_twin_sum`, certifying
  `Salt.HB.hb_l2c_master_unconditional` and, on its window, `Salt.HB.S1_le_S2`. Direction: **same
  inequalities**, with the window, the twisted weight and the sum over primes described in the
  statement.

* `Salt/Certs/PrimesInProgressions.lean` — `cert_bombieri_vinogradov`,
  `cert_bombieri_vinogradov_max`, `cert_bombieri_vinogradov_psi`, `cert_gaps_le_twelve`,
  `cert_gaps_le_twelve_of_level`, `cert_bounded_gaps_of_half`, `cert_variance_in_progressions`,
  certifying `Salt.SW.hasLevel_half`, `Salt.SW.pi_BV_choice`, `Salt.SW.psi_BV_choice`,
  `Salt.Twelve.gaps_le_twelve`, `Salt.Twelve.gaps_le_twelve_of_hasLevel`,
  `Salt.Maynard.bounded_gaps_from_eh_complete` and `Salt.LS.bdh`. The maximum over residues is
  written as a bound for every choice of one residue to each modulus, which is the same statement;
  the theorems on gaps rest on hypotheses that are not proved and say so.

* `Salt/Certs/Moebius.lean` — `cert_moebius_sum`, `cert_moebius_sum_twisted`, certifying
  `Salt.SW.mmuRate_holds` and `Salt.MR.mmuChiRate_holds_gated`: the sum of `μ(n)`, alone and with a
  character and a factor `n^{it}`, saves any power of `log y`. **Same propositions.**

* `Salt/Certs/HilbertInequality.lean` — `cert_hilbert_inequality`, certifying
  `Salt.MR.mvHilbertUniform_holds`. **Same proposition**, with its name unfolded.

* `Salt/Certs/ArithmeticLargeSieve.lean` — `cert_arithmetic_large_sieve`, certifying
  `Salt.LS.arithmetic_LS`. **Same proposition**, with the exponential sum written out.

* `Salt/Certs/SeparatedLargeSieve.lean` — `cert_large_sieve_separated_points`, certifying
  `Salt.LS.analytic_LS` with no name of this library left, and its use at equally spaced points,
  `cert_large_sieve_equally_spaced`. Direction: **a little more** (`δ ≤ 1/2` is not asked for).

* `Salt/Certs/KloostermanSums.lean` — `cert_kloosterman_bound`, certifying
  `Salt.Weil.norm_kloosterman_estermann_nat_of_v2_le`, and its case at a prime, `cert_weil_bound`.
  Direction: **same proposition**, with the sum written out.

* `Salt/Certs/TwinFreeIntegers.lean` — `cert_twin_free_integers`, certifying the second half of
  `Salt.Parity.twinFree_mem`, the step that carries the gap theorem. **Same proposition**, with
  the two sums and the weight written out.

* `Salt/Certs/LiouvilleWindows.lean` — `cert_liouville_short_windows_mean_square`, certifying
  `Salt.MR.flatDoorAllGradesW_holds` at the frequency 0 and `ε = 1/500`;
  `cert_liouville_twisted_windows`, certifying `Salt.MR.mrtUniformityXi_holds_flat`, and its case
  at the frequency 0, `cert_liouville_short_windows`. Direction: **less** (the header
  names the main conditions that are left out).

* `Salt/Certs/TwinConstant.lean` — `cert_twin_count_constant`, certifying
  `Salt.HardyLittlewood.Sel.twinCounting_upper_selberg`, and `cert_mertens_twin`, certifying
  `Salt.Mertens.mertens_twin_density_singularSeries`. Direction: **the same statements**, with
  the twin prime constant written as its product.

* `Salt/Certs/WeightNoGo.lean` — `cert_no_readable_certificate`, certifying
  `Salt.Chen.no_readable_certificate`. **Same proposition**, with its twelve conditions written out.

* `Salt/Certs/Standoff.lean` — `cert_standoff_iff`, `cert_no_siegel_zeros_iff`: what the hypothesis
  of the `_of_standoff` theorems says. Direction: **equivalences**. It certifies a hypothesis, and
  nothing in it says that the hypothesis is true.

* `Salt/Certs/ParityWall.lean` — `cert_parity_wall`, `cert_parity_wall_count`,
  `cert_parity_wall_fixed_level`, certifying `Salt.TwinBar.parity_wall_unconditional_local`,
  `Salt.TwinBar.siftedSum_sMinus` and
  `Salt.TwinBar.no_parity_beating_certificate_unconditional`. Direction: **implication** for the
  first and the third (the sifting range, the density and the total mass are fixed), and the same
  equality for the second. It is the wall for primes, not for twin primes.

* `Salt/Certs/TwinRatio.lean` — `cert_twin_ratio_squeeze`, certifying `Salt.TwinBar.M₂_squeeze`.
  Direction: the same upper bound, and a stronger lower one (the weight is written down).

* `Salt/Certs/NotPretentious.lean` — `cert_prime_distance`, `cert_liouville_away_from_twists`,
  `cert_liouville_away_from_twists_rate`, certifying `Salt.MR.lambda_nonpret`. Direction: **same
  inequality**; the last is an implication that keeps one error term.

* `Salt/Certs/FlatTower.lean` — `cert_flat_tower`, `cert_tower_any_schedule`, certifying five
  names of `Salt/Entropy/Chowla/TowerFlat.lean` in one statement about one sequence, and
  `Salt.Entropy.Chowla.towerShape_width_ge`. Direction: **same inequalities**.
  `cert_flat_tower_witness` shows that the condition on the start can be met.

* `Salt/Certs/TwinPrimes.lean` — `cert_twin_prime_conjecture_iff`, `cert_Z_written_out`,
  `cert_Z_iff_twin_primes`, `cert_twins_of_asymptotic`, certifying `Salt.Parity.Z_implies_TPC`,
  `Salt.Parity.TPC_implies_Z` and `Salt.TwinBar.twinB_min_implies_twins`. Direction:
  **equivalences** for the first three, the last an implication from an open conjecture. `Z θ A₀`
  is the twin prime conjecture under another name, for `0 < θ < 1/2` and `A₀ ≥ 0`.

* `Salt/Certs/Dichotomy.lean` — `cert_fulcrum_iff`, `cert_no_siegel_zeros_of_zeros_away`,
  `cert_dichotomy_iff`, `cert_dichotomy`, certifying `Salt.Fulcrum.fulcrum_dichotomy` and
  `Salt.Fulcrum.not_fulcrum_implies_noSiegelZeros`. Direction: **same implications**. The hypothesis
  of `cert_dichotomy` is not proved in this library.

* `Salt/Certs/HeathBrownLemma5.lean` — `cert_n7_exit_iff`, opening `Salt.HB.N7Exit`, the hypothesis
  of `Salt.HB.heathBrownDichotomy_of_N7`. Direction: **equivalence**. It says what the assumption
  means; the assumption is not proved in this library.

* `Salt/Certs/LeastK.lean` — `cert_least_k_simplex`, certifying `Salt.TwinBar.least_k_simplex`, with
  the two uses `cert_least_k_simplex_at_five` and `cert_least_k_simplex_at_four`. Direction: **same
  proposition**.

* `Salt/Certs/BlindWeights.lean` — `cert_sign_weight_iff`, `cert_blind_iff_one`,
  `cert_one_minus_sign_iff`, `cert_liouville_not_blind`, `cert_blind_needs_one_le`, certifying four
  names of `Salt/Entropy/Chowla/PinDichotomy.lean`. Direction: **equivalences** for the first three,
  with the class of weights written out; the last two are an example and a counterexample.

* `Salt/Certs/Repulsion.lean` — `cert_deuring_heilbronn`, `cert_zeros_pushed_away`, certifying
  `Salt.HB.dh_repulsion_tall_at`. Direction: **an implication**, with fewer conditions than the
  landed theorem: the zero-free region and Landau's theorem supply them.

* `Salt/Certs/TwinCount.lean` — `cert_twin_prime_counting_eq`, `cert_twin_count`, certifying
  `Salt.HardyLittlewood.twinCounting_upper_sharp`. Direction: an equality for the first; the second
  is an **implication**, with `100` in the place of a constant `C ≤ 100`.

* `Salt/Certs/LinearSieve.lean` — `cert_linear_sieve`, `cert_linear_sieve_functions`, with the
  witness `cert_linear_sieve_witness`, certifying `Salt.Chen.linear_sieve_upper_rosser` and
  `Salt.Chen.linear_sieve_lower_rosser` together with the comparison of the main terms that they
  assume. Direction: **a composition**: Rosser's weights and large primes only, and no comparison
  left as a hypothesis.

* `Salt/Certs/FundamentalLemma.lean` — `cert_fundamental_lemma`, with the application
  `cert_fundamental_lemma_interval`, certifying `Salt.HB.fl_dim4_lower` and
  `Salt.HB.fl_dim4_upper` together with the two facts that they assume. Direction: **a
  composition**, at the weight parameter `1/4` and for `z ≥ e^{e^{1500}}`.

## OWED (target list v1, anchored rows remaining)
`psiTot_pnt` [parked pending anchor ruling] — and NOTHING ELSE anchored.
**THE WALL (`twin_bar`/`no_twin_weight`/`least_k_theorem`, anchor = Pi's `neutrality_rate`
:1315) LANDED at `de7429b`, 2026-08-12, and moved to the roll-call above** — re-derived
from the roll-call per this stanza's own warning, not edited on memory.


⛔ **THIS LIST WENT STALE THE SAME WAY THE ANCHOR TABLE'S COUNT DID.** It named
`siegelWalfisz_holds`, `analytic_LS + char_LS` and `norm_kloosterman_estermann` as OWED
while their certs sat in the roll-call *below it in this same file*. **A list of what is
missing is a derived fact and rots exactly like a count** — re-derive it from the roll-call,
never read it. (`scripts/anchor_pin_check.py` ARM 5 checks the anchor table's marks against
the corpus; this list is the same class of claim and is NOT yet under any arm.)

✅ **ROOTED.** `Salt.lean:31` imports `Salt.Certs.All` (maestro, 2026-08-11, at the
first cert's seal), so the hub build replays this tree: full `../saltbuild.sh` green at
9724 jobs with `✓ Salt.Certs.cert_vaughan [3 axioms]` firing inside the hub run, not only
when the file is named. *This paragraph replaced a "rooting is not done" note that my own
commit left behind — it went stale the moment the import landed.*
-/

open Salt.Tactic in
#audit_axioms Salt.Certs.cert_vaughan
  Salt.Certs.cert_parity_gap
  Salt.Certs.cert_zeta_zero_free_pow
  Salt.Certs.cert_log_chowla_door_only
  Salt.Certs.cert_log_chowla_budget_head
  Salt.Certs.cert_bounded_gaps
  Salt.Certs.cert_bounded_gaps_iff
  Salt.Certs.cert_bounded_gaps_infinitely_many
  Salt.Certs.cert_bounded_gaps_infinitely_many_iff
  Salt.Certs.cert_chen
  Salt.Certs.cert_chen_omega
  Salt.Certs.cert_vmvt_iff
  Salt.Certs.cert_vmvt
  Salt.Certs.cert_vaughan_witness
  Salt.Certs.cert_parity_gap_witness
  Salt.Certs.cert_vmvt_witness
  -- row 10 (Nature :202, "the Weil bound for Kloosterman sums"): the landed bound is
  -- ESTERMANN's composite-modulus form; the cert closes the NAME gap by DERIVING the
  -- classical Weil bound 2√p at odd primes, where all three correction factors are one
  Salt.Certs.cert_kloosterman_estermann Salt.Certs.cert_weil_bound_prime
  Salt.Certs.cert_weil_bound_prime_witness
  -- row 7 (Nature :200 + Pi :322, "an unconditional Siegel–Walfisz theorem"): the landed
  -- statement is TWO opaque names deep (SiegelWalfisz, then psiAP); the cert unfolds BOTH
  -- and closes by `exact`, so the kernel certifies the paraphrase
  Salt.Certs.cert_siegel_walfisz
  -- row 8 (Nature :201 + :205, the adversary sentence): the anchor's point is that the
  -- external BV projects took the large sieve as an AXIOM (since fallen), so both certs carry their
  -- CONSTANTS in the statement — δ⁻¹ + 13N and Q² + 13N, explicit, no O(·)
  Salt.Certs.cert_analytic_large_sieve Salt.Certs.cert_char_large_sieve
  Salt.Certs.cert_arithmetic_large_sieve Salt.Certs.cert_no_readable_certificate
  Salt.Certs.cert_large_sieve_separated_points Salt.Certs.cert_large_sieve_equally_spaced
  Salt.Certs.cert_kloosterman_bound Salt.Certs.cert_weil_bound Salt.Certs.cert_weil_bound_witness
  Salt.Certs.cert_twin_free_integers Salt.Certs.cert_twin_free_integers_witness
  Salt.Certs.cert_liouville_twisted_windows Salt.Certs.cert_liouville_short_windows
  Salt.Certs.cert_liouville_short_windows_mean_square
  Salt.Certs.cert_liouville_short_windows_mean_square_applied
  Salt.Certs.cert_twin_count_constant Salt.Certs.cert_twin_count_constant_applied
  Salt.Certs.cert_mertens_twin
  -- witnesses NAMED at the maestro's 11:05 ruling: a witness the census cannot see is a
  -- control the census cannot vouch for. The two level-* rows are the Q = 2 MEASUREMENT
  -- (level 1 primitive, level 2 not), which the docstring's thinness claim rests on
  Salt.Certs.cert_analytic_large_sieve_witness Salt.Certs.cert_char_large_sieve_witness
  Salt.Certs.cert_char_large_sieve_level_one_primitive
  Salt.Certs.cert_char_large_sieve_level_two_not_primitive
  -- row 6 (Nature :202, "Chen's theorem"): the paper's ONE phrase covers TWO theorems and
  -- the corpus proves them as TWO declarations — the twin half is cert_chen above, this is
  -- the GOLDBACH half; the _isP2_iff PROVES the z = 2 size decorations are recoverable, so
  -- dropping them is a restatement and not a weakening
  Salt.Certs.cert_chen_goldbach_isP2_iff Salt.Certs.cert_chen_goldbach
  -- row 11 (THE WALL, anchor Pi :1173 `neutrality_rate`): the k = 2 pair is unfolded to
  -- primitive vocabulary and closes by `exact`, so the kernel certifies the paraphrase;
  -- the witness is NON-DEGENERACY (F ≡ 1, mass 1/2, bar within 3.9% of equality) because
  -- the obvious F ≡ 0 satisfies every hypothesis and makes the bound read 0 ≤ 0
  Salt.Certs.cert_twin_bar Salt.Certs.cert_no_twin_weight Salt.Certs.cert_least_k
  Salt.Certs.cert_twin_bar_witness
  -- headline names of docs/RESULTS.md that neither paper pins (no row in the anchor table)
  Salt.Certs.cert_log_chowla_windows Salt.Certs.cert_log_chowla_along_sequence
  Salt.Certs.cert_log_chowla_rated_iff Salt.Certs.cert_log_chowla_rated
  Salt.Certs.cert_sign_function_iff Salt.Certs.cert_sign_transfer
  Salt.Certs.cert_sign_transfer_liouville Salt.Certs.cert_sign_transfer_strict
  Salt.Certs.cert_twisted_twin_sum
  Salt.Certs.cert_bombieri_vinogradov Salt.Certs.cert_bombieri_vinogradov_max
  Salt.Certs.cert_bombieri_vinogradov_psi Salt.Certs.cert_gaps_le_twelve
  Salt.Certs.cert_gaps_le_twelve_of_level Salt.Certs.cert_variance_in_progressions
  Salt.Certs.cert_standoff_iff Salt.Certs.cert_no_siegel_zeros_iff
  Salt.Certs.cert_parity_wall Salt.Certs.cert_parity_wall_count
  Salt.Certs.cert_twin_ratio_squeeze
  Salt.Certs.cert_prime_distance Salt.Certs.cert_liouville_away_from_twists
  Salt.Certs.cert_liouville_away_from_twists_rate
  Salt.Certs.cert_flat_tower Salt.Certs.cert_flat_tower_witness
  Salt.Certs.cert_tower_any_schedule
  Salt.Certs.cert_twin_prime_conjecture_iff Salt.Certs.cert_Z_written_out
  Salt.Certs.cert_Z_iff_twin_primes Salt.Certs.cert_twins_of_asymptotic
  Salt.Certs.cert_fulcrum_iff Salt.Certs.cert_no_siegel_zeros_of_zeros_away
  Salt.Certs.cert_dichotomy_iff Salt.Certs.cert_dichotomy Salt.Certs.cert_n7_exit_iff
  Salt.Certs.cert_least_k_simplex Salt.Certs.cert_least_k_simplex_at_five
  Salt.Certs.cert_least_k_simplex_at_four
  Salt.Certs.cert_sign_weight_iff Salt.Certs.cert_blind_iff_one
  Salt.Certs.cert_one_minus_sign_iff Salt.Certs.cert_liouville_not_blind
  Salt.Certs.cert_blind_needs_one_le
  Salt.Certs.cert_bounded_gaps_of_half Salt.Certs.cert_parity_wall_fixed_level
  Salt.Certs.cert_deuring_heilbronn Salt.Certs.cert_zeros_pushed_away
  Salt.Certs.cert_twin_prime_counting_eq Salt.Certs.cert_twin_count
  Salt.Certs.cert_linear_sieve Salt.Certs.cert_linear_sieve_functions
  Salt.Certs.cert_linear_sieve_witness
  Salt.Certs.cert_fundamental_lemma Salt.Certs.cert_fundamental_lemma_interval
  Salt.Certs.cert_moebius_sum Salt.Certs.cert_moebius_sum_twisted
  Salt.Certs.cert_hilbert_inequality
  -- each certificate with a hypothesis, applied where its hypotheses hold (Witnesses.lean)
  Salt.Certs.cert_blind_iff_one_witness Salt.Certs.cert_one_minus_sign_iff_witness
  Salt.Certs.cert_sign_transfer_witness Salt.Certs.cert_liouville_away_from_twists_rate_witness
  Salt.Certs.cert_parity_wall_witness Salt.Certs.cert_parity_wall_count_witness
  Salt.Certs.cert_parity_wall_fixed_level_witness Salt.Certs.cert_bombieri_vinogradov_witness
  Salt.Certs.cert_variance_in_progressions_witness Salt.Certs.cert_Z_iff_twin_primes_witness
  Salt.Certs.cert_twin_ratio_squeeze_witness Salt.Certs.cert_twisted_twin_sum_witness
  Salt.Certs.cert_flat_tower_applied Salt.Certs.cert_fundamental_lemma_interval_witness
  Salt.Certs.cert_bombieri_vinogradov_max_witness Salt.Certs.cert_bombieri_vinogradov_psi_witness
  Salt.Certs.cert_moebius_sum_witness Salt.Certs.cert_moebius_sum_twisted_witness
  Salt.Certs.cert_hilbert_inequality_applied Salt.Certs.cert_arithmetic_large_sieve_witness
  Salt.Certs.cert_no_readable_certificate_witness
  Salt.Certs.cert_linear_sieve_applied Salt.Certs.cert_linear_sieve_functions_witness

