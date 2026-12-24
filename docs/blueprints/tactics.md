# Tactic engineering ledger (standing doc)

*Fable, 2026-07-11. Ratified direction from the user: tactic development is
a first-class planning axis — "make the work shorter and the proofs more
concise by writing tactics suited to the proof exploration." Process rule:
every rung BLUEPRINT includes a tactic-opportunities pass against this
ledger, and every rung CLOSE-OUT appends new friction observations. Tactics
are project code (`Salt/Tactic/`), promotable to mathlib when mature.*

## Doctrine

- A tactic node is justified when a friction pattern has appeared in ≥3
  executor reports, or when it unblocks an otherwise-infeasible node (the
  reflection case). Evidence column below cites actual nodes.
- Tactic code follows the same rules as proof code: kernel is the referee,
  no `native_decide` anywhere in a proof path (compiled evaluation is fine
  *inside tactic search*, but the produced proof must check pure).
- Classes: tactic nodes get the same A–D grades; metaprogram nodes are
  Opus-tier by default (the `TacticM` API is unforgiving).
- **Incompleteness doctrine (user, 2026-07-11):** tools capture real IDEAS
  and minimize mechanical cruft; no toolbox is complete and none should
  try to be. Corollaries: (i) incomplete tools must FAIL CLEANLY, leaving
  honest, readable residual goals (a documented contract — the
  `eventually_budget` model), never a half-transformed goal; (ii) do not
  chase the completeness asymptote (the growing-simp-set monster) — stop
  at the idea boundary; ten crisp tools beat one oracle; (iii) tactic
  incompleteness is SAFE by construction: tactics are search, the kernel
  checks — a bad tactic wastes time, never soundness. Readability is a
  first-class goal: idea-level tactics make the proof text mirror the
  informal sketch.

## The candidates (evidence-ranked)

### T1 — `CertEval`: reflection evaluator for rational certificates — class C, HIGH leverage
**The k=105 unblocke.** A verified evaluator for the certificate kernels
(`biQuad`/`biQuadW`, `DInt`, `simplexInt`/`ofPoly` closed forms) over
binary-representation `ℚ`, plus one soundness theorem; certificate checks
become single kernel computations instead of generic `norm_num` grinds.
**Evidence:** `J_Fstar_0..4` needed `maxHeartbeats 10000000` EACH for a
56-coefficient polynomial (3,136-term sums, `Certificate.lean:186-256`);
a single `m` timed out at 200k heartbeats. The k=105 certificate
(~10⁴–10⁵ terms) is INFEASIBLE on the generic path and plausibly a
weekend with reflection. **When:** before the k=105 certificate rung;
independent of BV — can be probed any time. **Probe:** re-verify
`J_Fstar_0` via a toy reflective evaluator; target ≥100× heartbeat
reduction.
**PROBE RESULT (2026-07-12, `Salt/Tactic/CertEval.lean`): GO — 2285×**
(477 heartbeats vs the landed 1.09M, exact same statement, via the
packed-`Exp5` rep + `cJD` closed form + the F-generic bridge; `decide
+kernel` MANDATORY — plain `decide`/`rfl` stall in the elaborator).
Scaling ~linear in pairwise terms (~4 hb + 0.5 ms/pair) ⇒ **k=105 ≈
minutes of kernel time: PLAUSIBLE, no further engineering required**.
Production residuals: factorial tabulation for high degree; optimizer
codegen; native packed-rep statements to erase the one-time `toPoly`
defeq tax. Gotchas ledgered: `#count_heartbeats` needs
`Elab.async false`; doc-comment placement after `set_option … in`.

### T2 — `eventually_budget`: the ∀ᶠ threshold-stack assembler — class C, HIGH leverage
Combine a list of eventual facts (`∀ᶠ N, fᵢ N ≤ εᵢ`) against a monotone
budget goal (`∀ᶠ N, Σᵢ fᵢ N < margin`), automating the `max`-threshold
plumbing and the per-piece `≤ U/K` splits.
**Evidence:** `WinFrontierDischarge` (the W5-7 threshold assembly),
`GapsUncond` ("7 vanishing pieces, each ≤ U/700000" + a private helper
family `eventually_logN_ge/eventually_logR_ge/eventually_div_logR_le/
eventually_polylog_ratio_le/eventually_poly_o_linear/eventually_R_ge/
eventually_DL` — ~120 lines of pure plumbing), `windowPNT_of_piAsymp`
(threshold extraction). Recurs in EVERY analytic assembly; V3/V5 of the
BV rung will hit it again. **When:** early in the BV rung (V3 is the
natural first consumer).
**FIRST-CONSUMER VERDICT (V3.1, honest): NOT USED.** The dispersion's
absorption collapsed to ONE dominant power-saving monomial
(`x^{19/20}(1+L)⁴`), not T2's target pattern (a flat +-tree of
independent →0 pieces à la GapsUncond's 7-piece budget). The extractors
duplicated plain mathlib there. T2's real consumer profile: multi-piece
eventual budgets — V4/V5 remain candidates; re-evaluate at rung close.
**STATUS: LANDED at both layers** (`Salt/Tactic/EventuallyBudget.lean`:
the Finset combinators + Tendsto extractors (mathlib duplicates aliased,
not re-proved) + the `eventually_budget [h₁,…]` macro with `</≤` handling;
kernel-checked self-tests + `#audit_axioms` dogfood. Known edge: the macro
needs syntactic piece-match — documented).

### T3 — `budget_num`: explicit-constant arithmetic closer — class B
A `norm_num`/`nlinarith` wrapper pre-loaded with the standard analytic
numerals (`Real.pi_lt_d2`, `log 4 + 4 ≤ 5.39`-style, `(log x)² ≤ 4x`,
`1 + log Q ≤ 2.45 log x` shapes) and product-hint heuristics.
**Evidence:** the `nlinarith` product hints in `AnalyticLS` ("needed
explicit `(N²·P)·(10−π²) ≥ 0`"), `BDH`'s numeral chain (≈5792 ≤ 6000),
`win_ratio_core` cert arithmetic, the `13N`/`4πN` slack discharges.
**When:** opportunistic; a shared lemma file (planned as `Numerals.lean`)
is step one and is class A. *(It landed as `ExpLogNum.lean` and `LogNum.lean`, below; no
`Numerals.lean` exists.)*
**FIRST CUT LANDED (2026-09-24, h2c, from the O15 proof-shape census; seat record `3f2fab874`):
`Salt/Tactic/ExpLogNum.lean`, rung (a) — seven lemmas closing numeral `exp`/`log` bounds at integer
exponent (`c ≤ exp n` · `c < exp n` · `exp n ≤ c` · `exp n < c` · `log d ≤ k` · `k ≤ log d`) in one
line each (six at the landing; the strict lower form, the per-form/edge selftests and three
`fail_if_success` refusal arms were added the same day, arms PR),
by `exp n = (exp 1)^n` + `Real.exp_one_gt_d9`/`lt_d9` raised to `n` + one `norm_num`. The census
measured the shape at 581 sites / 1,316 lines over 72 ladder/door/supply modules (111 sites,
379 lines in the integer-exponent coverage); first consumer `Salt.MR.s13_smallGradeFits_h_L`,
two 8-line blocks rewritten, statement token-identical: lines 175 → 162, heartbeats
90,294 → 85,228 (re-taken at the landing commit under `set_option Elab.async false` — without it
`#count_heartbeats` counts the header only, ~250, and reads plausible; math's non-author read of
#171, 09-24), kernel receipt unchanged (three axioms). DECLARED
LIMITS: integer exponents only; `n > 256` needs the site's `exponentiation.threshold`; a
`log` bound tighter than an integer (`2.0794 ≤ log 8`) is a later cut. Rung (c) (an `elab`
reading `n` off the goal) is not landed. **The census's cost axis** (one 5,755-line module
profiled whole: `nlinarith` 408.7 s of 441 s of tactic time, 124 calls) names the NEXT
candidate, `nlinarith?` — a certificate-replay suggester (run the search once, print
`linarith [products]`) — a rung-(c) metaprogram for a later word.

**SECOND CUT LANDED (2026-09-25, h2c, from the O15 price brief): `Salt/Tactic/NlinarithSuggest.lean` —
`nlinarith?`, certificate replay.** `nlinarith` multiplies every pair of comparisons before it searches
(a ninety-comparison context hands the oracle ~4,000 facts for a certificate of ≤ 5); `nlinarith?` runs
the search ONCE and prints the call that replays it — L1 `nlinarith only [the base hypotheses the
certificate used]`, L2 `linarith only [… the exact products]` — both VERIFIED by re-running before they
print, the goal closed by the strongest that verified. It owns its provenance (mathlib's `preprocess`
carries none: `filterComparisons` drops, `natToInt` prepends, `nlinarithExtras` returns
`squares ++ originals ++ products`), re-implementing the two private product helpers with tags.
Measured on the census's 8.03 M-heartbeat theorem, two calls hand-replayed from the traced certificates:
8,034,279 → 7,656,887 (one call, −377 k) → 7,377,005 (a second, linear, −280 k). Declared limits:
equality goals and `splitNe` are refused; the negated goal as a product factor withholds L2; a replay
that does not verify is a REFUSAL with the attempted call printed, never a suggestion. A provenance
mutant (the aux prefix over-read by one) turned every pinned arm into that refusal — the arms are
load-bearing. Upstream note: mathlib's own `linarith?` (v4.32.0-rc1) is index-misaligned for the same
reason and fails on `(x y : ℚ) (h1 : x ≤ y) (h2 : y ≤ 3) ⊢ x ≤ 3`; repro in the seat record.

### T4 — `salt_cast`: cast-discipline macro + conventions — class A/B
`push_cast`-led macro plus a curated `@[simp]`-cast set for the recurring
ℕ-division/floor/`% q` shapes.
**Evidence:** cast friction reported by nearly every executor: `Farey`
(the whole difficulty was "ℕ/ℤ/ℝ cast friction"), `PhiSum`
(`((Q/d : ℕ):ℝ)` vs real division), `TypeSums` (the `((a*b:ℝ):ℂ)`
ascription trap), `JcalPos`, the seam's `⌊(64N:ℝ)⌋₊` plumbing. **When:**
now-ish; cheap, immediate payoff.
**Status (2026-10-27, read at the object): NOT-YET.** No `salt_cast` in `Salt/`, and no `Salt/Tactic/` module for it.

### T5 — `#audit_axioms` command — class B
An in-file command `#audit_axioms decl₁ decl₂ …` that FAILS elaboration
if any declaration depends on axioms outside
`{propext, Classical.choice, Quot.sound}` — turning the scratch-file
protocol into a committed, CI-checked assertion at the bottom of each
track's `All.lean`.
**Evidence:** every single node verification this session ran the manual
scratch `#print axioms` dance (~40 times); the lint's phase-3 now does it
out-of-band, but in-file is stronger (fails at build time, not lint
time). **When:** any idle slot; pairs with wiring into `lean_action_ci`.
**STATUS: LANDED** (`Salt/Tactic/AuditAxioms.lean`, `#guard_msgs`-pinned
self-tests incl. a negative on `Lean.ofReduceBool`; adopted in
`Salt/BV/All.lean` — remaining tracks' `All.lean` adoption queued for the
next close-out sweep).

> **Note (2026-12-21):** `#audit_axioms` now stands in 26 of the 27 `Salt/*/All.lean`
> files (`Salt/Brun/All.lean` has none).

### T6 — Finset-reindexing helper library (+ aesop set) — class B, library-not-tactic
The `sum_nbij'`/`sum_sigma`/`sum_comm'`/fiberwise patterns, packaged.
**Evidence:** `ArithmeticLS`'s `sum_expSum_sq_le_of_spaced` engine,
`TypeSums`' `reindex_core`, `BDH`'s `regroup`, `PhiSum`'s divisor swap —
four independent reimplementations of adjacent idioms this session.
**When:** harvest AFTER BV (which will add 2–3 more instances to
generalize from); premature abstraction is the risk.
**Status (2026-10-27, read at the object): NOT-YET as a library.** `DyadicRec.lean` names itself "T6/T9" for its
dyadic re-indexing; no general Finset-reindexing module exists.

### T7 — instance-hygiene guard — class B, investigate-first
The `DecidableEq (DirichletCharacter ℂ q)`/`Fintype` clash cost the BDH
node its only real snag (resolved by a scoped priority-5000 Classical
instance + `Subsingleton.elim`). Candidate: a project-wide scoped
instances file + a linter that flags decidability-instance mismatches
across module boundaries. **Evidence:** `BDH.lean` friction report; the
`open Classical in`-before-docstring trap in `CharLS`. **When:** if it
bites a third time.
**Status (2026-10-27, read at the object): NOT-YET.** No guard or linter module exists.

### T8 — `slack_report`: retrospective proof-tightening miner — class C/D, SPECULATIVE (research-note)
User-raised question (2026-07-11): can landed proofs be tightened
retrospectively as new results arrive? Two mechanizable halves:
(1) **budget re-runner** — the explicit-constant doctrine makes every
estimate chain re-computable; when a sharper input lands (e.g. a
Mertens-sharp `κ⁻¹ ≲ log D` vs the landed `5√D`), re-run downstream
budgets and report every numeral that improves (concrete first target:
`GapsUncond`'s `Dfin ~ 10²⁸·A²` would drop to `~10¹⁷`-scale);
(2) **application-site slack analyzer** — a metaprogram walking proof
terms, comparing each lemma application's strength to what the step
consumes; would have found the struck-max artifact (6th correction)
retrospectively. Framing: computable reverse mathematics — "weakest
sufficient interface" as a batch query (done manually for WindowPNT →
PiAsymp). **When:** genuinely speculative; revisit when a sharpened
input actually lands (the Mertens case) or at a rung close-out with
idle capacity. Evidence will accumulate passively via the named-gate
discharges.
**Status (2026-10-27, read at the object): NOT-YET.** No `slack_report` in `Salt/`.

### Doctrine addition (2026-07-11, evidence-based): kernel lemmas land PUBLIC
~270 lines of duplication in one wave (V2.Perron replicated 6 PV privates,
LS-bil replicated the harmonic kernel again) traced to mathlib-style
`private` habits on shared analytic kernels. New rule for Salt executors:
chord/geometric/harmonic/`dist₁`-kernel lemmas land PUBLIC by default
(namespaced; `private` only for genuinely proof-local scaffolding).
Retroactive de-privating of `PolyaVinogradov.lean`'s six kernel lemmas +
dropping the two replica blocks = a queued close-out sweep item.

## The schema criterion (user doctrine, 2026-07-11)

**When a pattern of reasoning becomes visible in a domain and CANNOT be
captured in a lemma — because the recurring object is a proof SHAPE with
holes (a motive pattern), not a proposition — that is the signal to
capture it as a tactic or tactic-group** ("perform induction with this
hypothesis shape"; "handle the base shape of this class"; "handle the
step like this"). Capture ladder, cheapest first:
(a) **custom induction/elimination principle** — a higher-order LEMMA with
a motive; `induction … using it` gives most of the tactic experience with
zero metaprogramming; (b) **macro** bundling the eliminator + standard
discharge moves; (c) **elab tactic** only when genuine syntactic goal
analysis is required.

### T9 — schema harvest candidates (evidence-ranked, post-BV)
- **`dyadicRec` / dyadic-assembly** (4+ occurrences: `interval_decomp`
  strict-length induction, BDH conductor fibering, TypeII d-blocks,
  V2b-close's geometric sums): "split dyadically; per-block obligation;
  geometric close dominated at top/bottom." Start at ladder rung (a) —
  an eliminator parameterized by the block motive + domination direction.
  Merges with T6's library harvest.
- **`regime_split`** (the `√(a+b) ≤ √a+√b` four-regime budget expansion —
  AnalyticLS, BDH, V2b): rung (b) macro over the split + per-regime goals.
- **`guard_collapse`** (vanishing-factor filter elimination — typeIIData/V,
  MulChar off-units, lamPhiContractM off-box; three tracks): rung (a)/(b).
- **constants-first linter** (the ∃-opacity discipline as a CHECK: flag
  proofs introducing the modulus before obtaining ∃-constants): rung (c),
  speculative — pairs with T8.
Harvest AFTER the BV rung closes (V2b-close + V3.1 will add instances to
generalize from; premature abstraction remains the risk).
**HARVESTED (2026-07-12, `Salt/Tactic/DyadicRec.lean`):** the fibering
pair (`dyadic_cover_sum_le` + `_range` + `mem_dyadic_block`), the
domination quartet (`geom_sum_le_top/bot` + `_Icc` + the four
r-corollaries), and the ONE true eliminator `dyadic_interval_rec`
(sole natural client `interval_decomp`, verified). Could-have-consumed
checks verified against BDH/TypeII/TypeIIClose/MaxLS exact lines;
demonstrations 2-12 lines vs 15-40 by hand. `regime_split`/
`guard_collapse`: NOT-YET (1 instance / structurally-unrelated
discharges) — incompleteness doctrine applied. PhiSum's swap verified
NON-dyadic (excluded).

## Period-planning hooks

- **Blueprint checklist line:** "Which ledger tactics would shorten this
  rung's dominant node class? Any new tactic node justified?"
- **Close-out checklist line:** "Append new friction patterns + node
  citations to `tactics.md`."
- Current standing plan: T4+T5 opportunistic (any idle wave slot);
  T2 early in the BV rung; T1 gates the k=105 certificate rung and can be
  probed in parallel anytime; T3 step-one lemma file cheap; T6/T7 wait
  for more evidence.

> **Note (2026-12-21):** T1 (`Salt/Tactic/CertEval.lean`), T2 (`Salt/Tactic/EventuallyBudget.lean`),
> T5 (`Salt/Tactic/AuditAxioms.lean`), T3 step-one (`Salt/Tactic/ExpLogNum.lean`,
> `LogNum.lean`) and its second cut (`NlinarithSuggest.lean`), BV
> (`Salt.BV.hasLevel_half_of_siegelWalfisz`, `Salt/BV/AbelCore.lean:753`; hyp
> `hSW : SiegelWalfisz`), and the `k = 105` certificate rung
> (`Salt.MaynardK.gaps_le_600`, `Salt/MaynardK/Gaps600.lean:41`; hypotheses: none) have
> since landed.

## T10 (candidate, 2026-07-12): `interval_log_exp` — certified log/exp interval arithmetic

**Status (2026-10-27, read at the object): NOT-YET.** No `interval_log_exp` in `Salt/`. Consumer 1 is closed
without it (below); the numeral `exp`/`log` lemmas of T3 (`ExpLogNum`, `LogNum`) cover integer-exponent cases only.

Empirically motivated (the ledger doctrine: design from observed
friction, not speculation). Three consumers already waiting:
1. `Salt/Chen/SwitchConstant.lean`'s deferred `cbar_lt` — blocked on
   "no norm_num log extension" (≥220 tangent panels, each a
   log(rational) comparison). *(CLOSED without this tactic: `cbar_lt` is proved in
   `Salt/Chen/CbarCert.lean` by a generated 600-panel certificate, 2026-07-13.)*
2. The κ₃ ≤ 0.98 sharpening (chen C1c⁵/C1c⁶ flags) — certified
   exp-integral panel bounds.

> **Note (2026-12-21):** Consumer 2 is no longer waiting on T10: Chen's theorem landed
> unconditionally via `Salt.Chen.chen_headline` (`Salt/Chen/ChenTheorem.lean:38`;
> hypotheses: none).
3. The recurring hand-rolled rational bounds on e^x across ~6 nodes
   (`exp_pade_upper`, `exp_one_lt_d9` gymnastics, `pow99_2048`
   repeated squaring).
Shape: a norm_num extension (or standalone tactic) deciding goals
`log (p/q) < r`, `exp (p/q) < r` (and ≤/> variants) for rational
p/q, r via Taylor/Padé bounds with certified truncation error —
rational arithmetic only, kernel-checkable, no native_decide.
Usage census at proposal time: T5 in-build audit = 6 tracks / ~200
decls (the ledger's best ROI); T1 = instrument-only (the 2285× probe
gates k=105); T2/T6/T9 = zero consumers (honest verdicts stand).
