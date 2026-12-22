/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.M4Exit
import Salt.MR.DoorFloor1500
import Salt.MR.MRTProp24
import Salt.MR.RHSGrade
import Salt.MR.NonPret
import Salt.MR.VkMidSharp
import Salt.MR.M4Close

/-!
# The MRT port (item 15) — the landed nodes

Design block: `2026-08-24-item15-mrt-port-DESIGN-BLOCK-v6.md`.  This file
consolidates the port's first four Lean nodes, dispatched from the frozen executor brief
of 2026-08-24 and landed at salt `b85006f4` as four separate modules; merged here and
rooted under the maestro's approval so that the full build and the axiom audit can see
them.  *An unrooted module is invisible to every instrument.*

| node | declaration |
|---|---|
| **N1** | `regime_headroom_at_socket` |
| **N2** | `mrtQuality_lower_of_pointwise` |
| **N3** | `lam_eq_lamCoeff_of_prime`, `pretDistSq_lam_eq_lamCoeff` |
| **N4** | `mrtCompMultDatum_lamCoeff` |

⛔ **SCOPE, stated once for the whole file.**  These four close **named residuals** of the
port's design block.  **They do NOT compose to the door**, and none of them discharges
`MRTUniformityXi`.  The port's open gaps at the time of landing are the design block's
G1 (`mrtQuality` has no producer), G3 (the L¹ twin of the unit-cell bridge) and G4 (the
floor/socket datum mismatch).  Since then `mrtQuality_lamCoeff_ge` below supplies G1, and feeds
N2, at a FIXED modulus cap `Q` only; at a `Q` that grows with `X` G1 is still open.

The per-node docstrings that follow are those of the four original modules, unchanged but
for the sentences on what a fixed `Q` supplies.
-/

namespace Salt.MR

open scoped BigOperators
open MeasureTheory
open Salt.Entropy.Chowla

/-!
## N1 — Tao's W-headroom, transported to the split road's exit socket

Item 15 (the MRT port), design block v6 §4, node **N1**.

`m4_exit_socket_split` (`M4Exit.lean:487`) hands the split road a regime together with
the `¬ logChowla2Fails` implication, but the headroom conjunct it carries is the
head's TOWER endpoint law
(`50 ≤ loglog H₋ → loglog H₊ ≤ (loglog H₋)^5`) — passed through unused.  The
`B₅ = 12` W-headroom chain (`DoorFloor1500.lean:75`/`:90`) is stated at a regime and
is therefore free to be fired at the socket's regime; this file does exactly that,
trading the tower conjunct for

`(log H₊)^{1500} ≤ log (x / (2ω))`.

## What is NEW here, and what is not

📌 `regime_head_W_headroom_1500` (`DoorFloor1500.lean:221`) ALREADY carries the same
inequality — but at a **different regime supplier** (`chowlaRegime_exists_param_head_gJoin`,
with an `H0door δ₀` floor conjunct and no failure implication).  N1's content is the
**transport to the socket's regime**, which additionally carries the
`¬ logChowla2Fails` implication; nothing about the inequality itself is re-proved.

## The floor slot stays open

The socket has already spent its `extraFloor` slot at `0` (`M4Exit.lean:500`), so its
`U1floor` binder is the LAST floor slot on this road.  The three floor demands this
proof needs are therefore joined into that one slot,

`U1floor := max extraFloor (max ⌈Real.exp 36000000⌉₊ (epsFloor ε))`,

and the caller's own `extraFloor` is re-exposed as a binder of the conclusion.  Pinning
it here would strand every downstream consumer.

`⌈Real.exp 36000000⌉₊` is a SHAPE, never evaluated — no closed numeral of that size is
formed, exactly as `DoorFloor.lean:40` records of its own `exp(9·10³⁸)`.  The `hbig`
arm is pure `Nat.le_ceil` / `Real.log_exp` / `Real.log_le_log` monotonicity.

## Measured strength

The conclusion is the **ℕ-power** form `(Real.log R.Hhi) ^ (1500 : ℕ)`.  It does **not**
deliver Tao arXiv:1509.05422v2 Prop. 2.4's `rpow` binder `W ≤ (log X)^{1/125}`; the
passage between the two is a separate, NOT-dispatchable step (v6 §4's exclusion list).
`B₅`'s live value is `12`; the `(log H)^5` forms elsewhere in the corpus are the
RETIRED `B₅ = 5` and are not cited here.
-/



/-- **N1 — the socket, re-served with Tao's W-headroom at `B₅ = 12`.**  The split road's
exit socket (`m4_exit_socket_split`), with its unused tower conjunct traded for the
`1500`-headroom inequality `(log H₊)^{1500} ≤ log X_min`.  The caller's floor slot is
kept OPEN (`∀ extraFloor`); the three internal floor demands ride in the socket's own
last slot. -/
theorem regime_headroom_at_socket :
    ∃ (ε : ℚ) (δ₀ : ℝ), 0 < ε ∧ 0 < δ₀ ∧
      ∀ (extraFloor : ℕ) (g : ℕ → ℕ → ℕ),
        ∃ R : ChowlaRegime, R.eps = ε ∧ extraFloor ≤ R.Hlo ∧ g R.Hhi R.ω ≤ R.x ∧
          (Real.log (R.Hhi : ℝ)) ^ (1500 : ℕ) ≤ Real.log ((R.x : ℝ) / (2 * (R.ω : ℝ))) ∧
          ((∀ H : ℕ, ∀ [NeZero H], R.Hlo ≤ H → H ≤ R.Hhi → ∀ α : ℝ,
              NearRatTight (arcDen 12 H) H α →
                (∫ n, ‖absWindowSum lamCoeff H n α‖ ∂(logMeasure R.x R.ω)) ≤ δ₀ * (H : ℝ)) →
            ¬ logChowla2Fails R.eps R.x R.ω)
    := by
  obtain ⟨ε, δ₀, hε, hδ₀, hsock⟩ := m4_exit_socket_split
  refine ⟨ε, δ₀, hε, hδ₀, ?_⟩
  intro extraFloor g
  -- the socket's `U1floor` is the LAST floor slot: join all three demands into it
  obtain ⟨R, hReps, hU1, hRg, -, hR⟩ :=
    hsock (max extraFloor (max ⌈Real.exp 36000000⌉₊ (epsFloor ε))) g
  have hextra : extraFloor ≤ R.Hlo := le_trans (le_max_left _ _) hU1
  have hceil : ⌈Real.exp 36000000⌉₊ ≤ R.Hlo :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hU1
  have hepsF : epsFloor ε ≤ R.Hlo :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hU1
  -- the `hbig` arm: `exp 36000000 ≤ H₊` through the ceiling, then `log`-monotonicity
  have hbig : (36000000 : ℝ) ≤ Real.log (R.Hhi : ℝ) := by
    have hcast : ((⌈Real.exp (36000000 : ℝ)⌉₊ : ℕ) : ℝ) ≤ (R.Hhi : ℝ) := by
      exact_mod_cast le_trans hceil R.hHlohi
    have hle : Real.exp (36000000 : ℝ) ≤ (R.Hhi : ℝ) := le_trans (Nat.le_ceil _) hcast
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rwa [Real.log_exp] at hlog
  -- the `heps` arm composes only after `rw [hReps]` (`DoorFloor1500.lean:234-236`)
  have hepsHhi : epsFloor R.eps ≤ R.Hhi := by
    rw [hReps]
    exact le_trans hepsF R.hHlohi
  refine ⟨R, hReps, hextra, hRg, ?_, hR⟩
  exact regime_W_headroom_of_floor_1500 R
    (regime_hthr_of_scale_1500 R hbig (heps_arm_of_epsFloor hepsHhi))

/-!
## A pointwise floor transports to `mrtQuality`

`mrtQuality g X Q` (`Salt/MR/MRTProp24.lean:191-193`) is the infimum of
`pretDistSq g (chiTwist χ t) X` over the **triple** `(t, q, χ)` cut out by
`|t| ≤ X ∧ 1 ≤ q ∧ (q : ℝ) ≤ Q`.  This file records the `le_csInf` half of that
transport: a floor holding **pointwise, uniformly over the whole index set** is a
floor on the infimum.

⛔ **Both guards are load-bearing.**  `hX : 0 ≤ X` and `hQ : (1 : ℝ) ≤ Q` are what
make the index set nonempty, via the triple `(t, q, χ) = (0, 1, 1)`: `hX` is spent
on `|0| ≤ X` and `hQ` on `((1 : ℕ) : ℝ) ≤ Q`.  Drop either one and the set can be
empty; `Real.sInf ∅ = 0` in mathlib, so the pointwise hypothesis becomes vacuous and
**any `c > 0` refutes the conclusion** — the statement would be FALSE, not merely
unproved.  The witness character is mathlib's `(1 : DirichletCharacter ℂ 1)`; it is
**not** `chiPrin` (`Salt/MR/ChiFloor.lean:188`), which is `ℕ → ℂ` — the character
already applied and coerced — and cannot inhabit the `χ` binder.

The corpus's own landed instance of exactly this move is `mrtM_nonneg`
(`Salt/MR/MRTPropA3.lean · mrtM_nonneg`), which likewise spends its `hX` on the nonemptiness
witness; this proof is modelled on it.

⚠️ **Scope.**  This closes the `le_csInf` half only; the **index-uniformity** half is
supplied *up to a threshold hypothesis*, and the precise state of that is below.

⛔ **CORRECTION (2026-08-24, same day this landed).**  An earlier version of this
paragraph read "the landed twisted floors — **e.g.** `chi_floor_all_unconditional_twisted`
… are **not** uniform in the `(t, q, χ)` this lemma quantifies over.  The lemma is
therefore **true but inert**."  **The `e.g.` was doing work it had not earned: one
family member's non-uniformity was generalised to the family, and
`capFreeFloor_all_chi_vt` was never looked at.**  Corrected:

* `chi_floor_all_unconditional_twisted` (`Salt/MR/ChiLLower.lean:718-726`) really does
  carry `((2 * orderOf χ : ℕ) : ℝ) ^ 2` in a denominator and subtract `primeDivSum q X`
  — that half was true, and is why it cannot feed this lemma.
* But `capFreeFloor_all_chi_vt` (`Salt/MR/VkMidSharp.lean:442`) binds `∃ K` **outside**
  `∀ (q) [NeZero q] (χ) (X)`, so its floor value is uniform in `q` and `χ`; and
  `CapFreeFloor` (`Salt/MR/CapFreeArm.lean:111-113`) is stated over the box `|v| ≤ X`,
  which is this lemma's `|t| ≤ X`.  The two objects meet definitionally, by
  `pretDistSq_lam_chi_twist` (`Salt/MR/ChiFloor.lean:208`) composed with this file's own
  `pretDistSq_lam_eq_lamCoeff`.

⛔ **THE RESIDUAL, STATED SO IT IS NOT MISTAKEN FOR CLOSURE.**  That floor is gated by a
**per-`q` threshold hypothesis** (`VkMidSharp.lean:445-450`), which this lemma's `∀ q ≤ Q`
needs discharged at *every* `q`.  A `q ≤ Q`-shaped discharge of it was **NOT FOUND UNDER
THREE ARMS**; the nearest landed instrument, `pieceFloor_vt_threshold_of_loglog`
(`Salt/MR/RbdSupply.lean:492`), does exactly this job but at the arc-denominator cap
`(q:ℝ) ≤ arcDen 12 H` and at the datum `pieceDatum χ 𝒥 Pseq Qseq`, not at `lamChi χ`.
⇒ **For a `Q` that grows with `X` this half is supplied MODULO that absent uniformisation.**  At a
FIXED `Q` none is needed: `capFreeFloor_lamChi_eventually` below takes the largest threshold.
-/


/-- **A pointwise floor over the whole index set is a floor on `mrtQuality`.**
`c ≤ pretDistSq g (chiTwist χ t) X` for every admissible triple `(t, q, χ)` gives
`c ≤ mrtQuality g X Q`, by `le_csInf` with the `(0, 1, 1)` nonemptiness witness.
`hX` and `hQ` are exactly what that witness costs — see the module docstring. -/
theorem mrtQuality_lower_of_pointwise {g : ℕ → ℂ} {X Q c : ℝ}
    (hX : 0 ≤ X) (hQ : (1 : ℝ) ≤ Q)
    (h : ∀ (t : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q),
        |t| ≤ X → 1 ≤ q → (q : ℝ) ≤ Q → c ≤ pretDistSq g (chiTwist χ t) X) :
    c ≤ mrtQuality g X Q := by
  unfold mrtQuality
  refine le_csInf ⟨pretDistSq g (chiTwist (1 : DirichletCharacter ℂ 1) 0) X,
    ⟨0, 1, (1 : DirichletCharacter ℂ 1), by simpa using hX, le_refl 1,
      by simpa using hQ, rfl⟩⟩ ?_
  rintro b ⟨t, q, χ, ht, hq, hqQ, rfl⟩
  exact h t q χ ht hq hqQ

/-!
## Item 15, node N3 — the `lam` / `lamCoeff` bridge for `pretDistSq`

The MRT port (arXiv:1503.05121, Thm 1.7 / Prop 2.4) states its pretentious
distance at the honest Liouville coefficient `lamCoeff`, while this corpus's
non-pretentiousness stone S5 (`Salt/MR/NonPret.lean`) states it at `lam`, the
**constant `−1`**.  This module is the sanctioned bridge between the two.

## Why the bridge is legitimate — and why it is NOT a crossing

⚠️ The corpus carries a standing warning at ~15 sites (e.g. `M4Close.lean:587`,
"the two must never be crossed") against conflating `lam` with the true Liouville
function: `lam = fun _ => −1` (`NonPret.lean:48`) and `lamCoeff = λ`
(`M4Window.lean:74`) agree **only on primes** and differ everywhere else — most
visibly at `1`, where `λ(1) = 1 ≠ −1`.  Any statement summing over ALL `m`
(`sum_lam_residue_eq` vs `sum_liou_residue_eq`) genuinely must not cross them.

`pretDistSq` is not such a statement.  It sums over
`(Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime` — **primes only** (`Dist.lean:59-61`)
— and `pretDistSq_congr_primes` (`RHSGrade.lean:137-141`) reads its left datum at
primes and nowhere else.  So on this one object the two spellings are
interchangeable, and the exchange is a theorem rather than a confusion.

## Structure

* `lam_eq_lamCoeff_of_prime` — the pointwise fact: `lam p = lamCoeff p` for prime
  `p`, discharged by `lamCoeff_eq_liouvilleC` (`M4Exit.lean:99`, `rfl`) together
  with `liouvilleC_prime` (`M4Residue.lean:112`).  `pretDistSq_congr_primes`
  alone has nothing to feed it; this is the missing half.
* `pretDistSq_lam_eq_lamCoeff` — **the node**: the two distances are equal.
-/


/-- **The two λ-spellings agree at primes.**  `lam` is the constant `−1`
(`NonPret.lean:48`) and `lamCoeff` is the honest Liouville function
(`M4Window.lean:74`); at a prime `p` we have `Ω(p) = 1`, so `λ(p) = −1` and the
two coincide.  They do NOT coincide off the primes — see the module docstring. -/
theorem lam_eq_lamCoeff_of_prime {p : ℕ} (hp : p.Prime) : lam p = lamCoeff p := by
  have hlam : lam p = -1 := rfl
  have hliou : lamCoeff p = -1 := by
    rw [lamCoeff_eq_liouvilleC]
    exact liouvilleC_prime hp
  rw [hlam, hliou]

/-- **N3 — the `lam`/`lamCoeff` bridge for the pretentious distance.**
`𝔻(lam, g; X)² = 𝔻(lamCoeff, g; X)²`.  Legitimate because `pretDistSq` reads its
left datum only at primes (`Dist.lean:59-61`), where the constant `−1` and the
Liouville function agree.  This lets the S5 non-pretentiousness stone (stated at
`lam`) and the MRT port (stated at `lamCoeff`) meet on the same object. -/
theorem pretDistSq_lam_eq_lamCoeff (g : ℕ → ℂ) (X : ℝ) :
    pretDistSq lam g X = pretDistSq lamCoeff g X :=
  pretDistSq_congr_primes (fun _ hp => lam_eq_lamCoeff_of_prime hp) X

/-!
## N4 — `lamCoeff` inhabits MRT's 1-bounded completely multiplicative datum

Item 15, node N4 of the MRT port (design block
`2026-08-24-item15-mrt-port-DESIGN-BLOCK-v6.md`, §4).  One theorem:
the Liouville coefficient sequence `lamCoeff` (`M4Window.lean:74`) satisfies
`MrtCompMultDatum` (`MRTProp24.lean:199-205`), the structure that packages MRT's
"1-bounded completely multiplicative" hypothesis.

All three fields come off the `liouvilleC` arm of the corpus, transported by the
spelling bridge `lamCoeff_eq_liouvilleC` (`M4Exit.lean:99`, which is `rfl`):

| field | discharged by |
|---|---|
| `map_one : g 1 = 1` | `liouvilleC_one` (`M4Residue.lean:99`) |
| `map_mul : ∀ m n, m ≠ 0 → n ≠ 0 → g (m*n) = g m * g n` | `liouvilleC_mul` (`M4Residue.lean:106`) |
| `norm_le_one : ∀ n, ‖g n‖ ≤ 1` | `liouvilleC_norm_le_one` (`M4Residue.lean:124`) |

`liouvilleC_mul` is the **unconditional** form `liouvilleC (m*n) = liouvilleC m *
liouvilleC n`, with no `m ≠ 0` / `n ≠ 0` side conditions at all — strictly
stronger than the field asks for.  The two hypothesis binders are therefore
consumed and discarded (`fun m n _ _ => …`); stronger discharges weaker.

⚠️ **Statement-level caution, recorded not acted on** (flagged to the helm in the
design block, §4, N4).  `MrtCompMultDatum` encodes **complete** multiplicativity —
that is Proposition 2.4's hypothesis (p. 10).  MRT **Theorem 1.7** (p. 6) asks only
for a 1-bounded **multiplicative** function.  Using this structure for a Theorem 1.7
port therefore **over-assumes**.  `lamCoeff` satisfies the stronger form, so this
node is true as stated and this file builds it exactly as stated; restating the
structure at the weaker hypothesis is a Fable/human-tier statement change.

⛔ This node closes a residual.  It does **not** compose to the door.
-/


/-- **N4.**  The Liouville coefficient sequence is a 1-bounded completely
multiplicative datum in MRT's sense.

Proof: `lamCoeff = liouvilleC` definitionally (`lamCoeff_eq_liouvilleC`, `rfl`),
then the three landed `liouvilleC` facts.  `liouvilleC_mul` carries no
nonvanishing hypotheses, so the structure's `m ≠ 0` / `n ≠ 0` binders are
consumed unused. -/
theorem mrtCompMultDatum_lamCoeff : MrtCompMultDatum lamCoeff := by
  rw [lamCoeff_eq_liouvilleC]
  exact
    { map_one := liouvilleC_one
      map_mul := fun m n _ _ => liouvilleC_mul m n
      norm_le_one := liouvilleC_norm_le_one }

/-!
## The MRT port (item 15), node N6 — a `CapFreeFloor` producer for `mrtQuality`

Dispatched from the frozen executor brief
`2026-08-24-item15-N5toN7-EXECUTOR-BRIEF-FROZEN.md`.  The statement below is
the gate's, copied verbatim; it is **not** the maestro's paraphrase.

`mrtQuality_lower_of_pointwise` (`Salt/MR/MRTPort.lean:194`, node N2) is the `le_csInf`
half of Prop 2.4's quality bound and is inert until something supplies its pointwise
hypothesis at every admissible `(t, q, χ)`.  This node feeds it from the cap-free arm:
a `CapFreeFloor (lamChi χ) X` for every `χ` of every modulus `q ≤ Q` is exactly that
hypothesis, once the χ-twist is moved from the `g`-side to the `f`-side.

The chain, all three links landed:

* `CapFreeFloor` (`Salt/MR/CapFreeArm.lean:111`) read at the box point `v := t` — note it
  is **STRICT `<`**, deliberately so (its own docstring), and the conclusion here is `≤`:
  `le_of_lt` is a required link, not a formality.
* `pretDistSq_lam_chi_twist` (`Salt/MR/ChiFloor.lean:208`) — the EXACT twist transfer
  `𝔻(lam, χ·n^{it}; X)² = 𝔻(lam·χ̄, n^{it}; X)²`.  It is stated at the unfolded datum
  `fun n => χ n * costwist t n`, while the goal carries `chiTwist χ t`
  (`Salt/MR/ChiEuler.lean:74`).  The two are delta-equal, so the link is taken as a
  **type-ascribed `have`** — elaboration checks that at default transparency.  It is NOT
  taken by `rw`, whose `kabstract` runs at `TransparencyMode.instances`, under which a
  plain `noncomputable def` does not unfold.
* `pretDistSq_lam_eq_lamCoeff` (`Salt/MR/MRTPort.lean:255`, node N3) — the `lam`/`lamCoeff`
  bridge, legitimate because `pretDistSq` reads its left datum only at primes.

⛔ **SCOPE.**  `mrtQuality_lower_of_capFreeFloor` turns a cap-free datum floor, its hypothesis
`hfloor`, into a `mrtQuality` floor: the *shape* of design-block gap G1.  At every FIXED `Q`, for
`X` past a threshold that depends on `Q`, `capFreeFloor_lamChi_eventually` supplies `hfloor` from
`capFreeFloor_all_chi_vt` (`Salt/MR/VkMidSharp.lean:442`), and `mrtQuality_lamCoeff_ge` is the
composition.  For a `Q` that grows with `X`, `hfloor` still costs a bound on that threshold in
terms of `Q`, and this file has none.
-/


/-- **N6 — a cap-free floor at every `(q, χ)` is a floor on `mrtQuality`.**
If every Dirichlet character of every modulus `1 ≤ q ≤ Q` has the cap-free datum floor
`CapFreeFloor (lamChi χ) X`, then MRT's quality `M(lamCoeff; X, Q)` is bounded below by
`(1/32)·loglog X + 25`.  `hX` and `hQ` are what `mrtQuality_lower_of_pointwise`'s
nonemptiness witness costs. -/
theorem mrtQuality_lower_of_capFreeFloor {X Q : ℝ}
    (hX : 0 ≤ X) (hQ : (1 : ℝ) ≤ Q)
    (hfloor : ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Q →
        ∀ χ : DirichletCharacter ℂ q, CapFreeFloor (lamChi χ) X) :
    (1 / 32) * Real.log (Real.log X) + 25 ≤ mrtQuality lamCoeff X Q := by
  refine mrtQuality_lower_of_pointwise hX hQ ?_
  intro t q χ ht hq hqQ
  -- The cap-free floor read at the box point `v := t`.  STRICT `<`.
  have hstrict : (1 / 32) * Real.log (Real.log X) + 25
      < pretDistSq (lamChi χ) (costwist t) X := hfloor q hq hqQ χ t ht
  -- The twist transfer.  The ascribed type carries `chiTwist χ t`; the term's carries the
  -- unfolded lambda.  Defeq by delta, checked here rather than by `kabstract`.
  have hbridge : pretDistSq lam (chiTwist χ t) X
      = pretDistSq (lamChi χ) (costwist t) X := pretDistSq_lam_chi_twist χ t X
  calc (1 / 32) * Real.log (Real.log X) + 25
      ≤ pretDistSq (lamChi χ) (costwist t) X := le_of_lt hstrict
    _ = pretDistSq lam (chiTwist χ t) X := hbridge.symm
    _ = pretDistSq lamCoeff (chiTwist χ t) X := pretDistSq_lam_eq_lamCoeff _ X

/-- **The cap-free floor for every character of every modulus up to a fixed `N`, past one
threshold.**  `capFreeFloor_all_chi_vt N` gives the floor at each `q ≤ N` once
`40·logloglog X + 32·(debits at q) < loglog X`.  At a fixed `N` there are finitely many `q`, so
finitely many debits, and `40·log L ≤ L/2 + O(1)` at `L = loglog X` clears each of them for large
`X`; the finitely many thresholds have a common one.

The threshold is an existential that depends on `N`: nothing here bounds its growth in `N`. -/
theorem capFreeFloor_lamChi_eventually (N : ℕ) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ q : ℕ, 1 ≤ q → q ≤ N → ∀ χ : DirichletCharacter ℂ q, CapFreeFloor (lamChi χ) X := by
  obtain ⟨K, -, hK⟩ := capFreeFloor_all_chi_vt N
  have hLL : Filter.Tendsto (fun X : ℝ => Real.log (Real.log X)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have key : ∀ c : ℝ, ∀ᶠ X : ℝ in Filter.atTop,
      40 * Real.log (Real.log (Real.log X)) + c < Real.log (Real.log X) := by
    intro c
    filter_upwards [hLL.eventually_gt_atTop (max 0 (2 * (40 * Real.log 80 + c)))] with X hX
    have hL0 : 0 < Real.log (Real.log X) := lt_of_le_of_lt (le_max_left _ _) hX
    have hLc : 2 * (40 * Real.log 80 + c) < Real.log (Real.log X) :=
      lt_of_le_of_lt (le_max_right _ _) hX
    have h1 := Real.log_le_sub_one_of_pos (div_pos hL0 (by norm_num : (0 : ℝ) < 80))
    rw [Real.log_div hL0.ne' (by norm_num)] at h1
    linarith
  have hall : ∀ᶠ X : ℝ in Filter.atTop, ∀ i ∈ Finset.range N,
      40 * Real.log (Real.log (Real.log X))
          + 32 * ((1 / 8) * Real.log ((i + 1 : ℕ) : ℝ) + (1 / 4) * mertensCap (i + 1)
              + vkDebitConst (vkEulerCorr (i + 1) * vkTwistConst (i + 1))
              + vkMidDebitSharp (i + 1) + K + 25)
        < Real.log (Real.log X) :=
    (Filter.eventually_all_finset _).mpr fun i _ => key _
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max X₁ (Real.exp (Real.exp 1)), lt_max_of_lt_right (Real.exp_pos _), ?_⟩
  intro X hX q hq1 hqN χ
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq1)
  exact hK (i + 1) χ X hqN (le_trans (le_max_right _ _) hX)
    (hX₁ X (le_trans (le_max_left _ _) hX) i (Finset.mem_range.mpr hqN))

/-- **The Liouville function's quality `M(λ; X, Q)` tends to infinity with `X`, at every fixed
`Q ≥ 1`:** `(1/32)·loglog X + 25 ≤ M(lamCoeff; X, Q)` past a threshold that depends on `Q`.
This is `mrtQuality_lower_of_capFreeFloor` with its hypothesis `hfloor` supplied by
`capFreeFloor_lamChi_eventually` at `N = ⌊Q⌋₊`. -/
theorem mrtQuality_lamCoeff_ge {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (1 / 32) * Real.log (Real.log X) + 25 ≤ mrtQuality lamCoeff X Q := by
  obtain ⟨X₀, h0, h⟩ := capFreeFloor_lamChi_eventually ⌊Q⌋₊
  exact ⟨X₀, h0, fun X hX => mrtQuality_lower_of_capFreeFloor (h0.le.trans hX) hQ
    fun q hq hqQ χ => h X hX q hq (Nat.le_floor hqQ) χ⟩

/-- **Hypothesis (2.3) of MRT Proposition 2.4 holds for the Liouville function at every fixed
`W` and all large `X`:** `W ≤ exp(M(lamCoeff; X, W)/3)`, the hypothesis as `MRTProp24` states
it.  The threshold depends on `W`; for a `W` that grows with `X` this says nothing.  Below
`W = 1` no modulus is admissible, the infimum of the empty set is `0`, and `W < 1 = exp 0`. -/
theorem mrtQuality_lamCoeff_le_exp (W : ℝ) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → W ≤ Real.exp (mrtQuality lamCoeff X W / 3) := by
  rcases lt_or_ge W 1 with hW | hW
  · refine ⟨1, one_pos, fun X _ => ?_⟩
    have hempty : mrtQuality lamCoeff X W = 0 := by
      unfold mrtQuality
      convert Real.sInf_empty
      refine Set.eq_empty_of_forall_notMem ?_
      rintro m ⟨t, q, χ, -, hq, hqW, -⟩
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    rw [hempty, zero_div, Real.exp_zero]
    exact hW.le
  obtain ⟨X₀, h0, h⟩ := mrtQuality_lamCoeff_ge hW
  have hLL : Filter.Tendsto (fun X : ℝ => Real.log (Real.log X)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hLL.eventually_ge_atTop (96 * Real.log W))
  refine ⟨max X₀ X₁, lt_max_of_lt_left h0, fun X hX => ?_⟩
  have h1 := h X (le_trans (le_max_left _ _) hX)
  have h2 := hX₁ X (le_trans (le_max_right _ _) hX)
  rw [← Real.log_le_iff_le_exp (by linarith)]
  linarith

/-!
## Item 15 — N5: the `L`-side arm of Tao Prop. 2.4's `min` binder

Executor brief: `2026-08-24-item15-N5toN7-EXECUTOR-BRIEF-FROZEN.md`.
The statement is the adversarial gate's own, frozen; it is NOT repaired here.

`W_first_arm` is the companion of `W_second_arm` (`Salt/MR/DoorFloor1500.lean`): under
`le_min` the two arms together give Prop. 2.4's whole `min` binder at `B₅ = 12`.  Where
`W_second_arm` bounds `W = (log H)^{12}` by `H^{1/250}`, this arm bounds the same `W` by
`L^{1/125}` off the `1500`-power headroom `(log H)^{1500} ≤ L`.

⛔ **The type point, deliberate.**  This node is stated in `W_second_arm`'s conventions:
`Real.log H ^ (12 : ℕ)` is an **npow** with `H : ℝ`.  `arcDen 12 H` (`Salt/MR/BigXiArc.lean`)
is `Real.log (H : ℝ) ^ (12 : ℝ)` — an **rpow** with `H : ℕ`.  *Same printed symbol, two
elaborations, two index types.*  The bridge between them is a separate named step and is
not this node; nothing here is "simplified" toward `arcDen`.

⛔ **SCOPE.**  This is one arm of a `min`, not the door.  It closes no residual on its own.
-/


/-- **N5 — the `L`-side arm of Tao arXiv:1509.05422v2 Prop. 2.4 at `B₅ = 12`.**  From the
`1500`-power headroom `(log H)^{1500} ≤ L` and `1 ≤ log H`, the constraint
`W ≤ L^{1/125}` holds at `W = (log H)^{12}`, since `((log H)^{12})^{125} = (log H)^{1500}`.

The exponent bookkeeping runs through `rpow`: `le_rpow_inv_iff_of_pos` turns the goal into
`((log H)^{12})^{125} ≤ L`, and `rpow_natCast`/`rpow_mul` collapse `12 * 125` to `1500`
against `hpow`.  `1 ≤ log H` supplies both the `0 ≤ log H` side condition and, through
`hpow`, the `0 ≤ L` one. -/
theorem W_first_arm {H L : ℝ} (hH : 1 ≤ Real.log H)
    (hpow : Real.log H ^ (1500 : ℕ) ≤ L) :
    Real.log H ^ (12 : ℕ) ≤ L ^ ((1 : ℝ) / 125) := by
  have hlog0 : (0 : ℝ) ≤ Real.log H := le_trans zero_le_one hH
  have hone : (1 : ℝ) ≤ Real.log H ^ (1500 : ℕ) := one_le_pow₀ hH
  have hL0 : (0 : ℝ) ≤ L := le_trans (le_trans zero_le_one hone) hpow
  have h12 : (0 : ℝ) ≤ Real.log H ^ (12 : ℕ) := pow_nonneg hlog0 12
  rw [one_div, Real.le_rpow_inv_iff_of_pos h12 hL0 (by norm_num : (0 : ℝ) < 125)]
  calc (Real.log H ^ (12 : ℕ)) ^ (125 : ℝ)
      = Real.log H ^ (1500 : ℕ) := by
        rw [← Real.rpow_natCast (Real.log H) 12, ← Real.rpow_mul hlog0,
          ← Real.rpow_natCast (Real.log H) 1500]
        norm_num
    _ ≤ L := hpow

/-!
## ⟦N7⟧ — the split door's exit, carrying BOTH the W-headroom and the tower

Item 15 (the MRT port), node **N7**, dispatched from the frozen executor brief
`2026-08-24-item15-N5toN7-EXECUTOR-BRIEF-FROZEN.md`.

`M4Exit.m4_exit_socket_split` (`M4Exit.lean:487`) delivers, alongside the regime's own
data, the head's tower endpoint law

  `50 ≤ loglog R.Hlo → loglog R.Hhi ≤ (loglog R.Hlo)^5`

(⟦THE NAMED AMENDMENT⟧, the 2026-07-29 anchor ruling), which `M4Exit.lean:485-486` records
as *"available to any of them without a re-run"*.  Two landed forwarders each keep exactly
ONE of the socket's two optional payloads and drop the other:

* `M4Close.m4_door_contradiction_of_live_split` (`M4Close.lean:764`) discards the tower with
  a `-` in its `obtain` (`:778`) and carries no headroom conjunct at all;
* `MRTPort.regime_headroom_at_socket` (`MRTPort.lean:101`) discards the tower with a `-`
  (`:115`) and trades it for the `B₅ = 12` W-headroom `(log H₊)^{1500} ≤ log (x/(2ω))`, but
  serves the SOCKET's single open binder, not the door register.

This file is the join: the door register with BOTH conjuncts in one `∃ R` payload.  It is
the genre `S11Thread.lean:30-32` states verbatim — *"the landed proofs with one extra
component carried … No landed declaration is touched."*  Here two components are carried.

## What is NEW here, and what is not

📌 Neither inequality is re-proved.  The tower is the socket's own conjunct, named instead of
discarded; the headroom is `DoorFloor1500.regime_W_headroom_of_floor_1500 ∘
regime_hthr_of_scale_1500`, fired at the socket's regime exactly as `regime_headroom_at_socket`
fires it, with the same three floor demands joined into the socket's last floor slot

`U1floor := max U1floor (max ⌈Real.exp 36000000⌉₊ (epsFloor ε))`

and the caller's own floor re-exposed as a binder.  ⛔ `m4_door_contradiction_of_live_split_tower`
(`S11Thread.lean:50`) already carries the tower half; the CONJUNCTION with the headroom
conjunct is what was missing, and a corpus scan on 2026-08-24 found the `^ (1500 : ℕ)`
headroom conjunct only in `MRTPort.lean` and `DoorFloor1500.lean`, neither of which carries
the tower.

## Measured strength

The register (`M4DoorGates`, `0 ≤ Braw`, `M4GradeGateSplit`, `M4SievedDoorSq`) and the
conclusion `¬ logChowla2Fails R.eps R.x R.ω` are byte-identical to `M4Close.lean:764`'s.  The
headroom conjunct is the **ℕ-power** form `(Real.log R.Hhi) ^ (1500 : ℕ)`; it does NOT deliver
Tao arXiv:1509.05422v2 Prop. 2.4's `rpow` binder, exactly as `MRTPort.lean`'s N1 section
records of its own conclusion.  `⌈Real.exp 36000000⌉₊` is a SHAPE, never evaluated.
-/



/-- **N7 — the split door's exit, with the W-headroom AND the tower.**
`M4Close.m4_door_contradiction_of_live_split` (`M4Close.lean:764`) re-served so that its
`∃ R` payload carries BOTH `(log H₊)^{1500} ≤ log (x/(2ω))` (the `B₅ = 12` W-headroom of
`regime_headroom_at_socket`) and the socket's tower endpoint law
`50 ≤ loglog H₋ → loglog H₊ ≤ (loglog H₋)^5` (⟦THE NAMED AMENDMENT⟧, named here instead of
discarded).  Statement diff against the landed door: two extra conjuncts; the gate register
and the conclusion are byte-identical.  No landed declaration is touched. -/
theorem door_contradiction_with_headroom_and_tower :
    ∃ (Cg : ℝ) (ε : ℚ) (δ₀ : ℝ), 1 ≤ Cg ∧ 0 < ε ∧ 0 < δ₀ ∧
      ∀ (U1floor : ℕ) (g : ℕ → ℕ → ℕ),
        ∃ R : ChowlaRegime, R.eps = ε ∧ U1floor ≤ R.Hlo ∧ g R.Hhi R.ω ≤ R.x ∧
          (Real.log (R.Hhi : ℝ)) ^ (1500 : ℕ) ≤ Real.log ((R.x : ℝ) / (2 * (R.ω : ℝ))) ∧
          (50 ≤ Real.log (Real.log (R.Hlo : ℝ)) →
            Real.log (Real.log (R.Hhi : ℝ)) ≤ Real.log (Real.log (R.Hlo : ℝ)) ^ 5) ∧
          ∀ (δ : ℝ) (Braw : ℕ → ℝ) (M k : ℕ),
            M4DoorGates Cg R M k δ → (∀ H : ℕ, 0 ≤ Braw H) →
            M4GradeGateSplit R δ₀ δ Braw k →
            M4SievedDoorSq R M Braw →
              ¬ logChowla2Fails R.eps R.x R.ω := by
  obtain ⟨Cg, hCg, hhbd⟩ := m4_hbd_of_live_split
  obtain ⟨ε, δ₀, hε, hδ₀, hexit⟩ := m4_exit_socket_split
  refine ⟨Cg, ε, δ₀, hCg, hε, hδ₀, ?_⟩
  intro U1floor g
  -- the socket's `U1floor` is the LAST floor slot: join all three demands into it
  -- (as `regime_headroom_at_socket` does), and name ⟦THE NAMED AMENDMENT⟧ instead of discarding it
  obtain ⟨R, hReps, hU1, hRg, hRtow, hR⟩ :=
    hexit (max U1floor (max ⌈Real.exp 36000000⌉₊ (epsFloor ε))) g
  have hfloor : U1floor ≤ R.Hlo := le_trans (le_max_left _ _) hU1
  have hceil : ⌈Real.exp 36000000⌉₊ ≤ R.Hlo :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hU1
  have hepsF : epsFloor ε ≤ R.Hlo :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hU1
  -- the `hbig` arm: `exp 36000000 ≤ H₊` through the ceiling, then `log`-monotonicity
  have hbig : (36000000 : ℝ) ≤ Real.log (R.Hhi : ℝ) := by
    have hcast : ((⌈Real.exp (36000000 : ℝ)⌉₊ : ℕ) : ℝ) ≤ (R.Hhi : ℝ) := by
      exact_mod_cast le_trans hceil R.hHlohi
    have hle : Real.exp (36000000 : ℝ) ≤ (R.Hhi : ℝ) := le_trans (Nat.le_ceil _) hcast
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rwa [Real.log_exp] at hlog
  -- the `heps` arm composes only after `rw [hReps]` (`DoorFloor1500.lean:234-236`)
  have hepsHhi : epsFloor R.eps ≤ R.Hhi := by
    rw [hReps]
    exact le_trans hepsF R.hHlohi
  have hhead : (Real.log (R.Hhi : ℝ)) ^ (1500 : ℕ)
      ≤ Real.log ((R.x : ℝ) / (2 * (R.ω : ℝ))) :=
    regime_W_headroom_of_floor_1500 R
      (regime_hthr_of_scale_1500 R hbig (heps_arm_of_epsFloor hepsHhi))
  exact ⟨R, hReps, hfloor, hRg, hhead, hRtow,
    fun δ Braw M k hgates hBraw0 hgrade hsock =>
      hR (hhbd R δ₀ δ Braw M k hgates hBraw0 hgrade hsock)⟩
end Salt.MR
