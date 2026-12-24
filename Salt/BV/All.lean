/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.BV.Defs
import Salt.BV.MaxReduction
import Salt.BV.SWChar
import Salt.BV.MaxLS
import Salt.BV.SWMaxY
import Salt.BV.PolyaVinogradov
import Salt.BV.Completion
import Salt.BV.TypeI
import Salt.BV.BilinearLS
import Salt.BV.BilinearLSDvd
import Salt.BV.TypeII
import Salt.BV.TypeIIClose
import Salt.BV.Dispersion
import Salt.BV.DispersionClose
import Salt.BV.PsiToPi
import Salt.BV.Abel
import Salt.BV.DispersionMax
import Salt.BV.AbelCore
import Salt.BV.PrimesMax
import Salt.BV.Headline
import Salt.Tactic.AuditAxioms
import Salt.BV.DivisorSum

/-!
# The BV rung (`bv`) — aggregate import

Bombieri–Vinogradov modulo the single named `SiegelWalfisz` gate (proved since:
`Salt.SW.siegelWalfisz_holds`). Design: `docs/blueprints/bv.md`. Extended as modules land; wired
into `Salt.lean` from the first commit so the bare `lake build` covers the track.

**Headline (`bounded_gaps_of_siegelWalfisz`).** Bounded prime gaps —
`∃ C, ∀ N, ∃ p q, N < p ∧ N < q ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ |q − p| ≤ C` —
from the one hypothesis `SiegelWalfisz` (proved since: `Salt.SW.siegelWalfisz_holds`), no `sorry`;
the first Bombieri–Vinogradov chain consumed by a downstream theorem, in any public artifact as
of 2026-08-11 (priority survey row 2). The chain: `psi_BV_of_siegelWalfisz'` (ψ-form BV, for
each fixed `y ≤ x`) → `psiToPiTransfer_holds` (the Abel ψ→π bridge) →
`hasLevel_half_of_siegelWalfisz : HasLevel (1/2)` → the landed Rung-4b consumer
`Salt.Maynard.bounded_gaps_from_level`. Also en route (no priority claim): Pólya–Vinogradov
(`polya_vinogradov`), the maximal and bilinear large sieves (`char_LS_max`,
`bilinear_LS_shell`), the ψ-form and the π-form with the maximum over `y ≤ x` inside the sum over
`q` (`psi_BV_max_of_siegelWalfisz`, `psi_BV_choice_of_siegelWalfisz` and
`pi_BV_choice_of_siegelWalfisz`; the chain does not use them),
and the exact finite-Fourier cutoff completion (`fourierCutoff_indicator`).

Landed: `Defs` (V0.1 — the frozen carrier `SiegelWalfisz` + trivia:
monotonicity in the saving exponent `A`, the `q = 1` instance recovering an
unconditional bound on `psiTot`, and the `a`/`a % q` coprimality
normalization); `DivisorSum` (V1b — the divisor summatory bound
`sum_card_divisors_le` `Σ τ(n) ≤ x(1 + log x)` via the mathlib hyperbola
identity `sum_Ioc_sigma0_eq_sum_div`, plus the ℓ²-flavored corollary
`sum_log_sq_le`).
-/

-- Build-time axiom audit (T5 adoption): a stray axiom in the BV track fails
-- `lake build` here, not just the out-of-band lint.
open Salt.Tactic in
#audit_axioms Salt.BV.sum_card_divisors_le Salt.BV.psiAP_discrepancy_le
  Salt.BV.psiAP_discrepancy_sup'_le Salt.BV.siegelWalfisz_psiTot
  Salt.BV.psiChi_le_of_siegelWalfisz Salt.BV.psiChi_le_of_siegelWalfisz_absorbed
  Salt.BV.norm_psiChi_one_sub_psiTot_le Salt.BV.char_LS_max
  Salt.BV.sup_div_log_pow_le Salt.BV.polya_vinogradov
  Salt.BV.fourierCutoff_indicator Salt.BV.sum_norm_fourierCutoff_le
  Salt.BV.bilinear_factorization Salt.BV.typeI_one_maxdisc_le
  Salt.BV.typeI_two_maxdisc_le Salt.BV.bilinear_LS_shell
  Salt.BV.typeII_block_le Salt.BV.typeII_disc_reduce Salt.BV.typeII_disc_le
  Salt.BV.psi_BV_of_siegelWalfisz Salt.BV.psi_BV_of_siegelWalfisz'
  Salt.BV.psiToPiTransfer_of_core
  Salt.BV.hasLevel_half_of_siegelWalfisz_of_bridge
  Salt.BV.bounded_gaps_of_siegelWalfisz_of_bridge
  Salt.BV.psiToPiTransfer_holds Salt.BV.hasLevel_half_of_siegelWalfisz
  Salt.BV.bounded_gaps_of_siegelWalfisz
  Salt.BV.psi_BV_max_of_siegelWalfisz Salt.BV.psi_BV_choice_of_siegelWalfisz
  Salt.BV.pi_BV_choice_of_siegelWalfisz
