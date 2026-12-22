/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.RH.Targets
import Salt.RH.VonKoch
import Salt.RH.PerronPsi
import Salt.RH.VonKochRect
import Salt.RH.VonKochFinal
import Salt.RH.PiLi
import Salt.RH.Cramer
import Salt.RH.MillerRabin
import Salt.RH.MillerAlgebraic
import Salt.RH.GRHLogDeriv
import Salt.RH.GRHPerron
import Salt.RH.GRHPsi
import Salt.RH.GRHMiller
import Salt.RH.SevenEighths
import Salt.RH.GRHStandoff
import Salt.Tactic.AuditAxioms

/-!
# The RH track (`Salt.RH`) — aggregate import

Consequences of the Riemann hypothesis and of GRH for Dirichlet `L`-functions. The target
statements are the `Prop`s of `Salt/RH/Targets.lean`. Each theorem below takes Mathlib's
`RiemannHypothesis` or `Salt.RH.GRHDirichlet` as a named hypothesis, except three:
`grhDirichlet_iff_primitive` (an equivalence of two forms of GRH) and `millerAlgebraic` take
none, and `deterministicMR_of_smallNonMember` takes `SmallNonMember C`, which this track does
not prove: from GRH it reaches the `log³` forms instead, `smallNonMemberLog_three_of_GRH` and
`deterministicMRLog_three_of_GRH`. Nothing in this track assumes either hypothesis as an axiom.
-/

#audit_axioms Salt.RH.riemannHypothesis_of_GRHDirichlet
  Salt.RH.grhDirichlet_iff_primitive
  Salt.RH.vonKochPsi_three_of_RH
  Salt.RH.piLi2_three_of_RH
  Salt.RH.piLi2_two_of_RH
  Salt.RH.cramerGap_three_of_RH
  Salt.RH.millerAlgebraic
  Salt.RH.deterministicMR_of_smallNonMember
  Salt.RH.psiTwist_le_of_GRH
  Salt.RH.psiTwist_le_fine_of_GRH
  Salt.RH.psiTwist_le_halfint
  Salt.RH.smallNonMemberLog_six_of_GRH
  Salt.RH.deterministicMRLog_six_of_GRH
  Salt.RH.smallNonMemberLog_three_of_GRH
  Salt.RH.deterministicMRLog_three_of_GRH
  Salt.RH.sevenEighths_of_GRH
  Salt.RH.noSiegelZeros_of_GRH
  Salt.RH.noSiegelZerosAt_of_GRH
  Salt.RH.three_primes_of_GRH
  Salt.RH.gaps_le_636_of_GRH
  Salt.RH.gaps_le_600_of_GRH
  Salt.RH.chen_headline_of_GRH
  Salt.RH.chen_goldbach_of_GRH
