/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.RH.SevenEighths
import Salt.TwinBar.SevenEighthsStandoff

/-!
# O106: `GRHDirichlet` through the standoff

`sevenEighths_of_GRH` (`Salt/RH/SevenEighths.lean`) composed with the six theorems of
`Salt/TwinBar/SevenEighthsStandoff.lean`: the standoff at `c = (log 2)/8`, and the five theorems
that follow from it.

## What this does and does not say

* Each theorem below is an implication from `GRHDirichlet`, the generalized Riemann hypothesis
  for Dirichlet `L`-functions, which is a HYPOTHESIS here. Its proof term does not use Siegel's
  theorem: the certificate at the end checks each one against three names.
* The five conclusions are theorems of this repository with no hypothesis, whose proofs reach
  Siegel's theorem. For those five the hypothesis buys a proof without it, not a new conclusion.
* The standoff constant `(log 2)/8` is explicit; `N₀` in the two theorems that have one is not
  computed.
* The mathematics is classical, and nothing here claims priority.
-/

namespace Salt.RH

/-- **`GRHDirichlet` gives the standoff at `c = (log 2)/8`**: every real zero `β < 1` of `L(s, χ)`,
`χ` a nontrivial real primitive character mod `q ≥ 2`, has `β ≤ 1 − (log 2)/(8 log q)`. -/
theorem noSiegelZerosAt_of_GRH (h : GRHDirichlet) : Salt.SW.NoSiegelZerosAt (Real.log 2 / 8) :=
  Salt.TwinBar.noSiegelZerosAt_of_sevenEighths (sevenEighths_of_GRH h)

/-- Vinogradov's three-primes theorem from `GRHDirichlet`, without Siegel's theorem. -/
theorem three_primes_of_GRH (h : GRHDirichlet) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → Odd N →
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N :=
  Salt.TwinBar.three_primes_of_sevenEighths (sevenEighths_of_GRH h)

/-- Bounded gaps at most 636 from `GRHDirichlet`, without Siegel's theorem. -/
theorem gaps_le_636_of_GRH (h : GRHDirichlet) :
    ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧
      (q : ℤ) - (p : ℤ) ∈ Set.Icc (-636 : ℤ) 636 :=
  Salt.TwinBar.gaps_le_636_of_sevenEighths (sevenEighths_of_GRH h)

/-- Bounded gaps at most 600 from `GRHDirichlet`, without Siegel's theorem. -/
theorem gaps_le_600_of_GRH (h : GRHDirichlet) :
    ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧
      (q : ℤ) - (p : ℤ) ∈ Set.Icc (-600 : ℤ) 600 :=
  Salt.TwinBar.gaps_le_600_of_sevenEighths (sevenEighths_of_GRH h)

/-- Chen's theorem from `GRHDirichlet`, without Siegel's theorem. -/
theorem chen_headline_of_GRH (h : GRHDirichlet) :
    {p : ℕ | p.Prime ∧ Salt.Chen.IsP2 2 (p + 2)}.Infinite :=
  Salt.TwinBar.chen_headline_of_sevenEighths (sevenEighths_of_GRH h)

/-- Chen's Goldbach-form theorem from `GRHDirichlet`, without Siegel's theorem. -/
theorem chen_goldbach_of_GRH (h : GRHDirichlet) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p q : ℕ, N = p + q ∧ p.Prime ∧ Salt.Chen.IsP2 2 q :=
  Salt.TwinBar.chen_goldbach_of_sevenEighths (sevenEighths_of_GRH h)

end Salt.RH

open Salt.SW.StandoffCert

#assert_targets_exist

-- P+: the forms with no hypothesis reach Siegel's theorem.
#assert_reaches Salt.ThreePrimes.three_primes Salt.SW.siegel_theorem
#assert_reaches Salt.MaynardK.gaps_le_636 Salt.SW.siegel_theorem
#assert_reaches Salt.MaynardK.gaps_le_600 Salt.SW.siegel_theorem
#assert_reaches Salt.Chen.chen_headline Salt.SW.siegel_theorem
#assert_reaches Salt.Goldbach.chen_goldbach Salt.SW.siegel_theorem

-- THE CERTIFICATE: each composition, against all three names.
#assert_not_reaches Salt.RH.noSiegelZerosAt_of_GRH Salt.SW.siegel_theorem
#assert_not_reaches Salt.RH.noSiegelZerosAt_of_GRH Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.RH.noSiegelZerosAt_of_GRH Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.RH.three_primes_of_GRH Salt.SW.siegel_theorem
#assert_not_reaches Salt.RH.three_primes_of_GRH Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.RH.three_primes_of_GRH Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.RH.gaps_le_636_of_GRH Salt.SW.siegel_theorem
#assert_not_reaches Salt.RH.gaps_le_636_of_GRH Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.RH.gaps_le_636_of_GRH Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.RH.gaps_le_600_of_GRH Salt.SW.siegel_theorem
#assert_not_reaches Salt.RH.gaps_le_600_of_GRH Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.RH.gaps_le_600_of_GRH Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.RH.chen_headline_of_GRH Salt.SW.siegel_theorem
#assert_not_reaches Salt.RH.chen_headline_of_GRH Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.RH.chen_headline_of_GRH Salt.SW.L1_lower_siegel
#assert_not_reaches Salt.RH.chen_goldbach_of_GRH Salt.SW.siegel_theorem
#assert_not_reaches Salt.RH.chen_goldbach_of_GRH Salt.SW.siegel_L_one_exceptional
#assert_not_reaches Salt.RH.chen_goldbach_of_GRH Salt.SW.L1_lower_siegel

-- TOKEN CHECKS: each conclusion is the landed statement (one binder, the hypothesis).
#assert_conclusion_is Salt.RH.three_primes_of_GRH 1 Salt.ThreePrimes.three_primes
#assert_conclusion_is Salt.RH.gaps_le_636_of_GRH 1 Salt.MaynardK.gaps_le_636
#assert_conclusion_is Salt.RH.gaps_le_600_of_GRH 1 Salt.MaynardK.gaps_le_600
#assert_conclusion_is Salt.RH.chen_headline_of_GRH 1 Salt.Chen.chen_headline
#assert_conclusion_is Salt.RH.chen_goldbach_of_GRH 1 Salt.Goldbach.chen_goldbach
