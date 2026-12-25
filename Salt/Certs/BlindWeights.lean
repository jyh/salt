/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Entropy.Chowla.PinDichotomy

/-!
# COMPREHENSIBILITY CERTIFICATE — which sign weights cannot tell twin primes apart

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified, all from
`Salt/Entropy/Chowla/PinDichotomy.lean`: `blind_iff_const` (`cert_blind_iff_one`),
`pin_iff_detecting` (`cert_one_minus_sign_iff`), `liouville_pinned` (`cert_liouville_not_blind`) and
`blind_iff_const_fails_unguarded` (`cert_blind_needs_one_le`).

## WHAT IT SAYS, in one sentence
**Among the weights with `w n = ±1` and `w (m·n) = w m · w n` for `m, n ≥ 1`, only the weight that
is `1` at every `n ≥ 1` has `w n · w (n+2)` equal at all twin primes and at all other `n ≥ 1`.**

So a single value `w n = −1` is enough for a difference somewhere. Liouville's function
`λ(n) = (−1)^{Ω(n)}` is such a weight: `λ(3)·λ(5) = 1` at the twin prime `3`, and
`λ(7)·λ(9) = −1`, where `7` is not a twin prime because `9` is not prime.

## WHAT IT DOES NOT SAY
* **Not that such a weight finds twin primes.** It says that two values differ, at one twin prime
  and one other number; for `λ` these are `3` and `7`.
* **Nothing about how many twin primes there are.**
* **Nothing about a weight that is not completely multiplicative.**

## DIRECTION (rule 3)
`cert_sign_weight_iff`, `cert_blind_iff_one` and `cert_one_minus_sign_iff`: **equivalences**, from
the landed ones. `cert_liouville_not_blind` and `cert_blind_needs_one_le`: **the same facts** as the
landed ones, an example and a counterexample. The landed theorems state the class by `PmNormalized`
and `PairCollapse`; `cert_sign_weight_iff` proves that it is the class above. Their two notions of
detection differ in the condition `1 ≤ n` alone, which is why the landed `twinDetecting'_imp`, from
the notion with the condition to the one without, has a one-line proof.

## WITNESS (rule 6)
The class has the constant weight `1` on one side and `λ` on the other
(`Salt.Entropy.Chowla.liouville_pmNormalized` and `liouville_pairCollapse` put it in the class).

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Salt.Entropy.Chowla

/-- **The class of weights in this file.** The two conditions of the landed theorems, `PmNormalized`
and `PairCollapse`, hold together exactly when `w n = ±1` for every `n ≥ 1` and
`w (m·n) = w m · w n` for all `m, n ≥ 1`. -/
theorem cert_sign_weight_iff (w : ℕ → ℝ) :
    PmNormalized w ∧ PairCollapse w ↔
      (∀ n, 1 ≤ n → w n = 1 ∨ w n = -1) ∧
        ∀ m n, 1 ≤ m → 1 ≤ n → w (m * n) = w m * w n := by
  constructor
  · rintro ⟨hb, hc⟩
    exact ⟨hb.1, (slots_iff_completelyMult w hb).mp hc⟩
  · rintro ⟨hs, hm⟩
    have h1 : w 1 = 1 := by
      have h := hm 1 1 le_rfl le_rfl
      rw [Nat.mul_one] at h
      rcases hs 1 le_rfl with h' | h'
      · exact h'
      · rw [h'] at h; norm_num at h
    exact ⟨⟨hs, h1⟩, (slots_iff_completelyMult w ⟨hs, h1⟩).mpr hm⟩

/-- **Only the constant weight `1` is blind to twin primes.** Let `w n = ±1` and
`w (m·n) = w m · w n` for `m, n ≥ 1`. If `w n · w (n+2)` takes the same value whenever `n` is a twin
prime and whenever it is not, then `w n = 1` for every `n ≥ 1`, and conversely. Here a twin prime is
a prime `m` with `m + 2` prime, the other numbers `n` begin at `1`, and nothing is said of `w 0`. -/
theorem cert_blind_iff_one (w : ℕ → ℝ) (hs : ∀ n, 1 ≤ n → w n = 1 ∨ w n = -1)
    (hm : ∀ m n, 1 ≤ m → 1 ≤ n → w (m * n) = w m * w n) :
    (∀ m n, (m.Prime ∧ (m + 2).Prime) → ¬ (n.Prime ∧ (n + 2).Prime) → 1 ≤ n →
        w m * w (m + 2) = w n * w (n + 2)) ↔ ∀ n, 1 ≤ n → w n = 1 := by
  obtain ⟨hb, hc⟩ := (cert_sign_weight_iff w).mpr ⟨hs, hm⟩
  rw [← blind_iff_const w hb hc]
  constructor
  · rintro h ⟨m, n, h1, h2, h3, h4⟩
    exact h4 (h m n h1 h2 h3)
  · intro h m n h1 h2 h3
    by_contra h4
    exact h ⟨m, n, h1, h2, h3, h4⟩

/-- **One value `-1` is enough.** For the same weights: `w n = -1` for some `n ≥ 1` exactly when
there are a twin prime `m` and an `n ≥ 1` that is not one, with
`w m · w (m+2) ≠ w n · w (n+2)`. -/
theorem cert_one_minus_sign_iff (w : ℕ → ℝ) (hs : ∀ n, 1 ≤ n → w n = 1 ∨ w n = -1)
    (hm : ∀ m n, 1 ≤ m → 1 ≤ n → w (m * n) = w m * w n) :
    (∃ n, 1 ≤ n ∧ w n = -1) ↔
      ∃ m n, (m.Prime ∧ (m + 2).Prime) ∧ ¬ (n.Prime ∧ (n + 2).Prime) ∧ 1 ≤ n ∧
        w m * w (m + 2) ≠ w n * w (n + 2) := by
  obtain ⟨hb, hc⟩ := (cert_sign_weight_iff w).mpr ⟨hs, hm⟩
  exact pin_iff_detecting w hb hc

/-- **Liouville's function is not blind**: `λ(m)·λ(m+2)` at some twin prime `m` differs from
`λ(n)·λ(n+2)` at some `n ≥ 1` that is not one. (The proof takes `m = 3` and `n = 7`.) -/
theorem cert_liouville_not_blind :
    ∃ m n : ℕ, (m.Prime ∧ (m + 2).Prime) ∧ ¬ (n.Prime ∧ (n + 2).Prime) ∧ 1 ≤ n ∧
      (ArithmeticFunction.liouville m : ℝ) * ArithmeticFunction.liouville (m + 2)
        ≠ ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + 2) :=
  liouville_pinned

/-- **The condition `1 ≤ n` cannot be dropped** from `cert_blind_iff_one`. Nothing is asked of
`w 0`, and a weight that is `1` from `1` on and `5` at `0` gives another value at `n = 0`. -/
theorem cert_blind_needs_one_le :
    ¬ ∀ w : ℕ → ℝ, (∀ n, 1 ≤ n → w n = 1 ∨ w n = -1) →
      (∀ m n, 1 ≤ m → 1 ≤ n → w (m * n) = w m * w n) →
      ((∀ m n, (m.Prime ∧ (m + 2).Prime) → ¬ (n.Prime ∧ (n + 2).Prime) →
        w m * w (m + 2) = w n * w (n + 2)) ↔ ∀ n, 1 ≤ n → w n = 1) := by
  intro h
  refine blind_iff_const_fails_unguarded fun w hb hc => ?_
  obtain ⟨hs, hm⟩ := (cert_sign_weight_iff w).mp ⟨hb, hc⟩
  rw [← h w hs hm]
  constructor
  · intro h' m n h1 h2
    by_contra h4
    exact h' ⟨m, n, h1, h2, h4⟩
  · rintro h' ⟨m, n, h1, h2, h4⟩
    exact h4 (h' m n h1 h2)

end Salt.Certs
