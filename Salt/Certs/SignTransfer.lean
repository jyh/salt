/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.HB.SignLiouville

/-!
# COMPREHENSIBILITY CERTIFICATE — signs on the primes can only raise the twin sum

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
* `Salt.HB.S1_le_S2Gen` — the twin sum with signs is at least the twin sum without;
* `Salt.HB.LamTildeGen_lamR_eq_vonMangoldt` — with every sign `-1` nothing changes.

## WHAT IT SAYS, in one sentence
**Put a sign `+1` or `-1` on each prime, extend it to all integers by multiplication, and let it
twist the formula for `Λ`: the sum of `Λ(n)Λ(n+2)` over any finite set can only go up.**

The formula is `Λ(n) = ∑_{d ∣ n} μ(d) log(n/d)`. Since `μ(d) = μ(d)²·λ(d)`, where `λ` gives every
prime the sign `-1`, it is the case `f = λ` of `∑_{d ∣ n} μ(d)² f(d) log(n/d)`, the twisted weight.

## WHAT IT DOES NOT SAY
* **No upper bound.** How far the sum goes up is not bounded here. `Salt.HB.neutrality_rate`
  has an upper bound only because it assumes one: its hypothesis is that bound, rewritten by the
  identity `Salt.HB.S2Gen_sub_S1_eq`.
* **Nothing about how many twin primes there are.** The set is finite and arbitrary.
* **Not a real character.** A real Dirichlet character is `0` at the primes that divide its
  modulus, so it is not such an `f`.

## DIRECTION (rule 3)
* `cert_sign_transfer`: **same inequality**, with `S1`, `S2Gen` and `LamTildeGen` written out. No
  name of ours survives. The landed theorem also asks that `|f n| ≤ 1`; that follows from the other
  three conditions, and `cert_sign_function_iff` proves it, so leaving it out trades nothing.
* `cert_sign_transfer_liouville`: **same identity**, written out.

## WITNESS (rule 6)
Kind: **non-degeneracy**. The hypotheses hold at `f = λ`, and there the two sides are equal, so
that point alone would leave open that they are always equal. `cert_sign_transfer_strict` takes
every sign `+1` and the set `{2}`: the left side is `(log 2)²` and the right side `3·(log 2)²`.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open ArithmeticFunction Salt.HB
open scoped ArithmeticFunction.Moebius

/-- The condition `|f n| ≤ 1` follows from the other three. -/
private theorem abs_le_one_of_signs {f : ℕ → ℝ} (h1 : f 1 = 1)
    (hmul : ∀ a b : ℕ, f (a * b) = f a * f b)
    (hp : ∀ p : ℕ, p.Prime → f p = 1 ∨ f p = -1) (n : ℕ) : |f n| ≤ 1 := by
  induction n using Nat.recOnMul with
  | zero =>
    have h : f 0 = f 0 * f 0 := hmul 0 0
    have h' : f 0 * (f 0 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h' with h0 | h0
    · rw [h0]; norm_num
    · rw [sub_eq_zero.mp h0]; norm_num
  | one => rw [h1]; norm_num
  | prime p hpp => rcases hp p hpp with h | h <;> rw [h] <;> norm_num
  | mul a b ha hb => rw [hmul, abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb

/-- **What a sign function is:** `f 1 = 1`, `f` is multiplicative for all pairs, and `f p = ±1` at
every prime. The fourth condition of the definition, `|f n| ≤ 1`, follows from these. -/
theorem cert_sign_function_iff (f : ℕ → ℝ) :
    IsSignFunction f ↔ f 1 = 1 ∧ (∀ a b : ℕ, f (a * b) = f a * f b) ∧
      ∀ p : ℕ, p.Prime → f p = 1 ∨ f p = -1 :=
  ⟨fun h => ⟨h.map_one, h.map_mul, h.prime_pm⟩,
    fun h => ⟨h.1, h.2.1, abs_le_one_of_signs h.1 h.2.1 h.2.2, h.2.2⟩⟩

/-- **Signs can only raise the twin sum.** Let `f 1 = 1`, `f (a·b) = f a · f b` for all `a`, `b`,
and `f p = ±1` at every prime. Then for every finite set `A`, `∑_{n ∈ A} Λ(n)Λ(n+2)` is at most the
same sum with `∑_{d ∣ n} μ(d)² f(d) log(n/d)` in the place of `Λ(n)`. The quotients `n / d` are
exact, because `d` divides `n`. -/
theorem cert_sign_transfer (f : ℕ → ℝ) (h1 : f 1 = 1)
    (hmul : ∀ a b : ℕ, f (a * b) = f a * f b)
    (hp : ∀ p : ℕ, p.Prime → f p = 1 ∨ f p = -1) (A : Finset ℕ) :
    ∑ n ∈ A, Λ n * Λ (n + 2)
      ≤ ∑ n ∈ A,
          (∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 * f d * Real.log ((n / d : ℕ) : ℝ))
            * (∑ d ∈ (n + 2).divisors, (μ d : ℝ) ^ 2 * f d
              * Real.log (((n + 2) / d : ℕ) : ℝ)) :=
  S1_le_S2Gen ((cert_sign_function_iff f).mpr ⟨h1, hmul, hp⟩) A

/-- **With every sign `-1` nothing changes:** `∑_{d ∣ n} μ(d)² λ(d) log(n/d) = Λ(n)`, `λ` being
Liouville's function. -/
theorem cert_sign_transfer_liouville (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 * (ArithmeticFunction.liouville d : ℝ)
      * Real.log ((n / d : ℕ) : ℝ) = Λ n :=
  LamTildeGen_lamR_eq_vonMangoldt n

/-- **The inequality can be strict** (rule 6, a non-degeneracy witness): with every sign `+1`, the
one-element set `{2}` gives `(log 2)²` on the left and `3 · (log 2)²` on the right. -/
theorem cert_sign_transfer_strict :
    ∑ n ∈ ({2} : Finset ℕ), Λ n * Λ (n + 2)
      < ∑ n ∈ ({2} : Finset ℕ),
          (∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 * (fun _ : ℕ => (1 : ℝ)) d
              * Real.log ((n / d : ℕ) : ℝ))
            * (∑ d ∈ (n + 2).divisors, (μ d : ℝ) ^ 2 * (fun _ : ℕ => (1 : ℝ)) d
              * Real.log (((n + 2) / d : ℕ) : ℝ)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd2 : (2 : ℕ).divisors = {1, 2} := by decide
  have hd4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hm2 : μ 2 = -1 := moebius_apply_prime Nat.prime_two
  have hm4 : μ 4 = 0 := moebius_eq_zero_of_not_squarefree (by decide)
  have hΛ2 : Λ 2 = Real.log 2 := by
    have := vonMangoldt_apply_prime Nat.prime_two; simpa using this
  have hΛ4 : Λ 4 = Real.log 2 := by
    have := vonMangoldt_apply_pow (n := 2) (k := 2) two_ne_zero
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, this, hΛ2]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  simp only [Finset.sum_singleton, show (2 : ℕ) + 2 = 4 from rfl, hd2, hd4, hΛ2, hΛ4]
  rw [Finset.sum_pair (by norm_num), Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)]
  simp only [hm2, hm4, moebius_apply_one, Nat.div_one, Nat.reduceDiv]
  push_cast
  rw [hl4, Real.log_one]
  nlinarith [mul_pos hl hl]

end Salt.Certs
