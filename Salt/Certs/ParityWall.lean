/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.TwinBar.WallLocal
import Salt.TwinBar.WallUnconditional

/-!
# COMPREHENSIBILITY CERTIFICATE — the parity wall

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
* `Salt.TwinBar.parity_wall_unconditional_local` — the wall;
* `Salt.TwinBar.no_parity_beating_certificate_unconditional` — the wall at a level that stays fixed
  while `x` grows;
* `Salt.TwinBar.siftedSum_sMinus` — what the wall hides.

## WHAT IT SAYS, in one sentence
**A lower bound for the number of primes that is worked out from divisor sums alone, up to level
`√x`, cannot find the primes: there is a sequence on which it gives next to nothing, although what
it should count there is twice the number of primes in `(√x, x]`.**

The sequence is `1 − λ(n)`, `λ` being Liouville's function: `2` at the `n` with an odd number of
prime factors and `0` at the others. Its divisor sums are close to those of `1 + λ(n)`, which is `0`
at every prime. A rule that cannot tell the two apart cannot give the first more than it may give
the second, and the second has only `n = 1` left to count.

`cert_parity_wall_fixed_level` has the same wall for divisor sums up to a fixed level, as `x` grows.

## HOW LARGE THE BOUND IS
With `A = 3`, `B` is at most a constant times `x/(log x)²`, and the primes in `(√x, x]` are about
`x/log x`. So the rule finds at most a share of them that tends to `0`. For `A ≤ 2` the bound need
not be smaller than the number of primes, and the theorem says nothing of use.

## WHAT IT DOES NOT SAY
* **Nothing against a method that reads more than divisor sums.** The second condition on `Φ` is the
  whole hypothesis, and bilinear sums, for example, are outside it.
* **Nothing about twin primes.** This is the wall for primes.

## DIRECTION (rule 3)
**An implication from the landed theorem.** That one takes `Φ` on Mathlib's `BoundingSieve`, which
carries a sifting range, a density and a total mass; here these are fixed at the primes `≤ √x`,
`1/d` and `x`, and `Φ` sees a finite set with weights. `E` is the landed remainder at level `⌊√x⌋`.
No name of ours is left.

`cert_parity_wall_fixed_level` is an implication too, from the second landed theorem. There the rule
sees the divisor sums only up to a fixed `D`. It may use `x`, and it is given for every `x` at once,
before the share is chosen; the conclusion is that it misses every positive share of the primes for
arbitrarily large `x`. Its second condition holds with the larger of the two `E` in the place of a
common bound `B`, which is the same thing.

## WITNESS (rule 6)
Kind: **satisfiability, by hand**: `Φ = 0` meets both conditions, in both theorems. The first landed
theorem's own control, `Salt.TwinBar.exists_local_certificate_pos_at_sMinus`, shows more for sieves:
there the bound is attained within `2`.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open ArithmeticFunction Finset Salt.TwinBar

/-- `n` is prime to the product of the primes up to `m` when no prime up to `m` divides it. -/
private theorem coprime_primorial_iff (m n : ℕ) :
    Nat.Coprime (primorial m) n ↔ ∀ p : ℕ, p.Prime → p ≤ m → ¬ p ∣ n := by
  rw [primorial, Nat.coprime_prod_left_iff]
  constructor
  · intro h p hp hpm
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp
      (h p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩))
  · intro h p hp
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    exact (Nat.Prime.coprime_iff_not_dvd h2).mpr (h p h2 (by have := mem_range.mp h1; omega))

/-- For `D ≤ m`, the divisors below `D` of the product of the primes up to `m` are the squarefree
`d < D`. -/
private theorem divisors_primorial_lt {D m : ℕ} (h : D ≤ m) :
    (primorial m).divisors.filter (fun d : ℕ => (d : ℝ) < (D : ℝ))
      = (Ico 1 D).filter (fun d : ℕ => Squarefree d) := by
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Ico, Nat.cast_lt]
  constructor
  · rintro ⟨⟨hd, h0⟩, hm⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0), hm⟩,
      (primorial_squarefree m).squarefree_of_dvd hd⟩
  · rintro ⟨⟨h1, hm⟩, hsq⟩
    refine ⟨⟨?_, (primorial_squarefree m).ne_zero⟩, hm⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, primorial]
    refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩

open Classical in
/-- **The parity wall.** Fix `A > 0`. There are `C > 0` and `x₀` such that for every `x ≥ x₀`, with
`B = ⌊√x⌋ + C·x·(1 + log x)/(log x)^A`, the following holds. For a finite set `S` with weights
`a(n) ≥ 0` let `E(S, a) = ∑ |∑_{n ∈ S, d ∣ n} a(n) − x/d|`, over the squarefree `d < ⌊√x⌋`. Let `Φ`
be any rule that gives a number to each `(S, a)`, and suppose that
* `Φ` is a lower bound: `Φ(S, a)` is at most the sum of `a(n)` over the `n ∈ S` that have no prime
  factor `≤ √x`;
* `Φ` reads the divisor sums only: if `E(S, a) ≤ B` and `E(T, b) ≤ B`, then `Φ(S, a)` and `Φ(T, b)`
  differ by at most `2B`.

Then at `S = {1, …, x}` and `a(n) = 1 − λ(n)`, `λ` being Liouville's function, `Φ` is at most
`2 + 2B`. What it should have counted there is twice the number of primes in `(√x, x]`:
`cert_parity_wall_count`. -/
theorem cert_parity_wall (A : ℝ) (hA : 0 < A) :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
      ∀ B : ℝ, B = Nat.sqrt x + C * x * (1 + Real.log x) / Real.log x ^ A →
      ∀ E : Finset ℕ → (ℕ → ℝ) → ℝ,
        (∀ S a, E S a = ∑ d ∈ Ico 1 (Nat.sqrt x) with Squarefree d,
          |∑ n ∈ S with d ∣ n, a n - x / d|) →
      ∀ Φ : Finset ℕ → (ℕ → ℝ) → ℝ,
        (∀ S a, (∀ n, 0 ≤ a n) →
          Φ S a ≤ ∑ n ∈ S with ∀ p : ℕ, p.Prime → p ≤ Nat.sqrt x → ¬ p ∣ n, a n) →
        (∀ S a T b, (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) → E S a ≤ B → E T b ≤ B →
          |Φ S a - Φ T b| ≤ 2 * B) →
        Φ (Icc 1 x) (fun n => 1 - (liouville n : ℝ)) ≤ 2 + 2 * B := by
  obtain ⟨C, x₀, hC, h⟩ := parity_wall_unconditional_local A hA
  refine ⟨C, x₀, hC, fun x hx B hB E hE Φ hlow htol => ?_⟩
  -- the sieves with the three fields of `sMinus x`; the rule is `Φ` there and `0` elsewhere
  let P : BoundingSieve → Prop := fun s =>
    s.prodPrimes = primorial (Nat.sqrt x) ∧ s.nu = nuDiv ∧ s.totalMass = (x : ℝ)
  have hR : ∀ s : BoundingSieve, P s →
      Salt.Chen.rosserRemainder s (Nat.sqrt x : ℝ) = E s.support s.weights := by
    rintro s ⟨h1, h2, h3⟩
    rw [hE, Salt.Chen.rosserRemainder, h1, ← sum_filter, divisors_primorial_lt le_rfl]
    refine sum_congr rfl fun d _ => ?_
    rw [BoundingSieve.rem, BoundingSieve.multSum, h2, h3, nuDiv_apply, ← sum_filter,
      one_div_mul_eq_div]
  have key := h x hx (fun s => if P s then Φ s.support s.weights else 0) ?_ ?_
  · have hP : P (sMinus x) := ⟨rfl, rfl, rfl⟩
    simp only [if_pos hP] at key
    rw [hB]
    exact key
  · rintro s t ⟨h1, h2, h3, h4, h5⟩
    rw [← hB] at h4 h5 ⊢
    by_cases hs : P s
    · have ht : P t := ⟨h1 ▸ hs.1, h2 ▸ hs.2.1, h3 ▸ hs.2.2⟩
      simp only [if_pos hs, if_pos ht]
      exact htol _ _ _ _ s.weights_nonneg t.weights_nonneg (hR s hs ▸ h4) (hR t ht ▸ h5)
    · have ht : ¬ P t := fun ht => hs ⟨h1 ▸ ht.1, h2 ▸ ht.2.1, h3 ▸ ht.2.2⟩
      simp only [if_neg hs, if_neg ht, sub_zero, abs_zero]
      have : 0 ≤ Salt.Chen.rosserRemainder s (Nat.sqrt x : ℝ) :=
        sum_nonneg fun d _ => by split_ifs <;> positivity
      linarith
  · intro s
    by_cases hs : P s
    · simp only [if_pos hs]
      refine (hlow _ _ s.weights_nonneg).trans (le_of_eq ?_)
      rw [BoundingSieve.siftedSum, ← sum_filter, hs.1]
      exact sum_congr (filter_congr fun n _ => (coprime_primorial_iff _ n).symm) fun _ _ => rfl
    · simp only [if_neg hs]
      exact siftedSum_nonneg s

open Classical in
/-- **What is there to be counted.** Over the `n ≤ x` that have no prime factor `≤ √x`, the sum of
`1 − λ(n)` is twice the number of primes in `(√x, x]`. -/
theorem cert_parity_wall_count (x : ℕ) (hx : 2 ≤ x) :
    ∑ n ∈ Icc 1 x with ∀ p : ℕ, p.Prime → p ≤ Nat.sqrt x → ¬ p ∣ n, (1 - (liouville n : ℝ))
      = 2 * ((Nat.primeCounting x : ℝ) - Nat.primeCounting (Nat.sqrt x)) := by
  rw [← siftedSum_sMinus x hx, BoundingSieve.siftedSum, ← sum_filter]
  exact sum_congr (filter_congr fun n _ => (coprime_primorial_iff _ n).symm) fun _ _ => rfl

open Classical in
/-- **The wall at a fixed level.** Fix a level `D ≥ 2`. For each `x`, a finite set `S` and weights
`a(n) ≥ 0`, let `E(x, S, a) = ∑ |∑_{n ∈ S, d ∣ n} a(n) − x/d|`, over the squarefree `d < D`. Let `Φ`
be any rule that gives a number to each `(x, S, a)`, and suppose that
* `Φ` is a lower bound: `Φ(x, S, a)` is at most the sum of `a(n)` over the `n ∈ S` that have no
  prime factor `≤ √x`;
* `Φ` reads the divisor sums only: `Φ(x, S, a)` and `Φ(x, T, b)` differ by at most twice the larger
  of `E(x, S, a)` and `E(x, T, b)`.

Then, whatever `c > 0` is, there are arbitrarily large `x` at which `Φ`, on `S = {1, …, x}` and
`a(n) = 1 − λ(n)`, is less than `c` times the number of primes in `(√x, x]`. -/
theorem cert_parity_wall_fixed_level (D : ℕ) (hD : 2 ≤ D) (E : ℕ → Finset ℕ → (ℕ → ℝ) → ℝ)
    (hE : ∀ x S a, E x S a = ∑ d ∈ Ico 1 D with Squarefree d,
      |∑ n ∈ S with d ∣ n, a n - x / d|)
    (Φ : ℕ → Finset ℕ → (ℕ → ℝ) → ℝ)
    (hlow : ∀ x S a, (∀ n, 0 ≤ a n) →
      Φ x S a ≤ ∑ n ∈ S with ∀ p : ℕ, p.Prime → p ≤ Nat.sqrt x → ¬ p ∣ n, a n)
    (htol : ∀ x S a T b, (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) →
      |Φ x S a - Φ x T b| ≤ 2 * max (E x S a) (E x T b))
    (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ x ≥ N, Φ x (Icc 1 x) (fun n => 1 - (liouville n : ℝ))
      < c * ((Nat.primeCounting x : ℝ) - Nat.primeCounting (Nat.sqrt x)) := by
  -- the sieves with the three fields of `sMinus x`; the rule is `Φ x` there and `0` elsewhere
  let P : ℕ → BoundingSieve → Prop := fun x s =>
    D ≤ Nat.sqrt x ∧ s.prodPrimes = primorial (Nat.sqrt x) ∧ s.nu = nuDiv ∧ s.totalMass = (x : ℝ)
  have hR : ∀ (x : ℕ) (s : BoundingSieve), P x s →
      Salt.Chen.rosserRemainder s (D : ℝ) = E x s.support s.weights := by
    rintro x s ⟨h0, h1, h2, h3⟩
    rw [hE, Salt.Chen.rosserRemainder, h1, ← sum_filter, divisors_primorial_lt h0]
    refine sum_congr rfl fun d _ => ?_
    rw [BoundingSieve.rem, BoundingSieve.multSum, h2, h3, nuDiv_apply, ← sum_filter,
      one_div_mul_eq_div]
  by_contra! hcon
  refine no_parity_beating_certificate_unconditional 3 (by norm_num) D hD
    (fun s => if P ⌊s.totalMass⌋₊ s then Φ ⌊s.totalMass⌋₊ s.support s.weights else 0) ?_ ?_
    ⟨c / 2, by positivity, Filter.eventually_atTop.mpr ⟨max N (max 2 (D ^ 2)), fun x hx => ?_⟩⟩
  · rintro s t B ⟨h1, h2, h3, h4, h5⟩
    have hiff : P ⌊s.totalMass⌋₊ s ↔ P ⌊s.totalMass⌋₊ t := by simp only [P, h1, h2, h3]
    simp only [← h3]
    by_cases hs : P ⌊s.totalMass⌋₊ s
    · have ht := hiff.mp hs
      simp only [if_pos hs, if_pos ht]
      refine (htol _ _ _ _ _ s.weights_nonneg t.weights_nonneg).trans ?_
      have := max_le ((hR _ s hs).symm.le.trans h4) ((hR _ t ht).symm.le.trans h5)
      linarith
    · have ht := fun h => hs (hiff.mpr h)
      simp only [if_neg hs, if_neg ht, sub_zero, abs_zero]
      have : 0 ≤ Salt.Chen.rosserRemainder s (D : ℝ) :=
        sum_nonneg fun d _ => by split_ifs <;> positivity
      linarith
  · intro s
    by_cases hs : P ⌊s.totalMass⌋₊ s
    · simp only [if_pos hs]
      refine (hlow _ _ _ s.weights_nonneg).trans (le_of_eq ?_)
      rw [BoundingSieve.siftedSum, ← sum_filter, hs.2.1]
      exact sum_congr (filter_congr fun n _ => (coprime_primorial_iff _ n).symm) fun _ _ => rfl
    · simp only [if_neg hs]
      exact siftedSum_nonneg s
  · obtain ⟨hxN, hx2, hxD⟩ : N ≤ x ∧ 2 ≤ x ∧ D ^ 2 ≤ x := by simpa using hx
    have hfl : ⌊(sMinus x).totalMass⌋₊ = x := Nat.floor_natCast x
    have hP : P x (sMinus x) := ⟨Nat.le_sqrt'.mpr hxD, rfl, rfl, rfl⟩
    simp only [hfl, if_pos hP]
    refine le_trans (le_of_eq ?_) (hcon x hxN)
    rw [siftedSum_sMinus x hx2]
    ring

end Salt.Certs
