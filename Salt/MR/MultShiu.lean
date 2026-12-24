/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib
import Salt.MR.HalaszRepAsm
import Salt.Tactic.ExpLogNum

/-!
# MULT-SHIU — the `hfactor` secondary bound (GHS Lemma 2.4 at `κ = 1`)

The `z = x`, `q = 1` case of Shiu's theorem is *not* Shiu: it is the elementary
**Hall–Tenenbaum bound** (Tenenbaum, *Introduction to Analytic and Probabilistic
Number Theory*, Thm III.3.5 shape), proven by the swap-order argument with no
sieve and no bootstrap.  This file lands the stone ladder of the MULT-SHIU freeze
(`docs/exploration/mult-shiu-freeze.md`).

## Route committed (freeze HT-1 ⟦R⟧, single-route declaration)

The `ν ≥ 2` prime-power mass in the Hall–Tenenbaum core is handled by
`S(x/p^ν) ≤ x/p^ν` (which needs `F ≤ 1`), giving the absolutely-convergent
prime-power constant `B`, then reattached to `∑_{m≤x} F(m)/m` via `F 1 = 1 ⟹
∑ F(m)/m ≥ 1`.  We never bound `F(p^ν) ≤ 1` while dropping the `p^{-ν}` weight
(that path hits `ψ(y) − θ(y) ~ √y` and diverges).

## The partial-summation engine

Both the Chebyshev-`Λ` stone (CHEB-Λ) and the rough-prime tail (ROUGH-TAIL) ride
one reusable Abel lemma, `abel_master`: for a nonnegative sequence `a` whose
partial sums obey `∑_{i<m} a i ≤ c·m` and a nonnegative decreasing weight `w`,

  `∑_{i<N} w i · a i ≤ c · ∑_{i<N} w i`.

Instantiated at `a = Λ(·+1)` (so `∑_{i<m} = ψ(m) ≤ (log 4 + 4)·m` by mathlib's
`Chebyshev.psi_le_const_mul_self`) and `w = (·+1)^{-α}`, it turns the `Λ`-weighted
sum into a bare `∑ k^{-α}`, closed by the sum/integral comparison.

## Stones (freeze ladder)

* `abel_master`, `sum_range_vonMangoldt_succ` — the partial-summation engine.
* `lambda_partial_alpha` (CHEB-Λ) — `∑_{k≤K} Λ(k)/k^α ≤ 2(log4+4)·K^{1-α}/(1-α)`.
* `rough_prime_tail` (ROUGH-TAIL) — `∑_{y<p≤x} p^{-1-η} ≤ 2(log 4 + 4)` (absolute).

Constants are HONEST-EXPLICIT (house law #253); nothing absorbed silently.
-/

namespace Salt.MR

open scoped BigOperators
open Finset ArithmeticFunction

/-! ## The Abel partial-summation master lemma -/

/-- **Abel partial-summation master bound.**  Let `a : ℕ → ℝ` have partial sums
controlled by `∑_{i<m} a i ≤ c·m`, and let `w : ℕ → ℝ` be nonnegative and
decreasing (`w (i+1) ≤ w i`).  Then

  `∑_{i<N} w i · a i ≤ c · ∑_{i<N} w i`.

Proof: two applications of `Finset.sum_range_by_parts` (one with `g = a`, one with
`g = 1`) express both sides through the boundary term `w (N-1)` and the increment
sums `∑ (w i − w (i+1))·(partial sum)`; the partial-sum bound `≤ c·m` and the sign
of the (nonpositive) increments combine termwise.  No hypothesis on the sign of
`a` or `c` is needed. -/
theorem abel_master {a w : ℕ → ℝ} {c : ℝ} (N : ℕ)
    (hA : ∀ m, (∑ i ∈ Finset.range m, a i) ≤ c * m)
    (hw_dec : ∀ i, w (i + 1) ≤ w i)
    (hw_nn : ∀ i, 0 ≤ w i) :
    (∑ i ∈ Finset.range N, w i * a i) ≤ c * ∑ i ∈ Finset.range N, w i := by
  have key1 := Finset.sum_range_by_parts w a N
  have key2 := Finset.sum_range_by_parts w (fun _ => (1 : ℝ)) N
  simp only [smul_eq_mul] at key1
  simp only [smul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at key2
  -- key1 : ∑ w i * a i = w(N-1)·A N − ∑_{i<N-1} (w(i+1)−w i)·A(i+1)
  -- key2 : ∑ w i = w(N-1)·↑N − ∑_{i<N-1} (w(i+1)−w i)·↑(i+1)
  set S1 : ℝ := ∑ i ∈ Finset.range (N - 1),
      (w (i + 1) - w i) * ∑ j ∈ Finset.range (i + 1), a j with hS1
  set S1' : ℝ := ∑ i ∈ Finset.range (N - 1), (w (i + 1) - w i) * ((i + 1 : ℕ) : ℝ) with hS1'
  -- The boundary term: w(N-1) ≥ 0, A N ≤ c·N.
  have hb : w (N - 1) * (∑ i ∈ Finset.range N, a i) ≤ c * w (N - 1) * (N : ℝ) := by
    calc w (N - 1) * (∑ i ∈ Finset.range N, a i)
        ≤ w (N - 1) * (c * (N : ℝ)) := mul_le_mul_of_nonneg_left (hA N) (hw_nn _)
      _ = c * w (N - 1) * (N : ℝ) := by ring
  -- The increment term: c·S1' ≤ S1, comparing termwise with a sign flip.
  have hs : c * S1' ≤ S1 := by
    rw [hS1, hS1', Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hdec : w (i + 1) - w i ≤ 0 := by linarith [hw_dec i]
    have hAi : (∑ j ∈ Finset.range (i + 1), a j) ≤ c * ((i + 1 : ℕ) : ℝ) := hA (i + 1)
    nlinarith only [hdec, hAi]
  -- Assemble.
  have expand : c * (∑ i ∈ Finset.range N, w i) = c * w (N - 1) * (N : ℝ) - c * S1' := by
    rw [key2]; ring
  rw [key1, expand]
  linarith [hb, hs]

/-- `∑_{i<m} Λ(i+1) = ψ(m)` — the range-shifted von Mangoldt partial sum is
Chebyshev's `ψ` evaluated at the natural number `m`. -/
theorem sum_range_vonMangoldt_succ (m : ℕ) :
    (∑ i ∈ Finset.range m, (Λ (i + 1) : ℝ)) = Chebyshev.psi m := by
  have hpsi : ∀ j : ℕ, Chebyshev.psi (j : ℝ) = ∑ n ∈ Finset.Ioc 0 j, Λ n := by
    intro j; rw [Chebyshev.psi, Nat.floor_natCast]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, hpsi, hpsi, Finset.sum_Ioc_succ_top (by omega)]

/-- Reindex `∑_{1≤k≤K} f k = ∑_{i<K} f (i+1)` (shift the `Icc 1 K` sum onto `range K`). -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, f k = ∑ i ∈ Finset.range K, f (i + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : (1 : ℕ) ≤ n + 1), ih, Finset.sum_range_succ]

/-! ## Sum/integral comparison for the weight `k^{-β}` -/

/-- **Sum/integral comparison.**  For `0 ≤ β` and `1 ≤ K`, the discrete sum
`∑_{i<K} (i+1)^{-β}` exceeds its first term (`= 1`) by at most `∫₁ᴷ t^{-β}`:

  `∑_{i<K} (i+1)^{-β} ≤ 1 + ∫₁ᴷ t^{-β}`.

Antitone comparison (`AntitoneOn.sum_le_integral`) applied to the reindexed tail. -/
theorem sum_range_rpow_neg_le_integral {β : ℝ} (hβ : 0 ≤ β) {K : ℕ} (hK : 1 ≤ K) :
    (∑ i ∈ Finset.range K, ((i + 1 : ℕ) : ℝ) ^ (-β))
      ≤ 1 + ∫ t in (1 : ℝ)..(K : ℝ), t ^ (-β) := by
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h0 : ((0 + 1 : ℕ) : ℝ) ^ (-β) = 1 := by norm_num
  rw [h0]
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-β)) (Set.Icc (1 : ℝ) (1 + (M : ℝ))) := by
    intro s hs t _ hst
    simp only
    rw [Real.rpow_neg (by linarith [hs.1]), Real.rpow_neg (by linarith [hs.1])]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [hs.1]) β)
      (Real.rpow_le_rpow (by linarith [hs.1]) hst hβ)
  have hcmp := hanti.sum_le_integral
  have hcast : (1 : ℝ) + (M : ℝ) = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hcmp
  have hL : (∑ i ∈ Finset.range M, ((i + 1 + 1 : ℕ) : ℝ) ^ (-β))
      = ∑ i ∈ Finset.range M, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-β) := by
    apply Finset.sum_congr rfl; intro i _; congr 1; push_cast; ring
  rw [hL]
  linarith [hcmp]

/-! ## CHEB-Λ — the Chebyshev-`Λ` partial sum at a fractional exponent -/

/-- **CHEB-Λ (`lambda_partial_alpha`).**  For `0 ≤ α < 1` and any `K`,

  `∑_{k≤K} Λ(k)/k^α ≤ (log 4 + 4)·(1 + K^{1-α}/(1-α))`.

The `Λ`-weighted sum is turned into a bare `∑ (i+1)^{-α}` by `abel_master`
(partial sums `= ψ ≤ (log 4 + 4)·m`, `Chebyshev.psi_le_const_mul_self`); the bare
sum is closed by `sum_range_rpow_neg_le_integral` and `∫₁ᴷ t^{-α} = (K^{1-α}-1)/
(1-α)` (`integral_rpow`).  Constant `log 4 + 4 = c_ψ` is honest-explicit. -/
theorem lambda_partial_alpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (K : ℕ) :
    (∑ i ∈ Finset.range K, (Λ (i + 1) : ℝ) / ((i + 1 : ℕ) : ℝ) ^ α)
      ≤ (Real.log 4 + 4) * (1 + (K : ℝ) ^ (1 - α) / (1 - α)) := by
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcpos : (0 : ℝ) ≤ Real.log 4 + 4 := by linarith
  -- rewrite `Λ(i+1)/(i+1)^α` as `(i+1)^{-α}·Λ(i+1)`
  have hconv : (∑ i ∈ Finset.range K, (Λ (i + 1) : ℝ) / ((i + 1 : ℕ) : ℝ) ^ α)
      = ∑ i ∈ Finset.range K, ((i + 1 : ℕ) : ℝ) ^ (-α) * (Λ (i + 1) : ℝ) := by
    apply Finset.sum_congr rfl; intro i _
    rw [Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]
  rw [hconv]
  rcases Nat.eq_zero_or_pos K with hK0 | hK1
  · subst hK0
    rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Real.zero_rpow (show (1 : ℝ) - α ≠ 0 by linarith)]
    positivity
  -- Abel: `∑ (i+1)^{-α}·Λ(i+1) ≤ c·∑ (i+1)^{-α}`
  have habel := abel_master (a := fun i => (Λ (i + 1) : ℝ))
    (w := fun i => ((i + 1 : ℕ) : ℝ) ^ (-α)) (c := Real.log 4 + 4) K
    (fun m => by
      rw [sum_range_vonMangoldt_succ]; exact Chebyshev.psi_le_const_mul_self (by positivity))
    (fun i => by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ (i + 1)) hα0))
    (fun i => by positivity)
  refine habel.trans ?_
  apply mul_le_mul_of_nonneg_left _ hcpos
  refine (sum_range_rpow_neg_le_integral hα0 hK1).trans ?_
  have hint : (∫ t in (1 : ℝ)..(K : ℝ), t ^ (-α)) = ((K : ℝ) ^ (1 - α) - 1) / (1 - α) := by
    rw [integral_rpow (Or.inl (show (-1 : ℝ) < -α by linarith)),
      show (-α + 1 : ℝ) = 1 - α from by ring, Real.one_rpow]
  rw [hint]
  have h1α : 0 < 1 - α := by linarith
  gcongr
  linarith

/-! ## The shifted-exponent tail (analytic core of ROUGH-TAIL) -/

/-- **Shifted von Mangoldt tail (integer core).**  For `η > 0` and any `K`,

  `∑_{k≤K} Λ(k)·k^{-(1+η)} ≤ (log 4 + 4)·(1 + 1/η)`.

Same `abel_master` engine as CHEB-Λ but at the summable exponent `1+η > 1`; the
bare sum `∑ (i+1)^{-(1+η)} ≤ 1 + ∫₁ᴷ t^{-(1+η)} ≤ 1 + 1/η` since
`∫₁ᴷ t^{-(1+η)} = (K^{-η}-1)/(-η) ≤ 1/η`.  This is the analytic heart of
ROUGH-TAIL, before the prime restriction and the `log p ≥ log y` step. -/
theorem lambda_tail_shift {η : ℝ} (hη : 0 < η) (K : ℕ) :
    (∑ i ∈ Finset.range K, ((i + 1 : ℕ) : ℝ) ^ (-(1 + η)) * (Λ (i + 1) : ℝ))
      ≤ (Real.log 4 + 4) * (1 + 1 / η) := by
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcpos : (0 : ℝ) ≤ Real.log 4 + 4 := by linarith
  rcases Nat.eq_zero_or_pos K with hK0 | hK1
  · subst hK0
    rw [Finset.range_zero, Finset.sum_empty]
    have : (0 : ℝ) ≤ 1 / η := le_of_lt (by positivity)
    nlinarith only [hlog4, this]
  have habel := abel_master (a := fun i => (Λ (i + 1) : ℝ))
    (w := fun i => ((i + 1 : ℕ) : ℝ) ^ (-(1 + η))) (c := Real.log 4 + 4) K
    (fun m => by
      rw [sum_range_vonMangoldt_succ]; exact Chebyshev.psi_le_const_mul_self (by positivity))
    (fun i => by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (1 + η))
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ (i + 1)) (by linarith)))
    (fun i => by positivity)
  refine habel.trans ?_
  apply mul_le_mul_of_nonneg_left _ hcpos
  refine (sum_range_rpow_neg_le_integral (show (0 : ℝ) ≤ 1 + η by linarith) hK1).trans ?_
  have hint : (∫ t in (1 : ℝ)..(K : ℝ), t ^ (-(1 + η))) = ((K : ℝ) ^ (-η) - 1) / (-η) := by
    have hK1' : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    rw [integral_rpow (Or.inr ⟨by intro h; linarith, by
        rw [Set.uIcc_of_le hK1']; intro h; rw [Set.mem_Icc] at h; linarith [h.1]⟩),
      show (-(1 + η) + 1 : ℝ) = -η from by ring, Real.one_rpow]
  rw [hint]
  have hKη0 : (0 : ℝ) ≤ (K : ℝ) ^ (-η) := Real.rpow_nonneg (by positivity) _
  have hrw : ((K : ℝ) ^ (-η) - 1) / (-η) = (1 - (K : ℝ) ^ (-η)) / η := by
    rw [div_neg, ← neg_div, neg_sub]
  rw [hrw]
  gcongr
  linarith

/-! ## ROUGH-TAIL — the rough-prime tail is absolutely bounded -/

/-- **ROUGH-TAIL (`rough_prime_tail`).**  With the GHS smooth/rough cut `y ≥ 8` and
`η = 1/log y`, the rough-prime tail is bounded by an ABSOLUTE constant:

  `∑_{y<p≤x} p^{-1-η} ≤ 2·(log 4 + 4)`.

Route (freeze): on the range `p > y` we have `log p ≥ log y`, so
`p^{-1-η} ≤ (1/log y)·Λ(p)·p^{-1-η}`; extend the prime sum to all `n ≤ x`
(`Λ ≥ 0`) and apply `lambda_tail_shift`, giving `(1/log y)·(log4+4)·(1+1/η) =
(log4+4)·(1/log y + 1) ≤ 2·(log4+4)` since `log y ≥ log 8 > 1`.  The `y ≥ 8`
floor (freeze ⟦R⟧) is exactly what makes `1/log y ≤ 1`. -/
theorem rough_prime_tail {y x η : ℝ} (hy : 8 ≤ y) (hη : η = 1 / Real.log y) :
    (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (-1 - η))
      ≤ 2 * (Real.log 4 + 4) := by
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hcpos : (0 : ℝ) ≤ Real.log 4 + 4 := by linarith
  have hexp8 : Real.exp 1 < 8 := by have := Real.exp_one_lt_d9; linarith
  have hlogy1 : 1 < Real.log y := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log y := Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hLpos : 0 < Real.log y := by linarith
  have hηpos : 0 < η := by rw [hη]; positivity
  -- per-prime bound: `p^{-1-η} ≤ (1/log y)·(p^{-(1+η)}·Λ p)`
  have hper : ∀ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,
      (p : ℝ) ^ (-1 - η) ≤ (1 / Real.log y) * ((p : ℝ) ^ (-(1 + η)) * (Λ p : ℝ)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hyp, _⟩, hpp⟩ := hp
    have h1 : ⌊y⌋₊ + 1 ≤ p := hyp
    have hpy : y < (p : ℝ) := by
      have : (⌊y⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
      linarith [Nat.lt_floor_add_one y]
    have hlogp : Real.log y ≤ Real.log p := Real.log_le_log (by linarith) (le_of_lt hpy)
    have hppos : (0 : ℝ) < (p : ℝ) ^ (-(1 + η)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hpp.pos) _
    have hratio : (1 : ℝ) ≤ Real.log p / Real.log y := by
      rw [le_div_iff₀ hLpos, one_mul]; exact hlogp
    rw [show (-1 - η : ℝ) = -(1 + η) from by ring, vonMangoldt_apply_prime hpp]
    calc (p : ℝ) ^ (-(1 + η)) = (p : ℝ) ^ (-(1 + η)) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) ^ (-(1 + η)) * (Real.log p / Real.log y) :=
          mul_le_mul_of_nonneg_left hratio (le_of_lt hppos)
      _ = (1 / Real.log y) * ((p : ℝ) ^ (-(1 + η)) * Real.log p) := by ring
  refine (Finset.sum_le_sum hper).trans ?_
  rw [← Finset.mul_sum]
  -- extend the prime sum to `Icc 1 ⌊x⌋₊` and apply `lambda_tail_shift`
  have hsub : (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.one_lt.le, hp.1.2⟩
  have hcompare : (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,
        ((p : ℝ) ^ (-(1 + η)) * (Λ p : ℝ)))
      ≤ ∑ i ∈ Finset.range ⌊x⌋₊, (((i + 1 : ℕ) : ℝ) ^ (-(1 + η)) * (Λ (i + 1) : ℝ)) := by
    rw [← sum_Icc_one_eq_sum_range (fun n => ((n : ℝ) ^ (-(1 + η)) * (Λ n : ℝ)))]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) vonMangoldt_nonneg)
  have hbound := le_trans hcompare (lambda_tail_shift hηpos ⌊x⌋₊)
  calc (1 / Real.log y) * (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,
          ((p : ℝ) ^ (-(1 + η)) * (Λ p : ℝ)))
      ≤ (1 / Real.log y) * ((Real.log 4 + 4) * (1 + 1 / η)) :=
        mul_le_mul_of_nonneg_left hbound (div_nonneg zero_le_one hLpos.le)
    _ ≤ 2 * (Real.log 4 + 4) := by
        have h1η : 1 / η = Real.log y := by rw [hη, one_div_one_div]
        rw [h1η]
        have hinvL : 1 / Real.log y ≤ 1 := by rw [div_le_one hLpos]; linarith
        have hLne : Real.log y ≠ 0 := hLpos.ne'
        have heq : (1 / Real.log y) * ((Real.log 4 + 4) * (1 + Real.log y))
            = (Real.log 4 + 4) * (1 / Real.log y + 1) := by field_simp
        rw [heq]
        nlinarith only [hlog4, hinvL]

/-! ## HT-1 — the Hall–Tenenbaum core (`hall_tenenbaum_core`)

Route committed (freeze HT-1 ⟦R⟧): `S(x)·log x = ∑ F(n)·log(x/n) + ∑ F(n)·log n`;
the first term `≤ x·∑ F(n)/n` (pointwise `log t ≤ t − 1 ≤ t`); the second is
reindexed over exact prime-power divisors `p^k ∥ n` (`n = p^k·m`, `p ∤ m`,
`F n = F(p^k)·F m` by coprime multiplicativity).  The `k = 1` mass gives
`A·x·∑ F(m)/m` with `A = log 4` (θ-Chebyshev, `theta_le_log4_mul_x`), the `k ≥ 2`
mass gives `B·x` with `B` the absolutely-convergent prime-power constant, reattached
to `∑ F(m)/m` via `F 1 = 1 ⟹ ∑_{m≤x} F(m)/m ≥ 1`.  We never drop the `p^{-k}`
weight (that path hits `ψ(y) − θ(y) ~ √y`). -/

/-- **HT-1 first term.**  For `0 ≤ F` and `x > 0`, the "`log(x/n)`" half of the
Hall–Tenenbaum decomposition is bounded by `x·∑ F(n)/n`, pointwise via
`log t ≤ t − 1 ≤ t` (`Real.log_le_sub_one_of_pos`). -/
theorem ht_first_term {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, F n * Real.log (x / n)) ≤ x * ∑ n ∈ Finset.Icc 1 N, F n / n := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [Finset.mem_Icc] at hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hxn : (0 : ℝ) < x / n := div_pos hx hnpos
  have hlog : Real.log (x / n) ≤ x / n - 1 := Real.log_le_sub_one_of_pos hxn
  have hle : Real.log (x / n) ≤ x / n := by linarith
  calc F n * Real.log (x / n) ≤ F n * (x / n) := mul_le_mul_of_nonneg_left hle (hF0 n)
    _ = x * (F n / n) := by ring

/-- **HT-1 reattach.**  With `F 1 = 1` and `0 ≤ F`, the tail weight
`∑_{1 ≤ n ≤ N} F(n)/n ≥ 1` (the `n = 1` term alone is `1`).  This lets the `k ≥ 2`
mass `B·x` be reattached to `B·x·∑ F(m)/m`. -/
theorem ht_reattach {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n) (hFone : F 1 = 1) {N : ℕ}
    (hN : 1 ≤ N) : 1 ≤ ∑ n ∈ Finset.Icc 1 N, F n / n := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩
  have hnn : ∀ i ∈ Finset.Icc 1 N, 0 ≤ F i / (i : ℝ) := fun i _ =>
    div_nonneg (hF0 i) (by positivity)
  have := Finset.single_le_sum (f := fun n => F n / (n : ℝ)) hnn h1
  simpa [hFone] using this

/-- **HT-1 log-expansion + prime swap (Steps A,B).**  Expand `log n = ∑_{p∣n}
v_p(n)·log p` (`Real.log_nat_eq_sum_factorization`) and swap the order of summation
to the prime-outer form:

  `∑_{n≤N} F(n)·log n = ∑_{p≤N, p prime} log p · ∑_{n≤N, p∣n} F(n)·v_p(n)`.

The inner `n`-sum is exactly the object the per-prime valuation partition consumes. -/
theorem ht_second_term_swap {F : ℕ → ℝ} (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, F n * Real.log n)
      = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
          Real.log p * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
            F n * (n.factorization p : ℝ) := by
  set P := (Finset.Icc 1 N).filter Nat.Prime with hP
  -- Step 1+2: per `n`, `F n · log n = ∑_{p ∈ P} [p ∈ primeFactors n] · (F n · v_p(n) · log p)`.
  have hstep : ∀ n ∈ Finset.Icc 1 N,
      F n * Real.log n
        = ∑ p ∈ P, (if p ∈ n.primeFactors then
            F n * (n.factorization p : ℝ) * Real.log p else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hsub : n.primeFactors ⊆ P := by
      intro p hp
      rw [hP, Finset.mem_filter, Finset.mem_Icc]
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hple : p ≤ n := Nat.le_of_dvd (by omega) hpn
      exact ⟨⟨hpp.one_lt.le, le_trans hple hn.2⟩, hpp⟩
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hP, Finset.mem_filter] at hp
  rw [← Finset.sum_filter]
  have hfe : (Finset.Icc 1 N).filter (fun n => p ∈ n.primeFactors)
      = (Finset.Icc 1 N).filter (fun n => p ∣ n) := by
    apply Finset.filter_congr
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    rw [Nat.mem_primeFactors]
    exact ⟨fun h => h.2.1, fun h => ⟨hp.2, h, hn0⟩⟩
  rw [hfe, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _; ring

/-- **HT-1 valuation partition (Step C).**  For a prime `p`, the inner sum
`∑_{n≤N, p∣n} F(n)·v_p(n)` reindexes over exact prime-power divisors: writing
`n = p^k·m` with `k = v_p(n) ≥ 1` and `m = ordCompl[p] n` (`p ∤ m`), coprime
multiplicativity gives `F n = F(p^k)·F m`, so

  `∑_{n≤N, p∣n} F(n)·v_p(n) = ∑_{(k,m): p∤m, p^k·m ≤ N} k·F(p^k)·F(m)`.

The bijection is `n ↦ (v_p(n), ordCompl[p] n)` with inverse `(k,m) ↦ p^k·m`. -/
theorem ht_valuation_partition {F : ℕ → ℝ}
    (hmul : ∀ a b, Nat.Coprime a b → F (a * b) = F a * F b)
    {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), F n * (n.factorization p : ℝ))
      = ∑ q ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
            (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N),
          (q.1 : ℝ) * F (p ^ q.1) * F q.2 := by
  apply Finset.sum_nbij' (i := fun n => (n.factorization p, ordCompl[p] n))
    (j := fun q => p ^ q.1 * q.2)
  · -- hi : forward maps into the codomain
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hpn⟩ := hn
    have hn0 : n ≠ 0 := by omega
    have hk1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn0 hpn
    have hkN : n.factorization p ≤ N :=
      le_trans (le_of_lt (Nat.factorization_lt p hn0)) hnN
    have hoc_pos : 0 < ordCompl[p] n := Nat.ordCompl_pos p hn0
    have hoc_le : ordCompl[p] n ≤ n := Nat.le_of_dvd (by omega) (Nat.ordCompl_dvd n p)
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨hk1, hkN⟩, hoc_pos, le_trans hoc_le hnN⟩,
      Nat.not_dvd_ordCompl hp hn0, ?_⟩
    rw [Nat.ordProj_mul_ordCompl_eq_self n p]; exact hnN
  · -- hj : inverse maps into the domain
    intro q hq
    obtain ⟨k, m⟩ := q
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hk1, _⟩, hm1, _⟩, _, hpkm⟩ := hq
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith only [hpk1, hm1, (Nat.cast_nonneg _ : 0 ≤ ↑m)], hpkm⟩, ?_⟩
    exact Dvd.dvd.mul_right (dvd_pow_self p (by omega : k ≠ 0)) m
  · -- left_inv : j (i n) = n
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  · -- right_inv : i (j q) = q
    intro q hq
    obtain ⟨k, m⟩ := q
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hk1, _⟩, hm1, _⟩, hpm, _⟩ := hq
    have hm0 : m ≠ 0 := by omega
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.pos.ne'
    have hfp : (p ^ k * m).factorization p = k := by
      rw [Nat.factorization_mul hpk0 hm0, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
    have hoc : ordCompl[p] (p ^ k * m) = m := by
      show (p ^ k * m) / p ^ ((p ^ k * m).factorization p) = m
      rw [hfp, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hpk0)]
    change ((p ^ k * m).factorization p, ordCompl[p] (p ^ k * m)) = (k, m)
    rw [Prod.mk.injEq]; exact ⟨hfp, hoc⟩
  · -- summand match : f n = g (i n)
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, _⟩, _⟩ := hn
    have hn0 : n ≠ 0 := by omega
    have hcop : Nat.Coprime (p ^ (n.factorization p)) (ordCompl[p] n) :=
      (Nat.coprime_ordCompl hp hn0).pow_left _
    have hFn : F n = F (p ^ (n.factorization p)) * F (ordCompl[p] n) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
      exact hmul _ _ hcop
    simp only
    rw [hFn]; ring

/-- **θ-Chebyshev bound (Finset form).**  `∑_{p≤M, p prime} log p ≤ log 4 · M`, the
`k = 1` (prime, not prime-power) Chebyshev input for the Hall–Tenenbaum `A`-term.
A wrapper on mathlib's `Chebyshev.theta_le_log4_mul_x` via `primesLE = filter Icc`. -/
theorem ht_theta_bound (M : ℕ) :
    (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log p) ≤ Real.log 4 * M := by
  rw [← Nat.primesLE_eq_filter_Icc_one M, ← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)

/-! ## The prime-power tail constant `B` (HT-1 `k ≥ 2` mass) -/

/-- **Geometric tail.**  For `0 ≤ r ≤ 1/2` and any `N`,
`∑_{2 ≤ k ≤ N} k·r^k ≤ 6·r²`.  Reindex `k ↦ i+2`, bound the finite sum by the tail
`∑'_{i} f(i+2) = ∑' k·r^k − r = r/(1−r)² − r` (`tsum_coe_mul_geometric_of_norm_lt_one`),
then `r²(2−r)/(1−r)² ≤ 6r²` for `r ≤ 1/2`. -/
theorem ht_geom_tail {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    (∑ k ∈ Finset.Icc 2 N, (k : ℝ) * r ^ k) ≤ 6 * r ^ 2 := by
  have hr1 : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; linarith
  set f : ℕ → ℝ := fun k => (k : ℝ) * r ^ k with hf
  have hfnn : ∀ k, 0 ≤ f k := fun k => by rw [hf]; positivity
  have hsum : Summable f := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 hr1
    simpa [hf, pow_one] using h
  set g : ℕ → ℝ := fun k => if 2 ≤ k then f k else 0 with hg
  have hgnn : ∀ k, 0 ≤ g k := by
    intro k; rw [hg]; dsimp only; split; exacts [hfnn k, le_refl 0]
  have hgle : ∀ k, g k ≤ f k := by
    intro k; rw [hg]; dsimp only; split; exacts [le_refl _, hfnn k]
  have hgsum : Summable g := Summable.of_nonneg_of_le hgnn hgle hsum
  have heq : (∑ k ∈ Finset.Icc 2 N, f k) = ∑ k ∈ Finset.Icc 2 N, g k := by
    apply Finset.sum_congr rfl; intro k hk; rw [Finset.mem_Icc] at hk
    rw [hg]; dsimp only; rw [if_pos hk.1]
  rw [heq]
  refine (Summable.sum_le_tsum (Finset.Icc 2 N) (fun k _ => hgnn k) hgsum).trans ?_
  -- `∑' g = ∑'_i f(i+2) = (∑' f) − r`
  have htf : (∑' k : ℕ, f k) = r / (1 - r) ^ 2 := by
    simpa [hf, pow_one] using tsum_coe_mul_geometric_of_norm_lt_one hr1
  have hg2 : ∀ i, g (i + 2) = f (i + 2) := fun i => by rw [hg]; dsimp only; rw [if_pos (by omega)]
  have hsumg2 : (∑ k ∈ Finset.range 2, g k) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hg]; simp
  have hsumf2 : (∑ k ∈ Finset.range 2, f k) = r := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [hf]
  have hgtail := hgsum.sum_add_tsum_nat_add 2
  have hftail := hsum.sum_add_tsum_nat_add 2
  have htailval : (∑' k : ℕ, g k) = r / (1 - r) ^ 2 - r := by
    have e1 : (∑' i : ℕ, g (i + 2)) = ∑' i : ℕ, f (i + 2) := tsum_congr hg2
    have e2 : (∑' i : ℕ, f (i + 2)) = (∑' k : ℕ, f k) - r := by
      have h := hftail; rw [hsumf2] at h; linarith
    rw [← hgtail, hsumg2, zero_add, e1, e2, htf]
  rw [htailval]
  have h1r : (0 : ℝ) < 1 - r := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg r)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * r) (by linarith : (0 : ℝ) ≤ 4 - 3 * r))]

/-- Convergent `3/2`-power partial sum: `∑_{i<N} (i+1)^{-3/2} ≤ 3`.  Same
sum/integral engine as CHEB-Λ (`sum_range_rpow_neg_le_integral`), with
`∫₁ᴺ t^{-3/2} = 2(1 − N^{-1/2}) ≤ 2`. -/
theorem ht_rpow32_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) ≤ 3 := by
  rcases Nat.eq_zero_or_pos N with h0 | h1
  · subst h0; simp
  refine (sum_range_rpow_neg_le_integral (by norm_num) h1).trans ?_
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hint : (∫ t in (1 : ℝ)..(N : ℝ), t ^ (-(3 / 2) : ℝ))
      = ((N : ℝ) ^ (-(1 / 2) : ℝ) - 1) / (-(1 / 2)) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, by
        rw [Set.uIcc_of_le hN1]; intro h; rw [Set.mem_Icc] at h; linarith [h.1]⟩),
      show (-(3 / 2) + 1 : ℝ) = -(1 / 2) from by ring, Real.one_rpow]
  rw [hint]
  have hNn : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [div_neg, ← neg_div, neg_sub]
  have : (1 - (N : ℝ) ^ (-(1 / 2) : ℝ)) / (1 / 2) ≤ 2 := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [hNn]
  linarith

/-- **Prime `log p / p²` bound.**  `∑_{p≤N, p prime} log p / p² ≤ 6`, uniform in
`N`.  Per prime `log p ≤ 2√p` (from `log √p ≤ √p − 1`) gives `log p / p² ≤
2·p^{-3/2}`; extend the prime sum to all `n ≤ N` and apply `ht_rpow32_sum`. -/
theorem ht_log_p_sq_bound (N : ℕ) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ) ^ 2) ≤ 6 := by
  have hper : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      Real.log p / (p : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlog : Real.log p ≤ 2 * Real.sqrt p := by
      have h1 : Real.log (Real.sqrt p) ≤ Real.sqrt p - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hppos)
      have h2 : Real.log p = 2 * Real.log (Real.sqrt p) := by
        rw [Real.log_sqrt hppos.le]; ring
      linarith only [h2, h1]
    have hconv : 2 * (p : ℝ) ^ (-(3 / 2) : ℝ) = 2 * Real.sqrt p / (p : ℝ) ^ 2 := by
      rw [Real.sqrt_eq_rpow, show (-(3 / 2) : ℝ) = (1 / 2) + (-2) from by ring,
        Real.rpow_add hppos, Real.rpow_neg hppos.le,
        show (p : ℝ) ^ (2 : ℝ) = (p : ℝ) ^ 2 from by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]]
      ring
    rw [hconv]
    gcongr
  refine (Finset.sum_le_sum hper).trans ?_
  have hstep : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 2 * (p : ℝ) ^ (-(3 / 2) : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 N, 2 * (n : ℝ) ^ (-(3 / 2) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => by positivity)
  refine hstep.trans ?_
  rw [← Finset.mul_sum, sum_Icc_one_eq_sum_range (fun n => (n : ℝ) ^ (-(3 / 2) : ℝ))]
  have := ht_rpow32_sum N
  linarith

/-! ## HT-1 assembly -/

/-- **A-term per-`m` bound.**  `∑_{p prime, p·m ≤ N} log p ≤ log 4 · (N/m)`.  The
prime set `{p : p·m ≤ N}` equals `primesLE ⌊N/m⌋`, so this is `θ(N/m) ≤ log4·(N/m)`
(`ht_theta_bound`), with `⌊N/m⌋ ≤ N/m` closing the cast. -/
theorem ht_A_inner (m N : ℕ) (hm : 1 ≤ m) :
    (∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p * m ≤ N), Real.log p)
      ≤ Real.log 4 * ((N : ℝ) / (m : ℝ)) := by
  have hset : (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p * m ≤ N)
      = (Finset.Icc 1 (N / m)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp1, _⟩, hpp, hpm⟩
      exact ⟨⟨hp1, (Nat.le_div_iff_mul_le hm).mpr hpm⟩, hpp⟩
    · rintro ⟨⟨hp1, hpdiv⟩, hpp⟩
      exact ⟨⟨hp1, le_trans hpdiv (Nat.div_le_self N m)⟩, hpp,
        (Nat.le_div_iff_mul_le hm).mp hpdiv⟩
  rw [hset]
  refine (ht_theta_bound (N / m)).trans ?_
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le hlog4

/-- **U_A bound (the `k = 1` mass).**  After dropping `F(p^k) ≤ 1`, the `k = 1`
part of the second term is `∑_p log p · ∑_{p∤m, p·m≤N} F m`; grouping by `m` and
applying `ht_A_inner` (θ-Chebyshev) bounds it by `log 4 · N · ∑ F m/m`. -/
theorem ht_UA_bound {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n) {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p *
       ∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
           (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => q.1 = 1),
         (q.1 : ℝ) * F q.2)
      ≤ Real.log 4 * (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, F n / n) := by
  -- Step 1: rewrite the inner pair-sum as `∑_{m ∈ M_p} F m`.
  have hinner : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      Real.log p * (∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
           (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => q.1 = 1),
         (q.1 : ℝ) * F q.2)
      ≤ Real.log p * ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p * m ≤ N), F m := by
    intro p hp
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hset : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
          (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => q.1 = 1)
        = ({1} : Finset ℕ) ×ˢ ((Finset.Icc 1 N).filter (fun m => ¬ p ∣ m ∧ p * m ≤ N)) := by
      ext ⟨k, m⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, hm⟩, hpm2, hpk⟩, hk1⟩
        subst hk1
        exact ⟨rfl, hm, hpm2, by simpa [pow_one] using hpk⟩
      · rintro ⟨rfl, hm, hpm2, hpm⟩
        exact ⟨⟨⟨⟨le_refl 1, hN⟩, hm⟩, hpm2, by simpa [pow_one] using hpm⟩, rfl⟩
    rw [hset, Finset.sum_product, Finset.sum_singleton]
    apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
    calc (∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m ∧ p * m ≤ N), ((1 : ℕ) : ℝ) * F m)
        = ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ p ∣ m ∧ p * m ≤ N), F m := by
          simp
      _ ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p * m ≤ N), F m :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm => by simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2⟩)
            (fun m _ _ => hF0 m)
  refine (Finset.sum_le_sum hinner).trans ?_
  -- Step 2: group by `m` (swap over the fixed sets `P`, `Icc 1 N`).
  have hstepa : ∀ p : ℕ, Real.log (p : ℝ) *
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p * m ≤ N), F m
      = ∑ m ∈ Finset.Icc 1 N, if p * m ≤ N then Real.log (p : ℝ) * F m else 0 := by
    intro p
    rw [Finset.mul_sum]
    exact Finset.sum_filter (fun m => p * m ≤ N) (fun m => Real.log (p : ℝ) * F m)
  have hswap : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        Real.log p * ∑ m ∈ (Finset.Icc 1 N).filter (fun m => p * m ≤ N), F m)
      = ∑ m ∈ Finset.Icc 1 N, F m *
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p * m ≤ N), Real.log p := by
    rw [Finset.sum_congr rfl (fun p _ => hstepa p), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum, ← Finset.filter_filter, ← Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p _; rw [mul_comm]
  rw [hswap]
  have hfin : ∀ m ∈ Finset.Icc 1 N,
      F m * ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p * m ≤ N), Real.log p
        ≤ Real.log 4 * (N : ℝ) * (F m / m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm1 : 1 ≤ m := hm.1
    have hmne : (m : ℝ) ≠ 0 := by positivity
    calc F m * ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p * m ≤ N), Real.log p
        ≤ F m * (Real.log 4 * ((N : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (ht_A_inner m N hm1) (hF0 m)
      _ = Real.log 4 * (N : ℝ) * (F m / m) := by ring
  refine (Finset.sum_le_sum hfin).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]

/-- **U_B bound (the `k ≥ 2` mass).**  The `k ≥ 2` part decouples: `k·F m ≤
k·(N/p^k)·(F m/m)` (from `p^k·m ≤ N`), extend to the full product and factor into
`(∑_{k≥2} k·(1/p)^k)·(∑ F m/m)`; `ht_geom_tail` gives `≤ 6/p²` per prime and
`ht_log_p_sq_bound` sums `∑ log p/p² ≤ 6`, for the absolute constant `B = 36`. -/
theorem ht_UB_bound {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n) {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p *
       ∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
           (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => ¬ q.1 = 1),
         (q.1 : ℝ) * F q.2)
      ≤ 36 * (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, F n / n) := by
  set W : ℝ := ∑ n ∈ Finset.Icc 1 N, F n / n with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun n _ => div_nonneg (hF0 n) (by positivity))
  have hper : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      Real.log p * ∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
          (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => ¬ q.1 = 1),
        (q.1 : ℝ) * F q.2
      ≤ (6 * ((N : ℝ) * W)) * (Real.log p / (p : ℝ) ^ 2) := by
    intro p hp
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : 2 ≤ p := hpp.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hr0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hr : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp2)
    have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    -- Inner bound: decouple and factor.
    have hinner : (∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
            (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => ¬ q.1 = 1),
          (q.1 : ℝ) * F q.2)
        ≤ ((N : ℝ) * ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (1 / (p : ℝ)) ^ k) * W := by
      have hstep1 : (∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
              (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => ¬ q.1 = 1),
            (q.1 : ℝ) * F q.2)
          ≤ ∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
              (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => ¬ q.1 = 1),
            ((q.1 : ℝ) * ((N : ℝ) * (1 / (p : ℝ)) ^ q.1)) * (F q.2 / q.2) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_Icc] at hq
        obtain ⟨⟨⟨_, hm1, _⟩, _, hpkm⟩, _⟩ := hq
        have hmpos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (by omega : 0 < q.2)
        have hpkpos : (0 : ℝ) < (p : ℝ) ^ q.1 := by positivity
        have hmle : (q.2 : ℝ) ≤ (N : ℝ) * (1 / (p : ℝ)) ^ q.1 := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpkpos]
          calc (q.2 : ℝ) * (p : ℝ) ^ q.1 = ((q.2 * p ^ q.1 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (N : ℝ) := by exact_mod_cast (by rw [mul_comm]; exact hpkm : q.2 * p ^ q.1 ≤ N)
        have hFdiv : 0 ≤ F q.2 / q.2 := div_nonneg (hF0 q.2) hmpos.le
        have hknn : (0 : ℝ) ≤ (q.1 : ℝ) := by positivity
        have hFm : F q.2 = (q.2 : ℝ) * (F q.2 / q.2) := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hmle (mul_nonneg hknn hFdiv), hFm, hknn, hFdiv]
      refine hstep1.trans ?_
      have hsub : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
            (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => ¬ q.1 = 1)
          ⊆ (Finset.Icc 2 N) ×ˢ (Finset.Icc 1 N) := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_Icc] at hq
        obtain ⟨⟨⟨⟨hk1, hkN⟩, hm1, hmN⟩, _⟩, hk1'⟩ := hq
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨by omega, hkN⟩, hm1, hmN⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => mul_nonneg (by positivity)
          (div_nonneg (hF0 q.2) (by positivity)))).trans (le_of_eq ?_)
      rw [Finset.sum_product]
      have hcollapse : ∀ k : ℕ, (∑ m ∈ Finset.Icc 1 N,
            (k : ℝ) * ((N : ℝ) * (1 / (p : ℝ)) ^ k) * (F m / m))
          = (k : ℝ) * ((N : ℝ) * (1 / (p : ℝ)) ^ k) * W := by
        intro k; rw [← Finset.mul_sum, ← hW]
      rw [Finset.sum_congr rfl (fun k _ => hcollapse k), ← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    -- geom tail + reattach constant
    refine (mul_le_mul_of_nonneg_left hinner hlogp).trans ?_
    have hgeom : (∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (1 / (p : ℝ)) ^ k) ≤ 6 * (1 / (p : ℝ)) ^ 2 :=
      ht_geom_tail hr0 hr N
    have hgeom' : (N : ℝ) * ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (1 / (p : ℝ)) ^ k
        ≤ (N : ℝ) * (6 / (p : ℝ) ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
      refine hgeom.trans (le_of_eq ?_)
      rw [div_pow, one_pow]; ring
    have hNW0 : 0 ≤ (N : ℝ) * W := mul_nonneg (Nat.cast_nonneg N) hW0
    calc Real.log p * (((N : ℝ) * ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (1 / (p : ℝ)) ^ k) * W)
        ≤ Real.log p * (((N : ℝ) * (6 / (p : ℝ) ^ 2)) * W) := by
          apply mul_le_mul_of_nonneg_left _ hlogp
          exact mul_le_mul_of_nonneg_right hgeom' hW0
      _ = (6 * ((N : ℝ) * W)) * (Real.log p / (p : ℝ) ^ 2) := by ring
  refine (Finset.sum_le_sum hper).trans ?_
  rw [← Finset.mul_sum]
  have hlogsum := ht_log_p_sq_bound N
  have hNW0 : 0 ≤ 6 * ((N : ℝ) * W) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg N) hW0)
  calc (6 * ((N : ℝ) * W)) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ) ^ 2
      ≤ (6 * ((N : ℝ) * W)) * 6 := mul_le_mul_of_nonneg_left hlogsum hNW0
    _ = 36 * (N : ℝ) * W := by ring

/-- **HT-1 — the Hall–Tenenbaum core.**  For non-negative multiplicative `F ≤ 1`
with `F 1 = 1` and `x ≥ 2`,

  `(∑_{n≤x} F n)·log x ≤ (1 + log 4 + 36)·x·∑_{n≤x} F n / n`.

The constant is `1 + A + B` with `A = log 4` (θ-Chebyshev) and `B = 36` (the
absolute prime-power-tail constant), matching the freeze shape.  Proof: split
`S(x)·log x = ∑ F(n)·log(x/n) + ∑ F(n)·log n`; the first term is `≤ x·∑F/n`
(`ht_first_term`); the second is reindexed over exact prime-power divisors
(`ht_second_term_swap` ∘ `ht_valuation_partition`), then split into the `k = 1`
mass (`ht_UA_bound`, `≤ log4·N·∑F/n`) and the `k ≥ 2` mass (`ht_UB_bound`,
`≤ 36·N·∑F/n`), with `N = ⌊x⌋ ≤ x`. -/
theorem hall_tenenbaum_core {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hmul : ∀ a b, Nat.Coprime a b → F (a * b) = F a * F b)
    (hF1 : ∀ n, F n ≤ 1) (_hFone : F 1 = 1) {x : ℝ} (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n) * Real.log x
      ≤ (1 + Real.log 4 + 36) * x * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n / n) := by
  set N := ⌊x⌋₊ with hNdef
  have hxpos : (0 : ℝ) < x := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x))
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hxpos.le
  set W := ∑ n ∈ Finset.Icc 1 N, F n / n with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun n _ => div_nonneg (hF0 n) (by positivity))
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  -- Decompose `log x = log(x/n) + log n`.
  have hdecomp : (∑ n ∈ Finset.Icc 1 N, F n) * Real.log x
      = (∑ n ∈ Finset.Icc 1 N, F n * Real.log (x / n))
        + ∑ n ∈ Finset.Icc 1 N, F n * Real.log n := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    rw [Finset.mem_Icc] at hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.log_div hxpos.ne' hnpos.ne']; ring
  rw [hdecomp]
  have hfirst : (∑ n ∈ Finset.Icc 1 N, F n * Real.log (x / n)) ≤ x * W :=
    ht_first_term hF0 hxpos N
  -- Second term ≤ (log4 + 36)·N·W.
  have hsecond : (∑ n ∈ Finset.Icc 1 N, F n * Real.log n) ≤ (Real.log 4 + 36) * N * W := by
    rw [ht_second_term_swap]
    -- Bound `F(p^k) ≤ 1`, reindex, giving the "U" sum.
    have hstep1 : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), F n * (n.factorization p : ℝ))
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p *
          ∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
            (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)), (q.1 : ℝ) * F q.2 := by
      apply Finset.sum_le_sum; intro p hp
      have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
      rw [ht_valuation_partition hmul hpp]
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
      apply Finset.sum_le_sum; intro q _
      have h0 : (0 : ℝ) ≤ (q.1 : ℝ) * F q.2 := mul_nonneg (by positivity) (hF0 q.2)
      linarith only [mul_nonneg h0 (by linarith [hF1 (p ^ q.1)] : (0 : ℝ) ≤ 1 - F (p ^ q.1))]
    refine hstep1.trans ?_
    -- Split `U = U_A + U_B` by `k = 1` vs `k ≥ 2`.
    have hUsplit : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p *
          ∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
            (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)), (q.1 : ℝ) * F q.2)
        = (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p *
            ∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
              (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => q.1 = 1),
              (q.1 : ℝ) * F q.2)
          + (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p *
            ∑ q ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
              (fun q => ¬ p ∣ q.2 ∧ p ^ q.1 * q.2 ≤ N)).filter (fun q => ¬ q.1 = 1),
              (q.1 : ℝ) * F q.2) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
    rw [hUsplit]
    have hUA := ht_UA_bound hF0 hN1
    have hUB := ht_UB_bound hF0 hN1
    have hexp : (Real.log 4 + 36) * (N : ℝ) * W
        = Real.log 4 * (N : ℝ) * W + 36 * (N : ℝ) * W := by ring
    rw [hexp]; linarith [hUA, hUB]
  -- Combine.
  have hcomb : (Real.log 4 + 36) * (N : ℝ) * W ≤ (Real.log 4 + 36) * x * W := by
    apply mul_le_mul_of_nonneg_right _ hW0
    exact mul_le_mul_of_nonneg_left hNx (by linarith)
  have hid : (1 + Real.log 4 + 36) * x * W = x * W + (Real.log 4 + 36) * x * W := by ring
  linarith [hfirst, hsecond, hcomb, hid]

/-! ## HT-2 — the truncated-Euler exponential bound (`euler_exp_bound`)

The `∑_{n≤N} F(n)/n` sum is bounded by an Euler product over the primes `≤ N`, then
by `exp(∑_{p≤N} F(p)/p + B₂)`.  The wall — the first inequality — is dissolved by
`N!`: every `n ≤ N` is a divisor of `N!`, and the divisor sum of the multiplicative
`n ↦ F(n)/n` factors as `∏_{p ∣ N!} ∑_{j} F(p^j)/p^j` (`mult_divisor_sum_prod`, from
mathlib's `(ζ ⍟ ·)`-multiplicativity).  The `primeFactors` of `N!` are exactly the
primes `≤ N`.  The second inequality is `Real.prod_one_add_le_exp_sum`, with the
`ν ≥ 2` tail summed geometrically (`geom_tail_sq`) to the explicit `B₂ = 4`. -/

/-- `∑_{n≤N} 1/n² ≤ 2`, via the sum/integral engine (`sum_range_rpow_neg_le_integral`)
at `β = 2` (`∫₁ᴺ t^{-2} = 1 − 1/N ≤ 1`).  Bounds the `∑_p 2/p²` prime-power constant. -/
theorem sum_inv_sq_le (N : ℕ) : (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with h0 | h1
  · subst h0; simp
  rw [sum_Icc_one_eq_sum_range (fun n => 1 / (n : ℝ) ^ 2)]
  have hconv : (∑ i ∈ Finset.range N, 1 / ((i + 1 : ℕ) : ℝ) ^ 2)
      = ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    apply Finset.sum_congr rfl; intro i _
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
      Real.rpow_natCast, one_div]
  rw [hconv]
  refine (sum_range_rpow_neg_le_integral (by norm_num) h1).trans ?_
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hint : (∫ t in (1 : ℝ)..(N : ℝ), t ^ (-2 : ℝ)) = ((N : ℝ) ^ (-1 : ℝ) - 1) / (-1) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, by
        rw [Set.uIcc_of_le hN1]; intro h; rw [Set.mem_Icc] at h; linarith [h.1]⟩),
      show (-2 + 1 : ℝ) = -1 from by ring, Real.one_rpow]
  rw [hint]
  have hNn : (0 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [div_neg, ← neg_div, neg_sub]
  have : (1 - (N : ℝ) ^ (-1 : ℝ)) / 1 ≤ 1 := by rw [div_one]; linarith
  linarith

/-- **Divisor-sum-product for a multiplicative real arithmetic function.**  For
multiplicative `ĝ : ArithmeticFunction ℝ` and `M ≠ 0`,

  `∑_{d ∣ M} ĝ d = ∏_{p ∣ M} ∑_{j ≤ v_p(M)} ĝ(p^j)`.

The Dirichlet convolution `ζ ⍟ ĝ` is multiplicative (`isMultiplicative_zeta.natCast.mul`),
so `multiplicative_factorization` gives the product over `M.primeFactors`, and each
factor `(ζ ⍟ ĝ)(p^k) = ∑_{d ∣ p^k} ĝ d = ∑_{j ≤ k} ĝ(p^j)` (`sum_divisors_prime_pow`). -/
theorem mult_divisor_sum_prod (ĝ : ArithmeticFunction ℝ) (hĝ : ĝ.IsMultiplicative)
    {M : ℕ} (hM : M ≠ 0) :
    (∑ d ∈ M.divisors, ĝ d)
      = ∏ p ∈ M.primeFactors, ∑ j ∈ Finset.range (M.factorization p + 1), ĝ (p ^ j) := by
  have hmult : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) * ĝ).IsMultiplicative :=
    (ArithmeticFunction.isMultiplicative_zeta.natCast).mul hĝ
  rw [← ArithmeticFunction.coe_zeta_mul_apply, hmult.multiplicative_factorization _ hM,
    Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hpp]

/-- Partial geometric tail shifted by `2`: `∑_{i<m} r^{i+2} ≤ 2 r²` for `0 ≤ r ≤ 1/2`.
`∑_{i<m} r^{i+2} = r²·∑_{i<m} r^i ≤ r²·(1−r)⁻¹ ≤ 2 r²` (`geom_sum_eq`, `(1−r)⁻¹ ≤ 2`). -/
theorem geom_tail_sq {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (m : ℕ) :
    (∑ i ∈ Finset.range m, r ^ (i + 2)) ≤ 2 * r ^ 2 := by
  have hr1 : r < 1 := by linarith
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hgeom : (∑ i ∈ Finset.range m, r ^ i) ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq (ne_of_lt hr1) m, div_le_iff_of_neg (by linarith : r - 1 < 0)]
    have heq : (1 - r)⁻¹ * (r - 1) = -1 := by
      rw [inv_mul_eq_div, div_eq_iff h1r.ne']; ring
    rw [heq]; linarith only [pow_nonneg hr0 m]
  have hle2 : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1r (by norm_num)]; linarith
  calc (∑ i ∈ Finset.range m, r ^ (i + 2))
      = r ^ 2 * ∑ i ∈ Finset.range m, r ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [pow_add, mul_comm])
    _ ≤ r ^ 2 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 2 * r ^ 2 := by linarith only [mul_le_mul_of_nonneg_left hle2 (sq_nonneg r)]

/-- **HT-2 (`euler_exp_bound`).**  For non-negative multiplicative `F ≤ 1` with
`F 1 = 1`, the truncated `F(n)/n` sum is bounded by the exponential of the prime
reciprocal sum plus the honest-explicit prime-power constant `B₂ = 4`:

  `∑_{n≤N} F n / n ≤ exp((∑_{p≤N} F p / p) + 4)`.

Route (freeze HT-2): `N!` collects every `n ≤ N` as a divisor; the divisor sum of
the multiplicative `n ↦ F n / n` factors as an Euler product over the primes `≤ N`
(`mult_divisor_sum_prod`); each local factor `1 + f_p` is bounded by `exp(f_p)`
(`Real.prod_one_add_le_exp_sum`), and `f_p ≤ F p / p + 2/p²` splits off the `ν = 1`
term (`F p / p`) from the geometric `ν ≥ 2` tail (`geom_tail_sq`), with
`∑_p 2/p² ≤ 4` (`sum_inv_sq_le`). -/
theorem euler_exp_bound {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hmul : ∀ a b, Nat.Coprime a b → F (a * b) = F a * F b)
    (hF1 : ∀ n, F n ≤ 1) (hFone : F 1 = 1) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, F n / n)
      ≤ Real.exp ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, F p / p) + 4) := by
  set ĝ : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else F n / n, by simp⟩ with hĝdef
  have hĝ_apply : ∀ n, ĝ n = if n = 0 then 0 else F n / n := fun n => by rw [hĝdef]; rfl
  have hĝ_val : ∀ n, n ≠ 0 → ĝ n = F n / (n : ℝ) := fun n hn => by rw [hĝ_apply, if_neg hn]
  have hĝnn : ∀ n, 0 ≤ ĝ n := by
    intro n; rw [hĝ_apply]; split
    · exact le_refl 0
    · exact div_nonneg (hF0 n) (by positivity)
  have hĝmult : ĝ.IsMultiplicative := by
    refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
    · rw [hĝ_apply, if_neg (one_ne_zero), hFone]; norm_num
    · intro m n hm hn hmn
      rw [hĝ_val _ (mul_ne_zero hm hn), hĝ_val _ hm, hĝ_val _ hn, hmul m n hmn]
      push_cast; rw [mul_div_mul_comm]
  set N' := Nat.factorial N with hN'def
  have hN'0 : N' ≠ 0 := Nat.factorial_ne_zero N
  set P := (Finset.Icc 1 N).filter Nat.Prime with hPdef
  have hPF : N'.primeFactors = P := by
    ext p
    rw [Nat.mem_primeFactors, hPdef, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hpp, hpdvd, _⟩
      exact ⟨⟨hpp.one_lt.le, hpp.dvd_factorial.mp hpdvd⟩, hpp⟩
    · rintro ⟨⟨_, hpN⟩, hpp⟩
      exact ⟨hpp, hpp.dvd_factorial.mpr hpN, hN'0⟩
  have hstep1 : (∑ n ∈ Finset.Icc 1 N, F n / (n : ℝ)) ≤ ∑ d ∈ N'.divisors, ĝ d := by
    have hsub : Finset.Icc 1 N ⊆ N'.divisors := by
      intro n hn; rw [Finset.mem_Icc] at hn; rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_factorial (by omega) hn.2, hN'0⟩
    have hL : (∑ n ∈ Finset.Icc 1 N, F n / (n : ℝ)) = ∑ n ∈ Finset.Icc 1 N, ĝ n := by
      apply Finset.sum_congr rfl; intro n hn; rw [Finset.mem_Icc] at hn
      rw [hĝ_val n (by omega)]
    rw [hL]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hĝnn d)
  rw [mult_divisor_sum_prod ĝ hĝmult hN'0, hPF] at hstep1
  refine hstep1.trans ?_
  have hfactor_eq : ∀ p ∈ P, (∑ j ∈ Finset.range (N'.factorization p + 1), ĝ (p ^ j))
      = 1 + ∑ i ∈ Finset.range (N'.factorization p), ĝ (p ^ (i + 1)) := by
    intro p hp
    rw [Finset.sum_range_succ', pow_zero, hĝmult.map_one, add_comm]
  rw [Finset.prod_congr rfl hfactor_eq]
  refine (Real.prod_one_add_le_exp_sum P
    (fun p => Finset.sum_nonneg (fun i _ => hĝnn _))).trans ?_
  apply Real.exp_le_exp.mpr
  have hper : ∀ p ∈ P, (∑ i ∈ Finset.range (N'.factorization p), ĝ (p ^ (i + 1)))
      ≤ F p / (p : ℝ) + 2 / (p : ℝ) ^ 2 := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hp2 : 2 ≤ p := hpp.two_le
    have hr0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hr : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hppos (by norm_num)]; norm_num; exact_mod_cast hp2
    have hpdvd : p ∣ N' := Nat.dvd_of_mem_primeFactors (hPF ▸ hp)
    have hvp : 1 ≤ N'.factorization p := hpp.factorization_pos_of_dvd hN'0 hpdvd
    obtain ⟨w, hw⟩ : ∃ w, N'.factorization p = w + 1 := ⟨N'.factorization p - 1, by omega⟩
    rw [hw, Finset.sum_range_succ']
    have hg1 : ĝ (p ^ (0 + 1)) = F p / (p : ℝ) := by
      rw [zero_add, pow_one, hĝ_val p hpp.pos.ne']
    rw [hg1]
    have htail : (∑ i ∈ Finset.range w, ĝ (p ^ (i + 1 + 1))) ≤ 2 / (p : ℝ) ^ 2 := by
      have hbnd : (∑ i ∈ Finset.range w, ĝ (p ^ (i + 1 + 1)))
          ≤ ∑ i ∈ Finset.range w, (1 / (p : ℝ)) ^ (i + 2) := by
        apply Finset.sum_le_sum; intro i _
        rw [hĝ_val _ (pow_ne_zero _ hpp.pos.ne'), show i + 1 + 1 = i + 2 from rfl,
          div_pow, one_pow, Nat.cast_pow]
        gcongr
        exact hF1 _
      refine hbnd.trans ?_
      have := geom_tail_sq hr0 hr w
      rw [div_pow, one_pow, mul_one_div] at this
      linarith
    linarith
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib]
  have htail2 : (∑ p ∈ P, 2 / (p : ℝ) ^ 2) ≤ 4 := by
    have heq : (∑ p ∈ P, 2 / (p : ℝ) ^ 2) = 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [heq]
    have hsub : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => by positivity)
    linarith only [hsub, sum_inv_sq_le N]
  linarith [htail2]

/-- **Hall–Tenenbaum ∘ Euler (`hall_tenenbaum_euler`).**  The composition of HT-1 and
HT-2 into the shape the `MS-A` assembly consumes: for non-negative multiplicative `F ≤ 1`
with `F 1 = 1` and `x ≥ 2`,

  `∑_{n≤x} F n ≤ (1 + log 4 + 36)·(x/log x)·exp((∑_{p≤x} F p / p) + 4)`.

`hall_tenenbaum_core` supplies `(∑ F)·log x ≤ (1+log4+36)·x·∑ F/n`; dividing by
`log x > 0` and closing the tail sum `∑ F/n` with `euler_exp_bound` yields the product
`(x/log x)·exp(prime sum)`.  With `∑_{p≤x} F p/p ≤ loglog y + O(1)` (Mertens-second on the
smooth range plus `rough_prime_tail` on the rough range), the exponential is `O(log y)` —
the `(x/log x)·log y` shape of GHS (2.4) Term 1. -/
theorem hall_tenenbaum_euler {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hmul : ∀ a b, Nat.Coprime a b → F (a * b) = F a * F b)
    (hF1 : ∀ n, F n ≤ 1) (hFone : F 1 = 1) {x : ℝ} (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n)
      ≤ (1 + Real.log 4 + 36) * (x / Real.log x)
          * Real.exp ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, F p / p) + 4) := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hxpos : (0 : ℝ) < x := by linarith
  have hHT1 := hall_tenenbaum_core hF0 hmul hF1 hFone hx
  have hHT2 := euler_exp_bound hF0 hmul hF1 hFone ⌊x⌋₊
  have hW0 : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n / n :=
    Finset.sum_nonneg (fun n _ => div_nonneg (hF0 n) (by positivity))
  have hstep : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n) ≤ (1 + Real.log 4 + 36) * x
      * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n / n) / Real.log x := by
    rw [le_div_iff₀ hlogx]; linarith [hHT1]
  refine hstep.trans ?_
  have hCx : (0 : ℝ) ≤ (1 + Real.log 4 + 36) * (x / Real.log x) := by positivity
  calc (1 + Real.log 4 + 36) * x * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n / n) / Real.log x
      = (1 + Real.log 4 + 36) * (x / Real.log x) * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, F n / n) := by
        ring
    _ ≤ (1 + Real.log 4 + 36) * (x / Real.log x)
          * Real.exp ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, F p / p) + 4) :=
        mul_le_mul_of_nonneg_left hHT2 hCx

/-- Geometric tail with ratio bound `3/4`: `∑_{i<m} r^{i+2} ≤ 4 r²` for `0 ≤ r ≤ 3/4`.
The shifted-exponent sibling of `geom_tail_sq` (`(1−r)⁻¹ ≤ 4` at the `p^{α-1} ≤ 3/4`
ratio, `p ≥ 2`, `α ≤ 1/2`). -/
theorem geom_tail_four {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 4) (m : ℕ) :
    (∑ i ∈ Finset.range m, r ^ (i + 2)) ≤ 4 * r ^ 2 := by
  have hr1 : r < 1 := by linarith
  have h1r : (0 : ℝ) < 1 - r := by linarith
  have hgeom : (∑ i ∈ Finset.range m, r ^ i) ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq (ne_of_lt hr1) m, div_le_iff_of_neg (by linarith : r - 1 < 0)]
    have heq : (1 - r)⁻¹ * (r - 1) = -1 := by
      rw [inv_mul_eq_div, div_eq_iff h1r.ne']; ring
    rw [heq]; linarith only [pow_nonneg hr0 m]
  have hle4 : (1 - r)⁻¹ ≤ 4 := by rw [inv_le_comm₀ h1r (by norm_num)]; linarith
  calc (∑ i ∈ Finset.range m, r ^ (i + 2))
      = r ^ 2 * ∑ i ∈ Finset.range m, r ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [pow_add, mul_comm])
    _ ≤ r ^ 2 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 4 * r ^ 2 := by linarith only [mul_le_mul_of_nonneg_left hle4 (sq_nonneg r)]

/-- **HT-2 shifted (`euler_exp_bound_shifted`).**  The exponent-shifted analogue of
`euler_exp_bound` (freeze HT-2 ⟦R⟧, a SEPARATE stone — never a silent reuse of the
`ν = 1` version): for `α ∈ [0,1/2]` the `F(n)·n^{α-1}` sum is bounded by the
exponential of the shifted prime sum plus the geometric `ν ≥ 2` tail, kept EXPLICIT
in-statement (a growing / `α`-dependent quantity, house law #253 — the consuming
`MS-B` layer supplies the `p ≤ y` smoothness that makes `∑_p p^{2(α-1)}` an absolute
constant, via `α · log p ≤ α · log y ≤ 1`):

  `∑_{n≤N} F n·n^{α-1} ≤ exp((∑_{p≤N} F p·p^{α-1}) + 4·∑_{p≤N} p^{2(α-1)})`.

Same `N!`-divisor Euler-product route as `euler_exp_bound`; the local `ν ≥ 2` tail is
geometric with ratio `r = p^{α-1} ≤ p^{-1/2} ≤ 2^{-1/2} ≤ 3/4` (`geom_tail_four`),
so `∑_{ν≥2} F(p^ν)p^{ν(α-1)} ≤ 4·p^{2(α-1)}`. -/
theorem euler_exp_bound_shifted {F : ℕ → ℝ} (hF0 : ∀ n, 0 ≤ F n)
    (hmul : ∀ a b, Nat.Coprime a b → F (a * b) = F a * F b)
    (hF1 : ∀ n, F n ≤ 1) (hFone : F 1 = 1)
    {α : ℝ} (_hα0 : 0 ≤ α) (hα : α ≤ 1 / 2) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, F n * (n : ℝ) ^ (α - 1))
      ≤ Real.exp ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, F p * (p : ℝ) ^ (α - 1))
          + 4 * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ^ (2 * (α - 1))) := by
  set ĝ : ArithmeticFunction ℝ :=
    ⟨fun n => if n = 0 then 0 else F n * (n : ℝ) ^ (α - 1), by simp⟩ with hĝdef
  have hĝ_apply : ∀ n, ĝ n = if n = 0 then 0 else F n * (n : ℝ) ^ (α - 1) :=
    fun n => by rw [hĝdef]; rfl
  have hĝ_val : ∀ n, n ≠ 0 → ĝ n = F n * (n : ℝ) ^ (α - 1) := fun n hn => by
    rw [hĝ_apply, if_neg hn]
  have hĝnn : ∀ n, 0 ≤ ĝ n := by
    intro n; rw [hĝ_apply]; split
    · exact le_refl 0
    · exact mul_nonneg (hF0 n) (Real.rpow_nonneg (by positivity) _)
  have hĝmult : ĝ.IsMultiplicative := by
    refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
    · rw [hĝ_apply, if_neg (one_ne_zero), hFone, Nat.cast_one, Real.one_rpow]; norm_num
    · intro m n hm hn hmn
      rw [hĝ_val _ (mul_ne_zero hm hn), hĝ_val _ hm, hĝ_val _ hn, hmul m n hmn, Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity)]
      ring
  set N' := Nat.factorial N with hN'def
  have hN'0 : N' ≠ 0 := Nat.factorial_ne_zero N
  set P := (Finset.Icc 1 N).filter Nat.Prime with hPdef
  have hPF : N'.primeFactors = P := by
    ext p
    rw [Nat.mem_primeFactors, hPdef, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hpp, hpdvd, _⟩
      exact ⟨⟨hpp.one_lt.le, hpp.dvd_factorial.mp hpdvd⟩, hpp⟩
    · rintro ⟨⟨_, hpN⟩, hpp⟩
      exact ⟨hpp, hpp.dvd_factorial.mpr hpN, hN'0⟩
  have hstep1 : (∑ n ∈ Finset.Icc 1 N, F n * (n : ℝ) ^ (α - 1)) ≤ ∑ d ∈ N'.divisors, ĝ d := by
    have hsub : Finset.Icc 1 N ⊆ N'.divisors := by
      intro n hn; rw [Finset.mem_Icc] at hn; rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_factorial (by omega) hn.2, hN'0⟩
    have hL : (∑ n ∈ Finset.Icc 1 N, F n * (n : ℝ) ^ (α - 1)) = ∑ n ∈ Finset.Icc 1 N, ĝ n := by
      apply Finset.sum_congr rfl; intro n hn; rw [Finset.mem_Icc] at hn
      rw [hĝ_val n (by omega)]
    rw [hL]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hĝnn d)
  rw [mult_divisor_sum_prod ĝ hĝmult hN'0, hPF] at hstep1
  refine hstep1.trans ?_
  have hfactor_eq : ∀ p ∈ P, (∑ j ∈ Finset.range (N'.factorization p + 1), ĝ (p ^ j))
      = 1 + ∑ i ∈ Finset.range (N'.factorization p), ĝ (p ^ (i + 1)) := by
    intro p hp
    rw [Finset.sum_range_succ', pow_zero, hĝmult.map_one, add_comm]
  rw [Finset.prod_congr rfl hfactor_eq]
  refine (Real.prod_one_add_le_exp_sum P
    (fun p => Finset.sum_nonneg (fun i _ => hĝnn _))).trans ?_
  apply Real.exp_le_exp.mpr
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpp : p.Prime := (Finset.mem_filter.mp hp).2
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hp2 : 2 ≤ p := hpp.two_le
  have hr0 : (0 : ℝ) ≤ (p : ℝ) ^ (α - 1) := Real.rpow_nonneg hppos.le _
  have hr34 : (p : ℝ) ^ (α - 1) ≤ 3 / 4 := by
    have h1 : (p : ℝ) ^ (α - 1) ≤ (2 : ℝ) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp2) (by linarith)
    have h2 : (2 : ℝ) ^ (α - 1) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3 / 4 := by
      have hsq : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith only [h2, h1, hr0, hsq]
    linarith
  have hpdvd : p ∣ N' := Nat.dvd_of_mem_primeFactors (hPF ▸ hp)
  have hvp : 1 ≤ N'.factorization p := hpp.factorization_pos_of_dvd hN'0 hpdvd
  obtain ⟨w, hw⟩ : ∃ w, N'.factorization p = w + 1 := ⟨N'.factorization p - 1, by omega⟩
  rw [hw, Finset.sum_range_succ']
  have hg1 : ĝ (p ^ (0 + 1)) = F p * (p : ℝ) ^ (α - 1) := by
    rw [zero_add, pow_one, hĝ_val p hpp.pos.ne']
  rw [hg1]
  have htail : (∑ i ∈ Finset.range w, ĝ (p ^ (i + 1 + 1))) ≤ 4 * (p : ℝ) ^ (2 * (α - 1)) := by
    have hbnd : (∑ i ∈ Finset.range w, ĝ (p ^ (i + 1 + 1)))
        ≤ ∑ i ∈ Finset.range w, ((p : ℝ) ^ (α - 1)) ^ (i + 2) := by
      apply Finset.sum_le_sum; intro i _
      rw [hĝ_val _ (pow_ne_zero _ hpp.pos.ne'), show i + 1 + 1 = i + 2 from rfl]
      have hpow : (((p ^ (i + 2) : ℕ)) : ℝ) ^ (α - 1) = ((p : ℝ) ^ (α - 1)) ^ (i + 2) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ (α - 1)) (i + 2),
          ← Real.rpow_natCast (p : ℝ) (i + 2), ← Real.rpow_mul hppos.le,
          ← Real.rpow_mul hppos.le, mul_comm]
      rw [hpow]
      calc F (p ^ (i + 2)) * ((p : ℝ) ^ (α - 1)) ^ (i + 2)
          ≤ 1 * ((p : ℝ) ^ (α - 1)) ^ (i + 2) :=
            mul_le_mul_of_nonneg_right (hF1 _) (by positivity)
        _ = ((p : ℝ) ^ (α - 1)) ^ (i + 2) := one_mul _
    refine hbnd.trans ?_
    have hgt := geom_tail_four hr0 hr34 w
    have hsq : ((p : ℝ) ^ (α - 1)) ^ 2 = (p : ℝ) ^ (2 * (α - 1)) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (α - 1)) 2, ← Real.rpow_mul hppos.le,
        show ((2 : ℕ) : ℝ) = (2 : ℝ) from by norm_num, mul_comm]
    rw [hsq] at hgt
    linarith
  linarith

/-! ## SPLIT — the smooth×rough factorization bijection (`smooth_rough_split`)

Every `n ≥ 1` factors uniquely as `n = m·k` with `m` `P`-smooth (all prime factors satisfy
`P`) and `k` `¬P`-smooth, coprime by construction.  At the GHS cutoff `P p := (p:ℝ) ≤ y`,
`m` is the `y`-smooth part and `k` the `y`-rough part.  This block builds the split part
`splitPart` (a `factorization`-filter product) and lands the `Finset.sum` reindex that MS-A
consumes: a single-variable sum over `n ≤ X` becomes the antidiagonal pair sum over
`(m,k)` with `m·k ≤ X`. -/

/-- The `P`-part of `n`: the product of the prime powers `p^{v_p(n)}` over primes `p` with
`P p`.  A `Finsupp.filter` of the factorization, then `prod (· ^ ·)`. -/
noncomputable def splitPart (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  (n.factorization.filter P).prod (· ^ ·)

variable (P : ℕ → Prop) [DecidablePred P]

/-- The `P`- and `¬P`-parts multiply back to `n` (for `n ≠ 0`). -/
theorem splitPart_mul_splitPart_not {n : ℕ} (hn : n ≠ 0) :
    splitPart P n * splitPart (fun p => ¬ P p) n = n := by
  rw [splitPart, splitPart, Finsupp.prod_filter_mul_prod_filter_not,
    Nat.prod_factorization_pow_eq_self hn]

/-- The `P`-part is nonzero. -/
theorem splitPart_ne_zero (n : ℕ) : splitPart P n ≠ 0 := by
  rw [splitPart, Finsupp.prod]
  refine Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp.1).pos.ne'

/-- The factorization of the `P`-part is the `P`-filtered factorization. -/
theorem factorization_splitPart (n : ℕ) :
    (splitPart P n).factorization = n.factorization.filter P := by
  have hne : ∀ p ∈ (n.factorization.filter P).support, p ^ ((n.factorization.filter P) p) ≠ 0 := by
    intro p hp
    rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp.1).pos.ne'
  rw [splitPart, Finsupp.prod, Nat.factorization_prod hne]
  conv_rhs => rw [← Finsupp.sum_single (n.factorization.filter P), Finsupp.sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp.1)]

/-- The `P`- and `¬P`-parts are coprime (disjoint prime supports). -/
theorem splitPart_coprime (n : ℕ) : Nat.Coprime (splitPart P n) (splitPart (fun p => ¬ P p) n) := by
  rw [← Nat.disjoint_primeFactors (splitPart_ne_zero P n) (splitPart_ne_zero _ n),
    ← Nat.support_factorization, ← Nat.support_factorization,
    factorization_splitPart, factorization_splitPart, Finsupp.support_filter,
    Finsupp.support_filter, Finset.disjoint_left]
  intro q hq1 hq2
  rw [Finset.mem_filter] at hq1 hq2
  exact hq2.2 hq1.2

/-- The `P`-part is `P`-smooth: all its prime factors satisfy `P`. -/
theorem splitPart_smooth (n : ℕ) : ∀ p ∈ (splitPart P n).primeFactors, P p := by
  intro p hp
  rw [← Nat.support_factorization, factorization_splitPart, Finsupp.support_filter,
    Finset.mem_filter] at hp
  exact hp.2

/-- Reconstruction: if `m` is `P`-smooth and `k` is `¬P`-smooth, then `splitPart P (m·k) = m`. -/
theorem splitPart_mul_left {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0)
    (hmP : ∀ p ∈ m.primeFactors, P p) (hkP : ∀ p ∈ k.primeFactors, ¬ P p) :
    splitPart P (m * k) = m := by
  have hmem : ∀ j q : ℕ, j.factorization q ≠ 0 → q ∈ j.primeFactors := fun j q hjq => by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hjq
  have hself : m.factorization.filter P = m.factorization :=
    (Finsupp.filter_eq_self_iff P m.factorization).mpr (fun p hp => hmP p (hmem m p hp))
  have hzero : k.factorization.filter P = 0 :=
    (Finsupp.filter_eq_zero_iff P k.factorization).mpr fun p hpP => by
      by_contra hkp; exact hkP p (hmem k p hkp) hpP
  have hfact : (splitPart P (m * k)).factorization = m.factorization := by
    rw [factorization_splitPart, Nat.factorization_mul hm hk, Finsupp.filter_add, hself,
      hzero, add_zero]
  exact Nat.factorization_inj (splitPart_ne_zero P (m * k)) hm hfact

/-- **SPLIT (`smooth_rough_split`).**  The smooth×rough factorization bijection.  For a
decidable prime predicate `P` and any weights `a b : ℕ → ℝ`, the single-variable sum over
`n ≤ X` of `a(P-part n)·b(¬P-part n)` reindexes as the pair sum over `(m,k)` with `m`
`P`-smooth, `k` `¬P`-smooth and `m·k ≤ X`, the bijection being `n ↦ (splitPart P n,
splitPart ¬P n)` with inverse `(m,k) ↦ m·k` (`splitPart_mul_splitPart_not`,
`splitPart_mul_left`).  This is the UFD scoper's antidiagonal split at the smooth/rough
cutoff — the shape MS-A consumes to assemble a single multiplicative `F` from the two
carriers. -/
theorem smooth_rough_split (a b : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, a (splitPart P n) * b (splitPart (fun p => ¬ P p) n))
      = ∑ q ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
          (fun q => (∀ p ∈ q.1.primeFactors, P p) ∧ (∀ p ∈ q.2.primeFactors, ¬ P p)
            ∧ q.1 * q.2 ≤ X),
        a q.1 * b q.2 := by
  apply Finset.sum_nbij' (i := fun n => (splitPart P n, splitPart (fun p => ¬ P p) n))
    (j := fun q => q.1 * q.2)
  · -- hi : forward maps into the codomain
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hmul : splitPart P n * splitPart (fun p => ¬ P p) n = n :=
      splitPart_mul_splitPart_not P hn0
    have hsmdvd : splitPart P n ∣ n := ⟨_, hmul.symm⟩
    have hrhdvd : splitPart (fun p => ¬ P p) n ∣ n := ⟨_, by rw [mul_comm]; exact hmul.symm⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr (splitPart_ne_zero P n),
        le_trans (Nat.le_of_dvd (by omega) hsmdvd) hn.2⟩,
      ⟨Nat.one_le_iff_ne_zero.mpr (splitPart_ne_zero _ n),
        le_trans (Nat.le_of_dvd (by omega) hrhdvd) hn.2⟩⟩,
      splitPart_smooth P n, splitPart_smooth (fun p => ¬ P p) n, ?_⟩
    rw [hmul]; exact hn.2
  · -- hj : inverse maps into the domain
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hm1, _⟩, hk1, _⟩, _, _, hmk⟩ := hq
    rw [Finset.mem_Icc]
    exact ⟨by nlinarith only [hk1, hm1, (Nat.cast_nonneg _ : 0 ≤ ↑q.1)], hmk⟩
  · -- left_inv : j (i n) = n
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact splitPart_mul_splitPart_not P (by omega)
  · -- right_inv : i (j q) = q
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hm1, _⟩, hk1, _⟩, hmP, hkP, _⟩ := hq
    have hm0 : q.1 ≠ 0 := by omega
    have hk0 : q.2 ≠ 0 := by omega
    have h1 : splitPart P (q.1 * q.2) = q.1 := splitPart_mul_left P hm0 hk0 hmP hkP
    have h2 : splitPart (fun p => ¬ P p) (q.1 * q.2) = q.2 := by
      rw [mul_comm]
      exact splitPart_mul_left (fun p => ¬ P p) hk0 hm0 hkP (fun p hp => not_not.mpr (hmP p hp))
    exact Prod.ext h1 h2
  · -- summand match
    intro n _
    rfl

end Salt.MR

/-! ## MULT-SHIU CLOSING PASS — carrier study + MS-A / MS-B / MS-EXIT

The engines above (`hall_tenenbaum_euler`, `euler_exp_bound_shifted`, `smooth_rough_split`,
`lambda_partial_alpha`, `rough_prime_tail`) are abstract.  This block wires them to the
**corpus-native carriers** determined by the freeze:

* `s = ellLin (restrictBelow y g)`  — the `y`-smooth part (GHS small-prime datum, `p ≤ y`);
  1-bounded (`ellLin_norm_le_one`), multiplicative (`ellLin_mul_coprime`), squarefree-supported.
* `ℓ = ellLin (restrictAbove y g)` — the `y`-rough part (`p > y`); same three properties.
* `Λ_ℓ = lambdaLin (restrictAbove y g)` — mass `‖Λ_ℓ n‖ ≤ Λ n` (`lambdaLin_norm_le`).

`restrictBelow`, `restrictAbove`, `ellLin`, `lambdaLin` live in `HalaszRepAsm`/`HalaszLambda`
(imported above).  The **carrier study** proves the assembled
`F N = ‖s(smooth N)‖·‖ℓ(rough N)‖·(rough N)^{-η}` satisfies exactly the hypotheses of
`hall_tenenbaum_euler` (multiplicative, `0 ≤ F ≤ 1`, `F 1 = 1`); no carrier fails, so no
iron-rule-1 STOP arises. -/

namespace Salt.MR

open scoped BigOperators
open Finset ArithmeticFunction

/-! ### Carrier study — `splitPart` at 0/1/prime, divisibility, and coprime multiplicativity -/

section Carrier

variable {P : ℕ → Prop} [DecidablePred P]

/-- The `P`-part of `0` is `1` (empty factorization). -/
lemma splitPart_zero : splitPart P 0 = 1 := by
  rw [splitPart, Nat.factorization_zero, Finsupp.filter_zero, Finsupp.prod_zero_index]

/-- The `P`-part of `1` is `1`. -/
lemma splitPart_one : splitPart P 1 = 1 := by
  rw [splitPart, Nat.factorization_one, Finsupp.filter_zero, Finsupp.prod_zero_index]

/-- At a prime `p`, the `P`-part is `p` if `P p` and `1` otherwise. -/
lemma splitPart_prime {p : ℕ} (hp : p.Prime) : splitPart P p = if P p then p else 1 := by
  rw [splitPart, hp.factorization]
  by_cases h : P p
  · rw [Finsupp.filter_single_of_pos _ h, Finsupp.prod_single_index (pow_zero p), pow_one, if_pos h]
  · rw [Finsupp.filter_single_of_neg _ h, Finsupp.prod_zero_index, if_neg h]

/-- `splitPart P p = p` at a prime `p` with `P p` (`splitPart_prime`). Read once in this file;
no consumer outside it. -/
lemma splitPart_prime_pos {p : ℕ} (hp : p.Prime) (h : P p) : splitPart P p = p := by
  rw [splitPart_prime hp, if_pos h]

/-- `splitPart P p = 1` at a prime `p` without `P p` (`splitPart_prime`). Read once in this
file; no consumer outside it. -/
lemma splitPart_prime_neg {p : ℕ} (hp : p.Prime) (h : ¬ P p) : splitPart P p = 1 := by
  rw [splitPart_prime hp, if_neg h]

/-- The `P`-part always divides `n`. -/
lemma splitPart_dvd (n : ℕ) : splitPart P n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [splitPart_zero]; exact one_dvd 0
  · exact ⟨splitPart (fun p => ¬ P p) n, (splitPart_mul_splitPart_not P hn).symm⟩

/-- The `P`-part is multiplicative across a coprime factorization. -/
lemma splitPart_mul_coprime {M N : ℕ} (h : Nat.Coprime M N) :
    splitPart P (M * N) = splitPart P M * splitPart P N := by
  rcases eq_or_ne M 0 with rfl | hM
  · rw [Nat.coprime_zero_left] at h; subst h; rw [mul_one, splitPart_one, mul_one]
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Nat.coprime_zero_right] at h; subst h; rw [mul_zero, splitPart_one, one_mul]
  · have hfact : (splitPart P (M * N)).factorization
        = (splitPart P M * splitPart P N).factorization := by
      rw [Nat.factorization_mul (splitPart_ne_zero P M) (splitPart_ne_zero P N),
          factorization_splitPart, factorization_splitPart, factorization_splitPart,
          Nat.factorization_mul hM hN, Finsupp.filter_add]
    exact Nat.factorization_inj (splitPart_ne_zero P (M * N))
      (Nat.mul_ne_zero (splitPart_ne_zero P M) (splitPart_ne_zero P N)) hfact

/-- **Support-vanishing.**  If some prime factor of `m` sends the datum `d` to `0`, then
the linearized twist `ellLin d m` vanishes (squarefree product hits a `0` factor, or `m` is
not squarefree). -/
lemma ellLin_eq_zero_of_mem_factor {d : ℕ → ℂ} {m p : ℕ}
    (hp : p ∈ m.primeFactors) (hd : d p = 0) : ellLin d m = 0 := by
  have hm : m ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  simp only [ellLin, if_neg hm]
  split_ifs with hsq
  · exact Finset.prod_eq_zero hp hd
  · rfl

end Carrier

/-! ### MS-A — Term 1 of GHS (2.4): `∑_{m·n ≤ x} ‖s m‖·‖ℓ n‖/n^η ≤ C_A·(x/log x)·log y` -/

/-- **MS-A (FROZEN, freeze §FROZEN TARGETS).**  For the corpus carriers `s = ellLin
(restrictBelow y g)`, `ℓ = ellLin (restrictAbove y g)`, and `η = 1/log y`, the smooth×rough
antidiagonal sum of `‖s m‖·‖ℓ n‖/n^η` over `m·n ≤ x` is `O((x/log x)·log y)` uniformly on
`8 ≤ y ≤ x` (constant `∃`-packaged per house law; it absorbs the Meissel–Mertens constant
`M` of `mertens_second_sharp`).

Route (freeze MS-A-ASM): assemble `F N = ‖s(smooth N)‖·‖ℓ(rough N)‖·(rough N)^{-η}`
(multiplicative, `0 ≤ F ≤ 1`, `F 1 = 1` — the carrier study); `smooth_rough_split` turns the
`(m,n)` sum into `∑_{N≤x} F N`; `hall_tenenbaum_euler` bounds it by `C·(x/log x)·exp(prime
sum + 4)`; the prime sum splits `∑_{p≤y}‖s p‖/p + ∑_{y<p≤x}‖ℓ p‖p^{-1-η} ≤ (loglog y + M +
c) + 2(log 4 + 4)` via `mertens_second_sharp` + `rough_prime_tail`; `exp(loglog y + O(1)) =
O(log y)`. -/
theorem mult_shiu_MS_A (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) :
    ∃ C_A : ℝ, ∀ (x y : ℝ), 8 ≤ y → y ≤ x →
      (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter (fun q => q.1 * q.2 ≤ ⌊x⌋₊),
          ‖ellLin (restrictBelow y g) q.1‖ * ‖ellLin (restrictAbove y g) q.2‖
            / (q.2 : ℝ) ^ (1 / Real.log y))
        ≤ C_A * (x / Real.log x) * Real.log y := by
  obtain ⟨M, Cm, hCm0, hM⟩ := Salt.Mertens.mertens_second_sharp
  refine ⟨(1 + Real.log 4 + 36)
      * Real.exp (M + Cm / Real.log 8 + 2 * (Real.log 4 + 4) + 4), fun x y hy hyx => ?_⟩
  classical
  -- basic positivity
  have hy1 : (1 : ℝ) < y := by linarith
  have hylog : 0 < Real.log y := Real.log_pos hy1
  have hypos : (0 : ℝ) < y := by linarith
  set η : ℝ := 1 / Real.log y with hηdef
  have hηpos : 0 < η := by rw [hηdef]; positivity
  have hη0 : 0 ≤ η := hηpos.le
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  -- the smooth/rough cutoff predicate and the two carriers
  set P : ℕ → Prop := fun p => (p : ℝ) ≤ y with hPdef
  set a : ℕ → ℝ := fun m => ‖ellLin (restrictBelow y g) m‖ with hadef
  set b : ℕ → ℝ := fun n => ‖ellLin (restrictAbove y g) n‖ * (n : ℝ) ^ (-η) with hbdef
  set F : ℕ → ℝ := fun N => a (splitPart P N) * b (splitPart (fun p => ¬ P p) N) with hFdef
  -- carrier study: pointwise sign/bounds for `a`, `b`
  have hann : ∀ m, 0 ≤ a m := fun m => by rw [hadef]; exact norm_nonneg _
  have hale1 : ∀ m, a m ≤ 1 := fun m => by
    rw [hadef]; exact ellLin_norm_le_one (restrictBelow y g) (restrictBelow_norm_le hg) m
  have hbnn : ∀ k, 0 ≤ b k := fun k => by
    rw [hbdef]; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hble1 : ∀ k, 1 ≤ k → b k ≤ 1 := fun k hk => by
    rw [hbdef]
    have h1 : ‖ellLin (restrictAbove y g) k‖ ≤ 1 :=
      ellLin_norm_le_one (restrictAbove y g) (restrictAbove_norm_le hg) k
    have h2 : (k : ℝ) ^ (-η) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by linarith)
    calc ‖ellLin (restrictAbove y g) k‖ * (k : ℝ) ^ (-η)
        ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) zero_le_one
      _ = 1 := mul_one 1
  -- carrier study: `F` is `0 ≤ F ≤ 1`, multiplicative, `F 1 = 1`
  have hFnn : ∀ N, 0 ≤ F N := fun N => by rw [hFdef]; exact mul_nonneg (hann _) (hbnn _)
  have hF1 : ∀ N, F N ≤ 1 := fun N => by
    rw [hFdef]
    have hk1 : 1 ≤ splitPart (fun p => ¬ P p) N :=
      Nat.one_le_iff_ne_zero.mpr (splitPart_ne_zero _ N)
    calc a (splitPart P N) * b (splitPart (fun p => ¬ P p) N)
        ≤ 1 * 1 := mul_le_mul (hale1 _) (hble1 _ hk1) (hbnn _) zero_le_one
      _ = 1 := mul_one 1
  have hFone : F 1 = 1 := by
    rw [hFdef]
    simp only [splitPart_one, hadef, hbdef, ellLin_one, norm_one, Nat.cast_one, Real.one_rpow,
      mul_one]
  have hFmul : ∀ u v : ℕ, Nat.Coprime u v → F (u * v) = F u * F v := by
    intro u v huv
    have hcopP : Nat.Coprime (splitPart P u) (splitPart P v) :=
      (Nat.Coprime.coprime_dvd_left (splitPart_dvd u) huv).coprime_dvd_right (splitPart_dvd v)
    have hcopN : Nat.Coprime (splitPart (fun p => ¬ P p) u) (splitPart (fun p => ¬ P p) v) :=
      (Nat.Coprime.coprime_dvd_left (splitPart_dvd u) huv).coprime_dvd_right (splitPart_dvd v)
    have haM : a (splitPart P u * splitPart P v) = a (splitPart P u) * a (splitPart P v) := by
      simp only [hadef]
      rw [ellLin_mul_coprime (restrictBelow y g) (splitPart_ne_zero P u) (splitPart_ne_zero P v)
        hcopP, norm_mul]
    have hbM : b (splitPart (fun p => ¬ P p) u * splitPart (fun p => ¬ P p) v)
        = b (splitPart (fun p => ¬ P p) u) * b (splitPart (fun p => ¬ P p) v) := by
      simp only [hbdef]
      rw [ellLin_mul_coprime (restrictAbove y g) (splitPart_ne_zero _ u) (splitPart_ne_zero _ v)
        hcopN, norm_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      ring
    simp only [hFdef]
    rw [splitPart_mul_coprime (P := P) huv, splitPart_mul_coprime (P := fun p => ¬ P p) huv,
      haM, hbM]
    ring
  -- ENGINE 1: Hall–Tenenbaum ∘ Euler
  have hHTE := hall_tenenbaum_euler hFnn hFmul hF1 hFone hx2
  -- ENGINE 2: smooth×rough reindex `∑_{N≤x} F N = ∑_{filtered pairs} a·b`
  have hFsum_eq : (∑ N ∈ Finset.Icc 1 ⌊x⌋₊, F N)
      = ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
          (fun q => (∀ p ∈ q.1.primeFactors, P p) ∧ (∀ p ∈ q.2.primeFactors, ¬ P p)
            ∧ q.1 * q.2 ≤ ⌊x⌋₊),
        a q.1 * b q.2 := by
    rw [show (∑ N ∈ Finset.Icc 1 ⌊x⌋₊, F N)
          = ∑ N ∈ Finset.Icc 1 ⌊x⌋₊, a (splitPart P N) * b (splitPart (fun p => ¬ P p) N)
        from Finset.sum_congr rfl (fun N _ => rfl)]
    exact smooth_rough_split P a b ⌊x⌋₊
  -- prime-sum bound: split the prime reciprocal sum at the cutoff `y`
  have hsmooth : (∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter P, F p / (p : ℝ))
      ≤ Real.log (Real.log y) + M + Cm / Real.log 8 := by
    have h8y_nat : 8 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
    have h8y : (8 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h8y_nat
    have hlogfloor_pos : 0 < Real.log (⌊y⌋₊ : ℝ) := Real.log_pos (by linarith)
    have hle1 : (∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter P, F p / (p : ℝ))
        ≤ ∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter P, (1 : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.2.pos
      gcongr
      exact hF1 p
    have hle2 : (∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter P, (1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        obtain ⟨⟨_, hpp⟩, hPp⟩ := hp
        have hple : p ≤ ⌊y⌋₊ := Nat.le_floor (show (p : ℝ) ≤ y from hPp)
        exact ⟨by omega, hpp⟩
      · intro p _ _; positivity
    have h2y : 2 ≤ ⌊y⌋₊ := by omega
    have hmert := (abs_le.mp (hM ⌊y⌋₊ h2y)).2
    have hll : Real.log (Real.log (⌊y⌋₊ : ℝ)) ≤ Real.log (Real.log y) := by
      apply Real.log_le_log hlogfloor_pos
      exact Real.log_le_log (by linarith) (Nat.floor_le hypos.le)
    have hcm : Cm / Real.log (⌊y⌋₊ : ℝ) ≤ Cm / Real.log 8 := by
      have h8pos : (0 : ℝ) < Real.log 8 := Real.log_pos (by norm_num)
      have hinv : (Real.log (⌊y⌋₊ : ℝ))⁻¹ ≤ (Real.log 8)⁻¹ :=
        inv_anti₀ h8pos (Real.log_le_log (by norm_num) h8y)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hCm0
    linarith [hle1, hle2, hmert, hll, hcm]
  have hrough : (∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p => ¬ P p),
        F p / (p : ℝ)) ≤ 2 * (Real.log 4 + 4) := by
    calc (∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p => ¬ P p), F p / (p : ℝ))
        ≤ ∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).filter (fun p => ¬ P p),
            (p : ℝ) ^ (-1 - η) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_filter] at hp
          have hpp : p.Prime := hp.1.2
          have hnP : ¬ P p := hp.2
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          have hsN : splitPart (fun p' => ¬ P p') p = p := splitPart_prime_pos hpp hnP
          have hsP : splitPart P p = 1 := splitPart_prime_neg hpp hnP
          have hFp : F p ≤ (p : ℝ) ^ (-η) := by
            rw [hFdef]
            simp only [hsN, hsP, hadef, hbdef, ellLin_one, norm_one, one_mul]
            calc ‖ellLin (restrictAbove y g) p‖ * (p : ℝ) ^ (-η)
                ≤ 1 * (p : ℝ) ^ (-η) :=
                  mul_le_mul_of_nonneg_right
                    (ellLin_norm_le_one (restrictAbove y g) (restrictAbove_norm_le hg) p)
                    (Real.rpow_nonneg (by positivity) _)
              _ = (p : ℝ) ^ (-η) := one_mul _
          have hpow : (p : ℝ) ^ (-η) / (p : ℝ) = (p : ℝ) ^ (-1 - η) := by
            rw [show (-1 - η : ℝ) = (-η) + (-1) from by ring, Real.rpow_add hp0,
              Real.rpow_neg_one, div_eq_mul_inv]
          rw [← hpow, div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hFp (by positivity)
      _ ≤ ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, (p : ℝ) ^ (-1 - η) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
            obtain ⟨⟨⟨_, hpx⟩, hpp⟩, hnP⟩ := hp
            have hpy : ⌊y⌋₊ < p := by
              by_contra h
              exact hnP (show (p : ℝ) ≤ y from
                le_trans (by exact_mod_cast (not_lt.mp h)) (Nat.floor_le hypos.le))
            exact ⟨⟨hpy, hpx⟩, hpp⟩
          · intro p _ _; exact Real.rpow_nonneg (by positivity) _
      _ ≤ 2 * (Real.log 4 + 4) := rough_prime_tail hy hηdef
  -- combine the prime-sum halves
  have hprime : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, F p / (p : ℝ))
      ≤ Real.log (Real.log y) + M + Cm / Real.log 8 + 2 * (Real.log 4 + 4) := by
    have hsplitsum := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) P (fun p => F p / (p : ℝ))
    linarith [hsplitsum, hsmooth, hrough]
  -- push through `exp`: `exp(prime + 4) ≤ log y · exp(Ctot)`
  have hexp : Real.exp ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, F p / (p : ℝ)) + 4)
      ≤ Real.log y * Real.exp (M + Cm / Real.log 8 + 2 * (Real.log 4 + 4) + 4) := by
    calc Real.exp ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, F p / (p : ℝ)) + 4)
        ≤ Real.exp (Real.log (Real.log y)
            + (M + Cm / Real.log 8 + 2 * (Real.log 4 + 4) + 4)) :=
          Real.exp_le_exp.mpr (by linarith [hprime])
      _ = Real.exp (Real.log (Real.log y))
            * Real.exp (M + Cm / Real.log 8 + 2 * (Real.log 4 + 4) + 4) := Real.exp_add _ _
      _ = Real.log y * Real.exp (M + Cm / Real.log 8 + 2 * (Real.log 4 + 4) + 4) := by
          rw [Real.exp_log hylog]
  -- bridge: the stated plain antidiagonal equals the smooth×rough filtered `a·b` sum
  have hCnn : (0 : ℝ) ≤ (1 + Real.log 4 + 36) * (x / Real.log x) := by positivity
  set S : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
    (fun q => q.1 * q.2 ≤ ⌊x⌋₊) with hSdef
  set T : Finset (ℕ × ℕ) := (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
    (fun q => (∀ p ∈ q.1.primeFactors, P p) ∧ (∀ p ∈ q.2.primeFactors, ¬ P p)
      ∧ q.1 * q.2 ≤ ⌊x⌋₊) with hTdef
  have hTS : T ⊆ S := by
    intro q hq; rw [hTdef, Finset.mem_filter] at hq; rw [hSdef, Finset.mem_filter]
    exact ⟨hq.1, hq.2.2.2⟩
  have hzero : ∀ q ∈ S, q ∉ T → a q.1 * b q.2 = 0 := by
    intro q hqS hqT
    rw [hSdef, Finset.mem_filter] at hqS
    rw [hTdef, Finset.mem_filter] at hqT
    have hnsr : ¬ ((∀ p ∈ q.1.primeFactors, P p) ∧ (∀ p ∈ q.2.primeFactors, ¬ P p)) := by
      intro hsr; exact hqT ⟨hqS.1, hsr.1, hsr.2, hqS.2⟩
    rw [not_and_or] at hnsr
    rcases hnsr with hns | hnr
    · obtain ⟨p, hpmem, hnle⟩ : ∃ p ∈ q.1.primeFactors, ¬ ((p : ℝ) ≤ y) := by
        by_contra hc
        exact hns fun p hp => by by_contra hnp; exact hc ⟨p, hp, hnp⟩
      have hrb0 : restrictBelow y g p = 0 := by unfold restrictBelow; rw [if_neg hnle]
      have hz : ellLin (restrictBelow y g) q.1 = 0 := ellLin_eq_zero_of_mem_factor hpmem hrb0
      simp only [hadef, hz, norm_zero, zero_mul]
    · obtain ⟨p, hpmem, hle⟩ : ∃ p ∈ q.2.primeFactors, (p : ℝ) ≤ y := by
        by_contra hc
        exact hnr fun p hp hPp => hc ⟨p, hp, hPp⟩
      have hnlt : ¬ (y < (p : ℝ)) := by intro hlt; linarith
      have hra0 : restrictAbove y g p = 0 := by unfold restrictAbove; rw [if_neg hnlt]
      have hz : ellLin (restrictAbove y g) q.2 = 0 := ellLin_eq_zero_of_mem_factor hpmem hra0
      simp only [hbdef, hz, norm_zero, zero_mul, mul_zero]
  have hbridge : (∑ q ∈ S, ‖ellLin (restrictBelow y g) q.1‖ * ‖ellLin (restrictAbove y g) q.2‖
        / (q.2 : ℝ) ^ η) = ∑ q ∈ T, a q.1 * b q.2 := by
    have hcongr : (∑ q ∈ S, ‖ellLin (restrictBelow y g) q.1‖ * ‖ellLin (restrictAbove y g) q.2‖
          / (q.2 : ℝ) ^ η) = ∑ q ∈ S, a q.1 * b q.2 := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [hSdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      have hq2 : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (by omega : 0 < q.2)
      simp only [hadef, hbdef, Real.rpow_neg hq2.le]
      ring
    rw [hcongr]
    exact (Finset.sum_subset hTS hzero).symm
  -- assemble
  rw [hbridge, ← hFsum_eq]
  calc (∑ N ∈ Finset.Icc 1 ⌊x⌋₊, F N)
      ≤ (1 + Real.log 4 + 36) * (x / Real.log x)
          * Real.exp ((∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, F p / (p : ℝ)) + 4) := hHTE
    _ ≤ (1 + Real.log 4 + 36) * (x / Real.log x)
          * (Real.log y * Real.exp (M + Cm / Real.log 8 + 2 * (Real.log 4 + 4) + 4)) :=
        mul_le_mul_of_nonneg_left hexp hCnn
    _ = (1 + Real.log 4 + 36)
          * Real.exp (M + Cm / Real.log 8 + 2 * (Real.log 4 + 4) + 4)
          * (x / Real.log x) * Real.log y := by ring

/-! ### MS-B supply — the `α`-integral `∫₀^η x^{1-α} dα ≤ x/log x` (freeze MS-B-ASM)

The last analytic step of the GHS (2.4) Term-2 bound: after the `k`-partial-summation
(`lambda_partial_alpha`) contributes `x^{1-α}/(1-α)` and the smooth/rough Euler factors are
pulled out, the outer `α`-integral collapses to `x/log x`.  `∫₀^η x^{1-α} dα =
(x - x^{1-η})/log x ≤ x/log x` via FTC with antiderivative `-x^{1-α}/log x`. -/
/-- The `α`-integral of MS-B: for `2 ≤ x`, `∫ α in 0..η, x ^ (1 - α) ≤ x / log x` — the
antiderivative is `-x ^ (1 - α) / log x`, and the endpoint at `η` is dropped. Read once in this
file; no consumer outside it. -/
theorem ms_b_integral_bound {x η : ℝ} (hx : 2 ≤ x) (_hη : 0 ≤ η) :
    (∫ α in (0 : ℝ)..η, x ^ (1 - α)) ≤ x / Real.log x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  set L := Real.log x with hLdef
  have hval : ∀ α : ℝ, x ^ (1 - α) = Real.exp ((1 - α) * L) := by
    intro α; rw [hLdef, Real.rpow_def_of_pos hxpos]; congr 1; ring
  have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) η,
      HasDerivAt (fun α => -(Real.exp ((1 - α) * L) / L)) (x ^ (1 - α)) α := by
    intro α _
    have h1 : HasDerivAt (fun α : ℝ => (1 - α) * L) (-L) α := by
      simpa using ((hasDerivAt_id α).const_sub (1 : ℝ)).mul_const L
    have h2 : HasDerivAt (fun α : ℝ => Real.exp ((1 - α) * L))
        (Real.exp ((1 - α) * L) * (-L)) α := (Real.hasDerivAt_exp _).comp α h1
    have h3 : HasDerivAt (fun α : ℝ => -(Real.exp ((1 - α) * L) / L))
        (-(Real.exp ((1 - α) * L) * (-L) / L)) α := (h2.div_const L).neg
    have hEq : -(Real.exp ((1 - α) * L) * (-L) / L) = x ^ (1 - α) := by
      rw [hval, mul_neg, neg_div, neg_neg, mul_div_assoc, div_self hL.ne', mul_one]
    rw [hEq] at h3
    exact h3
  have hcont : Continuous (fun α : ℝ => x ^ (1 - α)) := by
    have he : (fun α : ℝ => x ^ (1 - α)) = fun α => Real.exp ((1 - α) * L) := funext hval
    rw [he]; exact Real.continuous_exp.comp (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 η),
    ← hval, ← hval]
  have hx1 : x ^ (1 - (0 : ℝ)) = x := by rw [sub_zero, Real.rpow_one]
  have hxη : (0 : ℝ) ≤ x ^ (1 - η) := Real.rpow_nonneg hxpos.le _
  rw [hx1]
  have hrw : -(x ^ (1 - η) / L) - -(x / L) = (x - x ^ (1 - η)) / L := by ring
  rw [hrw, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith [hxη]) (inv_nonneg.mpr hL.le)

/-! ### MS-B supply — the rough Euler factor is an ABSOLUTE constant (freeze MS-B-ASM)

The `n`-side factor `∑_{n≤N} ‖ℓ n‖·n^{-1-2η}` (ℓ the `y`-rough carrier) is `O(1)`, NOT
`O(log y)`: this is the load-bearing correction of the `(log y)²`-vs-`(log y)¹` trap.  The
naive `‖ℓ n‖ ≤ 1` bound would give `∑ n^{-1-2η} ≈ 1 + 1/(2η) = O(log y)`; instead the rough
support (ℓ vanishes on `p ≤ y`) makes the Euler product `∏_{p>y}(1 + ‖ℓ p‖p^{-1-2η})` close
to an absolute constant via `rough_prime_tail`.  Route: `G n = ‖ℓ n‖·n^{-2η}` is
multiplicative, `0 ≤ G ≤ 1`, `G 1 = 1`; `euler_exp_bound` gives `∑ G n/n ≤ exp(∑_{p≤N} G p/p
+ 4)`, and `∑_{p≤N} G p/p = ∑_{y<p≤N} ‖ℓ p‖p^{-1-2η} ≤ ∑_{y<p≤N} p^{-1-η} ≤ 2(log 4 + 4)`. -/
/-- The rough Euler factor of MS-B is an absolute constant: for `g` bounded by `1` on primes and
`8 ≤ y`, `∑ n ∈ Finset.Icc 1 N, ‖ellLin (restrictAbove y g) n‖ * n ^ (-1 - 2 / log y)` is at
most `exp (2 * (log 4 + 4) + 4)`, uniformly in `N` (`euler_exp_bound`, with the prime sum split
at `y` and the rough half by `rough_prime_tail`). Read once in this file; no consumer outside
it. -/
theorem ms_b_rough_factor (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) {y : ℝ}
    (hy : 8 ≤ y) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖ellLin (restrictAbove y g) n‖
        * (n : ℝ) ^ (-1 - 2 * (1 / Real.log y)))
      ≤ Real.exp (2 * (Real.log 4 + 4) + 4) := by
  classical
  have hy1 : (1 : ℝ) < y := by linarith
  have hylog : 0 < Real.log y := Real.log_pos hy1
  set η : ℝ := 1 / Real.log y with hηdef
  have hηpos : 0 < η := by rw [hηdef]; positivity
  set G : ℕ → ℝ := fun n => ‖ellLin (restrictAbove y g) n‖ * (n : ℝ) ^ (-(2 * η)) with hGdef
  -- carrier study for `G`
  have hGone : G 1 = 1 := by
    simp only [hGdef, ellLin_one, norm_one, Nat.cast_one, Real.one_rpow, mul_one]
  have hGnn : ∀ n, 0 ≤ G n := fun n => by
    simp only [hGdef]; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hGle1 : ∀ n, G n ≤ 1 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : ‖ellLin (restrictAbove y g) 0‖ = 0 := by
        rw [show ellLin (restrictAbove y g) 0 = 0 from by simp [ellLin]]; exact norm_zero
      simp only [hGdef, h0, zero_mul]; exact zero_le_one
    · simp only [hGdef]
      have h1 : ‖ellLin (restrictAbove y g) n‖ ≤ 1 :=
        ellLin_norm_le_one (restrictAbove y g) (restrictAbove_norm_le hg) n
      have h2 : (n : ℝ) ^ (-(2 * η)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0) (by linarith [hηpos])
      calc ‖ellLin (restrictAbove y g) n‖ * (n : ℝ) ^ (-(2 * η))
          ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) zero_le_one
        _ = 1 := mul_one 1
  have hGmul : ∀ u v, Nat.Coprime u v → G (u * v) = G u * G v := by
    intro u v huv
    rcases eq_or_ne u 0 with rfl | hu
    · rw [Nat.coprime_zero_left] at huv; subst huv; rw [mul_one, hGone, mul_one]
    rcases eq_or_ne v 0 with rfl | hv
    · rw [Nat.coprime_zero_right] at huv; subst huv; rw [mul_zero, hGone, one_mul]
    · simp only [hGdef]
      rw [ellLin_mul_coprime (restrictAbove y g) hu hv huv, norm_mul, Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity)]
      ring
  -- `∑ ‖ℓ n‖ n^{-1-2η} = ∑ G n / n`
  have hconv : (∑ n ∈ Finset.Icc 1 N, ‖ellLin (restrictAbove y g) n‖
          * (n : ℝ) ^ (-1 - 2 * η))
      = ∑ n ∈ Finset.Icc 1 N, G n / (n : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    simp only [hGdef]
    rw [mul_div_assoc]
    congr 1
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
    congr 1; ring
  rw [hconv]
  -- Euler bound and the prime-sum control
  refine (euler_exp_bound hGnn hGmul hGle1 hGone N).trans ?_
  apply Real.exp_le_exp.mpr
  have hprime : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, G p / (p : ℝ))
      ≤ 2 * (Real.log 4 + 4) := by
    set P : ℕ → Prop := fun p => (p : ℝ) ≤ y with hPdef
    have hsmoothzero : (∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter P, G p / (p : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hple : (p : ℝ) ≤ y := hp.2
      have hra0 : ellLin (restrictAbove y g) p = 0 := by
        apply ellLin_eq_zero_of_mem_factor (p := p)
        · rw [Nat.mem_primeFactors]; exact ⟨hp.1.2, dvd_refl p, hp.1.2.pos.ne'⟩
        · unfold restrictAbove; rw [if_neg (by intro hlt; linarith)]
      simp only [hGdef, hra0, norm_zero, zero_mul, zero_div]
    have hroughle : (∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => ¬ P p),
          G p / (p : ℝ))
        ≤ ∑ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, (p : ℝ) ^ (-1 - η) := by
      calc (∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => ¬ P p), G p / (p : ℝ))
          ≤ ∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => ¬ P p),
              (p : ℝ) ^ (-1 - η) := by
            apply Finset.sum_le_sum
            intro p hp
            simp only [Finset.mem_filter] at hp
            have hpp : p.Prime := hp.1.2
            have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
            have hG2η : G p / (p : ℝ) ≤ (p : ℝ) ^ (-1 - 2 * η) := by
              have hGle : G p ≤ (p : ℝ) ^ (-(2 * η)) := by
                simp only [hGdef]
                calc ‖ellLin (restrictAbove y g) p‖ * (p : ℝ) ^ (-(2 * η))
                    ≤ 1 * (p : ℝ) ^ (-(2 * η)) :=
                      mul_le_mul_of_nonneg_right
                        (ellLin_norm_le_one (restrictAbove y g) (restrictAbove_norm_le hg) p)
                        (Real.rpow_nonneg (by positivity) _)
                  _ = (p : ℝ) ^ (-(2 * η)) := one_mul _
              have hpow : (p : ℝ) ^ (-(2 * η)) / (p : ℝ) = (p : ℝ) ^ (-1 - 2 * η) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp0]; congr 1; ring
              rw [← hpow, div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right hGle (by positivity)
            refine hG2η.trans ?_
            apply Real.rpow_le_rpow_of_exponent_le hp1
            linarith [hηpos]
        _ ≤ ∑ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, (p : ℝ) ^ (-1 - η) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
              obtain ⟨⟨⟨_, hpx⟩, hpp⟩, hnP⟩ := hp
              refine ⟨⟨?_, hpx⟩, hpp⟩
              by_contra h
              exact hnP (le_trans (by exact_mod_cast (not_lt.mp h)) (Nat.floor_le (by linarith)))
            · intro p _ _; exact Real.rpow_nonneg (by positivity) _
    have hrt : (∑ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, (p : ℝ) ^ (-1 - η))
        ≤ 2 * (Real.log 4 + 4) := by
      have := rough_prime_tail (x := (N : ℝ)) hy hηdef
      rwa [Nat.floor_natCast] at this
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 N).filter Nat.Prime) P (fun p => G p / (p : ℝ))
    linarith [hsmoothzero, hroughle, hrt, hsplit]
  linarith [hprime]

/-! ### MS-B supply — the smooth Euler factor carries the single `log y` (freeze MS-B-ASM)

The `m`-side factor `∑_{m≤N} ‖s m‖·m^{α-1}` (s the `y`-smooth carrier) is `O(log y)`,
uniformly for `α ∈ [0, η]`, `η = 1/log y`, `y ≥ 8`.  This is where the ONLY `(log y)¹`
of GHS (2.4) Term-2 lives (the rough factor being `O(1)` absolute, `ms_b_rough_factor`).
Route (freeze): `euler_exp_bound_shifted` at `F = ‖s‖` (1-bounded multiplicative,
`F 1 = 1`); the shifted prime sum truncates at `y` (`s` vanishes on `p > y`) and
linearizes `p^{α-1} = p^{-1}·e^{α log p} ≤ p^{-1} + (e-1)·α·(log p)/p` via the convexity
bound `e^t ≤ 1 + (e-1)t` on `t = α log p ∈ [0,1]` (`α log p ≤ α log y ≤ 1`); Mertens-2
(`mertens_second_sharp`) closes `∑_{p≤y} 1/p ≤ loglog y + O(1)` and Mertens-1
(`mertens_first_upper`) closes `∑_{p≤y}(log p)/p ≤ log y + O(1)`; the shifted `ν≥2` tail
`∑_p p^{2(α-1)}` is absolute (`2(α-1) ≤ -(2-2/log 8) < -1`).  `exp(loglog y + O(1)) =
O(log y)`. -/

/-- **Convexity linearization of `exp` on `[0,1]`.**  For `0 ≤ t ≤ 1`,
`exp t ≤ 1 + (exp 1 − 1)·t`.  The secant bound from `convexOn_exp` at the endpoints
`0, 1` (`exp` convex ⟹ below-chord on `[0,1]`). -/
theorem exp_le_one_add_expm1_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + (Real.exp 1 - 1) * t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, Real.exp_zero, zero_add] at h
  linarith only [h]

/-- **Convergent `p`-series tail at exponent `> 1`.**  For `1 < β` and any `N`,
`∑_{n≤N} n^{-β} ≤ 1 + 1/(β−1)`.  The sum/integral engine
(`sum_range_rpow_neg_le_integral`) with `∫₁ᴺ t^{-β} = (N^{1-β}−1)/(1−β) ≤ 1/(β−1)`. -/
theorem sum_Icc_rpow_neg_le {β : ℝ} (hβ : 1 < β) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-β)) ≤ 1 + 1 / (β - 1) := by
  rcases Nat.eq_zero_or_pos N with h0 | h1
  · subst h0
    have hd : (0 : ℝ) < β - 1 := by linarith
    have hpos : (0 : ℝ) < 1 / (β - 1) := div_pos one_pos hd
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]; linarith
  rw [sum_Icc_one_eq_sum_range (fun n => (n : ℝ) ^ (-β))]
  refine (sum_range_rpow_neg_le_integral (by linarith : (0 : ℝ) ≤ β) h1).trans ?_
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have hint : (∫ t in (1 : ℝ)..(N : ℝ), t ^ (-β)) = ((N : ℝ) ^ (1 - β) - 1) / (1 - β) := by
    rw [integral_rpow (Or.inr ⟨by linarith, by
        rw [Set.uIcc_of_le hN1]; intro h; rw [Set.mem_Icc] at h; linarith [h.1]⟩),
      show (-β + 1 : ℝ) = 1 - β from by ring, Real.one_rpow]
  rw [hint]
  set A := (N : ℝ) ^ (1 - β) with hA
  have hAnn : (0 : ℝ) ≤ A := Real.rpow_nonneg (by positivity) _
  have hd : (0 : ℝ) < β - 1 := by linarith
  have h1β : (1 : ℝ) - β ≠ 0 := by intro h; linarith
  have hβ1 : (β : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hval : (A - 1) / (1 - β) = (1 - A) / (β - 1) := by field_simp; ring
  rw [hval]
  have hfin : (1 - A) / (β - 1) ≤ 1 / (β - 1) := by
    rw [div_le_div_iff₀ hd hd]; nlinarith only [hβ, hAnn]
  linarith [hfin]

/-- **MS-B smooth factor (freeze MS-B-ASM).**  For the corpus smooth carrier
`s = ellLin (restrictBelow y g)`, the shifted `m`-sum is `O(log y)` uniformly for
`α ∈ [0, 1/log y]`, `y ≥ 8`:

  `∑_{m≤N} ‖s m‖·m^{α-1} ≤ C·log y`  (`∃ C`, absolute).

This is the sole `(log y)¹` of GHS (2.4) Term-2. -/
theorem ms_b_smooth_factor (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) :
    ∃ C : ℝ, ∀ (y : ℝ), 8 ≤ y → ∀ (N : ℕ) (α : ℝ), 0 ≤ α → α ≤ 1 / Real.log y →
      (∑ m ∈ Finset.Icc 1 N, ‖ellLin (restrictBelow y g) m‖ * (m : ℝ) ^ (α - 1))
        ≤ C * Real.log y := by
  classical
  obtain ⟨M, Cm, hCm0, hM⟩ := Salt.Mertens.mertens_second_sharp
  -- log 8 > 2  (⟹ 1/log 8 ≤ 1/2 and 2 - 2/log 8 > 1)
  have hexp2lt8 : Real.exp 2 < 8 := by
    exact_mod_cast Salt.Tactic.exp_nat_lt_of_pow_lt 2 (by norm_num)
  have hlog8 : (2 : ℝ) < Real.log 8 := by
    have h2 : Real.log (Real.exp 2) < Real.log 8 := Real.log_lt_log (Real.exp_pos 2) hexp2lt8
    rwa [Real.log_exp] at h2
  have hlog8pos : (0 : ℝ) < Real.log 8 := by linarith
  set β₀ : ℝ := 2 - 2 / Real.log 8 with hβ₀def
  have hβ₀ : (1 : ℝ) < β₀ := by
    rw [hβ₀def]
    have h : 2 / Real.log 8 < 1 := by rw [div_lt_one hlog8pos]; linarith
    linarith
  have he1pos : (1 : ℝ) < Real.exp 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have he10 : (0 : ℝ) ≤ Real.exp 1 - 1 := by linarith
  have hlog44 : (0 : ℝ) ≤ Real.log 4 + 4 := by
    have : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num); linarith
  set C₁ : ℝ := M + Cm / Real.log 8 + (Real.exp 1 - 1)
      + (Real.exp 1 - 1) * (Real.log 4 + 4) / Real.log 8
      + 4 * (1 + 1 / (β₀ - 1)) with hC₁def
  refine ⟨Real.exp C₁, fun y hy N α hα0 hαη => ?_⟩
  have hy1 : (1 : ℝ) < y := by linarith
  have hypos : (0 : ℝ) < y := by linarith
  have hylog : 0 < Real.log y := Real.log_pos hy1
  have hlogy8 : Real.log 8 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hαlog8 : α ≤ 1 / Real.log 8 := le_trans hαη (one_div_le_one_div_of_le hlog8pos hlogy8)
  have hα12 : α ≤ 1 / 2 := by
    have h2 : (1 : ℝ) / Real.log 8 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlog8pos (by norm_num)]; linarith
    linarith [hαlog8, h2]
  have hαlogy : α * Real.log y ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hαη hylog.le
    rwa [one_div, inv_mul_cancel₀ hylog.ne'] at h
  -- carrier study for `F = ‖ellLin (restrictBelow y g)‖`
  have hF0 : ∀ n, (0 : ℝ) ≤ ‖ellLin (restrictBelow y g) n‖ := fun n => norm_nonneg _
  have hF1 : ∀ n, ‖ellLin (restrictBelow y g) n‖ ≤ 1 := fun n =>
    ellLin_norm_le_one (restrictBelow y g) (restrictBelow_norm_le hg) n
  have hFone : ‖ellLin (restrictBelow y g) 1‖ = 1 := by simp only [ellLin_one, norm_one]
  have hFmul : ∀ u v : ℕ, Nat.Coprime u v →
      ‖ellLin (restrictBelow y g) (u * v)‖
        = ‖ellLin (restrictBelow y g) u‖ * ‖ellLin (restrictBelow y g) v‖ := by
    intro u v huv
    rcases eq_or_ne u 0 with rfl | hu
    · rw [Nat.coprime_zero_left] at huv; subst huv; rw [mul_one, ellLin_one, norm_one, mul_one]
    rcases eq_or_ne v 0 with rfl | hv
    · rw [Nat.coprime_zero_right] at huv; subst huv; rw [mul_zero, ellLin_one, norm_one, one_mul]
    · rw [ellLin_mul_coprime (restrictBelow y g) hu hv huv, norm_mul]
  have hEuler := euler_exp_bound_shifted (F := fun n => ‖ellLin (restrictBelow y g) n‖)
    hF0 hFmul hF1 hFone hα0 hα12 N
  -- Part A: the shifted prime sum ≤ loglog y + O(1)
  have hpartA : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ‖ellLin (restrictBelow y g) p‖ * (p : ℝ) ^ (α - 1))
      ≤ Real.log (Real.log y) + M + Cm / Real.log 8 + (Real.exp 1 - 1)
          + (Real.exp 1 - 1) * (Real.log 4 + 4) / Real.log 8 := by
    set P : ℕ → Prop := fun p => (p : ℝ) ≤ y with hPdef
    have hnotP_zero : (∑ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter (fun p => ¬ P p),
        ‖ellLin (restrictBelow y g) p‖ * (p : ℝ) ^ (α - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hpp : p.Prime := hp.1.2
      have hnP : ¬ ((p : ℝ) ≤ y) := hp.2
      have hz : ellLin (restrictBelow y g) p = 0 := by
        rw [ellLin_apply_prime (restrictBelow y g) hpp]
        unfold restrictBelow; rw [if_neg hnP]
      rw [hz, norm_zero, zero_mul]
    set S := ((Finset.Icc 1 N).filter Nat.Prime).filter P with hSdef
    have h8y_nat : 8 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
    have h8y : (8 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h8y_nat
    have hlogfloor_pos : 0 < Real.log (⌊y⌋₊ : ℝ) := Real.log_pos (by linarith)
    -- termwise linearization on the smooth primes
    have hterm : ∀ p ∈ S, ‖ellLin (restrictBelow y g) p‖ * (p : ℝ) ^ (α - 1)
        ≤ 1 / (p : ℝ) + (Real.exp 1 - 1) * α * (Real.log p / (p : ℝ)) := by
      intro p hp
      rw [hSdef, Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨_, hpp⟩, hpP⟩ := hp
      have hple : (p : ℝ) ≤ y := hpP
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hpne : (p : ℝ) ≠ 0 := hp0.ne'
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
      have hlogp0 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg hp1
      have ht0 : 0 ≤ α * Real.log p := mul_nonneg hα0 hlogp0
      have hlogpy : Real.log p ≤ Real.log y := Real.log_le_log hp0 hple
      have ht1 : α * Real.log p ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hlogpy hα0) hαlogy
      have hpα : (p : ℝ) ^ (α - 1) = Real.exp (α * Real.log p) * (p : ℝ)⁻¹ := by
        rw [show (α - 1 : ℝ) = α + (-1) from by ring, Real.rpow_add hp0, Real.rpow_neg_one,
          Real.rpow_def_of_pos hp0, mul_comm (Real.log p) α]
      have hexpbd : Real.exp (α * Real.log p) ≤ 1 + (Real.exp 1 - 1) * (α * Real.log p) :=
        exp_le_one_add_expm1_mul ht0 ht1
      have hnorm1 : ‖ellLin (restrictBelow y g) p‖ ≤ 1 :=
        ellLin_norm_le_one (restrictBelow y g) (restrictBelow_norm_le hg) p
      calc ‖ellLin (restrictBelow y g) p‖ * (p : ℝ) ^ (α - 1)
          ≤ 1 * (p : ℝ) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right hnorm1 (Real.rpow_nonneg hp0.le _)
        _ = (p : ℝ) ^ (α - 1) := one_mul _
        _ = Real.exp (α * Real.log p) * (p : ℝ)⁻¹ := hpα
        _ ≤ (1 + (Real.exp 1 - 1) * (α * Real.log p)) * (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hexpbd (by positivity)
        _ = 1 / (p : ℝ) + (Real.exp 1 - 1) * α * (Real.log p / (p : ℝ)) := by
            field_simp
    -- ∑ 1/p ≤ loglog y + M + Cm/log 8
    have hsum1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Real.log y) + M + Cm / Real.log 8 := by
      have hle2 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ))
          ≤ ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [hSdef] at hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          obtain ⟨⟨_, hpp⟩, hPp⟩ := hp
          have hple : p ≤ ⌊y⌋₊ := Nat.le_floor (show (p : ℝ) ≤ y from hPp)
          exact ⟨by omega, hpp⟩
        · intro p _ _; positivity
      have h2y : 2 ≤ ⌊y⌋₊ := by omega
      have hmert := (abs_le.mp (hM ⌊y⌋₊ h2y)).2
      have hll : Real.log (Real.log (⌊y⌋₊ : ℝ)) ≤ Real.log (Real.log y) := by
        apply Real.log_le_log hlogfloor_pos
        exact Real.log_le_log (by linarith) (Nat.floor_le hypos.le)
      have hcm : Cm / Real.log (⌊y⌋₊ : ℝ) ≤ Cm / Real.log 8 := by
        have hinv : (Real.log (⌊y⌋₊ : ℝ))⁻¹ ≤ (Real.log 8)⁻¹ :=
          inv_anti₀ hlog8pos (Real.log_le_log (by norm_num) h8y)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv hCm0
      linarith [hle2, hmert, hll, hcm]
    -- ∑ (log p)/p ≤ log y + (log 4 + 4)
    have hsum2 : (∑ p ∈ S, Real.log p / (p : ℝ)) ≤ Real.log y + (Real.log 4 + 4) := by
      have hle : (∑ p ∈ S, Real.log p / (p : ℝ))
          ≤ ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, Real.log p / (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [hSdef] at hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          obtain ⟨⟨_, hpp⟩, hPp⟩ := hp
          have hple : p ≤ ⌊y⌋₊ := Nat.le_floor (show (p : ℝ) ≤ y from hPp)
          exact ⟨by omega, hpp⟩
        · intro p hp _
          simp only [Finset.mem_filter, Finset.mem_range] at hp
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)) (by positivity)
      have hmert1 : (∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, Real.log p / (p : ℝ))
          ≤ Real.log y + (Real.log 4 + 4) := by
        have hfloor : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ y)
        have hbase := Salt.Maynard.sum_log_div_prime_le hfloor
        have hfl_pos : (0 : ℝ) < (⌊y⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊y⌋₊)
        have hlog : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
          Real.log_le_log hfl_pos (Nat.floor_le hypos.le)
        linarith [hbase, hlog]
      exact hle.trans hmert1
    -- assemble Part A
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 N).filter Nat.Prime) P
      (fun p => ‖ellLin (restrictBelow y g) p‖ * (p : ℝ) ^ (α - 1))
    have hPsum : (∑ p ∈ S, ‖ellLin (restrictBelow y g) p‖ * (p : ℝ) ^ (α - 1))
        ≤ Real.log (Real.log y) + M + Cm / Real.log 8 + (Real.exp 1 - 1)
            + (Real.exp 1 - 1) * (Real.log 4 + 4) / Real.log 8 := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hstep2 : (Real.exp 1 - 1) * α * (∑ p ∈ S, Real.log p / (p : ℝ))
          ≤ (Real.exp 1 - 1) + (Real.exp 1 - 1) * (Real.log 4 + 4) / Real.log 8 := by
        have hmul : (Real.exp 1 - 1) * α * (∑ p ∈ S, Real.log p / (p : ℝ))
            ≤ (Real.exp 1 - 1) * α * (Real.log y + (Real.log 4 + 4)) :=
          mul_le_mul_of_nonneg_left hsum2 (mul_nonneg he10 hα0)
        have h1 : (Real.exp 1 - 1) * α * Real.log y ≤ (Real.exp 1 - 1) := by
          calc (Real.exp 1 - 1) * α * Real.log y
              = (Real.exp 1 - 1) * (α * Real.log y) := by ring
            _ ≤ (Real.exp 1 - 1) * 1 := mul_le_mul_of_nonneg_left hαlogy he10
            _ = Real.exp 1 - 1 := mul_one _
        have h2 : (Real.exp 1 - 1) * α * (Real.log 4 + 4)
            ≤ (Real.exp 1 - 1) * (Real.log 4 + 4) / Real.log 8 := by
          have hc : (0 : ℝ) ≤ (Real.exp 1 - 1) * (Real.log 4 + 4) := mul_nonneg he10 hlog44
          calc (Real.exp 1 - 1) * α * (Real.log 4 + 4)
              = (Real.exp 1 - 1) * (Real.log 4 + 4) * α := by ring
            _ ≤ (Real.exp 1 - 1) * (Real.log 4 + 4) * (1 / Real.log 8) :=
                mul_le_mul_of_nonneg_left hαlog8 hc
            _ = (Real.exp 1 - 1) * (Real.log 4 + 4) / Real.log 8 := by rw [mul_one_div]
        have hexpand : (Real.exp 1 - 1) * α * (Real.log y + (Real.log 4 + 4))
            = (Real.exp 1 - 1) * α * Real.log y + (Real.exp 1 - 1) * α * (Real.log 4 + 4) := by
          ring
        linarith [hmul, h1, h2, hexpand]
      linarith [hsum1, hstep2]
    linarith [hsplit, hnotP_zero, hPsum]
  -- Part B: the shifted ν≥2 prime tail is absolute
  have hpartB : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ^ (2 * (α - 1)))
      ≤ 1 + 1 / (β₀ - 1) := by
    have h1 : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ^ (2 * (α - 1)))
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ^ (-β₀) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.one_lt.le
      apply Real.rpow_le_rpow_of_exponent_le hp1
      rw [hβ₀def, show (2 : ℝ) / Real.log 8 = 2 * (1 / Real.log 8) from by rw [mul_one_div]]
      linarith [hαlog8]
    have h2 : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ^ (-β₀))
        ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-β₀) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => Real.rpow_nonneg (by positivity) _)
    exact (h1.trans h2).trans (sum_Icc_rpow_neg_le hβ₀ N)
  -- assemble
  have hexp_bound : (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        ‖ellLin (restrictBelow y g) p‖ * (p : ℝ) ^ (α - 1))
        + 4 * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ^ (2 * (α - 1)))
      ≤ Real.log (Real.log y) + C₁ := by
    have hB4 : 4 * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ^ (2 * (α - 1)))
        ≤ 4 * (1 + 1 / (β₀ - 1)) := mul_le_mul_of_nonneg_left hpartB (by norm_num)
    rw [hC₁def]; linarith [hpartA, hB4]
  refine hEuler.trans ?_
  refine (Real.exp_le_exp.mpr hexp_bound).trans ?_
  rw [Real.exp_add, Real.exp_log hylog]
  exact le_of_eq (mul_comm (Real.log y) (Real.exp C₁))

/-! ### MS-B assembly — the triple-sum k-fiber bound (freeze MS-B-ASM)

The heart of the (2.4) Term-2 reindex: fibering the `{(m,k,n) : mkn ≤ X}` sum by
`(m,n)`, the inner `k`-sum is Chebyshev-`Λ` partial-summed to
`3(log4+4)·(X/(mn))^{1-α}`, distributing as `X^{1-α}·m^{α-1}·n^{α-1}` (the `α`
cancels against the rough weight `n^{-(2η+α)}` downstream). -/

/-- **The inner `k`-sum bound.**  For `m, n ≥ 1` and `α ∈ [0, 1/2]`,
`∑_{k : mkn ≤ X} Λ(k)/k^α ≤ 3(log4+4)·X^{1-α}·m^{α-1}·n^{α-1}`.  Route: subset into
`Icc 1 (X/(mn))`, `lambda_partial_alpha`, and `K^{1-α} ≤ (X/(mn))^{1-α}` from
`K·mn ≤ X`.  The `mn > X` (empty-fiber) corner is handled separately. -/
theorem ms_b_ksum_bound {α : ℝ} (hα0 : 0 ≤ α) (hα12 : α ≤ 1 / 2) (X m n : ℕ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k * n ≤ X), (Λ k : ℝ) / (k : ℝ) ^ α)
      ≤ 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α) * (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1) := by
  have hlog44 : (0 : ℝ) ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have hα1 : α < 1 := by linarith
  have h1α : (0 : ℝ) ≤ 1 - α := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by exact_mod_cast Nat.mul_pos hm hn
  have hmn0 : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ) := hmpos.le
  have hRHS0 : (0 : ℝ) ≤ 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α)
      * (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1) := by
    have h3 : (0 : ℝ) ≤ 3 * (Real.log 4 + 4) := by linarith only [hlog44]
    have hX0 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - α) := Real.rpow_nonneg (Nat.cast_nonneg X) _
    have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ (α - 1) := Real.rpow_nonneg (Nat.cast_nonneg m) _
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ (α - 1) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact mul_nonneg (mul_nonneg (mul_nonneg h3 hX0) hm0) hn0
  by_cases hmnX : m * n ≤ X
  · -- `m*n ≤ X`: the fiber is `Icc 1 (X/(mn))` with `K = X/(mn) ≥ 1`
    set K := X / (m * n) with hKdef
    have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
    have hK1 : 1 ≤ K := (Nat.one_le_div_iff hmn_pos).mpr hmnX
    have hKR1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hsubset : (Finset.Icc 1 X).filter (fun k => m * k * n ≤ X) ⊆ Finset.Icc 1 K := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, _⟩, hmkn⟩ := hk
      rw [Finset.mem_Icc]
      refine ⟨hk1, ?_⟩
      rw [hKdef, Nat.le_div_iff_mul_le hmn_pos]
      calc k * (m * n) = m * k * n := by ring
        _ ≤ X := hmkn
    have hsum_le : (∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k * n ≤ X), (Λ k : ℝ) / (k : ℝ) ^ α)
        ≤ ∑ k ∈ Finset.Icc 1 K, (Λ k : ℝ) / (k : ℝ) ^ α :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun k _ _ => div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _))
    have hpartial : (∑ k ∈ Finset.Icc 1 K, (Λ k : ℝ) / (k : ℝ) ^ α)
        ≤ (Real.log 4 + 4) * (1 + (K : ℝ) ^ (1 - α) / (1 - α)) := by
      rw [sum_Icc_one_eq_sum_range (fun k => (Λ k : ℝ) / (k : ℝ) ^ α)]
      exact lambda_partial_alpha hα0 hα1 K
    have hK1α : (1 : ℝ) ≤ (K : ℝ) ^ (1 - α) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (1 - α) := (Real.one_rpow _).symm
        _ ≤ (K : ℝ) ^ (1 - α) := Real.rpow_le_rpow zero_le_one hKR1 h1α
    have hinv2 : 1 / (1 - α) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - α)]; linarith
    have hle3 : (Real.log 4 + 4) * (1 + (K : ℝ) ^ (1 - α) / (1 - α))
        ≤ 3 * (Real.log 4 + 4) * (K : ℝ) ^ (1 - α) := by
      have hbr : 1 + (K : ℝ) ^ (1 - α) / (1 - α) ≤ 3 * (K : ℝ) ^ (1 - α) := by
        rw [show (K : ℝ) ^ (1 - α) / (1 - α) = (K : ℝ) ^ (1 - α) * (1 / (1 - α)) from by
          rw [mul_one_div]]
        linarith only [hK1α, mul_le_mul_of_nonneg_left hinv2 (Real.rpow_nonneg hK0 (1 - α))]
      calc (Real.log 4 + 4) * (1 + (K : ℝ) ^ (1 - α) / (1 - α))
          ≤ (Real.log 4 + 4) * (3 * (K : ℝ) ^ (1 - α)) := mul_le_mul_of_nonneg_left hbr hlog44
        _ = 3 * (Real.log 4 + 4) * (K : ℝ) ^ (1 - α) := by ring
    have hKmn : (K : ℝ) * ((m : ℝ) * (n : ℝ)) ≤ (X : ℝ) := by
      have hle : K * (m * n) ≤ X := Nat.div_mul_le_self X (m * n)
      calc (K : ℝ) * ((m : ℝ) * (n : ℝ)) = ((K * (m * n) : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (X : ℝ) := by exact_mod_cast hle
    have hmnrpow_pos : (0 : ℝ) < ((m : ℝ) * (n : ℝ)) ^ (1 - α) := Real.rpow_pos_of_pos hmpos _
    have hKle : (K : ℝ) ^ (1 - α)
        ≤ (X : ℝ) ^ (1 - α) * (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1) := by
      have hmn_eq : (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1) = ((m : ℝ) * (n : ℝ)) ^ (α - 1) :=
        (Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)).symm
      rw [mul_assoc, hmn_eq, show (α - 1 : ℝ) = -(1 - α) from by ring, Real.rpow_neg hmn0,
        ← div_eq_mul_inv, le_div_iff₀ hmnrpow_pos, ← Real.mul_rpow hK0 hmn0]
      exact Real.rpow_le_rpow (by positivity) hKmn h1α
    calc (∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k * n ≤ X), (Λ k : ℝ) / (k : ℝ) ^ α)
        ≤ ∑ k ∈ Finset.Icc 1 K, (Λ k : ℝ) / (k : ℝ) ^ α := hsum_le
      _ ≤ (Real.log 4 + 4) * (1 + (K : ℝ) ^ (1 - α) / (1 - α)) := hpartial
      _ ≤ 3 * (Real.log 4 + 4) * (K : ℝ) ^ (1 - α) := hle3
      _ ≤ 3 * (Real.log 4 + 4) * ((X : ℝ) ^ (1 - α) * (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hKle (by linarith only [hlog44])
      _ = 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α) * (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1) := by
          ring
  · -- `m*n > X`: the fiber is empty
    have hempty : (Finset.Icc 1 X).filter (fun k => m * k * n ≤ X) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk
      rw [Finset.mem_Icc] at hk
      have h1 : m * n ≤ m * k * n := by
        calc m * n = m * 1 * n := by ring
          _ ≤ m * k * n := by gcongr; exact hk.1
      omega
    rw [hempty, Finset.sum_empty]
    exact hRHS0

/-- **MS-B (FROZEN, freeze §FROZEN TARGETS).**  Term 2 of GHS (2.4): for the corpus
carriers `s = ellLin (restrictBelow y g)`, `ℓ = ellLin (restrictAbove y g)`,
`Λ_ℓ = lambdaLin (restrictAbove y g)`, and `η = 1/log y`,

  `∫₀^η ∑_{mkn ≤ x} ‖s m‖·(‖Λ_ℓ k‖/k^α)·‖ℓ n‖/n^{2η+α} dα ≤ C_B·(x/log x)·log y`

uniformly on `8 ≤ y ≤ x` (`∃ C_B`).  Route (freeze MS-B-ASM): fiber the triple sum
by `(m,n)`; the inner `k`-sum is `ms_b_ksum_bound` (`3(log4+4)·X^{1-α}·m^{α-1}·n^{α-1}`);
the `α` cancels on the rough side (`n^{α-1}/n^{2η+α} = n^{-1-2η}`); the `(m,n)`-grid
decouples into `ms_b_smooth_factor` (`≤ C_s·log y`) times `ms_b_rough_factor`
(`≤ C_r`, absolute — the `(log y)²` trap dissolved); finally
`∫₀^η x^{1-α} dα ≤ x/log x` (`ms_b_integral_bound`). -/
theorem mult_shiu_MS_B (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) :
    ∃ C_B : ℝ, ∀ (x y : ℝ), 8 ≤ y → y ≤ x →
      (∫ α in (0 : ℝ)..(1 / Real.log y),
          ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
              (fun q => q.1 * q.2.1 * q.2.2 ≤ ⌊x⌋₊),
            ‖ellLin (restrictBelow y g) q.1‖
              * (‖lambdaLin (restrictAbove y g) q.2.1‖ / (q.2.1 : ℝ) ^ α)
              * ‖ellLin (restrictAbove y g) q.2.2‖ / (q.2.2 : ℝ) ^ (2 * (1 / Real.log y) + α))
        ≤ C_B * (x / Real.log x) * Real.log y := by
  classical
  obtain ⟨C_s, hC_s⟩ := ms_b_smooth_factor g hg
  refine ⟨3 * (Real.log 4 + 4) * C_s * Real.exp (2 * (Real.log 4 + 4) + 4),
      fun x y hy hyx => ?_⟩
  set C_r : ℝ := Real.exp (2 * (Real.log 4 + 4) + 4) with hCrdef
  have hCr0 : (0 : ℝ) ≤ C_r := (Real.exp_pos _).le
  have hlog44 : (0 : ℝ) ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  -- y / x facts
  have hy1 : (1 : ℝ) < y := by linarith
  have hypos : (0 : ℝ) < y := by linarith
  have hylog : 0 < Real.log y := Real.log_pos hy1
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog8pos : (0 : ℝ) < Real.log 8 := Real.log_pos (by norm_num)
  have hlog8ge2 : (2 : ℝ) < Real.log 8 := by
    have hexp2lt8 : Real.exp 2 < 8 := by
      exact_mod_cast Salt.Tactic.exp_nat_lt_of_pow_lt 2 (by norm_num)
    have h2 : Real.log (Real.exp 2) < Real.log 8 := Real.log_lt_log (Real.exp_pos 2) hexp2lt8
    rwa [Real.log_exp] at h2
  have hlogy8 : Real.log 8 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  set X : ℕ := ⌊x⌋₊ with hXdef
  set η : ℝ := 1 / Real.log y with hηdef
  have hη0 : (0 : ℝ) ≤ η := by rw [hηdef]; positivity
  have hη12 : η ≤ 1 / 2 := by
    have h1 : η ≤ 1 / Real.log 8 := by
      rw [hηdef]; exact one_div_le_one_div_of_le hlog8pos hlogy8
    have h2 : (1 : ℝ) / Real.log 8 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hlog8pos (by norm_num)]; linarith
    linarith
  have hXlex : (X : ℝ) ≤ x := by rw [hXdef]; exact Nat.floor_le hxpos.le
  -- C_s · log y ≥ 0 (via the empty smooth sum)
  have hcoeff_part : (0 : ℝ) ≤ C_s * Real.log y := by
    have h := hC_s y hy 0 0 le_rfl (div_nonneg zero_le_one hylog.le)
    simpa using h
  have hcoeff0 : (0 : ℝ) ≤ 3 * (Real.log 4 + 4) * (C_s * Real.log y) * C_r :=
    mul_nonneg (mul_nonneg (by linarith only [hlog44]) hcoeff_part) hCr0
  -- ENGINE: pointwise integrand bound
  have hpoint : ∀ α ∈ Set.Icc (0 : ℝ) η,
      (∑ q ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
          (fun q => q.1 * q.2.1 * q.2.2 ≤ X),
        ‖ellLin (restrictBelow y g) q.1‖
          * (‖lambdaLin (restrictAbove y g) q.2.1‖ / (q.2.1 : ℝ) ^ α)
          * ‖ellLin (restrictAbove y g) q.2.2‖ / (q.2.2 : ℝ) ^ (2 * η + α))
        ≤ 3 * (Real.log 4 + 4) * (C_s * Real.log y) * C_r * x ^ (1 - α) := by
    intro α hαmem
    rw [Set.mem_Icc] at hαmem
    obtain ⟨hα0, hαη⟩ := hαmem
    have hα12 : α ≤ 1 / 2 := le_trans hαη hη12
    have hαlogy : α ≤ 1 / Real.log y := hηdef ▸ hαη
    have h1α : (0 : ℝ) ≤ 1 - α := by linarith
    -- reindex the triple sum
    have hΦeq : (∑ q ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
            (fun q => q.1 * q.2.1 * q.2.2 ≤ X),
          ‖ellLin (restrictBelow y g) q.1‖
            * (‖lambdaLin (restrictAbove y g) q.2.1‖ / (q.2.1 : ℝ) ^ α)
            * ‖ellLin (restrictAbove y g) q.2.2‖ / (q.2.2 : ℝ) ^ (2 * η + α))
        = ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 X,
            (if m * k * n ≤ X then
              ‖ellLin (restrictBelow y g) m‖
                * (‖lambdaLin (restrictAbove y g) k‖ / (k : ℝ) ^ α)
                * ‖ellLin (restrictAbove y g) n‖ / (n : ℝ) ^ (2 * η + α) else 0) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_product, Finset.sum_comm]
    rw [hΦeq]
    refine le_trans (b := ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
        3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α)
          * (‖ellLin (restrictBelow y g) m‖ * (m : ℝ) ^ (α - 1))
          * (‖ellLin (restrictAbove y g) n‖ * (n : ℝ) ^ (-1 - 2 * η)))
      (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_) ?_
    · -- inner (m,n) bound
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hCmn0 : (0 : ℝ) ≤ ‖ellLin (restrictBelow y g) m‖
          * ‖ellLin (restrictAbove y g) n‖ / (n : ℝ) ^ (2 * η + α) := by positivity
      have hkey : (∑ k ∈ Finset.Icc 1 X,
            (if m * k * n ≤ X then
              ‖ellLin (restrictBelow y g) m‖
                * (‖lambdaLin (restrictAbove y g) k‖ / (k : ℝ) ^ α)
                * ‖ellLin (restrictAbove y g) n‖ / (n : ℝ) ^ (2 * η + α) else 0))
          = (‖ellLin (restrictBelow y g) m‖ * ‖ellLin (restrictAbove y g) n‖
              / (n : ℝ) ^ (2 * η + α))
            * ∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k * n ≤ X),
                (‖lambdaLin (restrictAbove y g) k‖ / (k : ℝ) ^ α) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hc : m * k * n ≤ X
        · rw [if_pos hc, if_pos hc]; ring
        · rw [if_neg hc, if_neg hc]
      rw [hkey]
      have hkbound : (∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k * n ≤ X),
            (‖lambdaLin (restrictAbove y g) k‖ / (k : ℝ) ^ α))
          ≤ 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α) * (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1) := by
        refine le_trans (Finset.sum_le_sum fun k hk => ?_)
          (ms_b_ksum_bound hα0 hα12 X m n hm1 hn1)
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hd0 : (0 : ℝ) < (k : ℝ) ^ α := Real.rpow_pos_of_pos hkpos α
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (lambdaLin_norm_le (restrictAbove y g) (restrictAbove_norm_le hg) k)
          (inv_nonneg.mpr hd0.le)
      have hncancel : (n : ℝ) ^ (α - 1) / (n : ℝ) ^ (2 * η + α) = (n : ℝ) ^ (-1 - 2 * η) := by
        rw [← Real.rpow_sub hn0, show (α - 1) - (2 * η + α) = -1 - 2 * η from by ring]
      calc (‖ellLin (restrictBelow y g) m‖ * ‖ellLin (restrictAbove y g) n‖
              / (n : ℝ) ^ (2 * η + α))
            * (∑ k ∈ (Finset.Icc 1 X).filter (fun k => m * k * n ≤ X),
                (‖lambdaLin (restrictAbove y g) k‖ / (k : ℝ) ^ α))
          ≤ (‖ellLin (restrictBelow y g) m‖ * ‖ellLin (restrictAbove y g) n‖
              / (n : ℝ) ^ (2 * η + α))
            * (3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α) * (m : ℝ) ^ (α - 1) * (n : ℝ) ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left hkbound hCmn0
        _ = 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α)
              * (‖ellLin (restrictBelow y g) m‖ * (m : ℝ) ^ (α - 1))
              * (‖ellLin (restrictAbove y g) n‖
                  * ((n : ℝ) ^ (α - 1) / (n : ℝ) ^ (2 * η + α))) := by ring
        _ = 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α)
              * (‖ellLin (restrictBelow y g) m‖ * (m : ℝ) ^ (α - 1))
              * (‖ellLin (restrictAbove y g) n‖ * (n : ℝ) ^ (-1 - 2 * η)) := by rw [hncancel]
    · -- decouple the (m,n)-grid and cash the smooth × rough factors
      have hfactor : (∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X,
            3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α)
              * (‖ellLin (restrictBelow y g) m‖ * (m : ℝ) ^ (α - 1))
              * (‖ellLin (restrictAbove y g) n‖ * (n : ℝ) ^ (-1 - 2 * η)))
          = 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α)
              * ((∑ m ∈ Finset.Icc 1 X, ‖ellLin (restrictBelow y g) m‖ * (m : ℝ) ^ (α - 1))
                * (∑ n ∈ Finset.Icc 1 X,
                    ‖ellLin (restrictAbove y g) n‖ * (n : ℝ) ^ (-1 - 2 * η))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [hfactor]
      have hsmooth := hC_s y hy X α hα0 hαlogy
      have hrough := ms_b_rough_factor g hg hy X
      rw [← hηdef, ← hCrdef] at hrough
      have hSA0 : (0 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 X,
          ‖ellLin (restrictBelow y g) m‖ * (m : ℝ) ^ (α - 1) :=
        Finset.sum_nonneg (fun m _ => by positivity)
      have hSD0 : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X,
          ‖ellLin (restrictAbove y g) n‖ * (n : ℝ) ^ (-1 - 2 * η) :=
        Finset.sum_nonneg (fun n _ => by positivity)
      have h3lognn : (0 : ℝ) ≤ 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α) :=
        mul_nonneg (by linarith only [hlog44]) (Real.rpow_nonneg (Nat.cast_nonneg X) _)
      have hXx : (X : ℝ) ^ (1 - α) ≤ x ^ (1 - α) :=
        Real.rpow_le_rpow (Nat.cast_nonneg X) hXlex h1α
      calc 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α)
              * ((∑ m ∈ Finset.Icc 1 X, ‖ellLin (restrictBelow y g) m‖ * (m : ℝ) ^ (α - 1))
                * (∑ n ∈ Finset.Icc 1 X, ‖ellLin (restrictAbove y g) n‖ * (n : ℝ) ^ (-1 - 2 * η)))
            ≤ 3 * (Real.log 4 + 4) * (X : ℝ) ^ (1 - α) * ((C_s * Real.log y) * C_r) := by
              apply mul_le_mul_of_nonneg_left _ h3lognn
              exact mul_le_mul hsmooth hrough hSD0 (le_trans hSA0 hsmooth)
          _ = 3 * (Real.log 4 + 4) * (C_s * Real.log y) * C_r * (X : ℝ) ^ (1 - α) := by ring
          _ ≤ 3 * (Real.log 4 + 4) * (C_s * Real.log y) * C_r * x ^ (1 - α) :=
              mul_le_mul_of_nonneg_left hXx hcoeff0
  -- continuity / integrability
  have hcont_rpow0 : ∀ j : ℕ, 1 ≤ j → Continuous (fun α : ℝ => (j : ℝ) ^ α) := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have heq : (fun α : ℝ => (j : ℝ) ^ α) = fun α => Real.exp (Real.log j * α) := by
      funext α; rw [Real.rpow_def_of_pos hjpos]
    rw [heq]; exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hΦ_cont : Continuous (fun α : ℝ =>
      ∑ q ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
          (fun q => q.1 * q.2.1 * q.2.2 ≤ X),
        ‖ellLin (restrictBelow y g) q.1‖
          * (‖lambdaLin (restrictAbove y g) q.2.1‖ / (q.2.1 : ℝ) ^ α)
          * ‖ellLin (restrictAbove y g) q.2.2‖ / (q.2.2 : ℝ) ^ (2 * η + α)) := by
    apply continuous_finsetSum
    intro q hq
    have hmem := Finset.mem_filter.mp hq
    have hk1 : 1 ≤ q.2.1 :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem.1).2).1).1
    have hn1 : 1 ≤ q.2.2 :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem.1).2).2).1
    have hkpos : (0 : ℝ) < (q.2.1 : ℝ) := by exact_mod_cast (by omega : 0 < q.2.1)
    have hnpos : (0 : ℝ) < (q.2.2 : ℝ) := by exact_mod_cast (by omega : 0 < q.2.2)
    have hck : Continuous (fun α : ℝ => (q.2.1 : ℝ) ^ α) := hcont_rpow0 _ hk1
    have hcn : Continuous (fun α : ℝ => (q.2.2 : ℝ) ^ (2 * η + α)) := by
      have heq : (fun α : ℝ => (q.2.2 : ℝ) ^ (2 * η + α))
          = fun α => (q.2.2 : ℝ) ^ (2 * η) * (q.2.2 : ℝ) ^ α := by
        funext α; rw [← Real.rpow_add hnpos]
      rw [heq]; exact continuous_const.mul (hcont_rpow0 _ hn1)
    exact Continuous.div
      ((continuous_const.mul
        (Continuous.div continuous_const hck (fun α => (Real.rpow_pos_of_pos hkpos α).ne'))).mul
        continuous_const) hcn (fun α => (Real.rpow_pos_of_pos hnpos _).ne')
  have hcont_x : Continuous (fun α : ℝ => x ^ (1 - α)) := by
    have heq : (fun α : ℝ => x ^ (1 - α)) = fun α => Real.exp (Real.log x * (1 - α)) := by
      funext α; rw [Real.rpow_def_of_pos hxpos]
    rw [heq]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hbd_int : IntervalIntegrable
      (fun α => 3 * (Real.log 4 + 4) * (C_s * Real.log y) * C_r * x ^ (1 - α))
      MeasureTheory.volume 0 η :=
    (continuous_const.mul hcont_x).intervalIntegrable 0 η
  -- integrate the pointwise bound
  calc (∫ α in (0 : ℝ)..η,
          ∑ q ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
              (fun q => q.1 * q.2.1 * q.2.2 ≤ X),
            ‖ellLin (restrictBelow y g) q.1‖
              * (‖lambdaLin (restrictAbove y g) q.2.1‖ / (q.2.1 : ℝ) ^ α)
              * ‖ellLin (restrictAbove y g) q.2.2‖ / (q.2.2 : ℝ) ^ (2 * η + α))
        ≤ ∫ α in (0 : ℝ)..η, 3 * (Real.log 4 + 4) * (C_s * Real.log y) * C_r * x ^ (1 - α) :=
        intervalIntegral.integral_mono_on hη0 (hΦ_cont.intervalIntegrable 0 η) hbd_int hpoint
      _ = 3 * (Real.log 4 + 4) * (C_s * Real.log y) * C_r * ∫ α in (0 : ℝ)..η, x ^ (1 - α) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ 3 * (Real.log 4 + 4) * (C_s * Real.log y) * C_r * (x / Real.log x) :=
        mul_le_mul_of_nonneg_left (ms_b_integral_bound hx2 hη0) hcoeff0
      _ = 3 * (Real.log 4 + 4) * C_s * C_r * (x / Real.log x) * Real.log y := by ring

/-! ### MS-EXIT — the packaged `hfactor` secondary-term bound (GHS (2.4) at `κ = 1`) -/

/-- **MS-EXIT (freeze §FROZEN TARGETS).**  The GHS-(2.4) secondary-term discharge at
`κ = 1`: the sum of MS-A (Term 1) and MS-B (Term 2) is `O((x/log x)·log y)` uniformly on
`8 ≤ y ≤ x`.  This is exactly the shape `hfactor`'s error budget `E` consumes in
`prop21_analog` (`HalaszRepAsm.lean:471`), which accepts `E` as an arbitrary real bound —
so landing this `∃ C_E` retires the "Shiu/Lemma-2.4 secondary term `O(X/log X·(log y)^κ)`"
residual of the representation route.  Assembled directly from `mult_shiu_MS_A` and
`mult_shiu_MS_B`. -/
theorem mult_shiu_MS_EXIT (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ 1) :
    ∃ C_E : ℝ, ∀ (x y : ℝ), 8 ≤ y → y ≤ x →
      (∑ q ∈ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter (fun q => q.1 * q.2 ≤ ⌊x⌋₊),
            ‖ellLin (restrictBelow y g) q.1‖ * ‖ellLin (restrictAbove y g) q.2‖
              / (q.2 : ℝ) ^ (1 / Real.log y))
          + (∫ α in (0 : ℝ)..(1 / Real.log y),
              ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
                  (fun q => q.1 * q.2.1 * q.2.2 ≤ ⌊x⌋₊),
                ‖ellLin (restrictBelow y g) q.1‖
                  * (‖lambdaLin (restrictAbove y g) q.2.1‖ / (q.2.1 : ℝ) ^ α)
                  * ‖ellLin (restrictAbove y g) q.2.2‖ / (q.2.2 : ℝ) ^ (2 * (1 / Real.log y) + α))
        ≤ C_E * (x / Real.log x) * Real.log y := by
  obtain ⟨C_A, hA⟩ := mult_shiu_MS_A g hg
  obtain ⟨C_B, hB⟩ := mult_shiu_MS_B g hg
  refine ⟨C_A + C_B, fun x y hy hyx => ?_⟩
  have hexpand : (C_A + C_B) * (x / Real.log x) * Real.log y
      = C_A * (x / Real.log x) * Real.log y + C_B * (x / Real.log x) * Real.log y := by ring
  rw [hexpand]
  exact add_le_add (hA x y hy hyx) (hB x y hy hyx)

end Salt.MR
