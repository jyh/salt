/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Certs.ArithmeticLargeSieve
import Salt.Certs.BlindWeights
import Salt.Certs.FlatTower
import Salt.Certs.FundamentalLemma
import Salt.Certs.HilbertInequality
import Salt.Certs.LinearSieve
import Salt.Certs.Moebius
import Salt.Certs.NotPretentious
import Salt.Certs.ParityWall
import Salt.Certs.PrimesInProgressions
import Salt.Certs.SignTransfer
import Salt.Certs.TwinPrimes
import Salt.Certs.TwinRatio
import Salt.Certs.TwistedTwinSum
import Salt.Certs.WeightNoGo

/-!
# Witnesses — the readable forms applied at points where their hypotheses hold

A theorem whose hypotheses can never all hold says nothing, and the kernel accepts it like any
other. For each certificate of `Salt/Certs/` listed here that has a hypothesis, this file applies it
once at a point where every hypothesis is met, so the kernel has checked that the hypotheses can
hold together. The points are chosen to be easy, not to be interesting: read the certificates for
what the theorems say.

**Not here:** `cert_gaps_le_twelve`, `cert_gaps_le_twelve_of_level`, `cert_bounded_gaps_of_half`,
`cert_twins_of_asymptotic`, `cert_no_siegel_zeros_of_zeros_away` and `cert_dichotomy`. Each assumes
a statement that is open, or that this library does not have, so it cannot be applied here;
`scripts/vacuity/DECLARED-UNUSED.tsv` says which statement.
-/

namespace Salt.Certs

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate

/-! ## Weights with signs, at Liouville's function -/

private theorem liouville_weight :
    (∀ n : ℕ, 1 ≤ n → (liouville n : ℝ) = 1 ∨ (liouville n : ℝ) = -1) ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (liouville (m * n) : ℝ) = liouville m * liouville n :=
  (cert_sign_weight_iff fun n => (liouville n : ℝ)).mp
    ⟨Salt.Entropy.Chowla.liouville_pmNormalized, Salt.Entropy.Chowla.liouville_pairCollapse⟩

private theorem liouville_two : (liouville 2 : ℝ) = -1 := by
  rw [liouville_apply two_ne_zero, cardFactors_apply_prime Nat.prime_two]
  norm_num

/-- `cert_blind_iff_one` at Liouville's function: it takes the value `-1`, so it is not blind. -/
theorem cert_blind_iff_one_witness :
    ¬ ∀ m n : ℕ, (m.Prime ∧ (m + 2).Prime) → ¬ (n.Prime ∧ (n + 2).Prime) → 1 ≤ n →
      (liouville m : ℝ) * liouville (m + 2) = liouville n * liouville (n + 2) := by
  intro h
  have h2 : (liouville 2 : ℝ) = 1 :=
    (cert_blind_iff_one (fun n => (liouville n : ℝ)) liouville_weight.1 liouville_weight.2).mp h 2
      one_le_two
  rw [liouville_two] at h2
  norm_num at h2

/-- `cert_one_minus_sign_iff` at Liouville's function, whose value at `2` is `-1`. -/
theorem cert_one_minus_sign_iff_witness :
    ∃ m n : ℕ, (m.Prime ∧ (m + 2).Prime) ∧ ¬ (n.Prime ∧ (n + 2).Prime) ∧ 1 ≤ n ∧
      (liouville m : ℝ) * liouville (m + 2) ≠ liouville n * liouville (n + 2) :=
  (cert_one_minus_sign_iff (fun n => (liouville n : ℝ)) liouville_weight.1 liouville_weight.2).mp
    ⟨2, one_le_two, liouville_two⟩

/-- `cert_sign_transfer` at Liouville's function. By `cert_sign_transfer_liouville` the two sides
are equal there. -/
theorem cert_sign_transfer_witness (A : Finset ℕ) :
    ∑ n ∈ A, Λ n * Λ (n + 2)
      ≤ ∑ n ∈ A,
          (∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 * (liouville d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
            * (∑ d ∈ (n + 2).divisors, (μ d : ℝ) ^ 2 * (liouville d : ℝ)
              * Real.log (((n + 2) / d : ℕ) : ℝ)) :=
  cert_sign_transfer (fun n => (liouville n : ℝ))
    (by simp only [liouville_apply_one, Int.cast_one])
    (fun a b => by simp only [liouville_apply_mul, Int.cast_mul])
    (fun p hp => liouville_weight.1 p hp.one_le) A

/-- `cert_liouville_away_from_twists_rate` at `Q = 1`, `ε = 1/8`. -/
theorem cert_liouville_away_from_twists_rate_witness :
    ∃ x₀ : ℝ, ∀ x t : ℝ, x₀ ≤ x → |t| ≤ 1 * x →
      (1 / 4 - 1 / 8) * Real.log (Real.log x)
        ≤ ∑ p ∈ Icc 1 ⌊x⌋₊ with p.Prime,
            ‖(liouville p : ℂ) - (p : ℂ) ^ (t * Complex.I)‖ ^ 2 / 2 / p :=
  cert_liouville_away_from_twists_rate 1 (1 / 8) le_rfl (by norm_num)

/-! ## The parity wall -/

open Classical in
/-- `cert_parity_wall` at `A = 1`. -/
theorem cert_parity_wall_witness :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
      ∀ B : ℝ, B = Nat.sqrt x + C * x * (1 + Real.log x) / Real.log x ^ (1 : ℝ) →
      ∀ E : Finset ℕ → (ℕ → ℝ) → ℝ,
        (∀ S a, E S a = ∑ d ∈ Ico 1 (Nat.sqrt x) with Squarefree d,
          |∑ n ∈ S with d ∣ n, a n - x / d|) →
      ∀ Φ : Finset ℕ → (ℕ → ℝ) → ℝ,
        (∀ S a, (∀ n, 0 ≤ a n) →
          Φ S a ≤ ∑ n ∈ S with ∀ p : ℕ, p.Prime → p ≤ Nat.sqrt x → ¬ p ∣ n, a n) →
        (∀ S a T b, (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) → E S a ≤ B → E T b ≤ B →
          |Φ S a - Φ T b| ≤ 2 * B) →
        Φ (Icc 1 x) (fun n => 1 - (liouville n : ℝ)) ≤ 2 + 2 * B :=
  cert_parity_wall 1 one_pos

open Classical in
/-- `cert_parity_wall_count` at `x = 100`. -/
theorem cert_parity_wall_count_witness :
    ∑ n ∈ Icc 1 100 with ∀ p : ℕ, p.Prime → p ≤ Nat.sqrt 100 → ¬ p ∣ n, (1 - (liouville n : ℝ))
      = 2 * ((Nat.primeCounting 100 : ℝ) - Nat.primeCounting (Nat.sqrt 100)) :=
  cert_parity_wall_count 100 (by norm_num)

/-- `cert_parity_wall_fixed_level` at `D = 2`, `c = 1` and the rule `Φ = 0`, which meets both of its
conditions. -/
theorem cert_parity_wall_fixed_level_witness (N : ℕ) :
    ∃ x ≥ N, (0 : ℝ) < 1 * ((Nat.primeCounting x : ℝ) - Nat.primeCounting (Nat.sqrt x)) :=
  cert_parity_wall_fixed_level 2 le_rfl _ (fun _ _ _ => rfl) (fun _ _ _ => 0)
    (fun _ _ _ ha => Finset.sum_nonneg fun n _ => ha n)
    (fun _ _ _ _ _ _ _ => by
      simp only [sub_self, abs_zero]
      exact mul_nonneg zero_le_two
        (le_max_of_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
    1 one_pos N

/-! ## Primes in progressions, and the twin primes -/

/-- `cert_bombieri_vinogradov` at `A = 1`. -/
theorem cert_bombieri_vinogradov_witness :
    ∃ B C : ℝ, 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, (a q).Coprime q) →
      ∑ q ∈ Icc 1 ⌊√(x : ℝ) / Real.log x ^ B⌋₊,
          |(#{p ∈ Icc 1 x | p.Prime ∧ p ≡ a q [MOD q]} : ℝ)
            - (Nat.primeCounting x : ℝ) / q.totient|
        ≤ C * x / Real.log x ^ (1 : ℝ) :=
  cert_bombieri_vinogradov 1 one_pos

/-- `cert_bombieri_vinogradov_max` at `A = 1`. -/
theorem cert_bombieri_vinogradov_max_witness :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y a : ℕ → ℕ,
      (∀ q, y q ≤ x) → (∀ q, (a q).Coprime q) →
      ∑ q ∈ Icc 1 ⌊√(x : ℝ) / Real.log x ^ B⌋₊,
          |(#{p ∈ Icc 1 (y q) | p.Prime ∧ p ≡ a q [MOD q]} : ℝ)
            - (Nat.primeCounting (y q) : ℝ) / q.totient|
        ≤ C * x / Real.log x ^ (1 : ℝ) :=
  cert_bombieri_vinogradov_max 1 one_pos

/-- `cert_bombieri_vinogradov_psi` at `A = 1`. -/
theorem cert_bombieri_vinogradov_psi_witness :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y a : ℕ → ℕ,
      (∀ q, y q ≤ x) → (∀ q, (a q).Coprime q) →
      ∑ q ∈ Icc 1 ⌊√(x : ℝ) / Real.log x ^ B⌋₊,
          |(∑ n ∈ Icc 1 (y q) with n ≡ a q [MOD q], Λ n) - (y q : ℝ) / q.totient|
        ≤ C * x / Real.log x ^ (1 : ℝ) :=
  cert_bombieri_vinogradov_psi 1 one_pos

/-- `cert_variance_in_progressions` at `x = Q = N + 2`, for every `N`. -/
theorem cert_variance_in_progressions_witness (N : ℕ) :
    ∑ q ∈ Icc 1 (N + 2), ∑ a ∈ range q with q.Coprime a,
        ((∑ n ∈ Icc 1 (N + 2) with n ≡ a [MOD q], Λ n)
          - (∑ n ∈ Icc 1 (N + 2) with n.Coprime q, Λ n) / q.totient) ^ 2
      ≤ 6000 * (((N + 2 : ℕ) : ℝ) * (N + 2 : ℕ) + ((N + 2 : ℕ) : ℝ) ^ 2)
          * Real.log ((N + 2 : ℕ) : ℝ) ^ 2 :=
  cert_variance_in_progressions (x := N + 2) (Q := N + 2) (Nat.le_add_left 2 N)
    (Nat.le_add_left 2 N) le_rfl

/-- `cert_Z_iff_twin_primes` at `θ = 1/4`, `A₀ = 1`. -/
theorem cert_Z_iff_twin_primes_witness :
    Salt.Parity.Z (1 / 4) 1 ↔ {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite :=
  cert_Z_iff_twin_primes (by norm_num) (by norm_num) zero_le_one

/-- `cert_twin_ratio_squeeze` at the two integrals themselves, and at the weight
`1 + (9/7)·(1 − t₁ − t₂)` of its lower half: the mass is positive. -/
theorem cert_twin_ratio_squeeze_witness :
    0 < ∫ t₂ in (0 : ℝ)..1, ∫ t₁ in (0 : ℝ)..(1 - t₂), (1 + 9 / 7 * (1 - t₁ - t₂)) ^ 2 :=
  ((cert_twin_ratio_squeeze
    (fun F => ∫ t₂ in (0 : ℝ)..1, ∫ t₁ in (0 : ℝ)..(1 - t₂), F t₁ t₂ ^ 2)
    (fun F => (∫ t₂ in (0 : ℝ)..1, (∫ t₁ in (0 : ℝ)..(1 - t₂), F t₁ t₂) ^ 2)
      + ∫ t₁ in (0 : ℝ)..1, (∫ t₂ in (0 : ℝ)..(1 - t₁), F t₁ t₂) ^ 2)
    (fun _ => rfl) (fun _ => rfl)).2
    (fun t₁ t₂ => 1 + 9 / 7 * (1 - t₁ - t₂)) (fun _ _ => rfl)).1

private theorem twistedTwinSum_sizes :
    ∃ z x : ℕ, 100 ^ 16 ≤ z ∧ Real.log (2 * x + 2) ^ 8 ≤ z ∧ (z : ℝ) ^ 3 ≤ x := by
  refine ⟨100 ^ 16, 100 ^ 48, le_rfl, ?_, by norm_num⟩
  have h4 : Real.log 100 ≤ 99 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
    linarith
  have h3 : Real.log (100 ^ 49) = 49 * Real.log 100 := by
    rw [Real.log_pow, Nat.cast_ofNat]
  have h2 : Real.log (2 * ((100 ^ 48 : ℕ) : ℝ) + 2) ≤ Real.log (100 ^ 49) :=
    Real.log_le_log (by positivity) (by norm_num)
  have h1 : Real.log (2 * ((100 ^ 48 : ℕ) : ℝ) + 2) ≤ 4851 := by
    rw [h3] at h2
    linarith
  have h0 : 0 ≤ Real.log (2 * ((100 ^ 48 : ℕ) : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have h : (0 : ℝ) ≤ ((100 ^ 48 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact (pow_le_pow_left₀ h0 h1 8).trans (by norm_num)

/-- `cert_twisted_twin_sum` at the trivial character modulo `1`: there are `z` and `x` of the sizes
that it asks, and the set `W` that it describes. -/
theorem cert_twisted_twin_sum_witness :
    ∃ (z x : ℕ) (W : Finset ℕ), 100 ^ 16 ≤ z ∧ Real.log (2 * x + 2) ^ 8 ≤ z ∧ (z : ℝ) ^ 3 ≤ x ∧
      (∀ n, n ∈ W ↔ (x < n ∧ n ≤ 2 * x) ∧ (n * (n + 2)).Coprime 1 ∧
        ∀ p : ℕ, p.Prime → p < z → ((1 : DirichletCharacter ℂ 1) p).re ≠ -1 →
          ¬ p ∣ n * (n + 2)) ∧
      ∑ n ∈ W, Λ n * Λ (n + 2) ≤ ∑ n ∈ W,
        (∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 * ((1 : DirichletCharacter ℂ 1) d).re
          * Real.log ((n / d : ℕ) : ℝ))
        * (∑ d ∈ (n + 2).divisors, (μ d : ℝ) ^ 2 * ((1 : DirichletCharacter ℂ 1) d).re
          * Real.log (((n + 2) / d : ℕ) : ℝ)) := by
  classical
  obtain ⟨z, x, hz, hl, hzx⟩ := twistedTwinSum_sizes
  have hW : ∀ n, n ∈ (Ioc x (2 * x)).filter (fun n : ℕ => (n * (n + 2)).Coprime 1 ∧
      ∀ p : ℕ, p.Prime → p < z → ((1 : DirichletCharacter ℂ 1) p).re ≠ -1 → ¬ p ∣ n * (n + 2)) ↔
      (x < n ∧ n ≤ 2 * x) ∧ (n * (n + 2)).Coprime 1 ∧
        ∀ p : ℕ, p.Prime → p < z → ((1 : DirichletCharacter ℂ 1) p).re ≠ -1 →
          ¬ p ∣ n * (n + 2) := fun n => by
    rw [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨z, x, _, hz, hl, hzx, hW,
    (cert_twisted_twin_sum (1 : DirichletCharacter ℂ 1) (one_pow 2) hz hl hzx hW
      (Λ' := fun n => ∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 * ((1 : DirichletCharacter ℂ 1) d).re
        * Real.log ((n / d : ℕ) : ℝ)) (fun _ => rfl) rfl rfl).1⟩

/-! ## Sums of the Möbius function, and Hilbert's inequality -/

/-- `cert_moebius_sum` at `A = 1`. -/
theorem cert_moebius_sum_witness :
    ∃ (C : ℝ) (y₀ : ℕ), 0 < C ∧ ∀ y : ℕ, y₀ ≤ y →
      |∑ n ∈ Icc 1 y, (μ n : ℝ)| ≤ C * y / Real.log y ^ (1 : ℝ) :=
  cert_moebius_sum 1 one_pos

/-- `cert_moebius_sum_twisted` at `A = 1` and the character modulo `1`, which is `1` everywhere: the
conditions on `q` and `y` hold from some `y₀` on. -/
theorem cert_moebius_sum_twisted_witness :
    ∃ (C : ℝ) (y₀ : ℕ), 0 < C ∧ ∀ y : ℕ, y₀ ≤ y → ∀ t : ℝ, |t| ≤ y →
      ‖∑ n ∈ Icc 1 y, (μ n : ℂ) * (n : ℂ) ^ (t * Complex.I)‖ ≤ C * y / Real.log y ^ (1 : ℝ) := by
  obtain ⟨C, y₀, hC, h⟩ := cert_moebius_sum_twisted 1 one_pos
  refine ⟨C, max y₀ 3, hC, fun y hy t ht => ?_⟩
  have h3 : (3 : ℝ) ≤ y := by exact_mod_cast (le_max_right _ _).trans hy
  have hl : (1 : ℝ) ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3
  have hq : ((1 : ℕ) : ℝ) ≤ Real.log y ^ 12 := by
    rw [Nat.cast_one]
    exact one_le_pow₀ hl
  refine (le_of_eq (congrArg norm (sum_congr rfl fun n _ => ?_))).trans
    (h y ((le_max_left _ _).trans hy) 1 1 hq t ht)
  rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]

/-- `cert_hilbert_inequality` at the integers below `N`, which are `1` apart: Hilbert's own case. -/
theorem cert_hilbert_inequality_applied (N : ℕ) (x : ℕ → ℂ) :
    ‖∑ i ∈ range N, ∑ j ∈ range N with j ≠ i, x j * conj (x i) / ((j : ℂ) - i)‖
      ≤ Real.pi * ∑ i ∈ range N, ‖x i‖ ^ 2 := by
  have h := cert_hilbert_inequality (range N) (fun i => (i : ℝ)) x one_pos fun i _ j _ hij => by
    have h1 : (1 : ℤ) ≤ |(i : ℤ) - j| :=
      Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne hij))
    exact_mod_cast h1
  simpa only [div_one, Complex.ofReal_natCast] using h

/-! ## The flat tower, from `2^(k + 2048)` -/

private noncomputable def towerFrom (b : ℕ) : ℕ → ℕ
  | 0 => b
  | j + 1 => towerFrom b j * ⌊2 * 1 * Real.log (towerFrom b j)⌋₊

private theorem towerFrom_point (b : ℕ) (h1 : 4000000 ≤ b)
    (h2 : 100 * Real.log (2 * 1 * Real.log (b : ℝ)) ≤ Real.log (b : ℝ)) :
    ∃ (H : ℕ → ℕ) (m S : ℕ → ℝ), H 0 = b ∧ (∀ j, H (j + 1) = H j * ⌊m j⌋₊) ∧
      (∀ j, m j = 2 * 1 * Real.log (H j)) ∧ (∀ J, S J = ∑ j ∈ range J, 1 / m j) ∧
      ∃ J, Real.log 2 < S J ∧
        4 ^ (20 / 21 * (1 : ℝ)) * Real.log (2 * 1 * Real.log (H 0))
          ≤ Real.log (2 * 1 * Real.log (H J)) := by
  obtain ⟨-, ⟨J, hJ⟩, -⟩ := cert_flat_tower (A := 1) le_rfl (H := towerFrom b)
    (m := fun j => 2 * 1 * Real.log (towerFrom b j))
    (S := fun J => ∑ j ∈ range J, 1 / (2 * 1 * Real.log (towerFrom b j)))
    h1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h2
  exact ⟨towerFrom b, _, _, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, J, hJ,
    cert_tower_any_schedule (A := 1) le_rfl (φ := fun _ => 1) (fun _ => le_rfl)
      (H := towerFrom b) (m := fun j => 2 * 1 * Real.log (towerFrom b j))
      h1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h2 hJ⟩

/-- `cert_flat_tower` and `cert_tower_any_schedule` at `A = 1`, with the constant schedule, for the
tower that begins at `2^(k + 2048)`: it is there, its sums pass `log 2`, and the price of the second
theorem holds at that step. -/
theorem cert_flat_tower_applied (k : ℕ) :
    ∃ (H : ℕ → ℕ) (m S : ℕ → ℝ), H 0 = 2 ^ (k + 2048) ∧ (∀ j, H (j + 1) = H j * ⌊m j⌋₊) ∧
      (∀ j, m j = 2 * 1 * Real.log (H j)) ∧ (∀ J, S J = ∑ j ∈ range J, 1 / m j) ∧
      ∃ J, Real.log 2 < S J ∧
        4 ^ (20 / 21 * (1 : ℝ)) * Real.log (2 * 1 * Real.log (H 0))
          ≤ Real.log (2 * 1 * Real.log (H J)) :=
  have h := cert_flat_tower_witness (k + 2048) (Nat.le_add_left _ _)
  towerFrom_point _ h.1 h.2

/-! ## Sieves -/

/-- `cert_arithmetic_large_sieve` at `Q = 2`: the fractions are `0/1` and `1/2`. -/
theorem cert_arithmetic_large_sieve_witness (N : ℕ) (c : ℕ → ℂ) :
    ∑ q ∈ Icc 1 2, ∑ a ∈ range q with a.Coprime q,
        ‖∑ n ∈ range N, c n * Complex.exp (2 * Real.pi * Complex.I * (n * a / q))‖ ^ 2
      ≤ (((2 : ℕ) : ℝ) ^ 2 + 13 * N) * ∑ n ∈ range N, ‖c n‖ ^ 2 :=
  cert_arithmetic_large_sieve le_rfl c

/-- `cert_no_readable_certificate` at the function `0`, which is at most `p` because `p ≥ 0`, and at
a point where the twelve conditions hold: `a = 1`, `a₂ = a₃ = s = 199/300`, `p = 0`, `r = 1/200`. -/
theorem cert_no_readable_certificate_witness :
    (fun _ _ _ _ => 0 : ℝ → ℝ → ℝ → ℝ → ℝ) 1 (199 / 300) (199 / 300) (199 / 300) ≤ 0 :=
  cert_no_readable_certificate (L := 1) (H := 21 / 20) (H₂ := 1) (H₃ := 1) (H₄ := 1)
    (fun _ _ _ _ => 0) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp _ _ _ => hp)
    1 (199 / 300) (199 / 300) (199 / 300) 0 (1 / 200) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- `cert_fundamental_lemma_interval` with one prime, `P = 3`, at the smallest `z` and `s`. -/
theorem cert_fundamental_lemma_interval_witness (N : ℕ) :
    |(#{n ∈ Icc 1 N | n.Coprime 3} : ℝ) - N * (1 - 1 / ((3 : ℕ) : ℝ))|
      ≤ 4 ^ (25 - (25 : ℝ)) * N * (1 - 1 / ((3 : ℕ) : ℝ))
        + Real.exp (Real.exp 1500) ^ (25 : ℝ) := by
  refine cert_fundamental_lemma_interval N Nat.prime_three.squarefree le_rfl (fun p hp => ?_) le_rfl
    (by rw [Nat.prime_three.primeFactors, prod_singleton])
  rw [Nat.prime_three.primeFactors, mem_singleton] at hp
  subst hp
  refine ⟨by norm_num, ?_⟩
  have h1 := Real.add_one_le_exp (1500 : ℝ)
  have h2 := Real.add_one_le_exp (Real.exp 1500)
  rw [Nat.cast_ofNat]
  linarith

private noncomputable def recipFn : ArithmeticFunction ℝ := ⟨fun n => 1 / (n : ℝ), by simp⟩

private theorem recipFn_isMultiplicative : recipFn.IsMultiplicative :=
  ⟨show 1 / ((1 : ℕ) : ℝ) = 1 by simp, fun {m n} _ =>
    show 1 / ((m * n : ℕ) : ℝ) = 1 / (m : ℝ) * (1 / (n : ℝ)) by
      rw [one_div_mul_one_div, Nat.cast_mul]⟩

/-- `cert_linear_sieve` at `ε = 10⁻⁸`, for the integers up to `N`, `g(d) = 1/d` and the `k` primes
of `cert_linear_sieve_witness`: its upper half, at every level `D`. -/
theorem cert_linear_sieve_applied (N k : ℕ) :
    ∃ P z : ℕ, Squarefree P ∧ P.primeFactors.card = k ∧ ∀ D : ℕ,
      (1 ≤ Real.log D / Real.log z → Real.log D / Real.log z ≤ 3 →
        ∑ n ∈ Icc 1 N with n.Coprime P, (1 : ℝ)
          ≤ (268 / (75 * (Real.log D / Real.log z)) + 140000 * (1 / 100000000)) * N
              * ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))
            + ∑ d ∈ P.divisors with d < D,
                |∑ n ∈ Icc 1 N with d ∣ n, (1 : ℝ) - 1 / (d : ℝ) * N|) := by
  obtain ⟨P, z, hP, hc, hp⟩ := cert_linear_sieve_witness (1 / 100000000) k
  exact ⟨P, z, hP, hc, fun _ => (cert_linear_sieve (ε := 1 / 100000000) (by norm_num) (by norm_num)
    (Icc 1 N) (a := fun _ => 1) (fun _ => zero_le_one) hP recipFn_isMultiplicative
    (Nat.cast_nonneg N) hp rfl rfl rfl).1⟩

/-- `cert_linear_sieve_functions` at the functions of the library, `Salt.Chen.fseq`, which meet its
three recursions; the rest as in `cert_linear_sieve_applied`: its lower half. -/
theorem cert_linear_sieve_functions_witness (N k : ℕ) :
    ∃ P z : ℕ, Squarefree P ∧ P.primeFactors.card = k ∧ ∀ D : ℕ,
      (2 ≤ Real.log D / Real.log z →
        (1 - ∑ n ∈ Icc 1 P.primeFactors.card with Even n,
              Salt.Chen.fseq n (Real.log D / Real.log z)
            - 140000 * (1 / 100000000)) * N * ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))
          - ∑ d ∈ P.divisors with d < D, |∑ n ∈ Icc 1 N with d ∣ n, (1 : ℝ) - 1 / (d : ℝ) * N|
        ≤ ∑ n ∈ Icc 1 N with n.Coprime P, (1 : ℝ)) := by
  obtain ⟨P, z, hP, hc, hp⟩ := cert_linear_sieve_witness (1 / 100000000) k
  refine ⟨P, z, hP, hc, fun _ =>
    (cert_linear_sieve_functions (φ := Salt.Chen.fseq) Salt.Chen.fseq_one_eq
      (fun n ho s => ?_) (fun n hn he s => ?_) (ε := 1 / 100000000) (by norm_num) (by norm_num)
      (Icc 1 N) (a := fun _ => 1) (fun _ => zero_le_one) hP recipFn_isMultiplicative
      (Nat.cast_nonneg N) hp rfl rfl rfl).2⟩
  · by_cases h2 : 2 ≤ s
    · rw [if_pos h2, Salt.Chen.fseq_even_window ho.add_one h2]
    · rw [if_neg h2, Salt.Chen.fseq_even_below ho.add_one (not_le.mp h2)]
  · have hne : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr he.add_one
    by_cases h1 : 1 ≤ s
    · rw [if_pos h1]
      by_cases h3 : 3 ≤ s
      · rw [max_eq_left h3, Salt.Chen.fseq_odd_tail_window hn hne h3]
      · rw [max_eq_right (not_le.mp h3).le,
          Salt.Chen.fseq_odd_flat_window hn hne h1 (not_le.mp h3)]
    · rw [if_neg h1, Salt.Chen.fseq_odd_below hn hne (not_le.mp h1)]

end Salt.Certs
