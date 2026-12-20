/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.BV.AbelCore

/-!
# The discretized-Abel core at its own slots

This file holds `psiToPiCore_holds : PsiToPiCore`: the core of `Salt/BV/Abel.lean` at its own
slots `√x·(1 + log x)³ + 2M + 4x/(log x)^B`, for every `x ≥ 2`. It decides the U row
`PsiToPiCore` of the Tier A price.

* `sum_ppTerm_le_sqrt`: the prime-power correction `∑_{1<n≤x} ppTerm n` is at most `√x`. Each
  weight is at most `1/2` (`minFac n ^ 2 ≤ n` off the primes), and `p^k ↦ (p^⌊k/2⌋, k mod 2)`
  is injective from the proper prime powers up to `x` into `[1, ⌊√x⌋] × {0, 1}`.
* `x = 2`: each `maxDiscrepancy 2 q` is at most `π(2) = 1`, and `Q ≤ √2/(log 2)^B ≤ 8/(log 2)^B`.
* `x ≥ 3`: the route of `psiToPiCore'_holds` (`maxDiscrepancy_le_core`, `sum_w_telescope`),
  with the `ω/φ` sum at most `Q·log₂ Q ≤ √x·log x/(2 log 2)` and the freight
  `2·Q·P ≤ 2·(√x/(log x)^B)·2√x = 4x/(log x)^B`.
-/

namespace Salt.BV

open Finset Filter Salt.LS Salt.Maynard ArithmeticFunction
open scoped BigOperators

/-! ## The prime-power correction is at most `√x` -/

/-- Each prime-power correction weight is at most `1/2`. -/
lemma ppTerm_le_half (n : ℕ) : ppTerm n ≤ 1 / 2 := by
  unfold ppTerm
  by_cases hp : n.Prime
  · have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hp.one_lt)
    rw [if_pos hp, vonMangoldt_apply_prime hp, div_self hpos.ne']
    norm_num
  · rw [if_neg hp, sub_zero]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp
    · have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
      rw [div_le_iff₀ hlogn, vonMangoldt_apply]
      split_ifs with hpp
      · have hmin : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
        have hmpos : (0 : ℝ) < (n.minFac : ℝ) := by exact_mod_cast Nat.minFac_pos n
        have hle : Real.log ((n.minFac : ℝ) ^ 2) ≤ Real.log n :=
          Real.log_le_log (by positivity) (by exact_mod_cast hmin)
        rw [Real.log_pow] at hle
        push_cast at hle
        linarith
      · linarith

/-- The correction weight vanishes off the proper prime powers. -/
lemma ppTerm_eq_zero_of_not_properPrimePow {n : ℕ} (h : ¬ (IsPrimePow n ∧ ¬ n.Prime)) :
    ppTerm n = 0 := by
  by_cases hp : n.Prime
  · exact ppTerm_prime hp
  · have hpp : ¬ IsPrimePow n := fun hpp => h ⟨hpp, hp⟩
    unfold ppTerm
    rw [if_neg hp, vonMangoldt_apply, if_neg hpp]
    simp

/-- The proper prime powers up to `x` number at most `2·⌊√x⌋`. -/
lemma card_properPrimePow_le (x : ℕ) :
    ((Finset.Ioc 1 x).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card ≤ 2 * Nat.sqrt x := by
  set f : ℕ → ℕ × ℕ := fun n =>
    (n.minFac ^ (n.factorization n.minFac / 2), n.factorization n.minFac % 2) with hf
  have key : ∀ n ∈ (Finset.Ioc 1 x).filter (fun n => IsPrimePow n ∧ ¬ n.Prime),
      ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n ∧ p ^ k ≤ x ∧ f n = (p ^ (k / 2), k % 2) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨_, hnx⟩, hpp, hnp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst hk1
      exact hnp (by simpa using hp)
    refine ⟨p, k, hp, hk2, rfl, hnx, ?_⟩
    simp only [hf, hp.pow_minFac hk.ne', hp.factorization_pow, Finsupp.single_eq_same]
  have hcard : ((Finset.Icc 1 (Nat.sqrt x)) ×ˢ (Finset.range 2)).card = 2 * Nat.sqrt x := by
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range]
    omega
  refine (Finset.card_le_card_of_injOn f ?_ ?_).trans hcard.le
  · intro n hn
    obtain ⟨p, k, hp, hk2, rfl, hkx, hfn⟩ := key n (Finset.mem_coe.mp hn)
    rw [hfn, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero), ?_⟩, Nat.mod_lt _ (by norm_num)⟩
    rw [Nat.le_sqrt]
    calc p ^ (k / 2) * p ^ (k / 2) = p ^ (k / 2 + k / 2) := (pow_add _ _ _).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ x := hkx
  · intro n hn n' hn' heq
    obtain ⟨p, k, hp, hk2, rfl, -, hfn⟩ := key n (Finset.mem_coe.mp hn)
    obtain ⟨p', k', hp', hk2', rfl, -, hfn'⟩ := key n' (Finset.mem_coe.mp hn')
    rw [hfn, hfn', Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hpp' : p = p' := by
      have hdvd : p ∣ p' ^ (k' / 2) := by
        rw [← h1]
        exact dvd_pow_self p (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hdvd)
    subst hpp'
    have hk : k / 2 = k' / 2 := Nat.pow_right_injective hp.two_le h1
    have hkk : k = k' := by omega
    rw [hkk]

/-- **The prime-power correction is at most `√x`.** -/
lemma sum_ppTerm_le_sqrt (x : ℕ) : ∑ n ∈ Finset.Ioc 1 x, ppTerm n ≤ Real.sqrt x := by
  have hterm : ∀ n ∈ Finset.Ioc 1 x,
      ppTerm n ≤ if (IsPrimePow n ∧ ¬ n.Prime) then (1 / 2 : ℝ) else 0 := by
    intro n _
    split_ifs with h
    · exact ppTerm_le_half n
    · exact (ppTerm_eq_zero_of_not_properPrimePow h).le
  have hcard : ((((Finset.Ioc 1 x).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℕ) : ℝ)
      ≤ ((2 * Nat.sqrt x : ℕ) : ℝ) := by
    exact_mod_cast card_properPrimePow_le x
  calc ∑ n ∈ Finset.Ioc 1 x, ppTerm n
      ≤ ∑ n ∈ Finset.Ioc 1 x, (if (IsPrimePow n ∧ ¬ n.Prime) then (1 / 2 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Ioc 1 x).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) * (1 / 2) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * Nat.sqrt x : ℕ) : ℝ) * (1 / 2) :=
        mul_le_mul_of_nonneg_right hcard (by norm_num)
    _ = (Nat.sqrt x : ℝ) := by push_cast; ring
    _ ≤ Real.sqrt x := Real.nat_sqrt_le_real_sqrt

/-- **The prime-power correction is at most `2√x`.** -/
lemma sum_ppTerm_le_two_sqrt (x : ℕ) : ∑ n ∈ Finset.Ioc 1 x, ppTerm n ≤ 2 * Real.sqrt x := by
  have h := sum_ppTerm_le_sqrt x
  have h0 := Real.sqrt_nonneg (x : ℝ)
  linarith

/-! ## The small-`x` and conversion pieces -/

/-- Each maximal discrepancy is at most the prime count `π(x)`. -/
lemma maxDiscrepancy_le_primesCount (x q : ℕ) :
    maxDiscrepancy x q ≤ (primesCount x 1 0 : ℝ) := by
  have hπ0 : (0 : ℝ) ≤ (primesCount x 1 0 : ℝ) := Nat.cast_nonneg _
  unfold maxDiscrepancy
  split_ifs with hq
  · exact hπ0
  · refine Finset.sup'_le _ _ (fun a _ => ?_)
    have hle : primesCount x q a ≤ primesCount x 1 0 := by
      unfold primesCount
      exact Nat.count_mono_left (fun n _ hn => ⟨hn.1, Nat.mod_one n⟩)
    have ha : (primesCount x q a : ℝ) ≤ primesCount x 1 0 := by exact_mod_cast hle
    have ha0 : (0 : ℝ) ≤ primesCount x q a := Nat.cast_nonneg _
    have hφ1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)
    have hb : (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ) ≤ primesCount x 1 0 :=
      div_le_self hπ0 hφ1
    have hb0 : 0 ≤ (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ) := by positivity
    rw [abs_le]
    constructor <;> linarith

/-- `π(2) = 1`. -/
lemma primesCount_two_one_zero : primesCount 2 1 0 = 1 := by
  rw [primesCount_one_zero, show (2 + 1 : ℕ) = 0 + 1 + 1 + 1 from rfl, Nat.count_succ,
    Nat.count_succ, Nat.count_succ, Nat.count_zero]
  simp [Nat.prime_two, Nat.not_prime_zero, Nat.not_prime_one]

/-- The `ω/φ` sum over `q ≤ Q` is at most `Q·log₂ Q`. -/
lemma sum_omega_div_totient_le (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) / (q.totient : ℝ) ≤ Q * Real.logb 2 Q := by
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      (q.primeFactors.card : ℝ) / (q.totient : ℝ) ≤ Real.logb 2 Q := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq.1
    have hω : (q.primeFactors.card : ℝ) ≤ Real.logb 2 Q :=
      (primeFactors_card_le_logb hq.1).trans
        (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hq.1) (by exact_mod_cast hq.2))
    exact (div_le_self (by positivity) hφ1).trans hω
  calc ∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, Real.logb 2 Q := Finset.sum_le_sum hterm
    _ = Q * Real.logb 2 Q := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- Per `q`, the maximal discrepancy splits into the Abel transform of `dispDisc`, the `ω/φ`
conversion at `log x / log 2`, and twice the prime-power correction. -/
lemma maxDiscrepancy_le_split {x q : ℕ} (hx : 2 ≤ x) (hq : 1 ≤ q) :
    maxDiscrepancy x q
      ≤ ((Real.log x)⁻¹ * dispDisc x q
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q)
        + (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2)
        + 2 * ∑ n ∈ Finset.Ioc 1 x, ppTerm n := by
  refine (maxDiscrepancy_le_core hx hq).trans ?_
  have hLxpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htele := sum_w_telescope hx
  have hwnn : ∀ i ∈ Finset.Ioc 1 (x - 1),
      0 ≤ (Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    have h1 : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi.1)
    have hmono : Real.log i ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < i))
        (by exact_mod_cast (by omega : i ≤ i + 1))
    have hinv : (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log i)⁻¹ := by gcongr
    linarith
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hωφnn : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) / (q.totient : ℝ) := by positivity
  have hsplit :
      (Real.log x)⁻¹ * (dispDisc x q + (q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
        + ∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
              * (dispDisc i q + (q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
      = ((Real.log x)⁻¹ * dispDisc x q
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q)
        + ((Real.log x)⁻¹ * ((q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
                * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))) := by
    have hdist : ∑ i ∈ Finset.Ioc 1 (x - 1),
          ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
            * (dispDisc i q + (q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
        = (∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q)
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
                * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [mul_add, hdist]; ring
  have hop : (Real.log x)⁻¹ * ((q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
        + ∑ i ∈ Finset.Ioc 1 (x - 1),
            ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
              * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
      ≤ (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2) := by
    have e0 : (Real.log x)⁻¹ * ((q.primeFactors.card : ℝ) * Real.log x / (q.totient : ℝ))
        = (q.primeFactors.card : ℝ) / (q.totient : ℝ) := by
      field_simp
    have e1 : ∑ i ∈ Finset.Ioc 1 (x - 1),
          ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
            * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
        ≤ (q.primeFactors.card : ℝ) / (q.totient : ℝ)
            * (Real.log x * ((Real.log 2)⁻¹ - (Real.log x)⁻¹)) := by
      rw [← htele, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [Finset.mem_Ioc] at hi
      have hlogi : Real.log i ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < i))
          (by exact_mod_cast (by omega : i ≤ x))
      have hwi : 0 ≤ (Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ :=
        hwnn i (Finset.mem_Ioc.mpr hi)
      have hre : ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)
            * ((q.primeFactors.card : ℝ) * Real.log i / (q.totient : ℝ))
          = (q.primeFactors.card : ℝ) / (q.totient : ℝ)
              * (Real.log i * ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)) := by
        ring
      rw [hre]
      refine mul_le_mul_of_nonneg_left ?_ hωφnn
      exact mul_le_mul_of_nonneg_right hlogi hwi
    have ecomp : (q.primeFactors.card : ℝ) / (q.totient : ℝ)
          + (q.primeFactors.card : ℝ) / (q.totient : ℝ)
              * (Real.log x * ((Real.log 2)⁻¹ - (Real.log x)⁻¹))
        = (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2) := by
      field_simp
      ring
    rw [e0]
    linarith [e1, ecomp]
  rw [hsplit]
  linarith [hop]

/-- The Abel transform of `dispDisc`, summed over `q ≤ Q`, is at most `2M`. -/
lemma sum_dispPart_le {x Q : ℕ} (hx : 2 ≤ x) {M : ℝ} (hM : 0 ≤ M)
    (hyp : ∀ y : ℕ, y ≤ x → ∑ q ∈ Finset.Icc 1 Q, dispDisc y q ≤ M) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((Real.log x)⁻¹ * dispDisc x q
          + ∑ i ∈ Finset.Ioc 1 (x - 1),
              ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q)
      ≤ 2 * M := by
  have hLxnn : 0 ≤ Real.log x := (Real.log_pos (by exact_mod_cast hx)).le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htele := sum_w_telescope hx
  have hwnn : ∀ i ∈ Finset.Ioc 1 (x - 1),
      0 ≤ (Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    have h1 : 0 < Real.log i := Real.log_pos (by exact_mod_cast hi.1)
    have hmono : Real.log i ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < i))
        (by exact_mod_cast (by omega : i ≤ i + 1))
    have hinv : (Real.log ((i + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log i)⁻¹ := by gcongr
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbnd : ∑ q ∈ Finset.Icc 1 Q,
        ∑ i ∈ Finset.Ioc 1 (x - 1),
          ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹) * dispDisc i q
      ≤ (∑ i ∈ Finset.Ioc 1 (x - 1), ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)) * M := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [Finset.mem_Ioc] at hi
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hyp i (by omega)) (hwnn i (Finset.mem_Ioc.mpr hi))
  have hb0 : (Real.log x)⁻¹ * ∑ q ∈ Finset.Icc 1 Q, dispDisc x q ≤ (Real.log x)⁻¹ * M :=
    mul_le_mul_of_nonneg_left (hyp x le_rfl) (inv_nonneg.mpr hLxnn)
  have hle2 : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hlog2]; linarith only [hlog2, Real.log_two_gt_d9]
  have hcomb : (Real.log x)⁻¹ * M + (∑ i ∈ Finset.Ioc 1 (x - 1),
        ((Real.log i)⁻¹ - (Real.log ((i + 1 : ℕ) : ℝ))⁻¹)) * M ≤ 2 * M := by
    rw [← add_mul, htele]
    have hsum : (Real.log x)⁻¹ + ((Real.log 2)⁻¹ - (Real.log x)⁻¹) = (Real.log 2)⁻¹ := by ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_right hle2 hM
  linarith [hb0, hbnd, hcomb]

/-! ## The core at its own slots -/

/-- **`PsiToPiCore` holds** at its own slots `√x·(1 + log x)³ + 2M + 4x/(log x)^B`. -/
theorem psiToPiCore_holds : PsiToPiCore := by
  intro x B M hx2 hB hM hyp
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hLxpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLBpos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hLxpos B
  have hsqrtnn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  rw [← Real.sqrt_eq_rpow, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  set Q := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊ with hQdef
  have hQle_val : (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B := Nat.floor_le (by positivity)
  have hpolynn : 0 ≤ Real.sqrt x * (1 + Real.log x) ^ 3 := by positivity
  have hfrnn : 0 ≤ 4 * (x : ℝ) / (Real.log x) ^ B := by positivity
  rcases Nat.lt_or_ge x 3 with hx3 | hx3
  · -- `x = 2`: each maximal discrepancy is at most `π(2) = 1`
    have hx : x = 2 := by omega
    have hπ : (primesCount x 1 0 : ℝ) = 1 := by
      rw [hx, primesCount_two_one_zero]
      norm_num
    have hsq : Real.sqrt x ≤ 4 * x := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
    calc ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy x q
        ≤ ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) :=
          Finset.sum_le_sum (fun q _ => (maxDiscrepancy_le_primesCount x q).trans hπ.le)
      _ = (Q : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ Real.sqrt x / (Real.log x) ^ B := hQle_val
      _ ≤ 4 * x / (Real.log x) ^ B := by gcongr
      _ ≤ Real.sqrt x * (1 + Real.log x) ^ 3 + 2 * M + 4 * x / (Real.log x) ^ B := by
          linarith
  · -- `x ≥ 3`: the landed route, with the freight at `P ≤ 2√x`
    have hxR3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
    have hLx1 : 1 ≤ Real.log x := by
      rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
      exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLBge1 : (1 : ℝ) ≤ (Real.log x) ^ B := Real.one_le_rpow hLx1 hB
    have hQle_sqrt : (Q : ℝ) ≤ Real.sqrt x := by
      refine hQle_val.trans ?_
      rw [div_le_iff₀ hLBpos]; nlinarith only [hLBge1, hsqrtnn]
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
    · rw [hQ0, show Finset.Icc 1 0 = (∅ : Finset ℕ) from rfl, Finset.sum_empty]
      linarith
    refine (Finset.sum_le_sum (fun q hq =>
      maxDiscrepancy_le_split hx2 (Finset.mem_Icc.mp hq).1)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdisp := sum_dispPart_le hx2 hM hyp
    have homega : ∑ q ∈ Finset.Icc 1 Q,
          (q.primeFactors.card : ℝ) / (q.totient : ℝ) * (Real.log x / Real.log 2)
        ≤ Real.sqrt x * (1 + Real.log x) ^ 3 := by
      rw [← Finset.sum_mul]
      have hsum := sum_omega_div_totient_le Q
      have hlogQ : Real.log Q ≤ Real.log x / 2 := by
        have h := Real.log_le_log (show (0 : ℝ) < Q by exact_mod_cast hQpos) hQle_sqrt
        rwa [Real.log_sqrt hxpos.le] at h
      have hlogbQ : Real.logb 2 Q ≤ Real.log x / (2 * Real.log 2) := by
        rw [Real.logb, div_le_div_iff₀ hlog2 (by positivity)]
        nlinarith only [hlog2, hlogQ]
      have hlogbnn : 0 ≤ Real.logb 2 Q :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hQpos)
      have hLL2nn : 0 ≤ Real.log x / Real.log 2 := div_nonneg hLxpos.le hlog2.le
      have hc : (0.48 : ℝ) ≤ (Real.log 2) ^ 2 := by
        nlinarith [Real.log_two_gt_d9, sq_nonneg (Real.log 2 - 0.6931471803)]
      have hcube : 3 * (Real.log x) ^ 2 ≤ (1 + Real.log x) ^ 3 := by
        nlinarith [pow_pos hLxpos 3, hLxpos]
      have hcube_nn : (0 : ℝ) ≤ (1 + Real.log x) ^ 3 := by positivity
      calc (∑ q ∈ Finset.Icc 1 Q, (q.primeFactors.card : ℝ) / (q.totient : ℝ))
            * (Real.log x / Real.log 2)
          ≤ ((Q : ℝ) * Real.logb 2 Q) * (Real.log x / Real.log 2) :=
            mul_le_mul_of_nonneg_right hsum hLL2nn
        _ ≤ (Real.sqrt x * (Real.log x / (2 * Real.log 2))) * (Real.log x / Real.log 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hQle_sqrt hlogbQ hlogbnn hsqrtnn) hLL2nn
        _ = Real.sqrt x * ((Real.log x) ^ 2 / (2 * (Real.log 2) ^ 2)) := by ring
        _ ≤ Real.sqrt x * (1 + Real.log x) ^ 3 := by
            refine mul_le_mul_of_nonneg_left ?_ hsqrtnn
            rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_le_mul_of_nonneg_left hc hcube_nn, hcube, sq_nonneg (Real.log x)]
    have hfreight : ∑ q ∈ Finset.Icc 1 Q, 2 * ∑ n ∈ Finset.Ioc 1 x, ppTerm n
        ≤ 4 * (x : ℝ) / (Real.log x) ^ B := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      have hP := sum_ppTerm_le_two_sqrt x
      have hPnn : 0 ≤ ∑ n ∈ Finset.Ioc 1 x, ppTerm n :=
        Finset.sum_nonneg (fun n _ => ppTerm_nonneg n)
      calc (Q : ℝ) * (2 * ∑ n ∈ Finset.Ioc 1 x, ppTerm n)
          ≤ (Real.sqrt x / (Real.log x) ^ B) * (2 * (2 * Real.sqrt x)) :=
            mul_le_mul hQle_val (by linarith) (by positivity) (by positivity)
        _ = 4 * (Real.sqrt x * Real.sqrt x) / (Real.log x) ^ B := by ring
        _ = 4 * (x : ℝ) / (Real.log x) ^ B := by rw [Real.mul_self_sqrt hxpos.le]
    linarith [hdisp, homega, hfreight]

/-! ## The core used at a point (the vacuity gate's Tier B) -/

/-- `psiToPiCore_holds` USED at `x = 2`, `B = 0`, and `M` the sum over `y ≤ 2` of the
hypothesis's own left sides, which dominates each of them: its four hypotheses hold together
there. The use shows that they are jointly satisfiable, and nothing more. -/
theorem psiToPiCore_holds_at :
    type_of% (psiToPiCore_holds 2 0
      (∑ y ∈ Finset.range 3,
        ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt ((2 : ℕ) : ℝ) / (Real.log ((2 : ℕ) : ℝ)) ^ (0 : ℝ)⌋₊,
          dispDisc y q)
      le_rfl le_rfl
      (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun q _ => dispDisc_nonneg y q)
      (fun y hy => Finset.single_le_sum
        (f := fun y => ∑ q ∈ Finset.Icc 1
          ⌊Real.sqrt ((2 : ℕ) : ℝ) / (Real.log ((2 : ℕ) : ℝ)) ^ (0 : ℝ)⌋₊, dispDisc y q)
        (fun y _ => Finset.sum_nonneg fun q _ => dispDisc_nonneg y q)
        (Finset.mem_range.mpr (by omega)))) :=
  psiToPiCore_holds 2 0
    (∑ y ∈ Finset.range 3,
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt ((2 : ℕ) : ℝ) / (Real.log ((2 : ℕ) : ℝ)) ^ (0 : ℝ)⌋₊,
        dispDisc y q)
    le_rfl le_rfl
    (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun q _ => dispDisc_nonneg y q)
    (fun y hy => Finset.single_le_sum
      (f := fun y => ∑ q ∈ Finset.Icc 1
        ⌊Real.sqrt ((2 : ℕ) : ℝ) / (Real.log ((2 : ℕ) : ℝ)) ^ (0 : ℝ)⌋₊, dispDisc y q)
      (fun y _ => Finset.sum_nonneg fun q _ => dispDisc_nonneg y q)
      (Finset.mem_range.mpr (by omega)))

end Salt.BV

#audit_axioms Salt.BV.ppTerm_le_half Salt.BV.ppTerm_eq_zero_of_not_properPrimePow
  Salt.BV.card_properPrimePow_le Salt.BV.sum_ppTerm_le_sqrt Salt.BV.sum_ppTerm_le_two_sqrt
  Salt.BV.maxDiscrepancy_le_primesCount Salt.BV.primesCount_two_one_zero
  Salt.BV.sum_omega_div_totient_le Salt.BV.maxDiscrepancy_le_split Salt.BV.sum_dispPart_le
  Salt.BV.psiToPiCore_holds Salt.BV.psiToPiCore_holds_at
