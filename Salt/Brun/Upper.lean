/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib
import Salt.Brun
import Salt.Brun.Sieve
import Salt.Brun.SelbergPort
import Salt.Brun.M3
import Salt.Brun.M5Assembly

/-!
# Selberg's upper bound for twin primes: `π₂(x) ≪ x / log² x`

We sift `{n(n+2) : n ≤ N}` by the primes `p ≤ z` with Selberg's sieve at level `(z+1)²`
(`Salt.SelbergPort.selberg_bound_simple`). For `z = 4j²` this gives

`π₂(N) ≤ z + 1 + 4(N+1)/log²(j+1) + (z+1)⁸`,

because the main term is at least `log²(j+1)/4` and each remainder `|r_d|` is at most `d`.
Taking `j = ⌊x^(1/32)⌋` proves `TwinCountingBigO`.
-/

open Finset Filter Asymptotics ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace Salt.BrunUpper

/-! ## The sieve -/

/-- The Selberg sieve for the twin primes below `M`: sift `{n(n+2) : n < M}` by the primes
`p ≤ z`, at level `(z+1)²`. -/
noncomputable def twinSelberg (M z : ℕ) : SelbergSieve where
  support := (range M).image fun n => n * (n + 2)
  prodPrimes := primorial z
  prodPrimes_squarefree := Salt.M5Assembly.primorial_squarefree z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := M
  nu := Salt.TwinSieve.nu
  nu_mult := Salt.TwinSieve.nu_mult
  nu_pos_of_prime := fun p hp _ => Salt.TwinSieve.nu_pos_of_prime p hp
  nu_lt_one_of_prime := fun p hp _ => Salt.TwinSieve.nu_lt_one_of_prime p hp
  level := ((z : ℝ) + 1) ^ 2
  one_le_level := one_le_pow₀ (by simp)

/-- A sum over the support of the twin sieve that counts the `n < M` with property `p`. -/
lemma sum_support_ite (M z : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∑ a ∈ (twinSelberg M z).support, (if p a then (twinSelberg M z).weights a else 0)
      = #{n ∈ range M | p (n * (n + 2))} := by
  rw [show (twinSelberg M z).support = (range M).image fun n => n * (n + 2) from rfl,
    sum_image fun _ _ _ _ h => Salt.TwinSieve.twinProd_injective h]
  exact sum_boole _ _

/-! ## The remainder -/

/-- The `n < M` with `d ∣ n(n+2)` number `M ρ(d)/d` up to `ρ(d)`: each of the `ρ(d)` residue
classes mod `d` with `x(x+2) = 0` meets `[0, M)` in `⌊M/d⌋` or `⌊M/d⌋ + 1` points. -/
lemma count_dvd_twinProd (d M : ℕ) (hd : d ≠ 0) :
    |(#{n ∈ range M | d ∣ n * (n + 2)} : ℝ) - M * rho d / d| ≤ rho d := by
  haveI : NeZero d := ⟨hd⟩
  have hdvd : ∀ n : ℕ, d ∣ n * (n + 2) ↔ (n : ZMod d) * (n + 2) = 0 := fun n => by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have hclass : ∀ x : ZMod d,
      #{n ∈ range M | ((n : ℕ) : ZMod d) = x} = M / d + if x.val % d < M % d then 1 else 0 := by
    intro x
    rw [← Nat.count_modEq_card M (Nat.pos_of_ne_zero hd), Nat.count_eq_card_filter_range]
    exact congrArg card (filter_congr fun n _ => by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val])
  have hsum : #{n ∈ range M | d ∣ n * (n + 2)} = ∑ x ∈ univ.filter (fun x : ZMod d =>
      x * (x + 2) = 0), #{n ∈ range M | ((n : ℕ) : ZMod d) = x} := by
    rw [card_eq_sum_card_fiberwise (f := fun n : ℕ => (n : ZMod d))
      (t := univ.filter fun x : ZMod d => x * (x + 2) = 0) fun n hn => by
      simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hn
      simpa [hdvd] using hn.2]
    refine sum_congr rfl fun x hx => congrArg card ?_
    rw [filter_filter]
    exact filter_congr fun n _ => ⟨And.right, fun h => ⟨(hdvd n).2 (by simpa [h] using hx), h⟩⟩
  have hlo : rho d * (M / d) ≤ #{n ∈ range M | d ∣ n * (n + 2)} := by
    rw [hsum, rho_pos hd, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => by rw [hclass]; omega
  have hhi : #{n ∈ range M | d ∣ n * (n + 2)} ≤ rho d * (M / d) + rho d := by
    rw [hsum, rho_pos hd, ← mul_add_one, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => by rw [hclass]; split_ifs <;> omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hq1 : ((M / d : ℕ) : ℝ) * d ≤ M := by exact_mod_cast Nat.div_mul_le_self M d
  have hq2' : M ≤ (M / d + 1) * d := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (Nat.pos_of_ne_zero hd)).le
  have hq2 : (M : ℝ) ≤ ((M / d : ℕ) + 1) * d := by exact_mod_cast hq2'
  have hlo' : (rho d : ℝ) * (M / d : ℕ) ≤ #{n ∈ range M | d ∣ n * (n + 2)} := by
    exact_mod_cast hlo
  have hhi' : (#{n ∈ range M | d ∣ n * (n + 2)} : ℝ) ≤ rho d * (M / d : ℕ) + rho d := by
    exact_mod_cast hhi
  have hρ : (0 : ℝ) ≤ rho d := Nat.cast_nonneg _
  have h1 : (M : ℝ) * rho d / d ≤ rho d * (M / d : ℕ) + rho d := by
    rw [div_le_iff₀ hd']; nlinarith
  have h2 : (rho d : ℝ) * (M / d : ℕ) ≤ M * rho d / d := by rw [le_div_iff₀ hd']; nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- `ρ(d) ≤ d`: `ρ(d)` counts residues mod `d`. -/
lemma rho_le (d : ℕ) : rho d ≤ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [rho]
  haveI : NeZero d := ⟨hd⟩
  rw [rho_pos hd]
  exact (card_filter_le _ _).trans (by rw [card_univ, ZMod.card])

/-- The remainder of the twin sieve at `d ≠ 0` is at most `d`. -/
lemma abs_rem_le (M z : ℕ) {d : ℕ} (hd : d ≠ 0) : |(twinSelberg M z).rem d| ≤ d := by
  rw [BoundingSieve.rem, BoundingSieve.multSum, sum_support_ite]
  change |(_ : ℝ) - Salt.TwinSieve.nu d * M| ≤ d
  rw [Salt.TwinSieve.nu_apply, show (rho d : ℝ) / d * M = M * rho d / d by ring]
  exact (count_dvd_twinProd d M hd).trans (by exact_mod_cast rho_le d)

/-- For squarefree `d`, `3^ω(d) ≤ d²`, since `3 ≤ p²` for every prime `p`. -/
lemma three_pow_omega_le_sq {d : ℕ} (hd : Squarefree d) : 3 ^ ω d ≤ d ^ 2 := by
  have hω : ω d = #d.primeFactors := by rw [cardDistinctFactors_apply, ← List.card_toFinset]; rfl
  calc 3 ^ ω d = ∏ _p ∈ d.primeFactors, 3 := by rw [hω, prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p ^ 2 := prod_le_prod' fun p hp => by
        have := (Nat.prime_of_mem_primeFactors hp).two_le; nlinarith
    _ = d ^ 2 := by rw [prod_pow, Nat.prod_primeFactors_of_squarefree hd]

/-- **The error term.** The Selberg error sum of the twin sieve is at most `(z+1)⁸`: at most
`(z+1)²` divisors `d ≤ (z+1)²` of `z#`, each contributing `3^ω(d) |r_d| ≤ d² · d ≤ (z+1)⁶`. -/
lemma errSum_le (M z : ℕ) :
    ∑ d ∈ (twinSelberg M z).prodPrimes.divisors, (if (d : ℝ) ≤ (twinSelberg M z).level then
      (3 : ℝ) ^ ω d * |(twinSelberg M z).rem d| else 0) ≤ ((z : ℝ) + 1) ^ 8 := by
  set w := z + 1 with hw
  have hterm : ∀ d ∈ (primorial z).divisors, (if (d : ℝ) ≤ (twinSelberg M z).level then
      (3 : ℝ) ^ ω d * |(twinSelberg M z).rem d| else 0) ≤ if d ≤ w ^ 2 then (w : ℝ) ^ 6 else 0 := by
    intro d hd
    have hiff : (d : ℝ) ≤ (twinSelberg M z).level ↔ d ≤ w ^ 2 := by
      change (d : ℝ) ≤ ((z : ℝ) + 1) ^ 2 ↔ _; rw [hw]; exact_mod_cast Iff.rfl
    by_cases h : d ≤ w ^ 2
    · rw [if_pos (hiff.2 h), if_pos h]
      have h' : (d : ℝ) ≤ (w : ℝ) ^ 2 := by exact_mod_cast h
      have hsq : (3 : ℝ) ^ ω d ≤ (d : ℝ) ^ 2 := by
        exact_mod_cast three_pow_omega_le_sq
          ((Salt.M5Assembly.primorial_squarefree z).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
      calc (3 : ℝ) ^ ω d * |(twinSelberg M z).rem d| ≤ (d : ℝ) ^ 2 * d :=
            mul_le_mul hsq (abs_rem_le M z (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)))
              (abs_nonneg _) (by positivity)
        _ ≤ ((w : ℝ) ^ 2) ^ 2 * (w : ℝ) ^ 2 := by gcongr
        _ = (w : ℝ) ^ 6 := by ring
    · rw [if_neg (mt hiff.1 h), if_neg h]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hsub : (primorial z).divisors.filter (· ≤ w ^ 2) ⊆ Icc 1 (w ^ 2) := fun d hd => by
    simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
    exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (primorial_pos z), hd.2⟩
  have hcard : (#((primorial z).divisors.filter (· ≤ w ^ 2)) : ℝ) ≤ (w : ℝ) ^ 2 := by
    exact_mod_cast (card_le_card hsub).trans (by simp)
  calc (#((primorial z).divisors.filter (· ≤ w ^ 2)) : ℝ) * (w : ℝ) ^ 6
      ≤ (w : ℝ) ^ 2 * (w : ℝ) ^ 6 := by gcongr
    _ = ((z : ℝ) + 1) ^ 8 := by rw [hw]; push_cast; ring

/-! ## The main term -/

/-- `h(m) = 2^Ω(m)/m` on odd `m`, and `0` on even `m`. It is completely multiplicative, and
`h(p) = 2/p = ν(p)` at odd primes. -/
noncomputable def h2 : ℕ →* ℝ where
  toFun m := if Odd m then (2 : ℝ) ^ Ω m / m else 0
  map_one' := by simp
  map_mul' a b := by
    simp only [Nat.odd_mul]
    by_cases ha : Odd a
    · by_cases hb : Odd b
      · rw [if_pos ⟨ha, hb⟩, if_pos ha, if_pos hb, cardFactors_mul ha.pos.ne' hb.pos.ne', pow_add,
          Nat.cast_mul, mul_div_mul_comm]
      · simp [hb]
    · simp [ha]

lemma h2_apply (m : ℕ) : h2 m = if Odd m then (2 : ℝ) ^ Ω m / m else 0 := rfl

lemma h2_nonneg (m : ℕ) : 0 ≤ h2 m := by rw [h2_apply]; split_ifs <;> positivity

/-- At an odd prime `p`, `h(p) = ν(p) = 2/p`. -/
lemma h2_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) : h2 p = Salt.TwinSieve.nu p := by
  rw [h2_apply, if_pos hodd, cardFactors_apply_prime hp, Salt.TwinSieve.nu_apply,
    rho_odd_prime hp (by rintro rfl; exact absurd hodd (by decide))]
  norm_num

/-- **Radical fibres** (Euler product). If every `m ∈ F` has radical `ℓ`, then
`∑_{m ∈ F} h(m) ≤ h(ℓ) ∏_{p ∣ ℓ} (1 - h(p))⁻¹`: the `k = m/ℓ` are distinct, with all their
prime factors dividing `ℓ`, and `∑ h(k)` over all such `k` is the Euler product. -/
lemma sum_h2_le (ℓ : ℕ) (F : Finset ℕ) (hF : ∀ m ∈ F, radical m = ℓ) :
    ∑ m ∈ F, h2 m ≤ h2 ℓ * ∏ p ∈ ℓ.primeFactors, (1 - h2 p)⁻¹ := by
  have hlt : ∀ {p : ℕ}, p.Prime → ‖h2 p‖ < 1 := fun {p} hp => by
    rw [Real.norm_of_nonneg (h2_nonneg p), h2_apply]
    split_ifs with hodd
    · rw [cardFactors_apply_prime hp, pow_one, div_lt_one (by exact_mod_cast hp.pos)]
      have : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
      exact_mod_cast (by have := hp.two_le; omega : 2 < p)
    · norm_num
  have hE := hasSum_subtype_iff_indicator.1
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hlt
      ℓ.primeFactors).2
  rw [filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp] at hE
  have hdvd : ∀ m ∈ F, ℓ ∣ m := fun m hm => hF m hm ▸ radical_dvd_self
  calc ∑ m ∈ F, h2 m
      = h2 ℓ * ∑ m ∈ F, (Nat.factoredNumbers ℓ.primeFactors).indicator (⇑h2) (m / ℓ) := by
        rw [mul_sum]
        refine sum_congr rfl fun m hm => ?_
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [Nat.zero_div, Set.indicator_of_notMem fun h =>
            Nat.ne_zero_of_mem_factoredNumbers h rfl, mul_zero, h2_apply, if_neg (by decide)]
        have hpf : m.primeFactors = ℓ.primeFactors := by
          rw [← hF m hm, ← primeFactors_eq_natPrimeFactors, primeFactors_radical]
        have hk : m / ℓ ∈ Nat.factoredNumbers ℓ.primeFactors :=
          Nat.mem_factoredNumbers_of_primeFactors_subset
            ((Nat.div_ne_zero_iff_of_dvd (hdvd m hm)).2 ⟨hm0, hF m hm ▸ (Nat.radical_pos m).ne'⟩)
            ((Nat.primeFactors_mono (Nat.div_dvd_of_dvd (hdvd m hm)) hm0).trans hpf.subset)
        rw [Set.indicator_of_mem hk, ← map_mul, Nat.mul_div_cancel' (hdvd m hm)]
    _ ≤ h2 ℓ * ∏ p ∈ ℓ.primeFactors, (1 - h2 p)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (h2_nonneg ℓ)
        rw [← sum_image fun a ha b hb h => (Nat.div_left_inj (hdvd a ha) (hdvd b hb)).1 h]
        exact sum_le_hasSum _ (fun k _ => Set.indicator_nonneg (fun k _ => h2_nonneg k) k) hE

/-- On odd squarefree `ℓ`, `h(ℓ) = ν(ℓ)`: both are multiplicative and agree at odd primes. -/
lemma h2_eq_nu {ℓ : ℕ} (hodd : Odd ℓ) (hsq : Squarefree ℓ) : h2 ℓ = Salt.TwinSieve.nu ℓ := by
  rw [← Salt.TwinSieve.nu_mult.prod_primeFactors hsq]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  rw [map_prod]
  exact prod_congr rfl fun p hp => h2_prime (Nat.prime_of_mem_primeFactors hp)
    (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))

/-- **The main term.** `∑_{m < z, m odd} h(m) ≤ G`. Group the odd `m < z` by their radical `ℓ`:
an odd squarefree `ℓ < z`, so `ℓ ∣ z#` and `ℓ² ≤ (z+1)²`. Each fibre is at most
`h(ℓ) ∏_{p ∣ ℓ} (1 - h(p))⁻¹` (`sum_h2_le`), which is Selberg's term
`g(ℓ) = ν(ℓ) ∏_{p ∣ ℓ} (1 - ν(p))⁻¹` because `h = ν` there. -/
lemma sum_h2_le_boundingSum (M z : ℕ) :
    ∑ m ∈ (range z).filter Odd, h2 m ≤ Salt.SelbergPort.selbergBoundingSum (twinSelberg M z) := by
  classical
  have hmaps : ∀ m ∈ (range z).filter Odd,
      radical m ∈ (range z).filter fun ℓ => Odd ℓ ∧ Squarefree ℓ := fun m hm => by
    simp only [mem_filter, mem_range] at hm ⊢
    exact ⟨(Nat.radical_le_self_iff.2 hm.2.pos.ne').trans_lt hm.1,
      hm.2.of_dvd_nat radical_dvd_self, squarefree_radical⟩
  rw [← sum_fiberwise_of_maps_to hmaps, Salt.SelbergPort.selbergBoundingSum, ← sum_filter]
  calc _ ≤ ∑ ℓ ∈ (range z).filter (fun ℓ => Odd ℓ ∧ Squarefree ℓ),
          h2 ℓ * ∏ p ∈ ℓ.primeFactors, (1 - h2 p)⁻¹ :=
        sum_le_sum fun ℓ _ => sum_h2_le ℓ _ fun m hm => (mem_filter.1 hm).2
    _ = ∑ ℓ ∈ (range z).filter (fun ℓ => Odd ℓ ∧ Squarefree ℓ),
          (twinSelberg M z).selbergTerms ℓ := by
        refine sum_congr rfl fun ℓ hℓ => ?_
        obtain ⟨hodd, hsq⟩ := (mem_filter.1 hℓ).2
        rw [BoundingSieve.selbergTerms_apply, h2_eq_nu hodd hsq]
        exact congrArg _ (prod_congr rfl fun p hp => by
          rw [h2_prime (Nat.prime_of_mem_primeFactors hp)
            (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))]; rfl)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun l hl _ =>
        (BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.1 hl).1)).le
      simp only [mem_filter, mem_range] at hℓ
      refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hℓ.2.2.dvd_primorial.trans
        (primorial_dvd_primorial hℓ.1.le), (primorial_pos z).ne'⟩, ?_⟩
      change (ℓ : ℝ) ^ 2 ≤ ((z : ℝ) + 1) ^ 2
      have : (ℓ : ℝ) ≤ z := by exact_mod_cast hℓ.1.le
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2

/-- `(∑_{i<j} 1/(2i+1))² ≤ ∑_{m < 4j², m odd} h(m)`: expanding the square, the pairs `(i, i')`
with `(2i+1)(2i'+1) = m` number at most `τ(m) ≤ 2^Ω(m)`, since `2i+1 ∣ m` determines the pair. -/
lemma oddRecip_sq_le (j : ℕ) :
    (∑ i ∈ range j, (1 : ℝ) / (2 * i + 1)) ^ 2 ≤ ∑ m ∈ (range (4 * j ^ 2)).filter Odd, h2 m := by
  have hmaps : ∀ p ∈ range j ×ˢ range j,
      (2 * p.1 + 1) * (2 * p.2 + 1) ∈ (range (4 * j ^ 2)).filter Odd := fun p hp => by
    simp only [mem_product, mem_range] at hp
    simp only [mem_filter, mem_range]
    exact ⟨by nlinarith, (odd_two_mul_add_one _).mul (odd_two_mul_add_one _)⟩
  rw [sq, sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun m hm => ?_
  rw [sum_congr rfl fun p hp => show (1 : ℝ) / (2 * p.1 + 1) * (1 / (2 * p.2 + 1)) = 1 / m by
    rw [← (mem_filter.1 hp).2]; push_cast; rw [one_div_mul_one_div]]
  rw [sum_const, nsmul_eq_mul, mul_one_div, h2_apply, if_pos (mem_filter.1 hm).2]
  gcongr
  refine ((Nat.cast_le (α := ℝ)).2 ((card_le_card_of_injOn (fun p : ℕ × ℕ => 2 * p.1 + 1)
    (fun p hp => ?_) fun p hp q hq hpq => ?_).trans
    (card_divisors_le_two_pow_cardFactors (mem_filter.1 hm).2.pos.ne'))).trans_eq (by norm_num)
  · have hp' := (mem_filter.1 hp).2
    exact Nat.mem_divisors.2 ⟨⟨2 * p.2 + 1, hp'.symm⟩, by rw [← hp']; positivity⟩
  · have hp' := (mem_filter.1 hp).2
    have hq' := (mem_filter.1 hq).2
    have h1 : p.1 = q.1 := by simp only at hpq; omega
    have h2 : 2 * p.2 + 1 = 2 * q.2 + 1 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * p.1 + 1) (by rw [hp', h1, hq'])
    exact Prod.ext h1 (by omega)

/-- `log (j+1) ≤ 2 ∑_{i<j} 1/(2i+1)`, from `log (j+1) ≤ H_j` and `1/(i+1) ≤ 2/(2i+1)`. -/
lemma log_le_oddRecip (j : ℕ) : Real.log (j + 1) ≤ 2 * ∑ i ∈ range j, (1 : ℝ) / (2 * i + 1) := by
  have h := log_add_one_le_harmonic j
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  push_cast at h
  refine h.trans ?_
  rw [mul_sum]
  gcongr with i
  rw [mul_one_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ## The counting bound -/

/-- Twin primes `p ≤ N` are either `≤ z`, or have `p(p+2)` coprime to `z#`. -/
lemma twinPrimeCounting_le (N z : ℕ) :
    twinPrimeCounting N
      ≤ z + 1 + #{n ∈ range (N + 1) | Nat.Coprime (primorial z) (n * (n + 2))} := by
  have hcop : ∀ q, q.Prime → z < q → Nat.Coprime (primorial z) q := fun q hq hzq =>
    ((Nat.Prime.coprime_iff_not_dvd hq).2 fun h => by
      have := hq.dvd_primorial_iff.1 h; omega).symm
  rw [twinPrimeCounting, Nat.count_eq_card_filter_range,
    ← card_filter_add_card_filter_not (fun p => p ≤ z), filter_filter, filter_filter]
  gcongr with p hp
  · exact (card_le_card fun p hp => by simp only [mem_filter, mem_range] at hp ⊢; omega).trans
      (card_range _).le
  · rintro ⟨⟨hp1, hp2⟩, hpz⟩
    exact Nat.Coprime.mul_right (hcop p hp1 (by omega)) (hcop _ hp2 (by omega))

/-- **Selberg's bound for twin primes.** For `j ≥ 1`, sifting by the primes `≤ z = 4j²` gives
`π₂(N) ≤ z + 1 + 4(N+1)/log²(j+1) + (z+1)⁸`: the main term `G` is at least
`(∑_{i<j} 1/(2i+1))² ≥ log²(j+1)/4`. -/
theorem twin_sieve_bound (N j : ℕ) (hj : 1 ≤ j) :
    (twinPrimeCounting N : ℝ)
      ≤ 4 * j ^ 2 + 1 + 4 * (N + 1) / Real.log (j + 1) ^ 2 + (4 * j ^ 2 + 1 : ℝ) ^ 8 := by
  have hsel := Salt.SelbergPort.selberg_bound_simple (twinSelberg (N + 1) (4 * j ^ 2))
  have herr := errSum_le (N + 1) (4 * j ^ 2)
  have hlog : 0 < Real.log (j + 1) := Real.log_pos (by exact_mod_cast Nat.lt_succ_of_le hj)
  have hS : Real.log (j + 1) ^ 2 / 4
      ≤ Salt.SelbergPort.selbergBoundingSum (twinSelberg (N + 1) (4 * j ^ 2)) := by
    have h := log_le_oddRecip j
    calc Real.log (j + 1) ^ 2 / 4 ≤ (∑ i ∈ range j, (1 : ℝ) / (2 * i + 1)) ^ 2 := by nlinarith
      _ ≤ _ := oddRecip_sq_le j
      _ ≤ _ := sum_h2_le_boundingSum _ _
  have hL := pow_pos hlog 2
  have hmain : (twinSelberg (N + 1) (4 * j ^ 2)).totalMass
      / Salt.SelbergPort.selbergBoundingSum (twinSelberg (N + 1) (4 * j ^ 2))
      ≤ 4 * (N + 1) / Real.log (j + 1) ^ 2 := by
    change ((N + 1 : ℕ) : ℝ) / _ ≤ _
    rw [div_le_div_iff₀ (by linarith) hL]
    push_cast; nlinarith
  have hcount : (twinPrimeCounting N : ℝ)
      ≤ ((4 * j ^ 2 + 1 : ℕ) : ℝ) + (twinSelberg (N + 1) (4 * j ^ 2)).siftedSum := by
    rw [BoundingSieve.siftedSum, sum_support_ite]
    exact_mod_cast twinPrimeCounting_le N (4 * j ^ 2)
  push_cast at herr hcount
  linarith

/-- **N5.3, by Selberg's bound.** `π₂(x) = O(x / log² x)`: `twin_sieve_bound` with
`j = ⌊x^(1/32)⌋`, so that `j¹⁶ ≤ √x = o(x / log² x)` and `log (j+1) ≥ (log x)/32`. -/
theorem twinCountingBigO : TwinCountingBigO := by
  have hsmall : ∀ᶠ x : ℝ in atTop, x ^ (1 / 2 : ℝ) * Real.log x ^ 2 ≤ x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      one_pos, eventually_ge_atTop 1] with x hx hx1
    have h0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _), Real.norm_of_nonneg h0,
      one_mul, Real.rpow_two] at hx
    calc x ^ (1 / 2 : ℝ) * Real.log x ^ 2 ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hx h0
      _ = x := by rw [← Real.rpow_add (by linarith)]; norm_num
  refine IsBigO.of_bound (5 + 5 ^ 8 + 8192) ?_
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hx0 : 0 < x := by linarith
  obtain ⟨j, hjle, hjlt⟩ : ∃ j : ℕ, (j : ℝ) ≤ x ^ (1 / 32 : ℝ) ∧ x ^ (1 / 32 : ℝ) < j + 1 :=
    ⟨_, Nat.floor_le (Real.rpow_nonneg hx0.le _), Nat.lt_floor_add_one _⟩
  have hj0 : 0 < j := by
    have := Real.one_le_rpow (by linarith : 1 ≤ x) (by norm_num : (0 : ℝ) ≤ 1 / 32)
    exact_mod_cast (by linarith : (0 : ℝ) < j)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have hj16 : (j : ℝ) ^ 16 ≤ x ^ (1 / 2 : ℝ) := by
    calc (j : ℝ) ^ 16 ≤ (x ^ (1 / 32 : ℝ)) ^ 16 := by gcongr
      _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : Real.log x / 32 ≤ Real.log (j + 1) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hjlt.le
    rw [Real.log_rpow hx0] at h; linarith
  have hL : 0 < Real.log x ^ 2 := by positivity
  have hsq : x ^ (1 / 2 : ℝ) ≤ x / Real.log x ^ 2 := by rw [le_div_iff₀ hL]; exact hx
  have hpoly : 4 * (j : ℝ) ^ 2 + 1 + (4 * (j : ℝ) ^ 2 + 1) ^ 8 ≤ (5 + 5 ^ 8) * (j : ℝ) ^ 16 := by
    have h5 : 4 * (j : ℝ) ^ 2 + 1 ≤ 5 * (j : ℝ) ^ 2 := by nlinarith
    have h8 : (4 * (j : ℝ) ^ 2 + 1) ^ 8 ≤ 5 ^ 8 * (j : ℝ) ^ 16 :=
      (pow_le_pow_left₀ (by positivity) h5 8).trans_eq (by ring)
    nlinarith [pow_le_pow_right₀ hj1 (by norm_num : 2 ≤ 16)]
  have hmain : 4 * ((⌊x⌋₊ : ℝ) + 1) / Real.log (j + 1) ^ 2 ≤ 8192 * (x / Real.log x ^ 2) := by
    calc 4 * ((⌊x⌋₊ : ℝ) + 1) / Real.log (j + 1) ^ 2 ≤ 4 * (2 * x) / (Real.log x / 32) ^ 2 :=
          div_le_div₀ (by positivity) (by linarith [Nat.floor_le hx0.le]) (by positivity)
            (pow_le_pow_left₀ (by positivity) hlog 2)
      _ = 8192 * (x / Real.log x ^ 2) := by field_simp; ring
  have hbound := twin_sieve_bound ⌊x⌋₊ j hj0
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg hx0.le hL.le)]
  linarith

end Salt.BrunUpper
