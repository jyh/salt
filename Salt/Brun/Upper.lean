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
import Salt.Brun.M3Expansion
import Salt.Brun.M3Assembly
import Salt.Brun.M5Assembly

/-!
# Selberg's upper bound for twin primes: `π₂(x) ≪ x / log² x`

We sift `{n(n+2) : n ≤ N}` by the primes `p ≤ z` with Selberg's sieve at level `z²`
(`Salt.SelbergPort.selberg_bound_simple`). For `z = 4j²` this gives

`π₂(N) ≤ z + 1 + 4(N+1)/log²(j+1) + z⁸`,

because the main term is at least `log²(j+1)/4` and each remainder `|r_d|` is at most `d`.
Taking `j = ⌊x^(1/32)⌋` proves `TwinCountingBigO`.
-/

open Finset Filter Asymptotics ArithmeticFunction Salt.M3Expansion
open scoped ArithmeticFunction.omega

namespace Salt.BrunUpper

/-! ## The sieve -/

/-- The Selberg sieve for the twin primes below `M`: sift `{n(n+2) : n < M}` by the primes
`p ≤ z`, at level `z²`. -/
noncomputable def twinSelberg (M z : ℕ) (hz : 1 ≤ z) : SelbergSieve where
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
  level := (z : ℝ) ^ 2
  one_le_level := one_le_pow₀ (by exact_mod_cast hz)

/-- A sum over the support of the twin sieve that counts the `n < M` with property `p`. -/
lemma sum_support_ite (M z : ℕ) (hz : 1 ≤ z) (p : ℕ → Prop) [DecidablePred p] :
    ∑ a ∈ (twinSelberg M z hz).support, (if p a then (twinSelberg M z hz).weights a else 0)
      = #{n ∈ range M | p (n * (n + 2))} := by
  rw [show (twinSelberg M z hz).support = (range M).image fun n => n * (n + 2) from rfl,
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
lemma abs_rem_le (M z : ℕ) (hz : 1 ≤ z) {d : ℕ} (hd : d ≠ 0) :
    |(twinSelberg M z hz).rem d| ≤ d := by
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

/-- **The error term.** The Selberg error sum of the twin sieve is at most `z⁸`: at most `z²`
divisors `d ≤ z²` of `z#`, each contributing `3^ω(d) |r_d| ≤ d² · d ≤ z⁶`. -/
lemma errSum_le (M z : ℕ) (hz : 1 ≤ z) :
    ∑ d ∈ (twinSelberg M z hz).prodPrimes.divisors, (if (d : ℝ) ≤ (twinSelberg M z hz).level then
      (3 : ℝ) ^ ω d * |(twinSelberg M z hz).rem d| else 0) ≤ (z : ℝ) ^ 8 := by
  have hterm : ∀ d ∈ (primorial z).divisors, (if (d : ℝ) ≤ (twinSelberg M z hz).level then
      (3 : ℝ) ^ ω d * |(twinSelberg M z hz).rem d| else 0)
      ≤ if d ≤ z ^ 2 then (z : ℝ) ^ 6 else 0 := by
    intro d hd
    by_cases h : d ≤ z ^ 2
    · have h' : (d : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast h
      rw [if_pos (show (d : ℝ) ≤ (twinSelberg M z hz).level from h'), if_pos h]
      have hsq : (3 : ℝ) ^ ω d ≤ (d : ℝ) ^ 2 := by
        exact_mod_cast three_pow_omega_le_sq
          ((Salt.M5Assembly.primorial_squarefree z).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
      calc (3 : ℝ) ^ ω d * |(twinSelberg M z hz).rem d| ≤ (d : ℝ) ^ 2 * d :=
            mul_le_mul hsq (abs_rem_le M z hz (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)))
              (abs_nonneg _) (by positivity)
        _ ≤ ((z : ℝ) ^ 2) ^ 2 * (z : ℝ) ^ 2 := by gcongr
        _ = (z : ℝ) ^ 6 := by ring
    · have h' : ¬(d : ℝ) ≤ (twinSelberg M z hz).level := fun h' => by
        have h'' : (d : ℝ) ≤ (z : ℝ) ^ 2 := h'
        exact h (by exact_mod_cast h'')
      rw [if_neg h', if_neg h]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hsub : (primorial z).divisors.filter (· ≤ z ^ 2) ⊆ Icc 1 (z ^ 2) := fun d hd => by
    simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
    exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (primorial_pos z), hd.2⟩
  have hcard : (#((primorial z).divisors.filter (· ≤ z ^ 2)) : ℝ) ≤ (z : ℝ) ^ 2 := by
    exact_mod_cast (card_le_card hsub).trans (by simp)
  calc (#((primorial z).divisors.filter (· ≤ z ^ 2)) : ℝ) * (z : ℝ) ^ 6
      ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 6 := by gcongr
    _ = (z : ℝ) ^ 8 := by ring

/-! ## The main term -/

/-- The Selberg main term of the twin sieve dominates `∑ g(ℓ)` over odd squarefree `ℓ < z`:
each such `ℓ` divides `z#`, has `ℓ² ≤ z²`, and has Selberg term `g(ℓ)`. -/
lemma gTwin_sum_le_boundingSum (M z : ℕ) (hz : 1 ≤ z) :
    ∑ ℓ ∈ (range z).filter (fun ℓ => Odd ℓ ∧ Squarefree ℓ), gTwin ℓ
      ≤ Salt.SelbergPort.selbergBoundingSum (twinSelberg M z hz) := by
  classical
  have hdvd : ∀ ℓ ∈ (range z).filter (fun ℓ => Odd ℓ ∧ Squarefree ℓ), ℓ ∣ primorial z :=
    fun ℓ hℓ => by
      simp only [mem_filter, mem_range] at hℓ
      exact hℓ.2.2.dvd_primorial.trans (primorial_dvd_primorial hℓ.1.le)
  rw [Salt.SelbergPort.selbergBoundingSum, ← sum_filter]
  calc ∑ ℓ ∈ (range z).filter (fun ℓ => Odd ℓ ∧ Squarefree ℓ), gTwin ℓ
      = ∑ ℓ ∈ (range z).filter (fun ℓ => Odd ℓ ∧ Squarefree ℓ),
          (twinSelberg M z hz).selbergTerms ℓ := sum_congr rfl fun ℓ hℓ =>
        (Salt.TwinSieve.selbergTerms_eq_gTwin (N := 0)
          (hP := Salt.M5Assembly.primorial_squarefree z) (hdvd ℓ hℓ)
          (mem_filter.1 hℓ).2.1 (mem_filter.1 hℓ).2.2).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun l hl _ =>
        (BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.1 hl).1)).le
      refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdvd ℓ hℓ, (primorial_pos z).ne'⟩, ?_⟩
      have : (ℓ : ℝ) ≤ z := by exact_mod_cast (mem_range.1 (mem_filter.1 hℓ).1).le
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2

/-- `(∑_{i<j} 1/(2i+1))² ≤ ∑_{m < 4j², m odd} τ(m)/m`: expanding the square, the pairs
`(i, i')` with `(2i+1)(2i'+1) = m` number at most `τ(m)`, since `2i+1 ∣ m` determines the pair. -/
lemma oddRecip_sq_le (j : ℕ) :
    (∑ i ∈ range j, (1 : ℝ) / (2 * i + 1)) ^ 2
      ≤ ∑ m ∈ (range (4 * j ^ 2)).filter Odd, (#m.divisors : ℝ) / m := by
  have hmaps : ∀ p ∈ range j ×ˢ range j,
      (2 * p.1 + 1) * (2 * p.2 + 1) ∈ (range (4 * j ^ 2)).filter Odd := fun p hp => by
    simp only [mem_product, mem_range] at hp
    simp only [mem_filter, mem_range]
    exact ⟨by nlinarith, (odd_two_mul_add_one _).mul (odd_two_mul_add_one _)⟩
  rw [sq, sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun m hm => ?_
  rw [sum_congr rfl fun p hp => show (1 : ℝ) / (2 * p.1 + 1) * (1 / (2 * p.2 + 1)) = 1 / m by
    rw [← (mem_filter.1 hp).2]; push_cast; rw [one_div_mul_one_div]]
  rw [sum_const, nsmul_eq_mul, mul_one_div]
  gcongr
  refine card_le_card_of_injOn (fun p => 2 * p.1 + 1) (fun p hp => ?_) fun p hp q hq hpq => ?_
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

/-- **The main term grows like `log²`.** `∑ g(ℓ)` over odd squarefree `ℓ < 4j²` is at least
`log²(j+1)/4`: `g(ℓ)` dominates `ν*` on the radical fibre of `ℓ` (`nuStar_sum_le_gTwin_sum`),
`ν*(m) ≥ τ(m)/m` (`term_bound`), and `∑ τ(m)/m ≥ (∑ 1/(2i+1))²` (`oddRecip_sq_le`). -/
lemma log_sq_le_gTwin_sum (j : ℕ) :
    Real.log (j + 1) ^ 2 / 4
      ≤ ∑ ℓ ∈ (range (4 * j ^ 2)).filter (fun ℓ => Odd ℓ ∧ Squarefree ℓ), gTwin ℓ := by
  have h0 : 0 ≤ Real.log (j + 1) := Real.log_nonneg (by simp)
  have h := log_le_oddRecip j
  calc Real.log (j + 1) ^ 2 / 4 ≤ (∑ i ∈ range j, (1 : ℝ) / (2 * i + 1)) ^ 2 := by nlinarith
    _ ≤ ∑ m ∈ (range (4 * j ^ 2)).filter Odd, (#m.divisors : ℝ) / m := oddRecip_sq_le j
    _ ≤ ∑ m ∈ (range (4 * j ^ 2)).filter Odd, nuStar m :=
        sum_le_sum fun m hm => Salt.M3Assembly.term_bound (mem_filter.1 hm).2
    _ ≤ _ := nuStar_sum_le_gTwin_sum _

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

/-- **Selberg's bound for twin primes.** For `j ≥ 1`, sifting by the primes `≤ 4j²` at level
`(4j²)²` gives `π₂(N) ≤ 4j² + 1 + 4(N+1)/log²(j+1) + (4j²)⁸`. -/
theorem twin_sieve_bound (N j : ℕ) (hj : 1 ≤ j) :
    (twinPrimeCounting N : ℝ)
      ≤ 4 * j ^ 2 + 1 + 4 * (N + 1) / Real.log (j + 1) ^ 2 + (4 * j ^ 2 : ℝ) ^ 8 := by
  have hz : 1 ≤ 4 * j ^ 2 := by nlinarith
  have hsel := Salt.SelbergPort.selberg_bound_simple (twinSelberg (N + 1) (4 * j ^ 2) hz)
  have herr := errSum_le (N + 1) (4 * j ^ 2) hz
  have hS := (log_sq_le_gTwin_sum j).trans (gTwin_sum_le_boundingSum (N + 1) _ hz)
  have hsift : (twinSelberg (N + 1) (4 * j ^ 2) hz).siftedSum
      = #{n ∈ range (N + 1) | Nat.Coprime (primorial (4 * j ^ 2)) (n * (n + 2))} :=
    sum_support_ite _ _ hz _
  have hlog : 0 < Real.log (j + 1) := Real.log_pos (by exact_mod_cast Nat.lt_succ_of_le hj)
  have hL := pow_pos hlog 2
  have hmain : (twinSelberg (N + 1) (4 * j ^ 2) hz).totalMass
      / Salt.SelbergPort.selbergBoundingSum (twinSelberg (N + 1) (4 * j ^ 2) hz)
      ≤ 4 * (N + 1) / Real.log (j + 1) ^ 2 := by
    change ((N + 1 : ℕ) : ℝ) / _ ≤ _
    rw [div_le_div_iff₀ (by linarith) hL]
    push_cast; nlinarith
  have hcount : (twinPrimeCounting N : ℝ)
      ≤ ((4 * j ^ 2 + 1 : ℕ) : ℝ) + (twinSelberg (N + 1) (4 * j ^ 2) hz).siftedSum := by
    rw [hsift]; exact_mod_cast twinPrimeCounting_le N (4 * j ^ 2)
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
  refine IsBigO.of_bound (5 + 4 ^ 8 + 8192) ?_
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
  have hpoly : 4 * (j : ℝ) ^ 2 + 1 + (4 * (j : ℝ) ^ 2) ^ 8 ≤ (5 + 4 ^ 8) * (j : ℝ) ^ 16 := by
    nlinarith [pow_le_pow_right₀ hj1 (by norm_num : 2 ≤ 16), one_le_pow₀ (n := 16) hj1]
  have hmain : 4 * ((⌊x⌋₊ : ℝ) + 1) / Real.log (j + 1) ^ 2 ≤ 8192 * (x / Real.log x ^ 2) := by
    calc 4 * ((⌊x⌋₊ : ℝ) + 1) / Real.log (j + 1) ^ 2 ≤ 4 * (2 * x) / (Real.log x / 32) ^ 2 :=
          div_le_div₀ (by positivity) (by linarith [Nat.floor_le hx0.le]) (by positivity)
            (pow_le_pow_left₀ (by positivity) hlog 2)
      _ = 8192 * (x / Real.log x ^ 2) := by field_simp; ring
  have hbound := twin_sieve_bound ⌊x⌋₊ j hj0
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg hx0.le hL.le)]
  linarith

end Salt.BrunUpper
