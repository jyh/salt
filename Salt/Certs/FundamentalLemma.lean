/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Chen.BrunEll1
import Salt.HB.RosserDim4FL

/-!
# COMPREHENSIBILITY CERTIFICATE — the fundamental lemma of the sieve

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
`Salt.HB.fl_dim4_lower` and `Salt.HB.fl_dim4_upper`, which take the size of the sieving density and
the block decomposition as hypotheses, joined to `Salt.HB.hMert_dim4` and to
`Salt.BrunLower.hcorr_lower` and `hcorr_upper`, which prove those, and to the level bound
`Salt.HB.flB_level_bound`, for a general sifted sum.

## WHAT IT SAYS, in one sentence
**Sift a finite set of integers by any odd primes below a very large `z`, when about four parts in
`p` of it, or fewer, are divisible by `p`: what is left is what independence would leave, up to the
fraction `4^{25−s}` of it and the errors of level `z^s`.**

So once the set is known to be well distributed up to a large power `z^s` of the sifting limit, the
sieve gives an asymptotic count and not only a bound. The weights are Brun's, in the form that
Halberstam and Richert gave them, at sieve dimension 4.

## WHAT IT DOES NOT SAY
* **`z` is very large**: `z ≥ e^{e^{1500}}`. The number comes from the error terms of Mertens' sums
  in the proof; no attempt was made here to lower it.
* **Nothing for `s` near `25` or below.** At `s = 25` the error is as large as the main term. In the
  classical form the error decreases like `s^{−s}`; here it is `4^{−s}`, with a large constant.
* **The prime `2` is left out.** It has to be dealt with before, by the choice of the set.
* **Nothing about the errors `R`** in the first theorem. To bound them is the work of whoever uses
  it. In `cert_fundamental_lemma_interval` they are bounded.

## DIRECTION (rule 3)
**A composition.** The landed pair holds for any weight parameter `0 < λ` with `λ·e^{1+λ} < 1`, with
the error `C(λ, Λ)·λ^s` for `s ≥ levelE Λ`, `Λ` the scale of Brun's ladder, and assumes the two
facts named above; here `λ = 1/4`, both facts are
proved, and `14·e^{31} ≤ 4^{25}` stands in the place of the constant. The upper side of the landed
theorem is four times better than the lower one; here both have the larger error.

The library also has this sieve for a general sifted sum in another form, `Salt.HB.brun_lower_dim4`
and `Salt.HB.brun_upper_dim4`: a depth stands there in the place of the level, and each single error
is assumed to be small. Here the errors are only added up, over the `d` up to `z^s`.

## WITNESS (rule 6)
Kind: **an application with every hypothesis met**, `cert_fundamental_lemma_interval`: the integers
up to `N`, and any product of different odd primes below `z`.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Finset

/-- The constant of the landed theorem: `14·e^31 ≤ 4^25`. -/
private theorem fundamentalLemma_const : 14 * Real.exp 31 ≤ (4 : ℝ) ^ (25 : ℝ) := by
  have h : Real.exp 31 ≤ 2.72 ^ 31 := by
    have h1 : Real.exp 31 = Real.exp 1 ^ 31 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 31
  have h4 : (4 : ℝ) ^ (25 : ℝ) = 4 ^ 25 := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [h4]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)

/-- The fundamental lemma in the words of the library: Brun's weights at dimension 4. -/
private theorem fundamentalLemma_core (S : BoundingSieve) (hX : 0 ≤ S.totalMass) {z s : ℝ}
    (hz : Real.exp (Real.exp 1500) ≤ z) (hs : 25 ≤ s)
    (hp : ∀ p ∈ S.prodPrimes.primeFactors, p ≠ 2 ∧ (p : ℝ) < z ∧
      S.nu p ≤ (4 * p - 2) / (p * (p + 1))) :
    |S.siftedSum - S.totalMass * Salt.BrunLower.W S|
      ≤ (4 : ℝ) ^ (25 - s) * S.totalMass * Salt.BrunLower.W S
        + Salt.Chen.rosserRemainder S (⌊z ^ s⌋₊ + 1) := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  have hzT : Salt.BrunLower.zThresh (1 / 4) ≤ z := by
    refine le_trans ?_ hz
    rw [Salt.BrunLower.zThresh]
    exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num))
  have hz0 : 0 < z := (Real.exp_pos _).trans_le hz
  have hz1 : 1 < z := (Real.one_lt_exp_iff.mpr (Real.exp_pos _)).trans_le hz
  have hll : 1500 ≤ Real.log (Real.log z) := by
    have h1 : Real.exp 1500 ≤ Real.log z := (Real.le_log_iff_exp_le hz0).mpr hz
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)).mpr h1
  obtain ⟨L, hL⟩ : ∃ L, L = Salt.HB.Lam4 (1 / 4) z := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ Salt.HB.Lam4_pos h4 le_rfl hzT
  have hL10 : 1 / 10 ≤ L := by
    have h : 300 / Real.log (Real.log z) ≤ 1 / 5 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [hL, Salt.HB.Lam4]
    linarith
  have hE : Salt.HB.levelE L ≤ s := by
    have h := (Salt.HB.levelE_anti (by norm_num) hL10).trans Salt.HB.levelE_tenth_le
    linarith
  have hb := Salt.HB.one_le_flB hE
  have hlt : ∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) < z := fun p h => (hp p h).2.1
  have hnu : ∀ p ∈ S.prodPrimes.primeFactors, S.nu p ≤ Salt.HB.Gdens p / p := fun p h => by
    refine (hp p h).2.2.trans_eq ?_
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
    rw [Salt.HB.Gdens]
    field_simp
    ring
  have hM := Salt.HB.hMert_dim4 S h4 le_rfl hzT hlt (fun p h => (hp p h).1) hnu
  rw [← hL] at hM
  have h12 := Salt.HB.lam_exp_lt_one h4 le_rfl
  have hk := Salt.HB.kappa_dim4 (1 / 4)
  have hlow := Salt.HB.fl_dim4_lower S h4 h12 hE (Salt.BrunLower.windowPrimes S L z)
    (Salt.BrunLower.windowPrimes_subset S L z) (Salt.BrunLower.Wratio S L z)
    (fun n _ => (Salt.BrunLower.Wratio_pos S L z n).le) (Salt.BrunLower.Wratio_le_exp S hk hM)
    (Salt.BrunLower.windowSum_le S hk hM) (Salt.BrunLower.hcorr_lower S hL0 hz1 hb hlt)
  have hupp := Salt.HB.fl_dim4_upper S h4 h12 hE (Salt.BrunLower.windowPrimes S L z)
    (Salt.BrunLower.windowPrimes_subset S L z) (Salt.BrunLower.Wratio S L z)
    (fun n _ => (Salt.BrunLower.Wratio_pos S L z n).le) (Salt.BrunLower.Wratio_le_exp S hk hM)
    (Salt.BrunLower.windowSum_le S hk hM) (Salt.BrunLower.hcorr_upper S hL0 hz1 hb hlt)
  have hlev : ∀ side, 1 ≤ side → ∀ d, d ∣ S.prodPrimes →
      Salt.BrunLower.chi L z side (Salt.HB.flB s L) d → (d : ℝ) < ⌊z ^ s⌋₊ + 1 :=
    fun side hside d hd hc => by
      have hP0 := S.prodPrimes_squarefree.ne_zero
      have h := Salt.HB.flB_level_bound hL0 hz1 hside hE (ne_zero_of_dvd_ne_zero hP0 hd)
        (S.prodPrimes_squarefree.squarefree_of_dvd hd)
        (fun p hpd => hlt p (Nat.primeFactors_mono hd hP0 hpd)) hc
      exact_mod_cast Nat.lt_succ_of_le (Nat.le_floor h)
  have hlo := Salt.Chen.linear_sieve_lower S (Salt.Chen.blockTruncSieve₂ L z _ hb) rfl
    (hlev 2 (by norm_num)) hX hlow
  have hup := (BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := S) _
    ((Salt.Chen.blockTruncSieve L z _ hb).isUpperMoebius rfl)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hupp hX)
        (Salt.Chen.errSum_lam_le (Salt.Chen.blockTruncSieve L z _ hb) S (hlev 1 le_rfl)))
  have herr : Salt.HB.flConst (1 / 4) L * Real.exp (-Salt.HB.flRate (1 / 4) * s)
      ≤ (4 : ℝ) ^ (25 - s) := by
    have h : Real.exp (-Salt.HB.flRate (1 / 4) * s) = (4 : ℝ) ^ (-s) := by
      rw [Salt.HB.flRate, neg_neg, Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv,
        neg_mul, mul_neg]
    rw [h, sub_eq_add_neg, Real.rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_right
      ((Salt.HB.flConst_quarter_le hL10).trans fundamentalLemma_const)
      (Real.rpow_nonneg (by norm_num) _)
  have herr0 : 0 ≤ Salt.HB.flConst (1 / 4) L * Real.exp (-Salt.HB.flRate (1 / 4) * s) :=
    mul_nonneg (Salt.HB.flConst_pos h4 h12).le (Real.exp_pos _).le
  have hXW : 0 ≤ S.totalMass * Salt.BrunLower.W S :=
    mul_nonneg hX (Salt.BrunLower.W_pos S).le
  have h1 := mul_le_mul_of_nonneg_left herr hXW
  have h0 := mul_nonneg hXW herr0
  rw [abs_le]
  constructor <;> linarith

/-- **The fundamental lemma of the sieve, for dimension at most 4.** Sift a finite set `A` of
integers, with weights `a(n) ≥ 0`, by the primes that divide a squarefree `P`. Suppose that for
`d ∣ P` the weight of the multiples of `d` is about `g(d)·X`, with `g` multiplicative, and that
every prime `p ∣ P` is odd, is below `z`, and has `0 < g(p) ≤ (4p − 2)/(p(p + 1))`. Let
`z ≥ e^{e^{1500}}`, put `V = ∏_{p ∣ P} (1 − g(p))`, and for `s ≥ 25` let `R` be the sum of
`|∑_{n ∈ A, d ∣ n} a(n) − g(d)·X|` over the `d ∣ P` up to `z^s`. Then the weight that is left, the
sum of `a(n)` over the `n ∈ A` with no factor in common with `P`, differs from `X·V` by at most
`4^{25−s}·X·V + R`.

(The condition on `g(p)` holds if `g(p) ≤ 2/p`, and for `p ≥ 5` if `g(p) ≤ 3/p`.) -/
theorem cert_fundamental_lemma (A : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {P : ℕ}
    (hP : Squarefree P) {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) {X : ℝ} (hX : 0 ≤ X)
    {z : ℝ} (hz : Real.exp (Real.exp 1500) ≤ z)
    (hp : ∀ p ∈ P.primeFactors, p ≠ 2 ∧ (p : ℝ) < z ∧
      0 < g p ∧ g p ≤ (4 * p - 2) / (p * (p + 1)))
    {s V R : ℝ} (hs : 25 ≤ s) (hV : V = ∏ p ∈ P.primeFactors, (1 - g p))
    (hR : R = ∑ d ∈ P.divisors with ((d : ℕ) : ℝ) ≤ z ^ s, |∑ n ∈ A with d ∣ n, a n - g d * X|) :
    |∑ n ∈ A with n.Coprime P, a n - X * V| ≤ 4 ^ (25 - s) * X * V + R := by
  have hmem : ∀ p : ℕ, p.Prime → p ∣ P → p ∈ P.primeFactors := fun p hpp hd =>
    Nat.mem_primeFactors.mpr ⟨hpp, hd, hP.ne_zero⟩
  have hlt1 : ∀ p : ℕ, p.Prime → p ∣ P → g p < 1 := fun p hpp hd => by
    obtain ⟨h2, -, -, hgp⟩ := hp p (hmem p hpp hd)
    have h3 : (3 : ℝ) ≤ p := by
      have := hpp.two_le
      exact_mod_cast (by omega : 3 ≤ p)
    refine hgp.trans_lt ?_
    rw [div_lt_one (by positivity)]
    nlinarith
  let S : BoundingSieve :=
    { support := A
      prodPrimes := P
      prodPrimes_squarefree := hP
      weights := a
      weights_nonneg := ha
      totalMass := X
      nu := g
      nu_mult := hg
      nu_pos_of_prime := fun p hpp hd => (hp p (hmem p hpp hd)).2.2.1
      nu_lt_one_of_prime := hlt1 }
  have hsift : S.siftedSum = ∑ n ∈ A with n.Coprime P, a n := by
    rw [BoundingSieve.siftedSum, ← sum_filter]
    exact sum_congr (filter_congr fun n _ => Nat.coprime_comm) fun _ _ => rfl
  have hrem : Salt.Chen.rosserRemainder S (⌊z ^ s⌋₊ + 1) = R := by
    have hz0 : 0 ≤ z ^ s := Real.rpow_nonneg ((Real.exp_pos _).le.trans hz) s
    rw [hR, Salt.Chen.rosserRemainder, ← sum_filter]
    refine sum_congr (filter_congr fun d _ => ?_) fun d _ => ?_
    · rw [← Nat.le_floor_iff hz0, ← Nat.lt_succ_iff]
      exact_mod_cast Iff.rfl
    · rw [BoundingSieve.rem, BoundingSieve.multSum, ← sum_filter]
  have hWV : Salt.BrunLower.W S = V := hV.symm
  have h := fundamentalLemma_core S hX hz hs
    fun p hq => ⟨(hp p hq).1, (hp p hq).2.1, (hp p hq).2.2.2⟩
  rwa [hsift, hrem, hWV] at h

/-- **An application, with nothing left open: the integers up to `N`.** Let `P` be a product of
different odd primes, all below `z`, where `z ≥ e^{e^{1500}}`, and let `s ≥ 25`. The number of
`n ≤ N` with no factor in common with `P` differs from `N·∏_{p ∣ P} (1 − 1/p)` by at most the part
`4^{25−s}` of that number, and `z^s` more. -/
theorem cert_fundamental_lemma_interval (N : ℕ) {P : ℕ} (hP : Squarefree P) {z : ℝ}
    (hz : Real.exp (Real.exp 1500) ≤ z) (hp : ∀ p ∈ P.primeFactors, p ≠ 2 ∧ (p : ℝ) < z)
    {s V : ℝ} (hs : 25 ≤ s) (hV : V = ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) :
    |(#{n ∈ Icc 1 N | n.Coprime P} : ℝ) - N * V| ≤ 4 ^ (25 - s) * N * V + z ^ s := by
  let g : ArithmeticFunction ℝ := ⟨fun n => 1 / (n : ℝ), by simp⟩
  have hgv : ∀ n : ℕ, g n = 1 / (n : ℝ) := fun _ => rfl
  have hg : g.IsMultiplicative := by
    refine ⟨by simp [hgv], fun {m n} _ => ?_⟩
    rw [hgv, hgv, hgv, Nat.cast_mul, one_div_mul_one_div]
  have hz0 : 0 ≤ z ^ s := Real.rpow_nonneg ((Real.exp_pos _).le.trans hz) s
  have h := cert_fundamental_lemma (Icc 1 N) (a := fun _ => 1) (fun _ => zero_le_one) hP hg
    (Nat.cast_nonneg N) hz (fun p hq => ?_) hs hV rfl
  · have hcard : ∀ q : ℕ → Prop, ∀ _ : DecidablePred q,
        ∑ n ∈ Icc 1 N with q n, (1 : ℝ) = #{n ∈ Icc 1 N | q n} := fun q _ => by simp
    rw [hcard] at h
    refine h.trans (add_le_add_right ?_ _)
    calc ∑ d ∈ P.divisors with ((d : ℕ) : ℝ) ≤ z ^ s,
          |∑ n ∈ Icc 1 N with d ∣ n, (1 : ℝ) - g d * N|
        ≤ ∑ d ∈ P.divisors with ((d : ℕ) : ℝ) ≤ z ^ s, (1 : ℝ) := by
          refine sum_le_sum fun d hd => ?_
          have hd0 : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
          have hc : #{n ∈ Icc 1 N | d ∣ n} = N / d := by
            rw [← Nat.Ioc_filter_dvd_card_eq_div]
            rfl
          rw [hcard, hc, hgv, one_div_mul_eq_div, abs_le]
          have h1 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
          have h2 : (N : ℝ) / d < (N / d : ℕ) + 1 := by
            rw [← Nat.floor_div_eq_div (K := ℝ)]
            exact Nat.lt_floor_add_one _
          constructor <;> linarith
      _ ≤ ∑ d ∈ Icc 1 ⌊z ^ s⌋₊, (1 : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => zero_le_one
          obtain ⟨h1, h2⟩ := mem_filter.mp hd
          exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h1, Nat.le_floor h2⟩
      _ ≤ z ^ s := by
          simpa using Nat.floor_le hz0
  · have hpp := Nat.prime_of_mem_primeFactors hq
    have h3 : (3 : ℝ) ≤ p := by
      have := hpp.two_le
      have := (hp p hq).1
      exact_mod_cast (by omega : 3 ≤ p)
    refine ⟨(hp p hq).1, (hp p hq).2, by rw [hgv]; positivity, ?_⟩
    rw [hgv, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

end Salt.Certs
