/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Chen.A2Weighted
import Salt.Chen.FseqAntitone
import Salt.Chen.H4Cond
import Salt.Chen.SharpClose

/-!
# COMPREHENSIBILITY CERTIFICATE — the linear sieve, both sides

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified, all in
`Salt.Chen`: `linear_sieve_upper_rosser` and `linear_sieve_lower_rosser`, which take the comparison
of the main terms as a hypothesis, joined to `bjs_theorem6_sharpB_final_upper` and
`bjs_theorem6_sharpB_final_lower`, which prove that comparison, and to `h4_cond_of_base`, which
supplies the last hypothesis of those two.

## WHAT IT SAYS, in one sentence
**Sift a finite set of integers by large primes, when about one part in `p` of it, or less, is
divisible by `p`: with `s = log D / log z`, the part that is left is at most about `(3.5734/s)·X·V`
for `1 ≤ s ≤ 3` and at least about `0.9779·X·V` for `s ≥ 4`, up to the errors of level below `D`.**

`X` is the size of the set, `z` is above the primes that are used, `V` is the product of `1 − g(p)`,
which is what independence would leave, and `D` is the level up to which the set is known to be well
distributed. This is the sieve of Rosser and Iwaniec, in the explicit form of Bordignon, Johnston
and Starichkova (their Theorem 6).

## WHAT IT DOES NOT SAY
* **Small primes are left out.** Every prime used is at least `e^{40/log(1+ε)}`, and the error term
  is `140000·ε`: for an error of `0.0014` that is `ε = 10^{-8}` and primes above `e^{4·10^9}`. The
  primes below have to be dealt with by other means, before this sieve is used.
* **The constants are not the best ones.** The best upper function on `1 ≤ s ≤ 3` is
  `2e^γ/s = 3.5621…/s`, and the best lower one at `s = 4` is `e^γ·(log 3)/2 = 0.9783…`; neither is
  proved here. `cert_linear_sieve_functions` has the functions of the sieve themselves, cut off
  after as many steps as there are primes: above for every `s ≥ 1`, below for every `s ≥ 2`.
* **Nothing between `s = 3` and `s = 4` in the first theorem.** The second one covers it.
* **Nothing about the errors `R`.** To bound them is the work of whoever uses the sieve.

## DIRECTION (rule 3)
**A composition**, and neither stronger nor weaker than `Salt.Chen.linear_sieve_upper_chain` and
`Salt.Chen.linear_sieve_lower_chain`. Those two hold for any sieve weights of the same kind, at any
primes, and assume the comparison of the main terms; here the weights are Rosser's, the primes are
large and `g(p) ≤ 1/(p − 1)`, and nothing is assumed. The error `ε·C(ε)·e²·h(s)` of the landed
theorems is replaced by the larger `140000·ε`, and in the first theorem the functions by numbers.

## WITNESS (rule 6)
Kind: **satisfiability**, `cert_linear_sieve_witness`: `g(d) = 1/d`, with as many primes as one
likes.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Finset Salt.Chen

/-- The error term: `ε·C(ε)·e²·h(s) ≤ 140000·ε` for `0 < ε ≤ 1/1000`. -/
private theorem linearSieve_slack {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) (s : ℝ) :
    ε * CsharpB ε * Real.exp 2 * hBJS s ≤ 140000 * ε := by
  have hd : (3 : ℝ) / 200 ≤ 1 - chSharpB ε := by
    rw [chSharpB]
    linarith
  have hC : CsharpB ε ≤ 140000 := by
    rw [CsharpB, div_le_iff₀ (by linarith)]
    linarith
  have hC0 : 0 ≤ CsharpB ε := by
    rw [CsharpB]
    exact div_nonneg (by norm_num) (by linarith)
  have hh : Real.exp 2 * hBJS s ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hBJS_le_exp2 s) (Real.exp_pos 2).le).trans_eq ?_
    rw [← Real.exp_add]
    norm_num
  calc ε * CsharpB ε * Real.exp 2 * hBJS s = ε * CsharpB ε * (Real.exp 2 * hBJS s) := by ring
    _ ≤ ε * CsharpB ε * 1 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ 140000 * ε := by nlinarith

/-- Both sides of the linear sieve in the words of the library, no comparison assumed. -/
private theorem linearSieve_core {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) (S : BoundingSieve)
    (hX : 0 ≤ S.totalMass) {z D : ℕ}
    (hp : ∀ p ∈ S.prodPrimes.primeFactors, Real.exp (40 / Real.log (1 + ε)) ≤ p ∧ p < z ∧
      S.nu p ≤ 1 / ((p : ℝ) - 1)) (h1 : 1 ≤ logRatio z D) :
    S.siftedSum ≤ S.totalMass * (Salt.BrunLower.W S *
        (Fchain (maxDepth S) (logRatio z D) + 140000 * ε)) + rosserRemainder S D ∧
    (2 ≤ logRatio z D → S.totalMass * (Salt.BrunLower.W S *
        (fchain (maxDepth S) (logRatio z D) - 140000 * ε)) - rosserRemainder S D
          ≤ S.siftedSum) := by
  have hr : logRatio z D = Real.log D / Real.log z := rfl
  have hz2 : 2 ≤ z := by
    by_contra h
    have hz : z = 0 ∨ z = 1 := by omega
    rcases hz with rfl | rfl <;> norm_num [hr] at h1
  have hlz : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz2)
  have hle : Real.log z ≤ Real.log D := (one_le_div hlz).mp (hr ▸ h1)
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with rfl | h
    · rw [Nat.cast_zero, Real.log_zero] at hle
      linarith
    · exact h
  have hzD : z ≤ D := by
    exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast (by omega : 0 < z))
      (by exact_mod_cast hD0)).mp hle
  have hw3 : 3 ≤ w0R ε := by
    have hL : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hL1 : Real.log (1 + ε) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε by linarith)]
    have h40 : 40 ≤ 40 / Real.log (1 + ε) := by
      rw [le_div_iff₀ hL]
      linarith
    rw [w0R]
    linarith [Real.add_one_le_exp (40 / Real.log (1 + ε))]
  have hguard : ∀ q ∈ S.prodPrimes.primeFactors,
      3 ≤ (q : ℝ) ∧ 19 / Real.log q + 4 / ((q : ℝ) - 1) ≤ Real.log (1 + ε) := fun q hq =>
    ⟨hw3.trans (hp q hq).1, thresh_mono hw3 (hp q hq).1 (w0R_threshold hε)⟩
  have hlt : ∀ q ∈ S.prodPrimes.primeFactors, q < z := fun q hq => (hp q hq).2.1
  have hnu : ∀ q ∈ S.prodPrimes.primeFactors, S.nu q ≤ 1 / ((q : ℝ) - 1) :=
    fun q hq => (hp q hq).2.2
  have hW : 0 ≤ Salt.BrunLower.W S := (Salt.BrunLower.W_pos S).le
  have hs := linearSieve_slack hε hε' (logRatio z D)
  refine ⟨?_, fun h2 => ?_⟩
  · have hm := bjs_theorem6_sharpB_final_upper S z D ε (1 + ε) hD0 hlt hguard hnu hε.le hε' le_rfl
      (h4_cond_of_base ε (1 + ε) hε.le le_rfl) h1
    have h := linear_sieve_upper_rosser S D (hz2.trans hzD) hX _ _ ε (CsharpB ε) 1 le_rfl hm
    rw [one_mul] at h
    refine h.trans (add_le_add_left ?_ _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hW) hX
  · have hm := bjs_theorem6_sharpB_final_lower S z D ε (1 + ε) hD0 hlt hguard hnu hε.le hε' le_rfl
      (h4_cond_of_base ε (1 + ε) hε.le le_rfl) h2
    have h := linear_sieve_lower_rosser S D z hz2 hzD hlt hX _ _ ε (CsharpB ε) 1 le_rfl hm
    rw [one_mul] at h
    refine le_trans (sub_le_sub_right ?_ _) h
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hW) hX

/-- The same with the sieve written out: `S` is the sifted sum, `V` the product, `R` the
remainder. -/
private theorem linearSieve_out {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 1000)
    (A : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {P : ℕ} (hP : Squarefree P)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) {X : ℝ} (hX : 0 ≤ X) {z D : ℕ}
    (hp : ∀ p ∈ P.primeFactors, Real.exp (40 / Real.log (1 + ε)) ≤ p ∧ p < z ∧
      0 < g p ∧ g p ≤ 1 / ((p : ℝ) - 1))
    {V R : ℝ} (hV : V = ∏ p ∈ P.primeFactors, (1 - g p))
    (hR : R = ∑ d ∈ P.divisors with d < D, |∑ n ∈ A with d ∣ n, a n - g d * X|)
    (h1 : 1 ≤ logRatio z D) :
    0 ≤ V ∧ ∑ n ∈ A with n.Coprime P, a n
        ≤ X * (V * (Fchain P.primeFactors.card (logRatio z D) + 140000 * ε)) + R ∧
      (2 ≤ logRatio z D → X * (V * (fchain P.primeFactors.card (logRatio z D) - 140000 * ε)) - R
        ≤ ∑ n ∈ A with n.Coprime P, a n) := by
  have hmem : ∀ p : ℕ, p.Prime → p ∣ P → p ∈ P.primeFactors := fun p hpp hd =>
    Nat.mem_primeFactors.mpr ⟨hpp, hd, hP.ne_zero⟩
  have hlt1 : ∀ p : ℕ, p.Prime → p ∣ P → g p < 1 := fun p hpp hd => by
    obtain ⟨hw, -, -, hgp⟩ := hp p (hmem p hpp hd)
    have hL : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hL1 : Real.log (1 + ε) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε by linarith)]
    have h40 : 40 ≤ 40 / Real.log (1 + ε) := by
      rw [le_div_iff₀ hL]
      linarith
    have hp3 : (3 : ℝ) ≤ p := by linarith [Real.add_one_le_exp (40 / Real.log (1 + ε))]
    refine hgp.trans_lt ?_
    rw [div_lt_one (by linarith)]
    linarith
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
  have hrem : rosserRemainder S D = R := by
    rw [hR, rosserRemainder, ← sum_filter]
    refine sum_congr (filter_congr fun d _ => Nat.cast_lt) fun d _ => ?_
    rw [BoundingSieve.rem, BoundingSieve.multSum, ← sum_filter]
  have hWV : Salt.BrunLower.W S = V := hV.symm
  have h := linearSieve_core hε hε' S hX (z := z) (D := D)
    (fun p hq => ⟨(hp p hq).1, (hp p hq).2.1, (hp p hq).2.2.2⟩) h1
  rw [hsift, hrem, hWV] at h
  exact ⟨hWV ▸ (Salt.BrunLower.W_pos S).le, h⟩

/-- **The linear sieve, both sides.** Sift a finite set `A` of integers, with weights `a(n) ≥ 0`, by
the primes that divide a squarefree `P`. Suppose that for `d ∣ P` the weight of the multiples of `d`
is about `g(d)·X`, with `g` multiplicative, and that every prime `p ∣ P` has
`e^{40/log(1+ε)} ≤ p < z` and `0 < g(p) ≤ 1/(p − 1)`, where `0 < ε ≤ 1/1000`. Put
`V = ∏_{p ∣ P} (1 − g(p))`, take a level `D`, let `s = log D / log z`, and let `R` be the sum of
`|∑_{n ∈ A, d ∣ n} a(n) − g(d)·X|` over the `d ∣ P` below `D`. Then the weight that is left, the sum
of `a(n)` over the `n ∈ A` with no factor in common with `P`, is
* at most `(268/(75·s) + 140000·ε)·X·V + R`, if `1 ≤ s ≤ 3`;
* at least `(0.9779 − 140000·ε)·X·V − R`, if `s ≥ 4`.

(`268/75 = 3.5733…`; the best constant in its place is known to be `2e^γ = 3.5621…`.) -/
theorem cert_linear_sieve {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 1000)
    (A : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {P : ℕ} (hP : Squarefree P)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) {X : ℝ} (hX : 0 ≤ X) {z D : ℕ}
    (hp : ∀ p ∈ P.primeFactors, Real.exp (40 / Real.log (1 + ε)) ≤ p ∧ p < z ∧
      0 < g p ∧ g p ≤ 1 / ((p : ℝ) - 1))
    {s V R : ℝ} (hs : s = Real.log D / Real.log z) (hV : V = ∏ p ∈ P.primeFactors, (1 - g p))
    (hR : R = ∑ d ∈ P.divisors with d < D, |∑ n ∈ A with d ∣ n, a n - g d * X|) :
    (1 ≤ s → s ≤ 3 →
      ∑ n ∈ A with n.Coprime P, a n ≤ (268 / (75 * s) + 140000 * ε) * X * V + R) ∧
    (4 ≤ s →
      (0.9779 - 140000 * ε) * X * V - R ≤ ∑ n ∈ A with n.Coprime P, a n) := by
  have hr : logRatio z D = s := hs.symm
  refine ⟨fun h1 h3 => ?_, fun h4 => ?_⟩
  · obtain ⟨hV0, h, -⟩ := linearSieve_out hε hε' A ha hP hg hX hp hV hR (hr.symm ▸ h1)
    rw [hr] at h
    have hF : Fchain P.primeFactors.card s ≤ 268 / (75 * s) := by
      refine (Fchain_mono_depth (le_max_left _ 1) s).trans ?_
      rw [Fchain_eq_three_add_mass _ (le_max_right _ 1) h1 h3, ← div_div]
      have hm : A2massSum (max P.primeFactors.card 1) ≤ 43 / 75 := massSum_le_A2_final _
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    refine h.trans (add_le_add_left ?_ _)
    calc X * (V * (Fchain P.primeFactors.card s + 140000 * ε))
        ≤ X * (V * (268 / (75 * s) + 140000 * ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hV0) hX
      _ = (268 / (75 * s) + 140000 * ε) * X * V := by ring
  · obtain ⟨hV0, -, h⟩ := linearSieve_out hε hε' A ha hP hg hX hp hV hR
      (hr.symm ▸ (by linarith : (1 : ℝ) ≤ s))
    rw [hr] at h
    have hf : 0.9779 ≤ fchain P.primeFactors.card s := by
      refine le_trans ?_ (fchain_antitone_depth (le_max_left _ 2) s)
      have h0 := fchain_A1_final (max P.primeFactors.card 2) (le_max_right _ 2) 4
        ⟨by norm_num, le_rfl⟩
      have hanti : fchain (max P.primeFactors.card 2) 4
          ≤ fchain (max P.primeFactors.card 2) s := by
        refine sub_le_sub_left (sum_le_sum fun n hn => ?_) 1
        rcases eq_or_ne n 0 with rfl | hn0
        · exact le_rfl
        · exact fseq_antitoneOn_even hn0 (mem_filter.mp hn).2 (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by linarith)) h4
      norm_num at h0 ⊢
      linarith
    refine le_trans (sub_le_sub_right ?_ _) (h (by linarith))
    calc (0.9779 - 140000 * ε) * X * V = X * (V * (0.9779 - 140000 * ε)) := by ring
      _ ≤ X * (V * (fchain P.primeFactors.card s - 140000 * ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hV0) hX

/-- **The same for every `s ≥ 1` above and every `s ≥ 2` below, with the two functions of the linear
sieve.** They are given by a sequence of functions `φ_1, φ_2, …`:
* `φ_1(s) = (3 − s)/s` for `1 ≤ s ≤ 3`, and `0` elsewhere;
* for even `n`, `s·φ_n(s)` is the integral of `φ_{n−1}(t − 1)` over `t` from `s` to `n + 2`, for
  `s ≥ 2`, and `φ_n(s) = 0` below;
* for odd `n ≥ 3`, `s·φ_n(s)` is the same integral from `max(s, 3)`, for `s ≥ 1`, and `0` below.

The upper function is `1 + φ_1 + φ_3 + …`, the lower one is `1 − φ_2 − φ_4 − …`, and both sums stop
at the number of primes that divide `P`. The rest is as in `cert_linear_sieve`. -/
theorem cert_linear_sieve_functions {φ : ℕ → ℝ → ℝ}
    (hφ1 : ∀ s, φ 1 s = if 1 ≤ s ∧ s ≤ 3 then (3 - s) / s else 0)
    (hφe : ∀ n, Odd n → ∀ s, φ (n + 1) s
      = if 2 ≤ s then 1 / s * ∫ t in s..(n + 3 : ℝ), φ n (t - 1) else 0)
    (hφo : ∀ n, n ≠ 0 → Even n → ∀ s, φ (n + 1) s
      = if 1 ≤ s then 1 / s * ∫ t in (max s 3)..(n + 3 : ℝ), φ n (t - 1) else 0)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 1000)
    (A : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {P : ℕ} (hP : Squarefree P)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) {X : ℝ} (hX : 0 ≤ X) {z D : ℕ}
    (hp : ∀ p ∈ P.primeFactors, Real.exp (40 / Real.log (1 + ε)) ≤ p ∧ p < z ∧
      0 < g p ∧ g p ≤ 1 / ((p : ℝ) - 1))
    {s V R : ℝ} (hs : s = Real.log D / Real.log z) (hV : V = ∏ p ∈ P.primeFactors, (1 - g p))
    (hR : R = ∑ d ∈ P.divisors with d < D, |∑ n ∈ A with d ∣ n, a n - g d * X|) :
    (1 ≤ s → ∑ n ∈ A with n.Coprime P, a n
      ≤ (1 + ∑ n ∈ Icc 1 P.primeFactors.card with Odd n, φ n s + 140000 * ε) * X * V + R) ∧
    (2 ≤ s → (1 - ∑ n ∈ Icc 1 P.primeFactors.card with Even n, φ n s - 140000 * ε) * X * V - R
      ≤ ∑ n ∈ A with n.Coprime P, a n) := by
  have hφ : ∀ n, 1 ≤ n → ∀ s, φ n s = fseq n s := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun s => (hφ1 s).trans (fseq_one_eq s).symm
    | succ n hn ih =>
      intro s
      rcases Nat.even_or_odd n with he | ho
      · have hne : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr he.add_one
        rw [hφo n (by omega) he]
        simp only [ih]
        by_cases h1 : 1 ≤ s
        · rw [if_pos h1]
          rcases le_or_gt 3 s with h3 | h3
          · rw [max_eq_left h3, fseq_odd_tail_window (by omega) hne h3]
          · rw [max_eq_right h3.le, fseq_odd_flat_window (by omega) hne h1 h3]
        · rw [if_neg h1, fseq_odd_below (by omega) hne (not_le.mp h1)]
      · rw [hφe n ho]
        simp only [ih]
        by_cases h2 : 2 ≤ s
        · rw [if_pos h2, fseq_even_window ho.add_one h2]
        · rw [if_neg h2, fseq_even_below ho.add_one (not_le.mp h2)]
  have hr : logRatio z D = s := hs.symm
  have hFs : Fchain P.primeFactors.card s
      = 1 + ∑ n ∈ Icc 1 P.primeFactors.card with Odd n, φ n s := by
    rw [Fchain]
    refine congrArg (1 + ·) (Eq.symm (sum_congr ?_ fun n hn => ?_))
    · ext n
      simp only [mem_filter, mem_Icc, mem_range]
      exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨⟨h.2.pos, by omega⟩, h.2⟩⟩
    · exact hφ n (mem_filter.mp hn).2.pos s
  have hfs : fchain P.primeFactors.card s
      = 1 - ∑ n ∈ Icc 1 P.primeFactors.card with Even n, φ n s := by
    rw [fchain]
    refine congrArg (1 - ·) (Eq.symm ?_)
    rw [sum_congr rfl fun n hn => hφ n (mem_Icc.mp (mem_filter.mp hn).1).1 s]
    refine sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · simp only [mem_filter, mem_Icc, mem_range] at hn ⊢
      exact ⟨by omega, hn.2⟩
    · simp only [mem_filter, mem_Icc, mem_range] at hn hn'
      obtain rfl : n = 0 := by
        by_contra h0
        exact hn' ⟨⟨by omega, by omega⟩, hn.2⟩
      exact fseq_zero s
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨-, h, -⟩ := linearSieve_out hε hε' A ha hP hg hX hp hV hR (hr.symm ▸ h1)
    rw [hr, hFs] at h
    exact h.trans_eq (by ring)
  · obtain ⟨-, -, h⟩ := linearSieve_out hε hε' A ha hP hg hX hp hV hR
      (hr.symm ▸ (by linarith : (1 : ℝ) ≤ s))
    rw [hr, hfs] at h
    exact le_trans (le_of_eq (by ring)) (h h2)

/-- **The conditions can be met with as many primes as one likes**: for every `ε > 0` and `k` there
are a squarefree `P` with `k` prime factors and a `z` such that `g(d) = 1/d` meets the condition of
`cert_linear_sieve` at every prime `p ∣ P`. -/
theorem cert_linear_sieve_witness (ε : ℝ) (k : ℕ) :
    ∃ P z : ℕ, Squarefree P ∧ P.primeFactors.card = k ∧
      ∀ p ∈ P.primeFactors, Real.exp (40 / Real.log (1 + ε)) ≤ p ∧ p < z ∧
        0 < 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
  set w := ⌈Real.exp (40 / Real.log (1 + ε))⌉₊ with hw
  have hinf : {p : ℕ | p.Prime ∧ w ≤ p}.Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_
    obtain ⟨p, hle, hpp⟩ := Nat.exists_infinite_primes (max w (b + 1))
    have := hb ⟨hpp, (le_max_left _ _).trans hle⟩
    have := (le_max_right _ _).trans hle
    omega
  obtain ⟨t, ht, rfl⟩ := hinf.exists_subset_card_eq k
  have hpr : ∀ p ∈ t, p.Prime := fun p hp => (ht hp).1
  have hpf : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod hpr
  refine ⟨∏ p ∈ t, p, t.sup id + 1, ?_, by rw [hpf], fun p hp => ?_⟩
  · refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (hpr p hp).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq)
  · rw [hpf] at hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hpr p hp).two_le
    exact ⟨Nat.ceil_le.mp (ht hp).2, Nat.lt_succ_of_le (le_sup (f := id) hp), by positivity,
      one_div_le_one_div_of_le (by linarith) (by linarith)⟩

end Salt.Certs
