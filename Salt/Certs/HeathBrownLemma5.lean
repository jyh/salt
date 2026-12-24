/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.HB.CrownTheorem1
import Salt.HB.EulerAtOne

/-!
# COMPREHENSIBILITY CERTIFICATE — `N7Exit`, the assumption of the Heath-Brown dichotomy

Campaign: the certificate layer (`Salt/Certs/All.lean`). It opens `Salt.HB.N7Exit`, the one
hypothesis of `Salt.HB.heathBrownDichotomy_of_N7`. The conclusion of that theorem is opened by
`cert_dichotomy_iff` (`Salt/Certs/Dichotomy.lean`).

## WHAT IT SAYS
Let `χ` be a real primitive character modulo `q ≥ 3`, let `z ≥ 2` with `z³ ≤ q`, and let `x` lie
between `q^250` and `q^500`. Let `Λ'(n)` be the sum of `χ(d)·log(n/d)` over the divisors `d` of `n`
that are not divisible by `p²` for any prime `p < z` with `χ(p) = −1`. **For `d ∣ P` with `d³ ≤ q`,
the sum of `Λ'(4k+1)·Λ'(4k+3)` over the `k` in `(x, 2x]` for which `d` divides `(4k+1)(4k+3)` and
`(4k+1)(4k+3)` is prime to `q` equals**

    κ · G(d)/d · ( (L'/L(1, χ))² + A(d)² + A'(d) + C₀ ),     G(d) = ∏_{p ∣ d} 2(2p − 1)/(p + 1),

**up to an error of at most `Cerr · x · (log q)⁴ · 4^{ω(d)} / (z·d)`.** Here `P` is the product of
the odd primes `p < z` with `χ(p) = 1`, and `ω(d)` counts the primes that divide `d`. The functions
`A` and `A'` are additive on the divisors of `P`, with `|A(p)|` at most `CA · log p` and `|A'(p)|`
at most `CA' · (log q + |L'/L(1, χ)|) · log p` at the primes `p ∣ P`. The number `C₀` does not
depend on `d`, and `|C₀| ≤ CC · (log q + |L'/L(1, χ)|) · log q`. The factor `κ` is

    κ = x · L(1, χ)² · (1 − χ(2)/2)² · ∏_{p ∣ q, p ≠ 2} (1 − 2/p) · ∏_{p > 2} w(p),

where `w(p)` is `1 − 1/p²` if `χ(p) = 1`, `(1 − 2/p)(1 + 1/p)²` if `χ(p) = −1`, and `1` if `p ∣ q`.
The statement takes the real parts of `L(1, χ)` and `L'/L(1, χ)`; both are real, as `χ` is.

The constants `Cerr, CA, CA', CC ≥ 0` are the same for all `q`, `χ`, `z` and `x`. The number `C₀`
and the functions `A` and `A'` may depend on `q`, `χ`, `z` and `x`.

## WHAT IT DOES NOT SAY
* **It is not proved in this library.** The theorem below says what the assumption means, not that
  it holds.
* It is modelled on Lemma 5 of Heath-Brown's *Prime twins and Siegel zeros* (1983), and it is not
  word for word that lemma. The paper treats two general linear forms; this is the pair `4k + 1`,
  `4k + 3`. The paper also assumes throughout a real zero `β₀` of `L(s, χ)` with
  `1 − β₀ ≤ 1/(3 log q)`. `N7Exit` does not, so in this respect it claims more than the printed
  lemma. By this library's reading notes (`docs/sources/hb1983-notes.md`), the paper's proof of the
  lemma does not use the zero.
* It gives no value for the four constants.

## DIRECTION (rule 3)
**Equivalent**, with nothing traded. One condition of the landed form is dropped because it follows
from the rest: that `d` is prime to `4`, as `P` is a product of odd primes. The landed form also
repeats `0 ≤ Cerr, CA, CA'` for each character; here they stand once. Its conditions
`3 log z ≤ log q` and `d³ ≤ e^{log q}` are written `z³ ≤ q` and `d³ ≤ q`. It has a split Euler
product in the place of `L(1, χ)`; the two are equal by `Salt.HB.hbL1_eq_LFunction_one`, which asks
for `χ ≠ 1`: that holds because `χ` is primitive and `q ≥ 3`.

## WITNESS (rule 6)
The equivalence has no hypothesis. No constants that satisfy `N7Exit` are exhibited.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open Salt.HB

private lemma chiRe_eq_iff {q : ℕ} (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) (n : ℕ)
    (r : ℝ) : Salt.TwinBar.chiRe χ n = r ↔ χ (n : ZMod q) = (r : ℂ) := by
  rw [chi_eq_ofReal_chiRe χ hsq n]
  exact Complex.ofReal_inj.symm

open Classical in
private lemma lamStar_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) (z n : ℕ) :
    LamStar χ z n = ∑ d ∈ n.divisors with
      ∀ p : ℕ, p.Prime → p < z → χ (p : ZMod q) = -1 → ¬ p ^ 2 ∣ d,
        (χ (d : ZMod q)).re * Real.log ((n : ℝ) / d) := by
  rw [LamStar, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hiff : Admissible χ z d ↔
      ∀ p : ℕ, p.Prime → p < z → χ (p : ZMod q) = -1 → ¬ p ^ 2 ∣ d := by
    refine forall_congr' fun p => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [chiRe_eq_iff χ hsq p (-1)]
    push_cast
    rfl
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hcast : ((n / d : ℕ) : ℝ) = (n : ℝ) / d :=
    Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0
  by_cases h : Admissible χ z d
  · rw [if_pos h, if_pos (hiff.mp h), hcast]
    rfl
  · rw [if_neg h, if_neg fun h' => h (hiff.mpr h')]

open Classical in
private lemma hbP_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) (z : ℕ) :
    hbP (chiReChar χ hsq) (z : ℝ)
      = ∏ p ∈ Finset.range z with p.Prime ∧ 2 < p ∧ χ ((p : ℕ) : ZMod q) = 1, p := by
  rw [hbP, hbSiftSet_chiReChar]
  refine Finset.prod_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
  rw [chiRe_eq_iff χ hsq p 1, Complex.ofReal_one]

open Classical in
private lemma hbKappaN9_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q)
    (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) (x z : ℕ) :
    hbKappaN9 χ x z = x * (χ.LFunction 1).re ^ 2
      * (∏ p ∈ q.primeFactors with p ≠ 2, (1 - 2 / (p : ℝ))) * (1 - (χ 2).re / 2) ^ 2
      * ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
          if χ (p : ℕ) = 1 then 1 - 1 / (p : ℝ) ^ 2
          else if χ (p : ℕ) = -1 then (1 - 2 / (p : ℝ)) * (1 + 1 / (p : ℝ)) ^ 2 else 1 := by
  have hdvd : ∀ p : ℕ, p.Prime → (p ∣ 4 ↔ p = 2) := by
    intro p hp
    constructor
    · intro h
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
    · rintro rfl
      norm_num
  have h4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow two_ne_zero Nat.prime_two]
  have hA : (q.primeFactors.filter fun p => ¬ p ∣ 4) = q.primeFactors.filter fun p => p ≠ 2 :=
    Finset.filter_congr fun p hp => not_congr (hdvd p (Nat.prime_of_mem_primeFactors hp))
  have hT : hbKappaTail χ 4 = ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
      if χ (p : ℕ) = 1 then 1 - 1 / (p : ℝ) ^ 2
      else if χ (p : ℕ) = -1 then (1 - 2 / (p : ℝ)) * (1 + 1 / (p : ℝ)) ^ 2 else 1 := by
    rw [hbKappaTail]
    refine tprod_congr fun p => ?_
    have hp4 : ¬ (p : ℕ) ∣ 4 := fun h => by
      have h2 := (hdvd p p.2.1).mp h
      have h3 := p.2.2
      omega
    have h1 := chiRe_eq_iff χ hsq p 1
    have hm := chiRe_eq_iff χ hsq p (-1)
    rw [Complex.ofReal_one] at h1
    rw [Complex.ofReal_neg, Complex.ofReal_one] at hm
    rw [hbWfac, if_neg hp4, hbSfac]
    simp only [h1, hm]
  rw [hbKappaN9, hbKappa, hbL1_eq_LFunction_one
    (Salt.SW.ne_one_of_isPrimitive χ hprim (by omega)) hsq, h4, Finset.prod_singleton, hA, hT]
  simp only [Salt.TwinBar.chiRe, Nat.cast_ofNat]

private lemma lemma5Eval_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hsq : χ ^ 2 = 1) {z : ℕ} (hz : 2 ≤ z) (x : ℕ) {C₀ Cerr CA CA' CC κ : ℝ} {A A' : ℕ → ℝ}
    {P : ℕ} {Λ' : ℕ → ℝ} (h0 : 0 ≤ Cerr) (h1 : 0 ≤ CA) (h2 : 0 ≤ CA')
    (hP : hbP (chiReChar χ hsq) (z : ℝ) = P) (hΛ : ∀ n : ℕ, LamStar χ z n = Λ' n) :
    Lemma5Eval (hbDataHB χ hsq hz x) 4 x (Real.log q) (hbLL χ) κ C₀ Cerr CA CA' CC A A' ↔
      (A 1 = 0 ∧ ∀ d e : ℕ, d ∣ P → e ∣ P → d.Coprime e → A (d * e) = A d + A e) ∧
      (A' 1 = 0 ∧ ∀ d e : ℕ, d ∣ P → e ∣ P → d.Coprime e → A' (d * e) = A' d + A' e) ∧
      (∀ p ∈ P.primeFactors, |A p| ≤ CA * Real.log p) ∧
      (∀ p ∈ P.primeFactors, |A' p|
        ≤ CA' * (Real.log q + |(deriv χ.LFunction 1 / χ.LFunction 1).re|) * Real.log p) ∧
      |C₀| ≤ CC * (Real.log q + |(deriv χ.LFunction 1 / χ.LFunction 1).re|) * Real.log q ∧
      ∀ d ∈ P.divisors, d ^ 3 ≤ q →
        |∑ k ∈ Finset.Ioc x (2 * x) with
              ((4 * k + 1) * (4 * k + 3)).Coprime q ∧ d ∣ (4 * k + 1) * (4 * k + 3),
            Λ' (4 * k + 1) * Λ' (4 * k + 3)
          - κ * ((∏ p ∈ d.primeFactors, 2 * (2 * (p : ℝ) - 1) / (p + 1)) / d)
            * ((deriv χ.LFunction 1 / χ.LFunction 1).re ^ 2 + A d ^ 2 + A' d + C₀)|
          ≤ Cerr * x * Real.log q ^ 4 / (z * d) * 4 ^ d.primeFactors.card := by
  subst hP
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hLL : hbLL χ = (deriv χ.LFunction 1 / χ.LFunction 1).re := rfl
  have hcop : ∀ d ∈ (hbP (chiReChar χ hsq) (z : ℝ)).divisors, Nat.Coprime d 4 := by
    intro d hd
    have hdP := Nat.dvd_of_mem_divisors hd
    have hP0 := (Nat.mem_divisors.mp hd).2
    have h2d : ¬ 2 ∣ d := fun h =>
      hbP_odd (chiReChar χ hsq) (z : ℝ) 2
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h.trans hdP, hP0⟩) rfl
    exact Nat.Coprime.pow_right 2
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2d).symm
  have hG : ∀ d ∈ (hbP (chiReChar χ hsq) (z : ℝ)).divisors,
      hbG 4 d = ∏ p ∈ d.primeFactors, 2 * (2 * (p : ℝ) - 1) / (p + 1) := by
    intro d hd
    rw [hbG, if_pos (hcop d hd), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [mul_div_assoc]
  have hS : ∀ d : ℕ, (hbDataHB χ hsq hz x).S d
      = ∑ k ∈ Finset.Ioc x (2 * x) with
          ((4 * k + 1) * (4 * k + 3)).Coprime q ∧ d ∣ (4 * k + 1) * (4 * k + 3),
          Λ' (4 * k + 1) * Λ' (4 * k + 3) := by
    intro d
    change ∑ k ∈ ((Finset.Ioc x (2 * x)).filter
        (fun k => Nat.Coprime ((4 * k + 1) * (4 * k + 3)) q)).filter
        (fun k => d ∣ (4 * k + 1) * (4 * k + 3)),
        LamStar χ z (4 * k + 1) * LamStar χ z (4 * k + 3) = _
    rw [Finset.filter_filter]
    exact Finset.sum_congr rfl fun k _ => by rw [hΛ, hΛ]
  have hcube : ∀ d : ℕ, ((d : ℝ) ^ 3 ≤ Real.exp (Real.log q)) ↔ d ^ 3 ≤ q := by
    intro d
    rw [Real.exp_log hq0]
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    refine ⟨h.A_add, h.A'_add, h.A_prime, h.A'_prime, h.C₀_le, fun d hd hdq => ?_⟩
    have he := h.eval d hd (hcop d hd) ((hcube d).mpr hdq)
    rw [hS d, hG d hd] at he
    exact he
  · rintro ⟨ha, ha', hp, hp', hc, he⟩
    refine ⟨h1, h2, h0, ha, ha', hp, hp', hc, fun d hd _ hdq => ?_⟩
    rw [hS d, hG d hd]
    exact he d hd ((hcube d).mp hdq)

open Classical in
/-- **What `N7Exit Cerr CA CA' CC` says**, in Mathlib's words. The four constants come first: they
serve every `q`, `χ`, `z` and `x`. The number `C₀` and the functions `A` and `A'` may depend on `q`,
`χ`, `z` and `x`, but not on `d`. -/
theorem cert_n7_exit_iff (Cerr CA CA' CC : ℝ) :
    N7Exit Cerr CA CA' CC ↔
      (0 ≤ Cerr ∧ 0 ≤ CA ∧ 0 ≤ CA' ∧ 0 ≤ CC) ∧
      ∀ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
        3 ≤ q → χ.IsPrimitive → χ ^ 2 = 1 → ∀ z : ℕ, 2 ≤ z → z ^ 3 ≤ q →
        ∀ x : ℕ, q ^ 250 ≤ x → x ≤ q ^ 500 →
        let L : ℝ := Real.log q
        -- `L'/L(1, χ)`
        let ℓ : ℝ := (deriv χ.LFunction 1 / χ.LFunction 1).re
        -- the product of the odd primes `p < z` with `χ(p) = 1`
        let P : ℕ := ∏ p ∈ Finset.range z with p.Prime ∧ 2 < p ∧ χ ((p : ℕ) : ZMod q) = 1, p
        -- `∑ χ(d) log(n/d)` over the `d ∣ n` with no `p² ∣ d`, `p < z` a prime with `χ(p) = −1`
        let Λ' : ℕ → ℝ := fun n => ∑ d ∈ n.divisors with
          ∀ p : ℕ, p.Prime → p < z → χ (p : ZMod q) = -1 → ¬ p ^ 2 ∣ d,
            (χ (d : ZMod q)).re * Real.log ((n : ℝ) / d)
        -- the constant of the main term, `x · L(1, χ)² · …`
        let κ : ℝ := x * (χ.LFunction 1).re ^ 2
          * (∏ p ∈ q.primeFactors with p ≠ 2, (1 - 2 / (p : ℝ))) * (1 - (χ 2).re / 2) ^ 2
          * ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
              if χ (p : ℕ) = 1 then 1 - 1 / (p : ℝ) ^ 2
              else if χ (p : ℕ) = -1 then (1 - 2 / (p : ℝ)) * (1 + 1 / (p : ℝ)) ^ 2 else 1
        ∃ (C₀ : ℝ) (A A' : ℕ → ℝ),
          (A 1 = 0 ∧ ∀ d e : ℕ, d ∣ P → e ∣ P → d.Coprime e → A (d * e) = A d + A e) ∧
          (A' 1 = 0 ∧ ∀ d e : ℕ, d ∣ P → e ∣ P → d.Coprime e → A' (d * e) = A' d + A' e) ∧
          (∀ p ∈ P.primeFactors, |A p| ≤ CA * Real.log p) ∧
          (∀ p ∈ P.primeFactors, |A' p| ≤ CA' * (L + |ℓ|) * Real.log p) ∧
          |C₀| ≤ CC * (L + |ℓ|) * L ∧
          ∀ d ∈ P.divisors, d ^ 3 ≤ q →
            |∑ k ∈ Finset.Ioc x (2 * x) with
                  ((4 * k + 1) * (4 * k + 3)).Coprime q ∧ d ∣ (4 * k + 1) * (4 * k + 3),
                Λ' (4 * k + 1) * Λ' (4 * k + 3)
              - κ * ((∏ p ∈ d.primeFactors, 2 * (2 * (p : ℝ) - 1) / (p + 1)) / d)
                * (ℓ ^ 2 + A d ^ 2 + A' d + C₀)|
              ≤ Cerr * x * L ^ 4 / (z * d) * 4 ^ d.primeFactors.card := by
  have hlog : ∀ {q z : ℕ}, 3 ≤ q → 2 ≤ z →
      (3 * Real.log (z : ℝ) ≤ Real.log (q : ℝ) ↔ z ^ 3 ≤ q) := by
    intro q z hq hz
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have h3 : 3 * Real.log (z : ℝ) = Real.log ((z : ℝ) ^ 3) := by
      rw [Real.log_pow]; norm_num
    rw [h3, Real.log_le_log_iff (by positivity) hq0]
    exact_mod_cast Iff.rfl
  refine and_congr_right fun hs => ?_
  constructor
  · intro h q hq0 χ hq3 hprim hsq z hz hzq x hx1 hx2
    obtain ⟨C₀, A, A', hE⟩ := h q χ hq3 hprim hsq hz ((hlog hq3 hz).mpr hzq) x
      (by exact_mod_cast hx1) (by exact_mod_cast hx2)
    rw [hbKappaN9_eq χ hq3 hprim hsq x z] at hE
    exact ⟨C₀, A, A', (lemma5Eval_iff χ hsq hz x hs.1 hs.2.1 hs.2.2.1 (hbP_eq χ hsq z)
      (lamStar_eq χ hsq z)).mp hE⟩
  · intro h q hq0 χ hq3 hprim hsq z hz hzq x hx1 hx2
    obtain ⟨C₀, A, A', hE⟩ := h q hq0 χ hq3 hprim hsq z hz ((hlog hq3 hz).mp hzq) x
      (by exact_mod_cast hx1) (by exact_mod_cast hx2)
    refine ⟨C₀, A, A', ?_⟩
    rw [hbKappaN9_eq χ hq3 hprim hsq x z]
    exact (lemma5Eval_iff χ hsq hz x hs.1 hs.2.1 hs.2.2.1 (hbP_eq χ hsq z)
      (lamStar_eq χ hsq z)).mpr hE

end Salt.Certs
