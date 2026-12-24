import Salt.HB.CrownTheorem1

namespace Salt.HB

theorem hbL1_eq_LFunction_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (z : ℝ) :
    hbL1 χ z = (DirichletCharacter.LFunction χ 1).re := sorry

end Salt.HB

namespace Salt.Certs

open Salt.HB

private lemma chiRe_eq_iff {q : ℕ} (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) (n : ℕ)
    (r : ℝ) : Salt.TwinBar.chiRe χ n = r ↔ χ (n : ZMod q) = (r : ℂ) := by
  rw [chi_eq_ofReal_chiRe χ hsq n]
  exact Complex.ofReal_inj.symm

open Classical in
private lemma lamStar_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) (z : ℕ)
    {n : ℕ} (hn : n ≠ 0) :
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
    (hP : hbP (chiReChar χ hsq) (z : ℝ) = P) (hΛ : ∀ n : ℕ, n ≠ 0 → LamStar χ z n = Λ' n) :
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
    exact Finset.sum_congr rfl fun k _ => by rw [hΛ _ (by omega), hΛ _ (by omega)]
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
theorem cert_n7_exit_iff (Cerr CA CA' CC : ℝ) :
    N7Exit Cerr CA CA' CC ↔
      (0 ≤ Cerr ∧ 0 ≤ CA ∧ 0 ≤ CA' ∧ 0 ≤ CC) ∧
      ∀ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
        3 ≤ q → χ.IsPrimitive → χ ^ 2 = 1 → ∀ z : ℕ, 2 ≤ z → z ^ 3 ≤ q →
        ∀ x : ℕ, q ^ 250 ≤ x → x ≤ q ^ 500 →
        let L : ℝ := Real.log q
        let ℓ : ℝ := (deriv χ.LFunction 1 / χ.LFunction 1).re
        let P : ℕ := ∏ p ∈ Finset.range z with p.Prime ∧ 2 < p ∧ χ ((p : ℕ) : ZMod q) = 1, p
        let Λ' : ℕ → ℝ := fun n => ∑ d ∈ n.divisors with
          ∀ p : ℕ, p.Prime → p < z → χ (p : ZMod q) = -1 → ¬ p ^ 2 ∣ d,
            (χ (d : ZMod q)).re * Real.log ((n : ℝ) / d)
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
      (fun n hn => lamStar_eq χ hsq z hn)).mp hE⟩
  · intro h q hq0 χ hq3 hprim hsq z hz hzq x hx1 hx2
    obtain ⟨C₀, A, A', hE⟩ := h q hq0 χ hq3 hprim hsq z hz ((hlog hq3 hz).mp hzq) x
      (by exact_mod_cast hx1) (by exact_mod_cast hx2)
    refine ⟨C₀, A, A', ?_⟩
    rw [hbKappaN9_eq χ hq3 hprim hsq x z]
    exact (lemma5Eval_iff χ hsq hz x hs.1 hs.2.1 hs.2.2.1 (hbP_eq χ hsq z)
      (fun n hn => lamStar_eq χ hsq z hn)).mpr hE

end Salt.Certs

#print axioms Salt.Certs.cert_n7_exit_iff
