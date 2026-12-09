/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.MRTPropA3
import Salt.MR.TypicalDensity
import Salt.Tactic.AuditAxioms

/-!
# ⟦MRT-A3-VACUITY⟧ — `MRTPropA3 C` is false at every `C`

`MRTPropA3 C` (`MRTPropA3.lean`) carries `MRTPropA3Ambient`, which transcribes the `T ≤ X/2`
half of MRT's reduction (p. 22, *"we can assume `T ≤ X/2` and `M(f;X) ≥ 1`"*) and not the
`M`-half.  Without `1 ≤ M(f;X)` the predicate fails at every `C`:

* `f ≡ 1`, so `mrtM f X = 0` (`mrtM_one_eq_zero`) and the middle summand `M/exp M` is `0`;
* `η = 1/12`, `X = X₀ = N = 2^b`, `T = 1`, `J = 1`, with `P₁ = 2^a`, `Q₁ = 2^(aR)`, and
  `P_j = 2^(1000 b j³)`, `Q_j = 2^b` for `j ≠ 1` (`a3vP`, `a3vQ`);
* `typical_density_le` puts at least `N/2` integers of `(N, 2N]` in `S`, so `∑_{m∈S} 1/m ≥ 1/4`;
* for `|t| ≤ 1`, `‖dpolyA 1 S t‖ ≥ (1/2)·∑ 1/m ≥ 1/8`, so the left side is at least `1/32`;
* the first and third summands are each at most `1/K` with `K = 256(|C| + 1)`, and
  `T/(X/Q₁) + 1 ≤ 2`, so the right side is at most `1/64`.

The exponents are `a = 192(4m + 1)`, `b = 2^(4m)`, and `R = ⌈2·C_TD⌉₊ + 1` with `C_TD` the
constant of `typical_density_le`; `m` is explicit in `R` and `C`.

The sibling `MRTPropA3Ambient34` (same file) carries `1 ≤ mrtM f X`, and this witness does not
reach it.  This record changes no statement and decides no remedy.
-/

namespace Salt.MR

open scoped BigOperators

/-! ## (a) The band sequences -/

/-- The band starts of the witness: `P₁ = 2^a`, and `P_j = 2^(1000 b j³)` for `j ≠ 1`. -/
def a3vP (a b j : ℕ) : ℕ := if j = 1 then 2 ^ a else 2 ^ (1000 * b * j ^ 3)

/-- The band ends of the witness: `Q₁ = 2^q`, and `Q_j = 2^b` for `j ≠ 1`. -/
def a3vQ (q b j : ℕ) : ℕ := if j = 1 then 2 ^ q else 2 ^ b

/-- `P₁ = 2^a`. -/
theorem a3vP_one (a b : ℕ) : a3vP a b 1 = 2 ^ a := if_pos rfl

/-- `Q₁ = 2^q`. -/
theorem a3vQ_one (q b : ℕ) : a3vQ q b 1 = 2 ^ q := if_pos rfl

/-- `P_j = 2^(1000 b j³)` off `j = 1`. -/
theorem a3vP_ne_one {a b j : ℕ} (hj : j ≠ 1) : a3vP a b j = 2 ^ (1000 * b * j ^ 3) := if_neg hj

/-- `Q_j = 2^b` off `j = 1`. -/
theorem a3vQ_ne_one {q b j : ℕ} (hj : j ≠ 1) : a3vQ q b j = 2 ^ b := if_neg hj

/-- `log 2^k = k · log 2`, at a natural power cast to `ℝ`. -/
theorem a3v_log_two_pow (k : ℕ) : Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- The cap `2^q ≤ exp √(log 2^b)` holds once `q² ≤ b`. -/
theorem a3v_cap {q b : ℕ} (hqb : q ^ 2 ≤ b) :
    (((2 ^ q : ℕ) : ℝ)) ≤ Real.exp (Real.sqrt (Real.log (((2 ^ b : ℕ) : ℝ)))) := by
  have hL0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  rw [← Real.log_le_iff_le_exp (by positivity), a3v_log_two_pow, a3v_log_two_pow]
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have hqbR : ((q : ℝ)) ^ 2 ≤ b := by exact_mod_cast hqb
  have h1 : (q : ℝ) ^ 2 * Real.log 2 ^ 2 ≤ b * Real.log 2 ^ 2 :=
    mul_le_mul_of_nonneg_right hqbR (sq_nonneg _)
  have h2 : (b : ℝ) * Real.log 2 ^ 2 ≤ b * Real.log 2 := by
    have : Real.log 2 ^ 2 ≤ Real.log 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg b)
  calc ((q : ℝ) * Real.log 2) ^ 2 = (q : ℝ) ^ 2 * Real.log 2 ^ 2 := by ring
    _ ≤ b * Real.log 2 := h1.trans h2

/-- **The witness's bands satisfy `MRTBands`** at `X₀ = 2^b`, `η = 1/12`, for `b = 2^c`,
`a ≥ 192(c + 1)`, `1 ≤ q` and `q² ≤ b`. -/
theorem a3v_bands {a q b c : ℕ} (hb : b = 2 ^ c) (ha : 192 * (c + 1) ≤ a)
    (hq1 : 1 ≤ q) (hqb : q ^ 2 ≤ b) :
    MRTBands (((2 ^ b : ℕ) : ℝ)) (1 / 12) (a3vP a b) (a3vQ q b) := by
  have hL0 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL1 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hbR : (b : ℝ) = 2 ^ c := by rw [hb]; push_cast; ring
  have hcb : (c : ℝ) ≤ b := by
    have : c ≤ b := hb ▸ (Nat.lt_two_pow_self).le
    exact_mod_cast this
  have hqbR : (q : ℝ) ^ 2 ≤ b := by exact_mod_cast hqb
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqleb : (q : ℝ) ≤ b := by nlinarith
  have hb1 : (1 : ℝ) ≤ b := le_trans hq1R hqleb
  have haR : (192 : ℝ) * (c + 1) ≤ a := by exact_mod_cast ha
  -- the double logarithm of `Q_j = 2^b`
  have hll : Real.log (Real.log (((2 ^ b : ℕ) : ℝ))) ≤ c * Real.log 2 := by
    rw [a3v_log_two_pow, hbR]
    have hpow : (0 : ℝ) < 2 ^ c := by positivity
    calc Real.log ((2 : ℝ) ^ c * Real.log 2) ≤ Real.log ((2 : ℝ) ^ c) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = c * Real.log 2 := by rw [Real.log_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [a3vQ_one]; exact a3v_cap hqb
  · intro j hj
    rw [a3vQ_ne_one (by omega : j ≠ 1)]
    rcases (show j = 2 ∨ 3 ≤ j by omega) with rfl | hj3
    · rw [show (2 - 1 : ℕ) = 1 from rfl, a3vP_one, a3v_log_two_pow a]
      have haL : (192 : ℝ) * (c + 1) * Real.log 2 ≤ a * Real.log 2 :=
        mul_le_mul_of_nonneg_right haR (by linarith)
      have hD : 0 < (a : ℝ) * Real.log 2 - 1 := by nlinarith
      simp only [Nat.cast_ofNat]
      rw [div_le_div_iff₀ hD (by norm_num)]
      have e3 : Real.log (Real.log (((2 ^ b : ℕ) : ℝ))) * (4 * 2 ^ 2)
          ≤ c * Real.log 2 * (4 * 2 ^ 2) :=
        mul_le_mul_of_nonneg_right hll (by norm_num)
      nlinarith
    · have hj1 : j - 1 ≠ 1 := by omega
      rw [a3vP_ne_one hj1, a3v_log_two_pow (1000 * b * (j - 1) ^ 3)]
      have hjR : (3 : ℝ) ≤ j := by exact_mod_cast hj3
      have hcast : ((1000 * b * (j - 1) ^ 3 : ℕ) : ℝ) = 1000 * b * ((j : ℝ) - 1) ^ 3 := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
      rw [hcast]
      obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (j : ℝ) - 1 := ⟨_, rfl⟩
      have hjk : (j : ℝ) = k + 1 := by linarith
      rw [← hk, hjk]
      have hk2 : (2 : ℝ) ≤ k := by linarith
      have hkk : 2 * k ≤ k ^ 2 := by nlinarith
      have hk3 : 2 * k ^ 2 ≤ k ^ 3 := by nlinarith
      have h48 : 48 * (k + 1) ^ 2 ≤ 500 * k ^ 3 := by nlinarith
      have hcL : (c : ℝ) * Real.log 2 ≤ b * Real.log 2 :=
        mul_le_mul_of_nonneg_right hcb (by linarith)
      have hcL0 : (0 : ℝ) ≤ c * Real.log 2 := by positivity
      have e1 : 48 * (k + 1) ^ 2 * (c * Real.log 2) ≤ 500 * k ^ 3 * (b * Real.log 2) :=
        calc 48 * (k + 1) ^ 2 * (c * Real.log 2) ≤ 500 * k ^ 3 * (c * Real.log 2) :=
              mul_le_mul_of_nonneg_right h48 hcL0
          _ ≤ 500 * k ^ 3 * (b * Real.log 2) :=
              mul_le_mul_of_nonneg_left hcL (by positivity)
      have hk8 : (8 : ℝ) ≤ k ^ 3 := by nlinarith
      have hbL : (0.69 : ℝ) ≤ b * Real.log 2 := by nlinarith
      have e2 : 1 ≤ 500 * k ^ 3 * (b * Real.log 2) := by nlinarith
      have hD : 0 < 1000 * (b : ℝ) * k ^ 3 * Real.log 2 - 1 := by nlinarith
      rw [div_le_div_iff₀ hD (by positivity)]
      have e3 : Real.log (Real.log (((2 ^ b : ℕ) : ℝ))) * (4 * (k + 1) ^ 2)
          ≤ c * Real.log 2 * (4 * (k + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hll (by positivity)
      linarith
  · intro j hj
    have hj1 : j ≠ 1 := by omega
    rw [a3vP_ne_one hj1, a3v_log_two_pow (1000 * b * j ^ 3)]
    have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hQ : Real.log ((a3vQ q b (j - 1) : ℕ) : ℝ) ≤ b * Real.log 2 := by
      unfold a3vQ
      split_ifs
      · rw [a3v_log_two_pow]; exact mul_le_mul_of_nonneg_right hqleb (by linarith)
      · rw [a3v_log_two_pow]
    have hlogj : Real.log (j : ℝ) ≤ j := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < j by linarith)
      linarith
    have hR : (1 / 12 / (j : ℝ) ^ 2) * (((1000 * b * j ^ 3 : ℕ) : ℝ) * Real.log 2)
        = 1000 / 12 * b * j * Real.log 2 := by
      push_cast
      field_simp
    rw [hR]
    have hbj1 : (b : ℝ) ≤ b * j := le_mul_of_one_le_right (by positivity) (by linarith)
    have hbj2 : (j : ℝ) ≤ b * j := le_mul_of_one_le_left (by positivity) hb1
    have hbL : (b : ℝ) * Real.log 2 ≤ b := mul_le_of_le_one_right (by positivity) (by linarith)
    have hbjL : (b : ℝ) * j * 0.6931471803 ≤ (b * j) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hL0.le (by positivity)
    linarith

/-- **The witness's band count is `J = 1`** at `X₀ = 2^b`: `Q₁` sits under the cap and every
`Q_j = 2^b` with `j > 1` sits over it. -/
theorem a3v_bandCount {q b : ℕ} (hb : 2 ≤ b) (hqb : q ^ 2 ≤ b) :
    MRTBandCount (((2 ^ b : ℕ) : ℝ)) (a3vQ q b) 1 := by
  refine ⟨?_, ?_⟩
  · rw [a3vQ_one, ← Real.sqrt_eq_rpow]; exact a3v_cap hqb
  · intro j hj hle
    rw [a3vQ_ne_one (by omega), ← Real.sqrt_eq_rpow] at hle
    have hbL : 1 < (b : ℝ) * Real.log 2 := by
      have : (2 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith [Real.log_two_gt_d9]
    have hsq : Real.sqrt (Real.log (((2 ^ b : ℕ) : ℝ))) < Real.log (((2 ^ b : ℕ) : ℝ)) := by
      rw [a3v_log_two_pow, Real.sqrt_lt' (by linarith)]
      nlinarith
    have hlt : Real.exp (Real.sqrt (Real.log (((2 ^ b : ℕ) : ℝ)))) < ((2 ^ b : ℕ) : ℝ) := by
      calc _ < Real.exp (Real.log (((2 ^ b : ℕ) : ℝ))) := Real.exp_lt_exp.mpr hsq
        _ = _ := Real.exp_log (by positivity)
    linarith

/-! ## (b) The sifted set holds half of `(N, 2N]` -/

/-- **`∑_{m∈S} 1/m ≥ 1/4`** for `S = {n ∈ [N, 2N] : MemS Pseq Qseq 1 n}`, once at most `N/2`
integers of `(N, 2N]` are coprime to the first band's product.  An integer of `(N, 2N]` not
coprime to `bandProd P₁ Q₁` has a prime factor in `[P₁, Q₁]`
(`blockOmega_eq_zero_iff_coprime_bandProd`), so it lies in `S`. -/
theorem a3v_harmonic_ge (Pseq Qseq : ℕ → ℕ) {N P₁ Q₁ : ℕ} (hN : 1 ≤ N)
    (hP : Pseq 1 = P₁) (hQ : Qseq 1 = Q₁)
    (hcop : (((Finset.Ioc N (2 * N)).filter
        (fun n => (bandProd P₁ Q₁).Coprime n)).card : ℝ) ≤ N / 2) :
    1 / 4 ≤ ∑ m ∈ (Finset.Icc N (2 * N)).filter (fun n => MemS Pseq Qseq 1 n),
      1 / (m : ℝ) := by
  obtain ⟨S', hS'⟩ : ∃ S' : Finset ℕ,
      S' = (Finset.Ioc N (2 * N)).filter (fun n => ¬ (bandProd P₁ Q₁).Coprime n) :=
    ⟨_, rfl⟩
  have hsub : S' ⊆ (Finset.Icc N (2 * N)).filter (fun n => MemS Pseq Qseq 1 n) := by
    intro n hn
    rw [hS', Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hn.1.1.le, hn.1.2⟩, ?_⟩
    intro j hj
    have hj1 : j = 1 := by
      rw [Finset.mem_Icc] at hj
      omega
    subst hj1
    rw [hP, hQ, Nat.one_le_iff_ne_zero]
    intro h0
    exact hn.2 ((blockOmega_eq_zero_iff_coprime_bandProd (by omega)).mp h0)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Ioc N (2 * N))
    (fun n => (bandProd P₁ Q₁).Coprime n)
  have hIoc : (Finset.Ioc N (2 * N)).card = N := by
    rw [Nat.card_Ioc]
    omega
  have hnat : ((Finset.Ioc N (2 * N)).filter (fun n => (bandProd P₁ Q₁).Coprime n)).card
      + S'.card = N := by
    rw [hS']
    exact hsplit.trans hIoc
  have hreal : (((Finset.Ioc N (2 * N)).filter
      (fun n => (bandProd P₁ Q₁).Coprime n)).card : ℝ) + (S'.card : ℝ) = N := by
    exact_mod_cast hnat
  have hcard : (N : ℝ) / 2 ≤ S'.card := by linarith
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ m ∈ S', 1 / (2 * (N : ℝ)) ≤ 1 / (m : ℝ) := by
    intro m hm
    rw [hS', Finset.mem_filter, Finset.mem_Ioc] at hm
    have hm1 : (N : ℝ) < m := by exact_mod_cast hm.1.1
    have hm2 : (m : ℝ) ≤ 2 * N := by exact_mod_cast hm.1.2
    exact one_div_le_one_div_of_le (by linarith) hm2
  calc (1 : ℝ) / 4 = (N / 2) * (1 / (2 * N)) := by field_simp; ring
    _ ≤ S'.card * (1 / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ m ∈ S', 1 / (2 * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S', 1 / (m : ℝ) := Finset.sum_le_sum hterm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-! ## (c) The left side is at least `1/32` -/

/-- **A cosine lower bound on `‖dpolyA 1 S t‖`** for `S ⊆ [N, 2N]` and `|t| ≤ 1`: after the unit
rotation `N^{it}` every summand has real part `(1/m)·cos(t·log(N/m)) ≥ 1/(2m)`, since
`|t·log(N/m)| ≤ log 2 < 1`. -/
theorem a3v_dpolyA_norm_ge {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ}
    (hS : ∀ m ∈ S, N ≤ m ∧ m ≤ 2 * N) {t : ℝ} (ht : |t| ≤ 1) :
    (1 / 2) * ∑ m ∈ S, 1 / (m : ℝ) ≤ ‖dpolyA (fun _ => (1 : ℂ)) S t‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hu : ‖(N : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hNpos ((t : ℂ) * Complex.I)
    rw [Complex.ofReal_natCast] at h
    rw [h]
    simp
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg t) ht
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hterm : ∀ m ∈ S, (1 / 2) * (1 / (m : ℝ))
      ≤ ((N : ℂ) ^ ((t : ℂ) * Complex.I)
          * (1 / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))).re := by
    intro m hm
    obtain ⟨h1, h2⟩ := hS m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have heq : (N : ℂ) ^ ((t : ℂ) * Complex.I)
          * (1 / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))
        = Complex.exp ((Real.log N : ℂ) * ((t : ℂ) * Complex.I)
            - (Real.log m : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [Complex.exp_sub, Complex.cpow_def_of_ne_zero hN0, Complex.cpow_def_of_ne_zero hm0,
        ← Complex.natCast_log, ← Complex.natCast_log]
      ring
    have hre : ((Real.log N : ℂ) * ((t : ℂ) * Complex.I)
        - (Real.log m : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)).re = -Real.log m := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      ring
    have him : ((Real.log N : ℂ) * ((t : ℂ) * Complex.I)
        - (Real.log m : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)).im
        = t * (Real.log N - Real.log m) := by
      simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [heq, Complex.exp_re, hre, him, Real.exp_neg, Real.exp_log hmpos]
    have hlog1 : Real.log N ≤ Real.log m := Real.log_le_log hNpos (by exact_mod_cast h1)
    have hlog2 : Real.log m ≤ Real.log 2 + Real.log N := by
      rw [← Real.log_mul (by norm_num) hNpos.ne']
      exact Real.log_le_log hmpos (by exact_mod_cast h2)
    have hd : (Real.log N - Real.log m) ^ 2 ≤ 1 := by
      have e : (Real.log N - Real.log m) ^ 2 = (Real.log m - Real.log N) ^ 2 := by ring
      rw [e]
      exact pow_le_one₀ (by linarith) (by linarith)
    have hx2 : (t * (Real.log N - Real.log m)) ^ 2 ≤ 1 := by
      calc (t * (Real.log N - Real.log m)) ^ 2 = t ^ 2 * (Real.log N - Real.log m) ^ 2 := by
            ring
        _ ≤ 1 * 1 := mul_le_mul ht2 hd (sq_nonneg _) zero_le_one
        _ = 1 := by ring
    have hcos : 1 / 2 ≤ Real.cos (t * (Real.log N - Real.log m)) := by
      have := Real.one_sub_sq_div_two_le_cos (x := t * (Real.log N - Real.log m))
      linarith
    have hinv : (0 : ℝ) ≤ (m : ℝ)⁻¹ := (inv_pos.mpr hmpos).le
    have e : (1 : ℝ) / 2 * (1 / (m : ℝ)) = (m : ℝ)⁻¹ * (1 / 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hcos hinv
  calc (1 / 2) * ∑ m ∈ S, 1 / (m : ℝ) = ∑ m ∈ S, (1 / 2) * (1 / (m : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ m ∈ S, ((N : ℂ) ^ ((t : ℂ) * Complex.I)
          * (1 / (m : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I))).re := Finset.sum_le_sum hterm
    _ = ((N : ℂ) ^ ((t : ℂ) * Complex.I) * dpolyA (fun _ => (1 : ℂ)) S t).re := by
        rw [dpolyA, Finset.mul_sum, Complex.re_sum]
    _ ≤ ‖(N : ℂ) ^ ((t : ℂ) * Complex.I) * dpolyA (fun _ => (1 : ℂ)) S t‖ :=
        Complex.re_le_norm _
    _ = ‖dpolyA (fun _ => (1 : ℂ)) S t‖ := by rw [norm_mul, hu, one_mul]

/-- **`∫_{−1}^{1} ‖dpolyA 1 S t‖² ≥ 1/32`** for `S ⊆ [N, 2N]` with `∑_{m∈S} 1/m ≥ 1/4`: the
integrand is at least `(1/8)²` on `[−1, 1]` (`a3v_dpolyA_norm_ge`) and continuous
(`dpolyA_continuous`). -/
theorem a3v_integral_ge {N : ℕ} (hN : 1 ≤ N) {S : Finset ℕ}
    (hS : ∀ m ∈ S, N ≤ m ∧ m ≤ 2 * N) (hσ : 1 / 4 ≤ ∑ m ∈ S, 1 / (m : ℝ)) :
    1 / 32 ≤ ∫ t in (-1 : ℝ)..1, ‖dpolyA (fun _ => (1 : ℂ)) S t‖ ^ 2 := by
  have hpos : ∀ m ∈ S, 0 < m := fun m hm => by
    have := (hS m hm).1
    omega
  have hcont : Continuous (fun t : ℝ => ‖dpolyA (fun _ => (1 : ℂ)) S t‖ ^ 2) :=
    ((dpolyA_continuous _ S hpos).norm).pow 2
  have hmono : ∫ _ in (-1 : ℝ)..1, (1 / 64 : ℝ)
      ≤ ∫ t in (-1 : ℝ)..1, ‖dpolyA (fun _ => (1 : ℂ)) S t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) ?_
    intro t ht
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    have h1 := a3v_dpolyA_norm_ge hN hS ht'
    have h8 : (1 : ℝ) / 8 ≤ ‖dpolyA (fun _ => (1 : ℂ)) S t‖ := by linarith
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-! ## (d) The right side, and the choice of the exponents against `C` -/

/-- `(192(4m + 1)R)² ≤ 2^(4m)` once `1 ≤ m` and `960 R ≤ m`. -/
theorem a3v_sq_le_pow {m R : ℕ} (hm : 1 ≤ m) (hmR : 960 * R ≤ m) :
    (192 * (4 * m + 1) * R) ^ 2 ≤ 2 ^ (4 * m) := by
  have h1 : 192 * (4 * m + 1) * R ≤ m * m := by
    nlinarith [Nat.mul_le_mul_left m hmR, Nat.mul_le_mul_right R hm]
  have h2 : m < 2 ^ m := Nat.lt_two_pow_self
  calc (192 * (4 * m + 1) * R) ^ 2 ≤ (m * m) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = m ^ 4 := by ring
    _ ≤ (2 ^ m) ^ 4 := Nat.pow_le_pow_left h2.le 4
    _ = 2 ^ (4 * m) := by rw [← pow_mul, mul_comm]

/-- `log 2^a / log 2^(aR) = 1/R`. -/
theorem a3v_log_ratio {a R : ℕ} (ha : 1 ≤ a) (hR : 1 ≤ R) :
    Real.log (((2 ^ a : ℕ) : ℝ)) / Real.log (((2 ^ (a * R) : ℕ) : ℝ)) = 1 / R := by
  rw [a3v_log_two_pow a, a3v_log_two_pow (a * R)]
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  push_cast
  rw [div_eq_div_iff (mul_pos (mul_pos haR hRR) hL).ne' hRR.ne']
  ring

/-- **The first summand is at most `1/K`**: `(log Q₁)^{1/3} / P₁^{1/12} ≤ 192xR / 2^{16x}` at
`P₁ = 2^(192x)`, `Q₁ = 2^(192xR)`, and `192·K·R ≤ x` makes that at most `1/K`. -/
theorem a3v_firstTerm_le {x R : ℕ} {K : ℝ} (hK : 0 < K) (hR : 1 ≤ R) (hx : 1 ≤ x)
    (hbig : 192 * K * R ≤ x) :
    (Real.log (((2 ^ (192 * x * R) : ℕ) : ℝ))) ^ ((1 : ℝ) / 3)
        / (((2 ^ (192 * x) : ℕ) : ℝ)) ^ ((1 : ℝ) / 6 - 1 / 12) ≤ 1 / K := by
  have hL0 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hxR1 : (1 : ℝ) ≤ x * R := one_le_mul_of_one_le_of_one_le hxR hRR
  have hq : (0 : ℝ) ≤ 192 * (x : ℝ) * R := by positivity
  have hnum : (Real.log (((2 ^ (192 * x * R) : ℕ) : ℝ))) ^ ((1 : ℝ) / 3)
      ≤ 192 * (x : ℝ) * R := by
    rw [a3v_log_two_pow]
    push_cast
    have hxRL : 1 * 0.6931471803 ≤ (x : ℝ) * R * Real.log 2 :=
      mul_le_mul hxR1 hL0.le (by norm_num) (by positivity)
    have hq1 : 1 ≤ 192 * (x : ℝ) * R * Real.log 2 := by linarith
    calc (192 * (x : ℝ) * R * Real.log 2) ^ ((1 : ℝ) / 3)
        ≤ (192 * (x : ℝ) * R * Real.log 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ = 192 * (x : ℝ) * R * Real.log 2 := Real.rpow_one _
      _ ≤ 192 * (x : ℝ) * R := mul_le_of_le_one_right hq hL1.le
  have hden : (((2 ^ (192 * x) : ℕ) : ℝ)) ^ ((1 : ℝ) / 6 - 1 / 12) = (2 : ℝ) ^ (16 * x) := by
    have h12 : (1 : ℝ) / 6 - 1 / 12 = ((12 : ℕ) : ℝ)⁻¹ := by norm_num
    have hpow : (((2 ^ (192 * x) : ℕ) : ℝ)) = ((2 : ℝ) ^ (16 * x)) ^ 12 := by
      push_cast
      rw [← pow_mul]
      ring_nf
    rw [h12, hpow, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
  have hxx : (x : ℝ) * x ≤ (2 : ℝ) ^ (16 * x) := by
    have h1 : x * x ≤ 2 ^ (16 * x) := by
      have h2 : x < 2 ^ x := Nat.lt_two_pow_self
      calc x * x ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul h2.le h2.le
        _ = 2 ^ (2 * x) := by rw [two_mul, pow_add]
        _ ≤ 2 ^ (16 * x) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1
  have hkey : K * (192 * (x : ℝ) * R) ≤ (2 : ℝ) ^ (16 * x) := by
    have e : K * (192 * (x : ℝ) * R) = (192 * K * R) * x := by ring
    rw [e]
    calc (192 * K * R) * (x : ℝ) ≤ x * x := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ ≤ _ := hxx
  have hpos2 : (0 : ℝ) < 2 ^ (16 * x) := by positivity
  rw [hden]
  calc _ ≤ 192 * (x : ℝ) * R / (2 : ℝ) ^ (16 * x) := by gcongr
    _ ≤ 1 / K := by
      rw [div_le_div_iff₀ hpos2 hK]
      linarith

/-- **The third summand is at most `1/K`**: `(log 2^b)^{1/50} ≥ K` once `2·K^50 ≤ b`. -/
theorem a3v_thirdTerm_le {b : ℕ} {K Y : ℝ} (hK : 0 < K) (hY : Y = K ^ 50)
    (hbig : 2 * Y ≤ b) :
    1 / (Real.log (((2 ^ b : ℕ) : ℝ))) ^ ((1 : ℝ) / 50) ≤ 1 / K := by
  have hL0 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  rw [a3v_log_two_pow]
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hbL : Y ≤ (b : ℝ) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hL0.le (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    linarith
  have hroot : K ≤ ((b : ℝ) * Real.log 2) ^ ((1 : ℝ) / 50) := by
    have h1 : Y ^ ((1 : ℝ) / 50) ≤ ((b : ℝ) * Real.log 2) ^ ((1 : ℝ) / 50) :=
      Real.rpow_le_rpow hY0 hbL (by norm_num)
    have h2 : Y ^ ((1 : ℝ) / 50) = K := by
      rw [hY, show (1 : ℝ) / 50 = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hK.le (by norm_num)
    linarith
  exact one_div_le_one_div_of_le hK hroot

/-- **The error gate of `typical_density_le`** at `P = 2^a`, `Q = 2^(aR)`, `X = 2^b`: the band
product is at most `exp(3(R + 1)) ≤ 3^(3R+3)` (`prod_one_add_three_div_le`), and
`(2R·3^(3R+3))² ≤ 2^(14R+14) ≤ 2^b`. -/
theorem a3v_errGate {a R b : ℕ} (ha : 192 ≤ a) (hR : 1 ≤ R) (hb : 14 * R + 14 ≤ b) :
    ((Nat.sqrt (2 ^ b) : ℝ) + 1) * ∏ p ∈ primeBand (2 ^ a) (2 ^ (a * R)), (1 + 3 / (p : ℝ))
      ≤ ((2 ^ b : ℕ) : ℝ)
          * (Real.log ((2 ^ a : ℕ) : ℝ) / Real.log ((2 ^ (a * R) : ℕ) : ℝ)) := by
  have hL0 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have haR : (192 : ℝ) ≤ a := by exact_mod_cast ha
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hP2 : 2 ≤ 2 ^ a :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPQ : 2 ^ a ≤ 2 ^ (a * R) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right a hR)
  have hprod := prod_one_add_three_div_le hP2 hPQ
  have hlogP : Real.log (((2 ^ a : ℕ) : ℝ)) = a * Real.log 2 := a3v_log_two_pow a
  have haL : 0 < (a : ℝ) * Real.log 2 := by positivity
  have hQ1 : Real.log (((2 ^ (a * R) : ℕ) : ℝ) + 1) ≤ ((a : ℝ) * R + 1) * Real.log 2 := by
    have hle : ((2 ^ (a * R) : ℕ) : ℝ) + 1 ≤ ((2 ^ (a * R + 1) : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (a * R) := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith
    calc Real.log (((2 ^ (a * R) : ℕ) : ℝ) + 1) ≤ Real.log (((2 ^ (a * R + 1) : ℕ) : ℝ)) :=
          Real.log_le_log (by positivity) hle
      _ = ((a * R + 1 : ℕ) : ℝ) * Real.log 2 := a3v_log_two_pow _
      _ = ((a : ℝ) * R + 1) * Real.log 2 := by push_cast; ring
  have hratio : Real.log (((2 ^ (a * R) : ℕ) : ℝ) + 1) / Real.log (((2 ^ a : ℕ) : ℝ))
      ≤ R + 1 := by
    rw [hlogP, div_le_iff₀ haL]
    have : Real.log 2 ≤ a * Real.log 2 := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith
  have hratio_pos : 0 < Real.log (((2 ^ (a * R) : ℕ) : ℝ) + 1) / Real.log (((2 ^ a : ℕ) : ℝ)) := by
    apply div_pos _ (by rw [hlogP]; exact haL)
    apply Real.log_pos
    have : (0 : ℝ) < ((2 ^ (a * R) : ℕ) : ℝ) := by positivity
    linarith
  have hlr : Real.log (Real.log (((2 ^ (a * R) : ℕ) : ℝ) + 1) / Real.log (((2 ^ a : ℕ) : ℝ)))
      ≤ R := by
    have := Real.log_le_sub_one_of_pos hratio_pos
    linarith
  have h19 : 19 / Real.log (((2 ^ a : ℕ) : ℝ)) ≤ 1 := by
    rw [hlogP, div_le_one haL]
    nlinarith
  have hprod' : ∏ p ∈ primeBand (2 ^ a) (2 ^ (a * R)), (1 + 3 / (p : ℝ))
      ≤ Real.exp (3 * ((R : ℝ) + 1)) :=
    hprod.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp : Real.exp (3 * ((R : ℝ) + 1)) ≤ (3 : ℝ) ^ (3 * R + 3) := by
    have h1 : Real.exp (3 * ((R : ℝ) + 1)) = Real.exp 1 ^ (3 * R + 3) := by
      rw [Real.exp_one_pow]
      congr 1
      push_cast
      ring
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
  have hnat : (2 * R * 3 ^ (3 * R + 3)) ^ 2 ≤ 2 ^ b := by
    have h1 : 2 * R ≤ 2 ^ (R + 1) := by
      have : R < 2 ^ R := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
    have h2 : 3 ^ (3 * R + 3) ≤ 2 ^ (6 * R + 6) :=
      calc 3 ^ (3 * R + 3) ≤ 4 ^ (3 * R + 3) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (6 * R + 6) := by
          rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
          ring_nf
    calc (2 * R * 3 ^ (3 * R + 3)) ^ 2 ≤ (2 ^ (R + 1) * 2 ^ (6 * R + 6)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul h1 h2) 2
      _ = 2 ^ (14 * R + 14) := by ring
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hreal : (2 * (R : ℝ) * (3 : ℝ) ^ (3 * R + 3)) ^ 2 ≤ ((2 ^ b : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hN1 : (1 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hns : ((Nat.sqrt (2 ^ b) : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ b : ℕ) : ℝ) :=
    Real.nat_sqrt_le_real_sqrt
  have hs1 : 1 ≤ Real.sqrt ((2 ^ b : ℕ) : ℝ) := Real.one_le_sqrt.mpr hN1
  have hKs : 2 * (R : ℝ) * (3 : ℝ) ^ (3 * R + 3) ≤ Real.sqrt ((2 ^ b : ℕ) : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hreal
  have hss : Real.sqrt ((2 ^ b : ℕ) : ℝ) * Real.sqrt ((2 ^ b : ℕ) : ℝ) = ((2 ^ b : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hprod0 : 0 ≤ ∏ p ∈ primeBand (2 ^ a) (2 ^ (a * R)), (1 + 3 / (p : ℝ)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hK3 := hprod'.trans hexp
  have hRpos : (0 : ℝ) < R := by linarith
  rw [a3v_log_ratio (by omega) hR]
  have hs0 : 0 ≤ Real.sqrt ((2 ^ b : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hsK : Real.sqrt ((2 ^ b : ℕ) : ℝ) * (2 * (R : ℝ) * (3 : ℝ) ^ (3 * R + 3))
      ≤ Real.sqrt ((2 ^ b : ℕ) : ℝ) * Real.sqrt ((2 ^ b : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hKs hs0
  calc ((Nat.sqrt (2 ^ b) : ℝ) + 1) * ∏ p ∈ primeBand (2 ^ a) (2 ^ (a * R)), (1 + 3 / (p : ℝ))
      ≤ (Real.sqrt ((2 ^ b : ℕ) : ℝ) + Real.sqrt ((2 ^ b : ℕ) : ℝ)) * (3 : ℝ) ^ (3 * R + 3) :=
        mul_le_mul (by linarith) hK3 hprod0 (by positivity)
    _ ≤ ((2 ^ b : ℕ) : ℝ) * (1 / R) := by
        rw [mul_one_div, le_div_iff₀ hRpos]
        linarith

/-- **The right side is at most `1/64`** at `f ≡ 1`, `T = 1`, once `Q₁ ≤ N` and the first and
third summands are each at most `1/K`, `K = 256(|C| + 1)`: the middle summand is `0`
(`mrtM_one_eq_zero`), `T/(X/Q₁) + 1 ≤ 2`, and `|C|·2·(2/K) ≤ 1/64`. -/
theorem a3v_rhs_le (C : ℝ) {N Q₁ P₁ : ℕ} {K : ℝ} (hK : K = 256 * (|C| + 1))
    (hN : 1 ≤ N) (hQ₁ : 1 ≤ Q₁) (hQN : Q₁ ≤ N)
    (hA : (Real.log (Q₁ : ℝ)) ^ ((1 : ℝ) / 3) / (P₁ : ℝ) ^ ((1 : ℝ) / 6 - 1 / 12) ≤ 1 / K)
    (hD : 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 50) ≤ 1 / K) :
    C * (1 / ((N : ℝ) / (Q₁ : ℝ)) + 1)
        * ((Real.log (Q₁ : ℝ)) ^ ((1 : ℝ) / 3) / (P₁ : ℝ) ^ ((1 : ℝ) / 6 - 1 / 12)
          + mrtM (fun _ => (1 : ℂ)) (N : ℝ) / Real.exp (mrtM (fun _ => (1 : ℂ)) (N : ℝ))
          + 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 50)) ≤ 1 / 64 := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hQR : (1 : ℝ) ≤ Q₁ := by exact_mod_cast hQ₁
  have hQNR : (Q₁ : ℝ) ≤ N := by exact_mod_cast hQN
  have hKpos : 0 < K := by rw [hK]; positivity
  rw [mrtM_one_eq_zero (X := (N : ℝ)) (by positivity), zero_div, add_zero]
  have hA0 : 0 ≤ (Real.log (Q₁ : ℝ)) ^ ((1 : ℝ) / 3) / (P₁ : ℝ) ^ ((1 : ℝ) / 6 - 1 / 12) :=
    div_nonneg (Real.rpow_nonneg (Real.log_nonneg hQR) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hD0 : 0 ≤ 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 50) :=
    div_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg hNR) _)
  have hW0 : 0 ≤ 1 / ((N : ℝ) / (Q₁ : ℝ)) + 1 := by positivity
  have hW2 : 1 / ((N : ℝ) / (Q₁ : ℝ)) + 1 ≤ 2 := by
    rw [one_div_div]
    have := (div_le_one (by linarith : (0 : ℝ) < N)).mpr hQNR
    linarith
  have hB0 := add_nonneg hA0 hD0
  have hB : (Real.log (Q₁ : ℝ)) ^ ((1 : ℝ) / 3) / (P₁ : ℝ) ^ ((1 : ℝ) / 6 - 1 / 12)
      + 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 50) ≤ 2 / K := by
    have e : 1 / K + 1 / K = 2 / K := by ring
    linarith
  calc C * (1 / ((N : ℝ) / (Q₁ : ℝ)) + 1)
        * ((Real.log (Q₁ : ℝ)) ^ ((1 : ℝ) / 3) / (P₁ : ℝ) ^ ((1 : ℝ) / 6 - 1 / 12)
          + 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 50))
      ≤ |C| * (1 / ((N : ℝ) / (Q₁ : ℝ)) + 1)
        * ((Real.log (Q₁ : ℝ)) ^ ((1 : ℝ) / 3) / (P₁ : ℝ) ^ ((1 : ℝ) / 6 - 1 / 12)
          + 1 / (Real.log (N : ℝ)) ^ ((1 : ℝ) / 50)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hW0) hB0
    _ ≤ |C| * 2 * (2 / K) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW2 (abs_nonneg C)) hB hB0 (by positivity)
    _ = 4 * |C| / K := by ring
    _ ≤ 1 / 64 := by
        rw [div_le_div_iff₀ hKpos (by norm_num), hK]
        linarith [abs_nonneg C]

/-! ## The assembly -/

/-- **`MRTPropA3 C` is false at every `C`.**  The witness: `f ≡ 1`, `η = 1/12`, `T = 1`, `J = 1`,
`X = X₀ = 2^b` with `b = 2^(4m)`, `P = a3vP (192x) b`, `Q = a3vQ (192xR) b`, `x = 4m + 1`,
`R = ⌈2·C_TD⌉₊ + 1` and `m = ⌈960R + 192KR + 2K^50⌉₊ + 1`, `K = 256(|C| + 1)`.  The left side
is at least `1/32` and the right side at most `1/64`. -/
theorem not_mrtPropA3 (C : ℝ) : ¬ MRTPropA3 C := by
  intro h
  obtain ⟨CTD, hCTD, hTD⟩ := typical_density_le
  obtain ⟨R, hR1, hRC⟩ : ∃ R : ℕ, 1 ≤ R ∧ 2 * CTD ≤ R :=
    ⟨⌈2 * CTD⌉₊ + 1, by omega, by push_cast; linarith [Nat.le_ceil (2 * CTD)]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 256 * (|C| + 1) := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = K ^ 50 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  obtain ⟨m, hm1, hmbig⟩ : ∃ m : ℕ, 1 ≤ m ∧ 960 * (R : ℝ) + 192 * K * R + 2 * Y ≤ m :=
    ⟨⌈960 * (R : ℝ) + 192 * K * R + 2 * Y⌉₊ + 1, by omega,
      by push_cast; linarith [Nat.le_ceil (960 * (R : ℝ) + 192 * K * R + 2 * Y)]⟩
  have hKR : (0 : ℝ) ≤ 192 * K * R := by positivity
  have hm960 : 960 * R ≤ m := by
    have : (960 * R : ℝ) ≤ m := by linarith
    exact_mod_cast this
  -- the exponents `x = 4m + 1`, `a = 192x`, `q = 192xR`, `b = 2^(4m)`
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = 4 * m + 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 2 ^ (4 * m) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by omega
  have hqb : (192 * x * R) ^ 2 ≤ b := by rw [hx, hb]; exact a3v_sq_le_pow hm1 hm960
  have hxm : (m : ℝ) ≤ x := by rw [hx]; push_cast; linarith
  have hmb : m ≤ b := by
    rw [hb]
    have : 4 * m < 2 ^ (4 * m) := Nat.lt_two_pow_self
    omega
  have hxR : 1 ≤ x * R := Nat.mul_le_mul hx1 hR1
  have hq192 : 192 ≤ 192 * x * R := by rw [mul_assoc]; omega
  have hqq : 192 * x * R ≤ (192 * x * R) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hqN : 192 * x * R ≤ b := le_trans hqq hqb
  have h100 : 100 * (192 * x * R) ≤ b := by
    have : 100 * (192 * x * R) ≤ (192 * x * R) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans this hqb
  have hb14 : 14 * R + 14 ≤ b := by
    have : 192 * R ≤ 192 * x * R := Nat.mul_le_mul_right R (by omega)
    omega
  have hb4 : 4 ≤ b := by omega
  -- the hypotheses of `MRTPropA3` at the witness
  have hbands : MRTBands (((2 ^ b : ℕ) : ℝ)) (1 / 12) (a3vP (192 * x) b)
      (a3vQ (192 * x * R) b) :=
    a3v_bands (c := 4 * m) hb (by rw [hx]) (by omega) hqb
  have hcount : MRTBandCount (((2 ^ b : ℕ) : ℝ)) (a3vQ (192 * x * R) b) 1 :=
    a3v_bandCount (by omega) hqb
  have hS : ∀ n : ℕ, n ∈ (Finset.Icc (2 ^ b) (2 * 2 ^ b)).filter
        (fun n => MemS (a3vP (192 * x) b) (a3vQ (192 * x * R) b) 1 n)
      ↔ ((((2 ^ b : ℕ) : ℝ)) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (((2 ^ b : ℕ) : ℝ))
        ∧ MemS (a3vP (192 * x) b) (a3vQ (192 * x * R) b) 1 n) := by
    intro n
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, h3⟩
  have hN1 : (1 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hsqrt : Real.sqrt (((2 ^ b : ℕ) : ℝ)) ≤ ((2 ^ b : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h4 : (4 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
    have : 4 ≤ 2 ^ b :=
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hamb : MRTPropA3Ambient (((2 ^ b : ℕ) : ℝ)) 1 (a3vP (192 * x) b) := by
    refine ⟨by linarith [Real.exp_one_lt_d9], by linarith, ?_⟩
    rw [a3vP_one]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (192 * x) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have key := h (fun _ => (1 : ℂ)) (fun _ => by norm_num) rfl (fun _ _ _ => by simp)
    (((2 ^ b : ℕ) : ℝ)) (((2 ^ b : ℕ) : ℝ)) (1 / 12) (a3vP (192 * x) b)
    (a3vQ (192 * x * R) b) 1
    ((Finset.Icc (2 ^ b) (2 * 2 ^ b)).filter
      (fun n => MemS (a3vP (192 * x) b) (a3vQ (192 * x * R) b) 1 n))
    (by norm_num) (by norm_num) hsqrt le_rfl hbands hcount hS 1 le_rfl hamb
  rw [a3vQ_one, a3vP_one] at key
  -- the left side: `typical_density_le` at the first band, then the cosine bound
  have hP2 : 2 ≤ 2 ^ (192 * x) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (192 * x) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPQ : 2 ^ (192 * x) ≤ 2 ^ (192 * x * R) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hR1)
  have hgate : 100 * Real.log (((2 ^ (192 * x * R) : ℕ) : ℝ))
      ≤ Real.log (((2 ^ b : ℕ) : ℝ)) := by
    rw [a3v_log_two_pow (192 * x * R), a3v_log_two_pow b]
    have h1 : ((100 * (192 * x * R) : ℕ) : ℝ) ≤ b := by exact_mod_cast h100
    have hL : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have h2 := mul_le_mul_of_nonneg_right h1 hL
    push_cast at h2 ⊢
    linarith
  have herr := a3v_errGate (a := 192 * x) (by omega) hR1 hb14
  have hcop : (((Finset.Ioc (2 ^ b) (2 * 2 ^ b)).filter
      (fun n => (bandProd (2 ^ (192 * x)) (2 ^ (192 * x * R))).Coprime n)).card : ℝ)
      ≤ ((2 ^ b : ℕ) : ℝ) / 2 := by
    have h1 := hTD (2 ^ (192 * x)) (2 ^ (192 * x * R)) (2 ^ b) hP2 hPQ hgate herr
    rw [a3v_log_ratio (by omega) hR1] at h1
    have hN0 : (0 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by positivity
    have hc : CTD * (1 / R) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      linarith
    calc _ ≤ CTD * (1 / R) * ((2 ^ b : ℕ) : ℝ) := h1
      _ ≤ 1 / 2 * ((2 ^ b : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hc hN0
      _ = ((2 ^ b : ℕ) : ℝ) / 2 := by ring
  have hσ := a3v_harmonic_ge (a3vP (192 * x) b) (a3vQ (192 * x * R) b) (N := 2 ^ b)
    Nat.one_le_two_pow (a3vP_one _ _) (a3vQ_one _ _) hcop
  have hSmem : ∀ n ∈ (Finset.Icc (2 ^ b) (2 * 2 ^ b)).filter
      (fun n => MemS (a3vP (192 * x) b) (a3vQ (192 * x * R) b) 1 n),
      2 ^ b ≤ n ∧ n ≤ 2 * 2 ^ b := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1
  have hint := a3v_integral_ge Nat.one_le_two_pow hSmem hσ
  -- the right side
  have hA := a3v_firstTerm_le hKpos hR1 hx1 (by linarith : 192 * K * R ≤ (x : ℝ))
  have hD := a3v_thirdTerm_le (b := b) hKpos hY (by
    have : (m : ℝ) ≤ b := by exact_mod_cast hmb
    linarith)
  have hrhs := a3v_rhs_le C hK (N := 2 ^ b) (Q₁ := 2 ^ (192 * x * R)) (P₁ := 2 ^ (192 * x))
    Nat.one_le_two_pow Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) hqN) hA hD
  linarith

/-- **A.3 as a statement is false**: no `C > 0` (indeed no `C`) makes `MRTPropA3 C` true. -/
theorem not_mrtPropA3Statement : ¬ MRTPropA3Statement := by
  rintro ⟨C, -, hC⟩
  exact not_mrtPropA3 C hC

/-! ## Closed witnesses of the three ambient bundles

The band lemmas above hold at every admissible exponent; these fix one point each, so the bundles
`MRTBands`, `MRTBandCount` and `MRTPropA3Ambient` have a closed inhabitant (O114).  They are
witnesses, not producers: no consumer of A.3 is discharged by them. -/

/-- **Witness.** `MRTBands` holds at `X₀ = 2^4`, `η = 1/12`, `P = a3vP 576 4`, `Q = a3vQ 2 4`
(`a3v_bands` at `c = 2`). -/
theorem mrtBands_witness :
    MRTBands (((2 ^ 4 : ℕ) : ℝ)) (1 / 12) (a3vP 576 4) (a3vQ 2 4) :=
  a3v_bands (c := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Witness.** `MRTBandCount` holds at `X₀ = 2^4`, `Q = a3vQ 2 4`, `J = 1` (`a3v_bandCount`). -/
theorem mrtBandCount_witness : MRTBandCount (((2 ^ 4 : ℕ) : ℝ)) (a3vQ 2 4) 1 :=
  a3v_bandCount (by norm_num) (by norm_num)

/-- **Witness.** `MRTPropA3Ambient` holds at `X = 10`, `T = 1`, `Pseq ≡ 2`. -/
theorem mrtPropA3Ambient_witness : MRTPropA3Ambient 10 1 (fun _ => 2) := by
  refine ⟨?_, by norm_num, le_rfl⟩
  have := Real.exp_one_lt_d9
  linarith

end Salt.MR

#audit_axioms Salt.MR.not_mrtPropA3 Salt.MR.not_mrtPropA3Statement Salt.MR.mrtBands_witness
  Salt.MR.mrtBandCount_witness Salt.MR.mrtPropA3Ambient_witness
