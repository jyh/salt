/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.V7Rated
import Salt.MR.FlatDoorEpsRung2

/-!
# COMPREHENSIBILITY CERTIFICATE — log-Chowla with no hypothesis: what the two headlines say

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
* `Salt.MR.logChowla2_epsFamily_flatDoor_floor_holds` — one witnessed regime for each margin;
* `Salt.MR.logChowla2_v7_rated` — one witnessed regime at one opaque margin.

## WHAT THEY SAY, in one sentence
**There are windows `(x/ω, x]`, with `ω` and `x/ω` as large as you like, on which the sum of
`λ(n)λ(n+1)/n` is at most `ε · log ω`, for every `ε > 0`.** Here `λ` is Liouville's function,
and `log ω` is the size the sum would have if all its signs agreed.

## WHAT THEY DO NOT SAY
* **Not Tao's theorem.** Tao (arXiv:1509.05422) proves the bound for *every* window once `ω` is
  large. Here the windows are ones that the proof chooses: the bound holds along some sequence of
  windows, and nothing is said about the others.
* **No rate and no size.** Nothing says how large the windows are.
* **Nothing about twin primes.** The shift is `n + 1`.

## DIRECTION (rule 3), one certificate at a time
* `cert_log_chowla_windows` and `cert_log_chowla_along_sequence`: **implications** from the first
  theorem. No name of ours survives in them. Traded: the landed theorem gives a whole
  `ChowlaRegime` (an entropy tower, a range of block lengths and their size conditions); these keep
  its two window parameters and that they are large. Its margin is a rational `ε ≤ 1/500`; these
  take every real `ε > 0`, which is the same thing, because a smaller margin gives a smaller bound.
* `cert_log_chowla_rated_iff`: **an equivalence**, proved in both directions. The landed statement
  of `logChowla2_v7_rated` has fifteen existential variables, the regime among them. Twelve
  (`Cg`, `Kc`, `δ₀`, `Ct`, `β`, `Mfl`, `Cq`, `cs`, `T₀`, `Kq`, `Ks`, `C`) meet only bounds that
  a fixed number satisfies: the proof below gives `3` for `T₀` and `1` for the other eleven. They
  record the proof and say nothing about the sum, so the short statement has the same content.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three. No certificate here has a
hypothesis, so rule 6 asks for no witness.
-/

namespace Salt.Certs

open Filter Topology Salt.Entropy.Chowla Salt.MR

/-- The sum of `λ(n)λ(n+1)/n` over the window `(x/ω, x]`. Used in this file's proofs only: the
statements below write the sum out. -/
private noncomputable def windowSum (x ω : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc (x / ω) x,
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + 1) : ℝ) / (n : ℝ)

/-- `log ω` clears `log N`. -/
private theorem le_omega {eps : ℝ} {N Hlo Hhi ω : ℕ} (h0 : 0 < eps) (h1 : eps ≤ 1 / 2)
    (hN : N ≤ Hlo) (hfl : 4000000 ≤ Hlo) (hlh : Hlo ≤ Hhi) (hω : 2 ≤ ω)
    (hpnt : Real.sqrt (Hlo : ℝ) ≤ eps ^ 2 * (Hlo : ℝ) / 2)
    (hbig : (16 / eps) * Real.log (eps ^ 2 * (Hhi : ℝ)) + 64 / eps + 1 ≤ Real.log (ω : ℝ)) :
    N ≤ ω := by
  have hH : (0 : ℝ) < (Hlo : ℝ) := by exact_mod_cast (by omega : 0 < Hlo)
  have hH1 : (1 : ℝ) ≤ (Hlo : ℝ) := by exact_mod_cast (by omega : 1 ≤ Hlo)
  have hs : (0 : ℝ) < Real.sqrt (Hlo : ℝ) := Real.sqrt_pos.mpr hH
  have hle : (Hlo : ℝ) ≤ (Hhi : ℝ) := by exact_mod_cast hlh
  have h2 : Real.sqrt (Hlo : ℝ) ≤ eps ^ 2 * (Hhi : ℝ) := by
    have : eps ^ 2 * (Hlo : ℝ) ≤ eps ^ 2 * (Hhi : ℝ) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    linarith
  have h3 : Real.log (Hlo : ℝ) / 2 ≤ Real.log (eps ^ 2 * (Hhi : ℝ)) := by
    rw [← Real.log_sqrt hH.le]; exact Real.log_le_log hs h2
  have hlog0 : 0 ≤ Real.log (Hlo : ℝ) := Real.log_nonneg hH1
  have h16 : (2 : ℝ) ≤ 16 / eps := by rw [le_div_iff₀ h0]; linarith
  have h64 : (0 : ℝ) ≤ 64 / eps := by positivity
  have h4 : 2 * (Real.log (Hlo : ℝ) / 2) ≤ (16 / eps) * Real.log (eps ^ 2 * (Hhi : ℝ)) :=
    mul_le_mul h16 h3 (by linarith) (by linarith)
  have h5 : Real.log (Hlo : ℝ) ≤ Real.log (ω : ℝ) := by linarith
  have hω0 : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast (by omega : 0 < ω)
  have h6 : (Hlo : ℝ) ≤ (ω : ℝ) := (Real.log_le_log_iff hH hω0).mp h5
  exact hN.trans (by exact_mod_cast h6)

/-- `N·ω ≤ x` from the headroom. -/
private theorem mul_le_x {N Hlo Hhi ω x : ℕ} (hN : N ≤ Hlo) (hlh : Hlo ≤ Hhi)
    (hhead : Hhi ≤ x / ω) :
    N * ω ≤ x :=
  (Nat.mul_le_mul_right ω ((hN.trans hlh).trans hhead)).trans (Nat.div_mul_le_self x ω)

/-- A bound at every margin and every floor gives a sequence of windows. -/
private theorem along_sequence {S : ℕ → ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ x ω : ℕ, N ≤ ω ∧ N * ω ≤ x ∧ |S x ω| ≤ ε * Real.log (ω : ℝ)) :
    ∃ x ω : ℕ → ℕ, Tendsto ω atTop atTop ∧ Tendsto (fun k => x k / ω k) atTop atTop ∧
      Tendsto (fun k => S (x k) (ω k) / Real.log (ω k : ℝ)) atTop (𝓝 0) := by
  choose x ω h1 h2 h3 using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity) (k + 2)
  refine ⟨x, ω, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun k => (Nat.le_add_right k 2).trans (h1 k)) tendsto_id
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    have hω : 0 < ω k := lt_of_lt_of_le (by omega) (h1 k)
    exact (Nat.le_add_right k 2).trans ((Nat.le_div_iff_mul_le hω).mpr (h2 k))
  · refine squeeze_zero_norm (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hω : (1 : ℝ) < (ω k : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) (h1 k)
    have hl : 0 < Real.log (ω k : ℝ) := Real.log_pos hω
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl, div_le_iff₀ hl]
    exact h3 k

/-- The base `⌈e^{e^t}⌉` read twice through the logarithm. -/
private theorem loglog_ceil_ge (t : ℝ) :
    t ≤ Real.log (Real.log ((⌈Real.exp (Real.exp t)⌉₊ : ℕ) : ℝ)) := by
  have h1 : Real.exp (Real.exp t) ≤ ((⌈Real.exp (Real.exp t)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : Real.exp t ≤ Real.log ((⌈Real.exp (Real.exp t)⌉₊ : ℕ) : ℝ) :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).mpr h1
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h2)).mpr h2

private theorem sqrt_log_ceil_le {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (Real.log ((⌈Real.exp (Real.exp t)⌉₊ : ℕ) : ℝ)) ≤ 2 * Real.exp (t / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (Real.exp t) := Real.one_le_exp (Real.exp_pos _).le
  have h1 : ((⌈Real.exp (Real.exp t)⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (Real.exp t) := by
    have := (Nat.ceil_lt_add_one (Real.exp_pos (Real.exp t)).le).le
    linarith
  have hpos : (0 : ℝ) < ((⌈Real.exp (Real.exp t)⌉₊ : ℕ) : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)
  have h2 : Real.log ((⌈Real.exp (Real.exp t)⌉₊ : ℕ) : ℝ) ≤ Real.log 2 + Real.exp t := by
    calc _ ≤ Real.log (2 * Real.exp (Real.exp t)) := Real.log_le_log hpos h1
      _ = _ := by rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
  have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h4 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have h5 : Real.exp t = Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [mul_pow, ← h5]; linarith

/-- `e^{(log log y)/2} = √(log y)`. -/
private theorem exp_half_loglog {y : ℝ} (hy : 0 < Real.log y) :
    Real.exp (Real.log (Real.log y) / 2) = Real.sqrt (Real.log y) := by
  rw [Real.exp_half, Real.exp_log hy]

private theorem one_le_floor_div {A : ℝ} (hA : 162 ≤ A) :
    1 ≤ ⌊Real.exp (3.2 * A / 2) / 310301⌋₊ := by
  rw [Nat.one_le_floor_iff, le_div_iff₀ (by norm_num)]
  have h1 : Real.exp (1 * 20 : ℝ) ≤ Real.exp (3.2 * A / 2) := Real.exp_le_exp.mpr (by linarith)
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp (1 * 20 : ℝ) = Real.exp 1 ^ 20 := by
    rw [mul_comm, ← Real.exp_nat_mul]; norm_num
  have h4 : (2.7 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h2 20
  calc (1 : ℝ) * 310301 ≤ 2.7 ^ 20 := by norm_num
    _ ≤ Real.exp 1 ^ 20 := h4
    _ = Real.exp (1 * 20 : ℝ) := h3.symm
    _ ≤ _ := h1

/-- **Windows as large as you like, at every margin.** For every `ε > 0` and every `N` there are
`x` and `ω` with `ω ≥ N` and `x ≥ N·ω` such that
`|∑_{x/ω < n ≤ x} λ(n)λ(n+1)/n| ≤ ε · log ω`. The windows are ones the proof chooses. -/
theorem cert_log_chowla_windows (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ x ω : ℕ, N ≤ ω ∧ N * ω ≤ x ∧
      |∑ n ∈ Finset.Ioc (x / ω) x,
          (ArithmeticFunction.liouville n : ℝ)
            * (ArithmeticFunction.liouville (n + 1) : ℝ) / (n : ℝ)|
        ≤ ε * Real.log (ω : ℝ) := by
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (lt_min hε (by norm_num : (0 : ℝ) < 1 / 500))
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hq1 : (q : ℝ) < 1 / 500 := lt_of_lt_of_le hq (min_le_right _ _)
  have hq1' : q ≤ 1 / 500 := by
    have : (q : ℝ) ≤ ((1 / 500 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨R, hRe, hRN, hR⟩ := logChowla2_epsFamily_flatDoor_floor_holds q hq0' hq1' N
  have he0 : (0 : ℝ) < (R.eps : ℝ) := by exact_mod_cast R.heps
  have he1 : (R.eps : ℝ) ≤ 1 / 2 := by
    have : (R.eps : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast R.heps1
    simpa using this
  refine ⟨R.x, R.ω, le_omega he0 he1 hRN R.hHlo_floor R.hHlohi R.hω R.hPNTwindow R.hωbig,
    mul_le_x hRN R.hHlohi R.hheadroom, ?_⟩
  have hlog : 0 ≤ Real.log (R.ω : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) R.hω : 1 ≤ R.ω))
  have hle : (R.eps : ℝ) ≤ ε := by
    rw [hRe]; exact (hq.trans_le (min_le_left _ _)).le
  exact (not_lt.mp hR).trans (mul_le_mul_of_nonneg_right hle hlog)

/-- **The same as a limit.** There is a sequence of windows `(x_k/ω_k, x_k]` with `ω_k → ∞` and
`x_k/ω_k → ∞` along which `(1/log ω_k) · ∑ λ(n)λ(n+1)/n` tends to `0`. Tao's theorem says this
along every such sequence; this says that there is one. -/
theorem cert_log_chowla_along_sequence :
    ∃ x ω : ℕ → ℕ, Tendsto ω atTop atTop ∧ Tendsto (fun k => x k / ω k) atTop atTop ∧
      Tendsto (fun k => (∑ n ∈ Finset.Ioc (x k / ω k) (x k),
          (ArithmeticFunction.liouville n : ℝ)
            * (ArithmeticFunction.liouville (n + 1) : ℝ) / (n : ℝ)) / Real.log (ω k : ℝ))
        atTop (𝓝 0) :=
  along_sequence (S := windowSum) cert_log_chowla_windows

/-- **The long statement and the short one are the same.** Left: the statement of
`logChowla2_v7_rated`, word for word. Right: there are `A ≥ A₀` and a regime `R` whose smallest
block length is `H₋ = ⌈e^{e^{3.2A}}⌉`, whose largest satisfies `log log H₊ ≤ √(log H₋)`, and whose
margin `ε` is at least `1/500` (and at most `1/2`, as in every regime), with
`|∑_{x/ω < n ≤ x} λ(n)λ(n+1)/n| ≤ ε · log ω`. -/
theorem cert_log_chowla_rated_iff (A₀ : ℝ) :
    (∃ (ε : ℚ) (Cg Kc δ₀ Ct A β : ℝ) (Mfl : ℕ) (Cq cs T₀ Kq Ks C : ℝ),
      0 < ε ∧ 1 ≤ Cg ∧ 0 < Kc ∧ 0 < δ₀ ∧ 0 < Ct ∧ 1 ≤ Mfl ∧
      0 < Cq ∧ 0 < cs ∧ Real.exp (-100) ≤ cs ∧ 3 ≤ T₀ ∧ 0 < Kq ∧ 0 < Ks ∧ 0 < C ∧
      Real.log C ≤ 40 ∧ Cg ≤ 2 * 10 ^ 12 ∧ 1 / 500 ≤ ε ∧ 1 / 838400 ≤ δ₀ ∧
      Mfl ≤ flatDoorM A ∧ 0 < β ∧ 162 ≤ A ∧ A₀ ≤ A ∧
      ∃ R : ChowlaRegime,
        R.eps = ε ∧ R.Hlo = flatDesignBase A ∧
        (50 ≤ Real.log (Real.log (R.Hlo : ℝ)) →
          Real.log (Real.log (R.Hhi : ℝ))
            ≤ Real.exp (Real.log (Real.log (R.Hlo : ℝ)) / 2)) ∧
        3.2 * A ≤ Real.log (Real.log (R.Hlo : ℝ)) ∧
        Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * A / 2) ∧
        ¬ logChowla2Fails R.eps R.x R.ω)
    ↔ ∃ (A : ℝ) (R : ChowlaRegime), 162 ≤ A ∧ A₀ ≤ A ∧ 1 / 500 ≤ R.eps ∧
        R.Hlo = ⌈Real.exp (Real.exp (3.2 * A))⌉₊ ∧
        Real.log (Real.log (R.Hhi : ℝ)) ≤ Real.sqrt (Real.log (R.Hlo : ℝ)) ∧
        |∑ n ∈ Finset.Ioc (R.x / R.ω) R.x,
            (ArithmeticFunction.liouville n : ℝ)
              * (ArithmeticFunction.liouville (n + 1) : ℝ) / (n : ℝ)|
          ≤ (R.eps : ℝ) * Real.log (R.ω : ℝ) := by
  have hlogpos : ∀ R : ChowlaRegime, 0 < Real.log (R.Hlo : ℝ) := fun R =>
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num) R.hHlo_floor : 1 < R.Hlo))
  constructor
  · rintro ⟨ε, Cg, Kc, δ₀, Ct, A, β, Mfl, Cq, cs, T₀, Kq, Ks, C, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, hε, -, -, -, hA, hA₀, R, hRe, hRH, htow, hbase, -, hR⟩
    refine ⟨A, R, hA, hA₀, hRe ▸ hε, hRH, ?_, not_lt.mp hR⟩
    have h := htow (by linarith)
    rwa [exp_half_loglog (hlogpos R)] at h
  · rintro ⟨A, R, hA, hA₀, hε, hRH, htow, hR⟩
    have hbase : 3.2 * A ≤ Real.log (Real.log (R.Hlo : ℝ)) := by
      rw [hRH]; exact loglog_ceil_ge _
    have hup : Real.log (Real.log ((R.Hhi : ℕ) : ℝ)) ≤ 2 * Real.exp (3.2 * A / 2) := by
      refine htow.trans ?_
      rw [hRH]; exact sqrt_log_ceil_le (by linarith)
    refine ⟨R.eps, 1, 1, 1, 1, A, 1, 1, 1, 1, 3, 1, 1, 1, R.heps, le_refl _, one_pos, one_pos,
      one_pos, le_refl _, one_pos, one_pos, ?_, le_refl _, one_pos, one_pos, one_pos, ?_, ?_, hε,
      ?_, one_le_floor_div hA, one_pos, hA, hA₀, R, rfl, hRH, fun _ => ?_, hbase, hup,
      not_lt.mpr hR⟩
    · exact Real.exp_le_one_iff.mpr (by norm_num)
    · rw [Real.log_one]; norm_num
    · norm_num
    · norm_num
    · rwa [exp_half_loglog (hlogpos R)]

/-- **`logChowla2_v7_rated` in its short form.** -/
theorem cert_log_chowla_rated (A₀ : ℝ) :
    ∃ (A : ℝ) (R : ChowlaRegime), 162 ≤ A ∧ A₀ ≤ A ∧ 1 / 500 ≤ R.eps ∧
      R.Hlo = ⌈Real.exp (Real.exp (3.2 * A))⌉₊ ∧
      Real.log (Real.log (R.Hhi : ℝ)) ≤ Real.sqrt (Real.log (R.Hlo : ℝ)) ∧
      |∑ n ∈ Finset.Ioc (R.x / R.ω) R.x,
          (ArithmeticFunction.liouville n : ℝ)
            * (ArithmeticFunction.liouville (n + 1) : ℝ) / (n : ℝ)|
        ≤ (R.eps : ℝ) * Real.log (R.ω : ℝ) :=
  (cert_log_chowla_rated_iff A₀).mp (logChowla2_v7_rated A₀)

end Salt.Certs
