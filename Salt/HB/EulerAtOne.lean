/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.BV.SWChar
import Salt.ExpSum.Strip
import Salt.HB.CharTrio
import Salt.SW.Gate

/-!
# The Euler product of `L(s, χ)` at `s = 1`

For a Dirichlet character `χ ≠ 1`, the finite products `∏_{p < N} (1 − χ(p)/p)⁻¹` tend to
`L(1, χ)` (`tendsto_prod_primesBelow_LFunction_one`). Mathlib has the Euler product for
`1 < Re s` only: its proof needs absolute convergence, which fails at `s = 1`.

For a real `χ` it follows that `hbL1 χ z`, the split Euler value of `Salt/HB/CharTrio.lean`, is
`L(1, χ)` at every split point `z` (`hbL1_eq_LFunction_one`). That is the part of `hL1` which the
entry CHAR-TRIO of `docs/blueprints/flags.md` left open.

## The proof
1. `∑_p χ(p)/p` converges in the order of the primes (`exists_tendsto_primeSum`): the
   Siegel–Walfisz bound for `ψ(x, χ)` at the fixed modulus, and partial summation
   (`logChiSum_tendsto_of_envelope` with no zero taken out). Any bound `ψ(x, χ) ≪ x/log x` would
   do. The prime powers are summable (`ppDefect_le'`).
2. For real `s > 1`, `L(s, χ)` is the exponential of `∑_p χ(p) p^{−s}` plus an absolutely
   convergent sum. As `s → 1` the first sum tends to its value at `1` by Abel's limit theorem
   (`tendsto_tsum_weight_mul`), the second by dominated convergence.
3. `L(s, χ)` is continuous at `1`, so `L(1, χ)` is the limit, which is that of the products.

No rate of convergence is given, and no bound on `L(1, χ)`.

Axioms: `[propext, Classical.choice, Quot.sound]`.
-/

namespace Salt.HB

section EulerProduct

open Filter Complex DirichletCharacter
open scoped Topology

/-! ## 1. From the prime sum to the product -/

/-- **Abel's limit theorem for a family of weights.**  If `∑ b n` converges to `A` in the order
of `ℕ`, and the weights `f i` are antitone with values in `[0, 1]` and tend to `1` at every `n`,
then the weighted sums `∑' n, f i n · b n` tend to `A`. -/
theorem tendsto_tsum_weight_mul {ι : Type*} {l : Filter ι} {b : ℕ → ℂ} {A : ℂ} {f : ι → ℕ → ℝ}
    (hb : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, b n) atTop (𝓝 A))
    (hf0 : ∀ᶠ i in l, ∀ n, 0 ≤ f i n) (hf1 : ∀ᶠ i in l, ∀ n, f i n ≤ 1)
    (hanti : ∀ᶠ i in l, Antitone (f i)) (hlim : ∀ n, Tendsto (fun i => f i n) l (𝓝 1))
    (hsum : ∀ᶠ i in l, Summable (fun n => ((f i n : ℝ) : ℂ) * b n)) :
    Tendsto (fun i => ∑' n, ((f i n : ℝ) : ℂ) * b n) l (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hb) (ε / 8) hδ
  have hS : ∀ k, M ≤ k → ‖∑ n ∈ Finset.range (k + 1), b n - A‖ ≤ ε / 8 := fun k hk => by
    have h := hM (k + 1) (by omega)
    rw [dist_eq_norm] at h
    exact h.le
  have hsplit : ∀ (g : ℕ → ℂ) (k : ℕ), M ≤ k → ∑ n ∈ Finset.range (k + 1), g n
      = ∑ n ∈ Finset.range (M + 1), g n + ∑ n ∈ Finset.Ioc M k, g n := by
    intro g k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top hk, add_assoc]
  have hpref : ∀ k, M < k → ‖∑ n ∈ Finset.Ioc M k, b n‖ ≤ ε / 4 := by
    intro k hk
    have h3 : ∑ n ∈ Finset.Ioc M k, b n = (∑ n ∈ Finset.range (k + 1), b n - A)
        - (∑ n ∈ Finset.range (M + 1), b n - A) := by rw [hsplit b k hk.le]; ring
    rw [h3]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ ε / 8 + ε / 8 := add_le_add (hS k hk.le) (hS M le_rfl)
      _ = ε / 4 := by ring
  have hhead : Tendsto (fun i => ∑ n ∈ Finset.range (M + 1), ((f i n : ℝ) : ℂ) * b n) l
      (𝓝 (∑ n ∈ Finset.range (M + 1), b n)) := by
    refine tendsto_finsetSum _ (fun n _ => ?_)
    have h := ((Complex.continuous_ofReal.tendsto 1).comp (hlim n)).mul_const (b n)
    simpa using h
  filter_upwards [hf0, hf1, hanti, hsum, (Metric.tendsto_nhds.mp hhead) (ε / 8) hδ]
    with i h0 h1 ha hs hh
  have htail : ‖∑' n, ((f i n : ℝ) : ℂ) * b n
      - ∑ n ∈ Finset.range (M + 1), ((f i n : ℝ) : ℂ) * b n‖ ≤ ε / 4 := by
    have hT : Tendsto (fun k : ℕ => ∑ n ∈ Finset.range (k + 1), ((f i n : ℝ) : ℂ) * b n
        - ∑ n ∈ Finset.range (M + 1), ((f i n : ℝ) : ℂ) * b n) atTop
        (𝓝 (∑' n, ((f i n : ℝ) : ℂ) * b n
          - ∑ n ∈ Finset.range (M + 1), ((f i n : ℝ) : ℂ) * b n)) :=
      ((tendsto_add_atTop_iff_nat 1).mpr hs.hasSum.tendsto_sum_nat).sub_const _
    refine le_of_tendsto hT.norm ?_
    filter_upwards [eventually_gt_atTop M] with k hk
    rw [hsplit _ k hk.le, add_sub_cancel_left]
    refine (Salt.ExpSum.abel_antitone_prefix M k hk (f i) b (ε / 4) (fun n _ _ => h0 n)
      (fun n _ _ => ha (Nat.le_succ n)) (fun j hj _ => hpref j hj)).trans ?_
    calc f i (M + 1) * (ε / 4) ≤ 1 * (ε / 4) :=
          mul_le_mul_of_nonneg_right (h1 _) (by positivity)
      _ = ε / 4 := one_mul _
  rw [dist_eq_norm] at hh ⊢
  have h2 := hS M le_rfl
  calc ‖∑' n, ((f i n : ℝ) : ℂ) * b n - A‖
      = ‖(∑' n, ((f i n : ℝ) : ℂ) * b n - ∑ n ∈ Finset.range (M + 1), ((f i n : ℝ) : ℂ) * b n)
          + (∑ n ∈ Finset.range (M + 1), ((f i n : ℝ) : ℂ) * b n
              - ∑ n ∈ Finset.range (M + 1), b n)
          + (∑ n ∈ Finset.range (M + 1), b n - A)‖ := by congr 1; ring
    _ ≤ ε / 4 + ε / 8 + ε / 8 :=
        (norm_add₃_le).trans (add_le_add (add_le_add htail hh.le) h2)
    _ < ε := by linarith

/-- `−log(1 − z) = z + O(z²)` on the disc `‖z‖ ≤ 1/2`, with constant `1`. -/
lemma norm_neg_log_one_sub_sub_self_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg] at h
  have e : -Complex.log (1 - z) - z = -(Complex.log (1 + -z) - -z) := by
    rw [← sub_eq_add_neg]; ring
  rw [e, norm_neg]
  refine h.trans ?_
  have h2 : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖z‖)
  linarith

/-- `‖χ(n) n^{−s}‖ ≤ 1/n` for `n ≥ 1` and real `s ≥ 1`. -/
lemma norm_char_mul_cpow_neg_le {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : 1 ≤ s) : ‖χ (n : ZMod q) * (n : ℂ) ^ (-(s : ℂ))‖ ≤ 1 / (n : ℝ) := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
  have h1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have h2 : (n : ℝ) ^ (-(s : ℂ)).re ≤ (n : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by simpa using hs)
  rw [Real.rpow_neg_one] at h2
  calc _ ≤ 1 * (n : ℝ)⁻¹ := mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 / (n : ℝ) := by rw [one_mul, one_div]

/-- **The Euler product at `s = 1`, from the convergence of the prime sum.**  For `χ ≠ 1`, if
`∑_p χ(p)/p` converges in the order of the primes, then the products `∏_{p < N} (1 − χ(p)/p)⁻¹`
tend to `L(1, χ)`. -/
theorem tendsto_prod_primesBelow_of_primeSum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {A : ℂ}
    (hA : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      if n.Prime then χ (n : ZMod q) / (n : ℂ) else 0) atTop (𝓝 A)) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - χ (p : ZMod q) / (p : ℂ))⁻¹) atTop
      (𝓝 (LFunction χ 1)) := by
  set b : ℕ → ℂ := fun n => if n.Prime then χ (n : ZMod q) / (n : ℂ) else 0 with hb
  set G : ℝ → ℕ → ℂ := fun s n => if n.Prime then
    -Complex.log (1 - χ (n : ZMod q) * (n : ℂ) ^ (-(s : ℂ)))
      - χ (n : ZMod q) * (n : ℂ) ^ (-(s : ℂ)) else 0 with hG
  set f : ℝ → ℕ → ℝ := fun s n => (max 1 (n : ℝ)) ^ (1 - s) with hf
  have hhalf : ∀ {n : ℕ}, n.Prime → ∀ {s : ℝ}, 1 ≤ s →
      ‖χ (n : ZMod q) * (n : ℂ) ^ (-(s : ℂ))‖ ≤ 1 / 2 := by
    intro n hn s hs
    refine (norm_char_mul_cpow_neg_le χ hn.one_le hs).trans ?_
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
    exact one_div_le_one_div_of_le two_pos h2
  -- the terms beyond the first order
  have hGb : ∀ s : ℝ, 1 ≤ s → ∀ n, ‖G s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    intro s hs n
    by_cases hn : n.Prime
    · simp only [hG, if_pos hn]
      refine (norm_neg_log_one_sub_sub_self_le (hhalf hn hs)).trans ?_
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_char_mul_cpow_neg_le χ hn.one_le hs) 2
    · simp only [hG, if_neg hn, norm_zero]; positivity
  have hsq : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hGs : ∀ s : ℝ, 1 ≤ s → Summable (G s) := fun s hs =>
    Summable.of_norm_bounded hsq (hGb s hs)
  have hGlim : ∀ n, Tendsto (fun s : ℝ => G s n) (𝓝[>] 1) (𝓝 (G 1 n)) := by
    intro n
    by_cases hn : n.Prime
    · simp only [hG, if_pos hn]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne_zero
      have hc : Continuous fun s : ℝ => χ (n : ZMod q) * (n : ℂ) ^ (-(s : ℂ)) :=
        continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))
      have hsl : (1 - χ (n : ZMod q) * (n : ℂ) ^ (-((1 : ℝ) : ℂ))) ∈ slitPlane := by
        rw [sub_eq_add_neg]
        refine Complex.mem_slitPlane_of_norm_lt_one ?_
        rw [norm_neg]
        exact lt_of_le_of_lt (hhalf hn le_rfl) (by norm_num)
      have h1 : ContinuousAt (fun s : ℝ =>
          -Complex.log (1 - χ (n : ZMod q) * (n : ℂ) ^ (-(s : ℂ)))
            - χ (n : ZMod q) * (n : ℂ) ^ (-(s : ℂ))) 1 :=
        (((continuous_const.sub hc).continuousAt.clog hsl).neg).sub hc.continuousAt
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    · simp only [hG, if_neg hn]; exact tendsto_const_nhds
  have hT1 : Tendsto (fun s : ℝ => ∑' n, G s n) (𝓝[>] 1) (𝓝 (∑' n, G 1 n)) :=
    tendsto_tsum_of_dominated_convergence hsq hGlim
      (eventually_nhdsWithin_of_forall fun s hs n => hGb s (le_of_lt hs) n)
  -- the first-order terms, by Abel's limit theorem
  have hfb : ∀ (s : ℝ) (n : ℕ), ((f s n : ℝ) : ℂ) * b n
      = if n.Prime then χ (n : ZMod q) * (n : ℂ) ^ (-(s : ℂ)) else 0 := by
    intro s n
    by_cases hn : n.Prime
    · simp only [hf, hb, if_pos hn]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne_zero
      have hmax : max 1 (n : ℝ) = n := max_eq_right (by exact_mod_cast hn.one_le)
      have hp : (((n : ℝ) ^ (1 - s) : ℝ) : ℂ) = n * (n : ℂ) ^ (-(s : ℂ)) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
        push_cast
        rw [sub_eq_add_neg, Complex.cpow_add _ _ hn0, Complex.cpow_one]
      rw [hmax, hp]
      field_simp
    · simp only [hb, if_neg hn, mul_zero]
  have hfs : ∀ s : ℝ, 1 < s → Summable (fun n => ((f s n : ℝ) : ℂ) * b n) := by
    intro s hs
    refine Summable.of_norm_bounded (Real.summable_nat_rpow.mpr (by linarith : -s < -1)) ?_
    intro n
    rw [hfb s n]
    by_cases hn : n.Prime
    · rw [if_pos hn, norm_mul, Complex.norm_natCast_cpow_of_pos hn.pos]
      have h1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
      have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have hre : (-(s : ℂ)).re = -s := by simp
      rw [hre]
      exact mul_le_of_le_one_left h0 h1
    · rw [if_neg hn, norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ max 1 (n : ℝ) := fun n => le_max_left _ _
  have hT2 : Tendsto (fun s : ℝ => ∑' n, ((f s n : ℝ) : ℂ) * b n) (𝓝[>] 1) (𝓝 A) := by
    refine tendsto_tsum_weight_mul hA ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun s n => Real.rpow_nonneg (zero_le_one.trans (hone n)) _
    · exact eventually_nhdsWithin_of_forall fun s hs n =>
        Real.rpow_le_one_of_one_le_of_nonpos (hone n) (by linarith [Set.mem_Ioi.mp hs])
    · refine eventually_nhdsWithin_of_forall fun s hs m n hmn => ?_
      exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (hone m))
        (max_le_max le_rfl (by exact_mod_cast hmn)) (by linarith [Set.mem_Ioi.mp hs])
    · intro n
      have hc : Continuous fun s : ℝ => (max 1 (n : ℝ)) ^ (1 - s) :=
        Continuous.rpow continuous_const (by fun_prop)
          (fun _ => Or.inl (zero_lt_one.trans_le (hone n)).ne')
      have h := hc.tendsto 1
      rw [sub_self, Real.rpow_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs => hfs s hs
  -- `L(s, χ)` for real `s > 1`
  have hL : ∀ s : ℝ, 1 < s → LFunction χ (s : ℂ)
      = Complex.exp (∑' n, G s n + ∑' n, ((f s n : ℝ) : ℂ) * b n) := by
    intro s hs
    have hs' : 1 < (s : ℂ).re := by simpa using hs
    rw [LFunction_eq_LSeries χ hs', ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs',
      ← (hGs s hs.le).tsum_add (hfs s hs)]
    congr 1
    refine (tsum_subtype {p : ℕ | p.Prime} (fun p : ℕ =>
      -Complex.log (1 - χ (p : ZMod q) * (p : ℂ) ^ (-(s : ℂ))))).trans ?_
    refine tsum_congr fun n => ?_
    rw [hfb s n]
    by_cases hn : n.Prime
    · rw [Set.indicator_of_mem (by exact hn)]
      simp only [hG, if_pos hn]
      ring
    · rw [Set.indicator_of_notMem (by exact hn)]
      simp only [hG, if_neg hn, add_zero]
  have hcont : Tendsto (fun s : ℝ => LFunction χ (s : ℂ)) (𝓝[>] 1) (𝓝 (LFunction χ 1)) := by
    have hc : Continuous fun s : ℝ => LFunction χ (s : ℂ) :=
      (differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
    have h := hc.tendsto 1
    rw [Complex.ofReal_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have heq : LFunction χ 1 = Complex.exp (∑' n, G 1 n + A) := by
    refine tendsto_nhds_unique hcont ?_
    refine ((Complex.continuous_exp.tendsto _).comp (hT1.add hT2)).congr' ?_
    exact eventually_nhdsWithin_of_forall fun s hs => (hL s hs).symm
  -- the finite products
  have hprod : ∀ N : ℕ, Complex.exp (∑ n ∈ Finset.range N, G 1 n + ∑ n ∈ Finset.range N, b n)
      = ∏ p ∈ N.primesBelow, (1 - χ (p : ZMod q) / (p : ℂ))⁻¹ := by
    intro N
    rw [← Finset.sum_add_distrib, Complex.exp_sum, Nat.primesBelow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · have hz : χ (n : ZMod q) * (n : ℂ) ^ (-((1 : ℝ) : ℂ)) = χ (n : ZMod q) / (n : ℂ) := by
        rw [Complex.ofReal_one, Complex.cpow_neg_one, div_eq_mul_inv]
      have hh := hhalf hn (le_refl (1 : ℝ))
      rw [hz] at hh
      have hne : 1 - χ (n : ZMod q) / (n : ℂ) ≠ 0 := by
        intro h0
        rw [← sub_eq_zero.mp h0, norm_one] at hh
        norm_num at hh
      simp only [hG, hb, if_pos hn, hz, sub_add_cancel]
      rw [Complex.exp_neg, Complex.exp_log hne]
    · simp only [hG, hb, if_neg hn, add_zero, Complex.exp_zero]
  rw [heq]
  refine ((Complex.continuous_exp.tendsto _).comp
    ((hGs 1 le_rfl).hasSum.tendsto_sum_nat.add hA)).congr fun N => ?_
  exact hprod N

end EulerProduct

/-! ## 2. The prime sum converges -/

section PrimeSum

open Filter Complex DirichletCharacter ArithmeticFunction MeasureTheory
open Salt.SW
open scoped Topology

/-- **`∑_p χ(p)/p` converges for `χ ≠ 1`**, in the order of the primes.  From Siegel–Walfisz for
`ψ(x, χ)` at a fixed modulus by partial summation; no size is claimed for the limit. -/
theorem exists_tendsto_primeSum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ A : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      if n.Prime then χ (n : ZMod q) / (n : ℂ) else 0) atTop (𝓝 A) := by
  classical
  have hq2 : 2 ≤ q := by
    by_contra h
    have h0 := NeZero.ne q
    exact hχ (DirichletCharacter.level_one' χ (by omega))
  obtain ⟨K, hK0, hK⟩ := Salt.BV.psiChi_le_of_siegelWalfisz siegelWalfisz_holds
    (A := 1) (C := 1) one_pos one_pos
  set M : ℕ := ⌈Real.exp q⌉₊ + 3 with hM
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
  set c : ℝ := 2 * K * (q.totient : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hlogpos : ∀ t ∈ Set.Ici (M : ℝ), 0 < Real.log t := fun t ht =>
    Real.log_pos (by linarith [Set.mem_Ici.mp ht])
  -- Siegel–Walfisz as an envelope
  have henv : ∀ t ∈ Set.Ici (M : ℝ), ‖psiDefect χ (1 / 2) 0 t‖ ≤ t * (c / Real.log t) := by
    intro t ht
    have ht3 : (3 : ℝ) ≤ t := hM3.trans ht
    have hfl : M ≤ ⌊t⌋₊ := Nat.le_floor ht
    have hfl0 : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊t⌋₊)
    have hqlog : (q : ℝ) ≤ Real.log (⌊t⌋₊ : ℝ) := by
      rw [Real.le_log_iff_exp_le hfl0]
      exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp q⌉₊ ≤ ⌊t⌋₊))
    have hl0 : 0 < Real.log (⌊t⌋₊ : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < q)) hqlog
    have h := hK q hq2 χ hχ ⌊t⌋₊ (by omega) (by rw [Real.rpow_one]; exact hqlog)
    rw [Real.rpow_one] at h
    have hdef : psiDefect χ (1 / 2) 0 t = Salt.LS.psiChi ⌊t⌋₊ χ := by
      simp [psiDefect, psiChiR]
    have hlog2 := log_le_two_mul_log_floor ht3
    have hl1 := hlogpos t ht
    have hle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    rw [hdef]
    refine h.trans ?_
    calc K * (q.totient : ℝ) * (⌊t⌋₊ : ℝ) / Real.log (⌊t⌋₊ : ℝ)
        ≤ K * (q.totient : ℝ) * t / (Real.log t / 2) := by
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity) (by linarith)
      _ = t * (c / Real.log t) := by rw [hc]; field_simp
  have hGc : ContinuousOn (fun t : ℝ => c / Real.log t) (Set.Ici (M : ℝ)) :=
    continuousOn_const.div (Real.continuousOn_log.mono fun t ht => by
      have := hM3.trans ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith) (fun t ht => (hlogpos t ht).ne')
  have hGint : IntegrableOn (fun t : ℝ => c / Real.log t / (t * Real.log t))
      (Set.Ioi (M : ℝ)) := by
    have h := (integrableOn_inv_mul_log_sq (a := (M : ℝ)) (by linarith)).const_mul c
    refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
    have hl := hlogpos t (le_of_lt (Set.mem_Ioi.mp ht))
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    simp only
    field_simp
  have hGlim : Tendsto (fun t : ℝ => c / Real.log t / Real.log t) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).div_atTop Real.tendsto_log_atTop
  obtain ⟨S, hS, -⟩ := logChiSum_tendsto_of_envelope χ (β₀ := 1 / 2) (by norm_num) (by norm_num)
    0 hM3 hGc (fun t ht => div_nonneg hc0 (hlogpos t ht).le) henv hGint hGlim
  -- from `Λ` to the primes
  set b : ℕ → ℂ := fun n => if n.Prime then χ (n : ZMod q) / (n : ℂ) else 0 with hb
  set a : ℕ → ℂ := fun n => ((wLog n : ℝ) : ℂ) * ((vonMangoldt n : ℂ) * χ (n : ZMod q)) with ha
  have hab : ∀ n : ℕ, n.Prime → a n = b n := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne_zero
    have hl : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn.one_lt)).ne'
    have h1 : wLog n * Real.log (n : ℝ) = (n : ℝ)⁻¹ := by
      rw [wLog]; field_simp
    simp only [ha, hb, if_pos hn]
    rw [vonMangoldt_apply_prime hn, ← mul_assoc, ← Complex.ofReal_mul, h1, div_eq_mul_inv]
    push_cast
    ring
  set e : ℕ → ℝ := fun n => if M < n ∧ ¬ n.Prime then wLog n * vonMangoldt n else 0 with he
  have hwn : ∀ n : ℕ, M < n → 0 ≤ wLog n * vonMangoldt n := fun n hn =>
    mul_nonneg (wLog_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) vonMangoldt_nonneg
  have he0 : ∀ n, 0 ≤ e n := by
    intro n
    by_cases h : M < n ∧ ¬ n.Prime
    · simp only [he, if_pos h]; exact hwn n h.1
    · simp only [he, if_neg h]; exact le_rfl
  have hes : Summable e := by
    refine summable_of_sum_range_le (c := 10 / Real.sqrt (M : ℝ)) he0 fun N => ?_
    have hpp := ppDefect_le' hM3 (N : ℝ)
    rw [ppDefect, Nat.floor_natCast, Nat.floor_natCast] at hpp
    refine le_trans ?_ hpp
    simp only [he]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n hn _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
      exact ⟨⟨hn.2.1, by omega⟩, hn.2.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      exact hwn n hn.1.1
  set d : ℕ → ℂ := fun n => if M < n then a n - b n else 0 with hd
  have hds : Summable d := by
    refine Summable.of_norm_bounded hes fun n => ?_
    by_cases hMn : M < n
    · by_cases hn : n.Prime
      · simp only [hd, if_pos hMn, hab n hn, sub_self, norm_zero]; exact he0 n
      · have hbn : b n = 0 := by simp only [hb, if_neg hn]
        have hen : e n = wLog n * vonMangoldt n := by simp only [he, if_pos (And.intro hMn hn)]
        simp only [hd, if_pos hMn, hbn, sub_zero, hen, ha]
        rw [← mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hwn n hMn)]
        exact mul_le_of_le_one_right (hwn n hMn) (χ.norm_le_one _)
    · simp only [hd, if_neg hMn, norm_zero]; exact he0 n
  have hsplit : ∀ (g : ℕ → ℂ) (k : ℕ), M ≤ k → ∑ n ∈ Finset.range (k + 1), g n
      = ∑ n ∈ Finset.range (M + 1), g n + ∑ n ∈ Finset.Ioc M k, g n := by
    intro g k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih => rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top hk, add_assoc]
  refine ⟨∑ n ∈ Finset.range (M + 1), b n + S - ∑' n, d n, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have hS' : Tendsto (fun N : ℕ => logChiSum χ (M : ℝ) (N : ℝ)) atTop (𝓝 S) :=
    hS.comp tendsto_natCast_atTop_atTop
  have hD : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), d n) atTop (𝓝 (∑' n, d n)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hds.hasSum.tendsto_sum_nat
  refine ((hS'.const_add _).sub hD).congr' ?_
  filter_upwards [eventually_ge_atTop M] with N hN
  have h1 : ∑ n ∈ Finset.range (M + 1), d n = 0 := Finset.sum_eq_zero fun n hn => by
    have : ¬ M < n := by have := Finset.mem_range.mp hn; omega
    simp only [hd, if_neg this]
  have h2 : ∑ n ∈ Finset.Ioc M N, d n
      = ∑ n ∈ Finset.Ioc M N, a n - ∑ n ∈ Finset.Ioc M N, b n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n hn => by
      simp only [hd, if_pos (Finset.mem_Ioc.mp hn).1]
  have h3 : logChiSum χ (M : ℝ) (N : ℝ) = ∑ n ∈ Finset.Ioc M N, a n := by
    rw [logChiSum, Nat.floor_natCast, Nat.floor_natCast]
  rw [hsplit b N hN, hsplit d N hN, h1, h2, h3]
  ring

end PrimeSum

/-! ## 3. The product at `s = 1`, and the split Euler value -/

section AtOne

open Filter Complex DirichletCharacter
open scoped Topology

/-- **The Euler product at `s = 1`.**  For every Dirichlet character `χ ≠ 1`, the products
`∏_{p < N} (1 − χ(p)/p)⁻¹` over the primes below `N` tend to `L(1, χ)` as `N → ∞`.  The order of
the primes matters: the product does not converge absolutely. -/
theorem tendsto_prod_primesBelow_LFunction_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - χ (p : ZMod q) / (p : ℂ))⁻¹) atTop
      (𝓝 (LFunction χ 1)) :=
  let ⟨_, hA⟩ := exists_tendsto_primeSum hχ
  tendsto_prod_primesBelow_of_primeSum hχ hA

/-- **`hbL1 χ z` is `L(1, χ)`** for a real character `χ ≠ 1`, at every split point `z`. -/
theorem hbL1_eq_LFunction_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (z : ℝ) : hbL1 χ z = (LFunction χ 1).re := by
  have hT := tendsto_prod_primesBelow_LFunction_one hχ
  have hcast : ∀ Y : ℝ, ((hbEulerProdBelow χ Y : ℝ) : ℂ)
      = ∏ p ∈ (⌊Y⌋₊ + 1).primesBelow, (1 - χ (p : ZMod q) / (p : ℂ))⁻¹ := by
    intro Y
    rw [hbEulerProdBelow, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [chi_eq_ofReal_chiRe χ hsq p]
    push_cast
    rfl
  have hN : Tendsto (fun Y : ℝ => ⌊Y⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have hC : Tendsto (fun Y : ℝ => ((hbEulerProdBelow χ Y : ℝ) : ℂ)) atTop (𝓝 (LFunction χ 1)) :=
    (hT.comp hN).congr fun Y => (hcast Y).symm
  have hre : Tendsto (fun Y : ℝ => hbEulerProdBelow χ Y) atTop (𝓝 (LFunction χ 1).re) :=
    ((Complex.continuous_re.tendsto _).comp hC).congr fun Y => Complex.ofReal_re _
  have him : (LFunction χ 1).im = 0 :=
    tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp hC).congr
      fun Y => Complex.ofReal_im _) tendsto_const_nhds
  have hge : 0 ≤ (LFunction χ 1).re := ge_of_tendsto' hre fun Y =>
    Finset.prod_nonneg fun p hp =>
      inv_nonneg.mpr (one_sub_chiRe_div_pos χ (mem_Pz.mp hp).2).le
  have hpos : 0 < (LFunction χ 1).re := lt_of_le_of_ne hge fun h =>
    DirichletCharacter.LFunction_apply_one_ne_zero hχ (Complex.ext h.symm him)
  have hP := prod_one_sub_chiRe_div_Pz_pos χ z
  have hprod : Tendsto (fun Y : ℝ => hbEulerProd χ z Y) atTop
      (𝓝 ((∏ p ∈ Pz z, (1 - Salt.TwinBar.chiRe χ p / (p : ℝ))) * (LFunction χ 1).re)) := by
    refine (hre.const_mul _).congr' ?_
    filter_upwards [eventually_ge_atTop z] with Y hY
    rw [hbEulerProdBelow_split χ (Nat.floor_mono hY), mul_inv_cancel_left₀ hP.ne']
  have hlog := ((Real.continuousAt_log (mul_pos hP hpos).ne').tendsto.comp hprod).congr
    fun Y => log_hbEulerProd χ z Y
  exact hbL1_eq_of_tendsto χ hlog hre

end AtOne

end Salt.HB
