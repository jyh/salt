/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.ExpSum.Strip
import Salt.HB.CharTrio
import Salt.SW.StripConvergence

/-!
# The Euler product of `L(s, χ)` at `s = 1`

For a Dirichlet character `χ ≠ 1`, the finite products `∏_{p < N} (1 − χ(p)/p)⁻¹` tend to
`L(1, χ)` (`tendsto_prod_primesBelow_LFunction_one`). Mathlib has the Euler product for
`1 < Re s` only: its proof needs absolute convergence, which fails at `s = 1`.

For a real `χ ≠ 1` it follows that `hbL1 χ z` (`Salt/HB/CharTrio.lean`) is `L(1, χ)` for every real
`z` (`hbL1_eq_LFunction_one`). Here `hbL1 χ z` is the product of `(1 − χ(p)/p)⁻¹` over the primes
`p ≤ z`, times the limit of the same product over the primes `p > z`, taken in increasing order.
That equality is what the entry CHAR-TRIO of `docs/blueprints/flags.md` left open.

## The proof
1. The sums `∑_{n ≤ N} Λ(n) χ(n)/n` are bounded (`exists_norm_sum_vonMangoldt_char_div_le`): write
   `χ log` as the convolution of `χ Λ` and `χ`, and divide by `L(1, χ) ≠ 0`. By Dirichlet's test
   with the weights `1/log n`, `∑ Λ(n) χ(n)/(n log n)` converges. The powers `p^k` with
   `k ≥ 2` contribute an absolutely convergent sum to it, so `∑_p χ(p)/p` converges in the order
   of the primes (`exists_tendsto_primeSum`). About the primes only upper bounds of Chebyshev's
   kind are used: no zero-free region, and not Siegel's theorem.
2. For real `s > 1`, `L(s, χ)` is the exponential of a sum of two series: `∑_p χ(p) p^{−s}` and an
   absolutely convergent one. As `s → 1` the first tends to its value at `1` by Abel's limit
   theorem (`tendsto_tsum_weight_mul`), the second by dominated convergence.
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

/-- For `χ ≠ 1` modulo `q`, every partial sum of `χ(k)` has norm at most `q`: a full period sums
to `0`. -/
lemma norm_sum_range_char_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (u : ℕ) : ‖∑ k ∈ Finset.range u, χ (k : ZMod q)‖ ≤ q := by
  have hfull : ∑ k ∈ Finset.range q, χ (k : ZMod q) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hχ]
    refine Finset.sum_nbij (fun k : ℕ => (k : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro a ha b hb h
      have h' := (ZMod.natCast_eq_natCast_iff' a b q).mp h
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha), Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
        at h'
    · intro a _
      exact ⟨a.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt a)),
        ZMod.natCast_zmod_val a⟩
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases le_or_gt u q with h | h
    · calc ‖∑ k ∈ Finset.range u, χ (k : ZMod q)‖
          ≤ ∑ k ∈ Finset.range u, ‖χ (k : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range u, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
        _ = u := by simp
        _ ≤ q := by exact_mod_cast h
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h.le
      rw [Finset.sum_range_add, hfull, zero_add]
      have hper : ∀ i : ℕ, χ ((q + i : ℕ) : ZMod q) = χ (i : ZMod q) := fun i => by
        rw [Nat.cast_add, ZMod.natCast_self, zero_add]
      simp only [hper]
      exact ih v (by have := NeZero.pos q; omega)

/-- **Mertens' estimate for a character.**  For `χ ≠ 1`, the sums `∑_{n ≤ N} Λ(n) χ(n)/n` are
bounded.  It rests on `L(1, χ) ≠ 0` and on Chebyshev's bound for `ψ`; no zero-free region is
used. -/
theorem exists_norm_sum_vonMangoldt_char_div_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    ∃ B : ℝ, ∀ N : ℕ,
      ‖∑ n ∈ Finset.Ioc 0 N, (vonMangoldt n : ℂ) * χ (n : ZMod q) / (n : ℂ)‖ ≤ B := by
  classical
  have hq2 : 2 ≤ q := by
    by_contra h
    have h0 := NeZero.ne q
    exact hχ (DirichletCharacter.level_one' χ (by omega))
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hM := norm_sum_range_char_le hχ
  have hL0 : LFunction χ 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  set L : ℂ := LFunction χ 1 with hL
  set S : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ioc 0 m, χ (n : ZMod q) / (n : ℂ) with hSd
  -- the partial sums of `L(1, χ)`
  have hS : ∀ m : ℕ, 1 ≤ m → ‖L - S m‖ ≤ 3 * q / m := by
    intro m hm
    have h := norm_LFunction_sub_partial_le χ hχ hq2 hM (s := 1) (by simp) hm
    have hI : Finset.Icc 1 m = Finset.Ioc 0 m := by
      ext x; rw [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hsum : ∑ n ∈ Finset.Icc 1 m, χ (n : ZMod q) * (n : ℂ) ^ (-(1 : ℂ)) = S m := by
      rw [hI]
      exact Finset.sum_congr rfl fun n _ => by rw [Complex.cpow_neg_one, div_eq_mul_inv]
    rw [hsum] at h
    refine h.trans (le_of_eq ?_)
    rw [Complex.one_re, norm_one, Real.rpow_neg_one]
    ring
  -- `∑ χ(n) log n / n` is bounded
  set w : ℕ → ℝ := fun n => Real.log n / n with hw
  set H : ℕ → ℂ := fun N => ∑ n ∈ Finset.Ioc 0 N, ((w n : ℝ) : ℂ) * χ (n : ZMod q) with hHd
  have hw0 : ∀ n : ℕ, 0 ≤ w n := fun n =>
    div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
  set C : ℝ := ∑ n ∈ Finset.Ioc 0 3, ‖((w n : ℝ) : ℂ) * χ (n : ZMod q)‖ + w 4 * (2 * q) with hC
  have hH : ∀ N : ℕ, ‖H N‖ ≤ C := by
    intro N
    have hw4 : 0 ≤ w 4 * (2 * q) := mul_nonneg (hw0 4) (by positivity)
    rcases le_or_gt N 3 with h | h
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ioc_subset_Ioc_right h) fun _ _ _ => norm_nonneg _).trans ?_)
      rw [hC]; linarith
    · have hsp := Finset.sum_Ioc_consecutive
        (fun n : ℕ => ((w n : ℝ) : ℂ) * χ (n : ZMod q)) (Nat.zero_le 3) h.le
      simp only [hHd]
      rw [← hsp]
      refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
      refine Salt.ExpSum.abel_antitone_prefix 3 N h w (fun n => χ (n : ZMod q)) (2 * q)
        (fun n _ _ => hw0 n) (fun n hn _ => ?_) (fun k hk _ => ?_)
      · have he : Real.exp 1 ≤ (n : ℝ) :=
          (Real.exp_one_lt_d9.le.trans (by norm_num)).trans
            (by exact_mod_cast hn.le : (3 : ℝ) ≤ (n : ℝ))
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        exact Real.log_div_self_antitoneOn (Set.mem_Ici.mpr he)
          (Set.mem_Ici.mpr (he.trans hle)) hle
      · have hd : ∑ n ∈ Finset.Ioc 3 k, χ (n : ZMod q)
            = ∑ n ∈ Finset.range (k + 1), χ (n : ZMod q)
              - ∑ n ∈ Finset.range 4, χ (n : ZMod q) := by
          rw [eq_sub_iff_add_eq, add_comm]
          have hI : Finset.Ioc 3 k = Finset.Ico 4 (k + 1) := by
            ext x; rw [Finset.mem_Ioc, Finset.mem_Ico]; omega
          rw [hI, Finset.sum_range_add_sum_Ico _ (by omega : 4 ≤ k + 1)]
        rw [hd]
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ (q : ℝ) + q := add_le_add (hM _) (hM _)
          _ = 2 * q := by ring
  -- the convolution `χ log = χΛ ∗ χ`
  let F : ArithmeticFunction ℂ := ⟨fun n => (vonMangoldt n : ℂ) * χ (n : ZMod q) / (n : ℂ), by simp⟩
  let G : ArithmeticFunction ℂ := ⟨fun n => χ (n : ZMod q) / (n : ℂ), by simp⟩
  have hFG : ∀ n : ℕ, (F * G) n = ((w n : ℝ) : ℂ) * χ (n : ZMod q) := by
    intro n
    rw [ArithmeticFunction.mul_apply]
    have ht : ∀ x ∈ n.divisorsAntidiagonal,
        F x.1 * G x.2 = (vonMangoldt x.1 : ℂ) * (χ (n : ZMod q) / (n : ℂ)) := by
      intro x hx
      have hxn := (Nat.mem_divisorsAntidiagonal.mp hx).1
      change (vonMangoldt x.1 : ℂ) * χ (x.1 : ZMod q) / (x.1 : ℂ)
        * (χ (x.2 : ZMod q) / (x.2 : ℂ)) = _
      rw [← hxn, Nat.cast_mul, Nat.cast_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl ht, ← Finset.sum_mul,
      Nat.sum_divisorsAntidiagonal (fun i _ => (vonMangoldt i : ℂ)), ← Complex.ofReal_sum,
      vonMangoldt_sum]
    simp only [hw]
    push_cast
    ring
  refine ⟨(C + 6 * q * (Real.log 4 + 4)) / ‖L‖, fun N => ?_⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hL0)]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hH 0)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Finset.Ioc_self, Finset.sum_empty, norm_zero, zero_mul]
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hconv : ∑ n ∈ Finset.Ioc 0 N, F n * S (N / n) = H N := by
    have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum F G N
    rw [Finset.sum_congr rfl fun n _ => hFG n] at h
    exact h.symm
  have hid : (∑ n ∈ Finset.Ioc 0 N, (vonMangoldt n : ℂ) * χ (n : ZMod q) / (n : ℂ)) * L
      = H N + ∑ n ∈ Finset.Ioc 0 N, F n * (L - S (N / n)) := by
    rw [← hconv, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    change F n * L = _
    ring
  have hterm : ∀ n ∈ Finset.Ioc 0 N,
      ‖F n * (L - S (N / n))‖ ≤ 6 * q / N * vonMangoldt n := by
    intro n hn
    obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hm : 1 ≤ N / n := Nat.div_pos hnN hn0
    have hmR : (0 : ℝ) < ((N / n : ℕ) : ℝ) := by exact_mod_cast hm
    have hlt : (N : ℝ) ≤ 2 * n * ((N / n : ℕ) : ℝ) := by
      have h1 := (Nat.lt_mul_div_succ N hn0).le
      have h2 : n * (N / n + 1) ≤ 2 * n * (N / n) := by nlinarith
      exact_mod_cast h1.trans h2
    have hF : ‖F n‖ ≤ vonMangoldt n / n := by
      change ‖(vonMangoldt n : ℂ) * χ (n : ZMod q) / (n : ℂ)‖ ≤ _
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg, Complex.norm_natCast]
      gcongr
      exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _)
    rw [norm_mul]
    calc ‖F n‖ * ‖L - S (N / n)‖
        ≤ vonMangoldt n / n * (3 * q / ((N / n : ℕ) : ℝ)) :=
          mul_le_mul hF (hS _ hm) (norm_nonneg _) (div_nonneg vonMangoldt_nonneg hnR.le)
      _ = vonMangoldt n * (3 * q) * (1 / (n * ((N / n : ℕ) : ℝ))) := by field_simp
      _ ≤ vonMangoldt n * (3 * q) * (2 / N) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg vonMangoldt_nonneg (by positivity))
          rw [div_le_div_iff₀ (by positivity) hN0]
          linarith
      _ = 6 * q / N * vonMangoldt n := by ring
  have hpsi : ∑ n ∈ Finset.Ioc 0 N, vonMangoldt n ≤ (Real.log 4 + 4) * N := by
    have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) hN0.le
    rwa [Chebyshev.psi, Nat.floor_natCast] at h
  rw [← norm_mul, hid]
  refine (norm_add_le _ _).trans (add_le_add (hH N) ?_)
  calc ‖∑ n ∈ Finset.Ioc 0 N, F n * (L - S (N / n))‖
      ≤ ∑ n ∈ Finset.Ioc 0 N, 6 * q / N * vonMangoldt n :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = 6 * q / N * ∑ n ∈ Finset.Ioc 0 N, vonMangoldt n := by rw [Finset.mul_sum]
    _ ≤ 6 * q / N * ((Real.log 4 + 4) * N) :=
        mul_le_mul_of_nonneg_left hpsi (by positivity)
    _ = 6 * q * (Real.log 4 + 4) := by field_simp

/-- **`∑_p χ(p)/p` converges for `χ ≠ 1`**, in the order of the primes.  By Dirichlet's test with
the weights `1/log n` from the bound above; the prime powers are summable.  No size is claimed for
the limit. -/
theorem exists_tendsto_primeSum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ A : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      if n.Prime then χ (n : ZMod q) / (n : ℂ) else 0) atTop (𝓝 A) := by
  classical
  obtain ⟨B, hB⟩ := exists_norm_sum_vonMangoldt_char_div_le hχ
  set t : ℕ → ℂ := fun n => (vonMangoldt n : ℂ) * χ (n : ZMod q) / (n : ℂ) with ht
  set v : ℕ → ℝ := fun n => (Real.log (max 3 (n : ℝ)))⁻¹ with hv
  set b : ℕ → ℂ := fun n => if n.Prime then χ (n : ZMod q) / (n : ℂ) else 0 with hb
  have hlog3 : ∀ n : ℕ, 0 < Real.log (max 3 (n : ℝ)) := fun n =>
    Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hvanti : Antitone v := fun m n hmn =>
    inv_anti₀ (hlog3 m) (Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      (max_le_max le_rfl (by exact_mod_cast hmn)))
  have hmaxT : Tendsto (fun n : ℕ => max 3 (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) tendsto_natCast_atTop_atTop
  have hv0 : Tendsto v atTop (𝓝 0) := (Real.tendsto_log_atTop.comp hmaxT).inv_tendsto_atTop
  have hbd : ∀ n, ‖∑ i ∈ Finset.range n, t i‖ ≤ B := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.sum_range_zero, norm_zero]
      exact (norm_nonneg _).trans (hB 0)
    · have ht0 : t 0 = 0 := by simp [ht]
      have hs : ∑ i ∈ Finset.range n, t i = ∑ i ∈ Finset.Ioc 0 (n - 1), t i := by
        have hI : Finset.Ioc 0 (n - 1) = Finset.Ico 1 n := by
          ext x; rw [Finset.mem_Ioc, Finset.mem_Ico]; omega
        rw [hI, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, ht0, zero_add]
      rw [hs]; exact hB _
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete
    (hvanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hv0 hbd)
  -- from `Λ` to the primes
  have h3 : (3 : ℝ) ≤ ((3 : ℕ) : ℝ) := by norm_num
  set e : ℕ → ℝ := fun n => if 3 < n ∧ ¬ n.Prime then wLog n * vonMangoldt n else 0 with he
  have hwn : ∀ n : ℕ, 3 < n → 0 ≤ wLog n * vonMangoldt n := fun n hn =>
    mul_nonneg (wLog_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) vonMangoldt_nonneg
  have he0 : ∀ n, 0 ≤ e n := by
    intro n
    by_cases h : 3 < n ∧ ¬ n.Prime
    · simp only [he, if_pos h]; exact hwn n h.1
    · simp only [he, if_neg h]; exact le_rfl
  have hes : Summable e := by
    refine summable_of_sum_range_le (c := 10 / Real.sqrt ((3 : ℕ) : ℝ)) he0 fun N => ?_
    have hpp := ppDefect_le' h3 (N : ℝ)
    rw [ppDefect, Nat.floor_natCast, Nat.floor_natCast] at hpp
    refine le_trans ?_ hpp
    simp only [he]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n hn _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
      exact ⟨⟨hn.2.1, by omega⟩, hn.2.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
      exact hwn n hn.1.1
  have hds : Summable fun n => v n • t n - b n := by
    refine Summable.of_norm_bounded_eventually_nat hes ?_
    filter_upwards [eventually_gt_atTop 3] with n hn3
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hmax : max 3 (n : ℝ) = n := max_eq_right (by exact_mod_cast hn3.le)
    have hln : 0 < Real.log (n : ℝ) := by have h := hlog3 n; rwa [hmax] at h
    by_cases hn : n.Prime
    · have hz : v n • t n - b n = 0 := by
        simp only [hv, ht, hb, if_pos hn, hmax]
        rw [vonMangoldt_apply_prime hn, Complex.real_smul, sub_eq_zero]
        have hlC : ((Real.log (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hln.ne'
        rw [Complex.ofReal_inv, mul_div_assoc, inv_mul_cancel_left₀ hlC]
      rw [hz, norm_zero]; exact he0 n
    · have hbn : b n = 0 := by simp only [hb, if_neg hn]
      have hen : e n = wLog n * vonMangoldt n := by simp only [he, if_pos (And.intro hn3 hn)]
      rw [hbn, sub_zero, hen, norm_smul, Real.norm_eq_abs]
      simp only [hv, ht, hmax]
      rw [abs_of_pos (inv_pos.mpr hln), norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg, Complex.norm_natCast, wLog, mul_inv]
      calc (Real.log (n : ℝ))⁻¹ * (vonMangoldt n * ‖χ (n : ZMod q)‖ / n)
          ≤ (Real.log (n : ℝ))⁻¹ * (vonMangoldt n * 1 / n) := by
            have := χ.norm_le_one (n : ZMod q)
            have := vonMangoldt_nonneg (n := n)
            gcongr
        _ = (n : ℝ)⁻¹ * (Real.log (n : ℝ))⁻¹ * vonMangoldt n := by ring
  refine ⟨S - ∑' n, (v n • t n - b n), ?_⟩
  refine (hS.sub hds.hasSum.tendsto_sum_nat).congr fun N => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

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
