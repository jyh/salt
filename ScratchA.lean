import Salt.ExpSum.Strip

open Filter Complex DirichletCharacter
open scoped Topology

namespace Salt.HB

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
      exact Real.rpow_le_rpow_of_exponent_nonpos (zero_lt_one.trans_le (hone m))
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

end Salt.HB

#print axioms Salt.HB.tendsto_prod_primesBelow_of_primeSum
#print axioms Lean.reduceBool
