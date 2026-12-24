import Salt.HB.Lemma7Prod
import Salt.SW.Gate
import Salt.BV.SWChar

open Filter Complex DirichletCharacter ArithmeticFunction MeasureTheory
open Salt.SW
open scoped Topology

namespace Salt.HB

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
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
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

end Salt.HB

#print axioms Salt.HB.exists_tendsto_primeSum
#print axioms Lean.reduceBool
