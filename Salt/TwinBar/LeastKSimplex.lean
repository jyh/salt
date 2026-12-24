/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.TwinBar.LeastK
import Salt.TwinBar.SimplexIntegral

/-!
# The least-k theorem as one statement about integrals

`Salt.TwinBar.least_k_theorem` has two halves in two carriers: for `k = 2, 3, 4` it speaks of
continuous weights and real integrals, for `k = 5` of a rational number computed from a list of
monomials. Here both halves stand in one carrier. For a weight `F` on the simplex
`Δ k = {t : Fin k → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}` write

* the mass: `∫ t in Δ k, F t ^ 2`;
* the `m`-th marginal square:
  `∫ s in Δ (k - 1), (∫ u in 0..(1 - ∑ i, s i), F (m.insertNth u s)) ^ 2`.

`least_k_simplex`: for `2 ≤ k ≤ 5` there is a continuous weight with a positive mass, twice the mass
below the sum of the `k` marginal squares, exactly when `k = 5`. Nothing is said for `k ≥ 6`.

* **`k = 5`.** The rational forms `Ical` and `Jcal` of `Salt/Twelve/Certificate.lean` are the
  mass and the marginal squares, for every polynomial (`integral_polyFn_sq`,
  `integral_polyFn_marginal_sq`).
  Then `M5_cert` is the inequality.
* **`k = 2, 3, 4`.** A weight that is continuous on the simplex has a continuous extension (Tietze);
  the integral over the simplex is the nested integral of `Salt/TwinBar/LeastK.lean`.
-/

open MeasureTheory Set Salt.Twelve
open scoped Nat

namespace Salt.TwinBar

/-! ## Sums over a list -/

/-- The cast of a sum of rational numbers over a list. -/
lemma cast_list_sum_map {ι : Type*} (L : List ι) (f : ι → ℚ) :
    (((L.map f).sum : ℚ) : ℝ) = (L.map fun p => (f p : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]

/-- A sum of continuous functions over a list is continuous. -/
lemma continuous_list_sum_map {ι X : Type*} [TopologicalSpace X] (L : List ι) (f : ι → X → ℝ)
    (hf : ∀ p, Continuous (f p)) : Continuous fun x => (L.map fun p => f p x).sum := by
  induction L with
  | nil => simpa using continuous_const
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf p).add ih

/-- The integral over a compact set goes through a sum over a list. -/
lemma integral_list_sum_map {ι : Type*} {k : ℕ} {K : Set (Fin k → ℝ)} (hK : IsCompact K)
    (L : List ι) (f : ι → (Fin k → ℝ) → ℝ) (hf : ∀ p, Continuous (f p)) :
    ∫ t in K, (L.map fun p => f p t).sum = (L.map fun p => ∫ t in K, f p t).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add ((hf p).continuousOn.integrableOn_compact hK)
      ((continuous_list_sum_map L f hf).continuousOn.integrableOn_compact hK), ih]

/-- The integral over an interval goes through a sum over a list. -/
lemma intervalIntegral_list_sum_map {ι : Type*} (L : List ι) (f : ι → ℝ → ℝ)
    (hf : ∀ p, Continuous (f p)) (a b : ℝ) :
    ∫ u in a..b, (L.map fun p => f p u).sum = (L.map fun p => ∫ u in a..b, f p u).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add ((hf p).intervalIntegrable _ _)
      ((continuous_list_sum_map L f hf).intervalIntegrable _ _), ih]

/-- The square of a sum over a list is the double sum. -/
lemma list_sum_map_sq {ι : Type*} (L : List ι) (f : ι → ℝ) :
    (L.map f).sum ^ 2 = (L.map fun p => (L.map fun q => f p * f q).sum).sum := by
  simp only [sq, List.sum_map_mul_left, List.sum_map_mul_right]

/-- The integral of the square of a sum over a list, from the integrals of the products of two
terms. -/
lemma integral_list_sum_sq {ι : Type*} {k : ℕ} {K : Set (Fin k → ℝ)} (hK : IsCompact K)
    (L : List ι) (f : ι → (Fin k → ℝ) → ℝ) (hf : ∀ p, Continuous (f p)) (c : ι → ι → ℚ)
    (h : ∀ p q, ∫ t in K, f p t * f q t = (c p q : ℝ)) :
    ∫ t in K, (L.map fun p => f p t).sum ^ 2
      = (((L.map fun p => (L.map fun q => c p q).sum).sum : ℚ) : ℝ) := by
  simp only [list_sum_map_sq, cast_list_sum_map]
  refine (integral_list_sum_map hK L (fun p t => (L.map fun q => f p t * f q t).sum) fun p =>
    continuous_list_sum_map L (fun q t => f p t * f q t) fun q => (hf p).mul (hf q)).trans ?_
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  exact (integral_list_sum_map hK L (fun q t => f p t * f q t) fun q => (hf p).mul (hf q)).trans
    (congrArg List.sum (List.map_congr_left fun q _ => h p q))

/-! ## `k = 5`: the rational forms are integrals -/

/-- The polynomial function on `ℝ⁵` that a list of monomials stands for. -/
noncomputable def polyFn (P : Poly) (t : Fin 5 → ℝ) : ℝ :=
  (P.map fun p => (p.2 : ℝ) * ∏ i, t i ^ p.1 i).sum

/-- A polynomial function is continuous. -/
lemma continuous_polyFn (P : Poly) : Continuous (polyFn P) :=
  continuous_list_sum_map P (fun (p : Mono) (t : Fin 5 → ℝ) => (p.2 : ℝ) * ∏ i, t i ^ p.1 i)
    fun p => by fun_prop

/-- **The mass is the rational form `Ical`**, for every polynomial. -/
theorem integral_polyFn_sq (P : Poly) :
    ∫ t in simplexR 5 1, polyFn P t ^ 2 = (Ical P : ℝ) := by
  refine integral_list_sum_sq (isCompact_simplexR 5 1) P
    (fun (p : Mono) (t : Fin 5 → ℝ) => (p.2 : ℝ) * ∏ i, t i ^ p.1 i) (fun p => by fun_prop)
    (fun p q => p.2 * q.2 * DInt (p.1 + q.1)) fun p q => ?_
  have h := integral_simplexR_monomial 0 5 (p.1 + q.1) (r := 1) zero_le_one
  have hD : (∏ i, (((p.1 + q.1) i)! : ℝ)) * (0 ! : ℝ) / ((5 + ∑ i, (p.1 + q.1) i + 0)! : ℝ)
      * 1 ^ (5 + ∑ i, (p.1 + q.1) i + 0) = (DInt (p.1 + q.1) : ℝ) := by
    simp [DInt]
  rw [hD] at h
  calc ∫ t in simplexR 5 1, (p.2 : ℝ) * (∏ i, t i ^ p.1 i) * ((q.2 : ℝ) * ∏ i, t i ^ q.1 i)
      = ∫ t in simplexR 5 1, (p.2 : ℝ) * q.2
          * ((∏ i, t i ^ (p.1 + q.1) i) * (1 - ∑ i, t i) ^ 0) := by
        congr 1; funext t
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, pow_zero]; ring
    _ = _ := by rw [integral_const_mul, h]; push_cast; ring

/-- `JD` over the reals, with the four other coordinates listed by `m.succAbove`. -/
lemma JD_cast (α β : Fin 5 → ℕ) (m : Fin 5) :
    (JD α β m : ℝ) = (∏ i : Fin 4, ((α (m.succAbove i) + β (m.succAbove i))! : ℝ))
      * ((α m + β m + 2)! : ℝ) / (((α m : ℝ) + 1) * ((β m : ℝ) + 1)
        * ((4 + ∑ i : Fin 4, (α (m.succAbove i) + β (m.succAbove i)) + (α m + β m + 2))! : ℝ)) := by
  have hs : 6 + ∑ i, (α i + β i)
      = 4 + ∑ i : Fin 4, (α (m.succAbove i) + β (m.succAbove i)) + (α m + β m + 2) := by
    have h : ∑ i, (α i + β i)
        = (α m + β m) + ∑ i : Fin 4, (α (m.succAbove i) + β (m.succAbove i)) :=
      Fin.sum_univ_succAbove (fun i => α i + β i) m
    rw [h]; ring
  have hp : ∏ i ∈ Finset.univ.erase m, ((α i + β i)! : ℚ)
      = ∏ i : Fin 4, ((α (m.succAbove i) + β (m.succAbove i))! : ℚ) := by
    have h0 : ((α m + β m)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    exact mul_left_cancel₀ h0
      ((Finset.mul_prod_erase Finset.univ (fun i => ((α i + β i)! : ℚ)) (Finset.mem_univ m)).trans
        (Fin.prod_univ_succAbove (fun i => ((α i + β i)! : ℚ)) m))
  rw [JD, hp, hs]
  push_cast
  ring

/-- The marginal of a polynomial in the coordinate `m`, over an interval that begins at `0`. -/
lemma integral_polyFn_insertNth (P : Poly) (m : Fin 5) (w : ℝ) (s : Fin 4 → ℝ) :
    ∫ u in (0 : ℝ)..w, polyFn P (m.insertNth (α := fun _ => ℝ) u s)
      = (P.map fun p => (p.2 : ℝ) / ((p.1 m : ℝ) + 1)
          * ((∏ i, s i ^ p.1 (m.succAbove i)) * w ^ (p.1 m + 1))).sum := by
  have key : ∀ (a : Fin 5 → ℕ) (u : ℝ),
      ∏ i, (m.insertNth (α := fun _ => ℝ) u s : Fin 5 → ℝ) i ^ a i
      = u ^ a m * ∏ i, s i ^ a (m.succAbove i) := by
    intro a u
    refine (Fin.prod_univ_succAbove
      (fun i => (m.insertNth (α := fun _ => ℝ) u s : Fin 5 → ℝ) i ^ a i) m).trans ?_
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have h1 : ∀ u, polyFn P (m.insertNth (α := fun _ => ℝ) u s)
      = (P.map fun p => (p.2 : ℝ) * (u ^ p.1 m * ∏ i, s i ^ p.1 (m.succAbove i))).sum := by
    intro u
    exact congrArg List.sum (List.map_congr_left fun p _ => congrArg ((p.2 : ℝ) * ·) (key p.1 u))
  simp only [h1]
  refine (intervalIntegral_list_sum_map P
    (fun (p : Mono) (u : ℝ) => (p.2 : ℝ) * (u ^ p.1 m * ∏ i, s i ^ p.1 (m.succAbove i)))
    (fun p => by fun_prop) 0 w).trans ?_
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  ring

/-- **The `m`-th marginal square is the rational form `Jcal m`**, for every polynomial. -/
theorem integral_polyFn_marginal_sq (P : Poly) (m : Fin 5) :
    ∫ s in simplexR 4 1,
        (∫ u in (0 : ℝ)..(1 - ∑ i, s i), polyFn P (m.insertNth (α := fun _ => ℝ) u s)) ^ 2
      = (Jcal m P : ℝ) := by
  simp only [integral_polyFn_insertNth]
  refine integral_list_sum_sq (isCompact_simplexR 4 1) P
    (fun (p : Mono) (s : Fin 4 → ℝ) => (p.2 : ℝ) / ((p.1 m : ℝ) + 1)
      * ((∏ i, s i ^ p.1 (m.succAbove i)) * (1 - ∑ i, s i) ^ (p.1 m + 1))) (fun p => by fun_prop)
    (fun p q => p.2 * q.2 * JD p.1 q.1 m) fun p q => ?_
  have h := integral_simplexR_monomial (p.1 m + q.1 m + 2) 4
    (fun i => p.1 (m.succAbove i) + q.1 (m.succAbove i)) (r := 1) zero_le_one
  have alg : ∀ a b x y X D : ℝ, x / a * (y / b) * (X / D) = x * y * (X / (a * b * D)) := by
    intro a b x y X D
    rw [div_mul_div_comm, div_mul_div_comm, mul_div_assoc]
  calc ∫ s in simplexR 4 1, (p.2 : ℝ) / ((p.1 m : ℝ) + 1)
          * ((∏ i, s i ^ p.1 (m.succAbove i)) * (1 - ∑ i, s i) ^ (p.1 m + 1))
        * ((q.2 : ℝ) / ((q.1 m : ℝ) + 1)
          * ((∏ i, s i ^ q.1 (m.succAbove i)) * (1 - ∑ i, s i) ^ (q.1 m + 1)))
      = ∫ s in simplexR 4 1, (p.2 : ℝ) / ((p.1 m : ℝ) + 1) * ((q.2 : ℝ) / ((q.1 m : ℝ) + 1))
          * ((∏ i, s i ^ (p.1 (m.succAbove i) + q.1 (m.succAbove i)))
            * (1 - ∑ i, s i) ^ (p.1 m + q.1 m + 2)) := by
        congr 1; funext s
        simp only [pow_add, Finset.prod_mul_distrib]; ring
    _ = _ := by
        rw [integral_const_mul, h, one_pow, mul_one, alg, Rat.cast_mul, Rat.cast_mul, JD_cast]

/-- **At `k = 5` a weight passes the gate**: the polynomial of `Fstar`. -/
theorem exists_weight_at_five :
    ∃ F : (Fin 5 → ℝ) → ℝ, ContinuousOn F (simplexR 5 1) ∧
      0 < ∫ t in simplexR 5 1, F t ^ 2 ∧
      2 * ∫ t in simplexR 5 1, F t ^ 2 < ∑ m : Fin 5, ∫ s in simplexR 4 1,
        (∫ u in (0 : ℝ)..(1 - ∑ i, s i), F (m.insertNth (α := fun _ => ℝ) u s)) ^ 2 := by
  refine ⟨polyFn Fstar, (continuous_polyFn _).continuousOn, ?_, ?_⟩
  · rw [integral_polyFn_sq, I_Fstar]; norm_num
  · rw [integral_polyFn_sq, Finset.sum_congr rfl fun m _ => integral_polyFn_marginal_sq Fstar m]
    exact_mod_cast M5_cert

/-! ## From the simplex to nested integrals -/

/-- A function that is continuous on a compact set agrees there with a continuous function. -/
lemma exists_continuous_eqOn {k : ℕ} {K : Set (Fin k → ℝ)} (hK : IsCompact K)
    {F : (Fin k → ℝ) → ℝ} (hF : ContinuousOn F K) :
    ∃ G : (Fin k → ℝ) → ℝ, Continuous G ∧ EqOn G F K := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    ⟨K.restrict F, continuousOn_iff_continuous_restrict.mp hF⟩
  exact ⟨g, g.continuous, fun t ht => DFunLike.congr_fun hg ⟨t, ht⟩⟩

/-- `insertNth` is continuous in the value and the rest together. -/
lemma continuous_insertNth {j : ℕ} (m : Fin (j + 1)) :
    Continuous fun x : (Fin j → ℝ) × ℝ => m.insertNth (α := fun _ => ℝ) x.2 x.1 := by
  refine continuous_pi ((Fin.forall_iff_succAbove m).mpr ⟨?_, fun i => ?_⟩)
  · simpa only [Fin.insertNth_apply_same] using continuous_snd
  · simp only [Fin.insertNth_apply_succAbove]
    exact (continuous_apply i).comp continuous_fst

/-- `insertNth` is continuous in the rest, at a fixed value. -/
lemma continuous_insertNth_left {j : ℕ} (m : Fin (j + 1)) (u : ℝ) :
    Continuous fun s : Fin j → ℝ => m.insertNth (α := fun _ => ℝ) u s :=
  (continuous_insertNth m).comp (continuous_id.prodMk continuous_const)

/-- The square of a marginal of a continuous function is continuous. -/
lemma continuous_marginal_sq {j : ℕ} (m : Fin (j + 1)) {G : (Fin (j + 1) → ℝ) → ℝ}
    (hG : Continuous G) : Continuous fun s : Fin j → ℝ =>
      (∫ u in (0 : ℝ)..(1 - ∑ i, s i), G (m.insertNth (α := fun _ => ℝ) u s)) ^ 2 := by
  have h1 : Continuous (Function.uncurry fun (s : Fin j → ℝ) (u : ℝ) =>
      G (m.insertNth (α := fun _ => ℝ) u s)) := hG.comp (continuous_insertNth m)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h1
    (by fun_prop : Continuous fun s : Fin j → ℝ => 1 - ∑ i, s i)).pow 2

/-- A marginal square sees only the values on the simplex. -/
lemma integral_marginal_sq_congr {j : ℕ} (m : Fin (j + 1)) {G F : (Fin (j + 1) → ℝ) → ℝ}
    (h : EqOn G F (simplexR (j + 1) 1)) :
    ∫ s in simplexR j 1,
        (∫ u in (0 : ℝ)..(1 - ∑ i, s i), G (m.insertNth (α := fun _ => ℝ) u s)) ^ 2
      = ∫ s in simplexR j 1,
          (∫ u in (0 : ℝ)..(1 - ∑ i, s i), F (m.insertNth (α := fun _ => ℝ) u s)) ^ 2 := by
  refine setIntegral_congr_fun (isCompact_simplexR j 1).measurableSet fun s hs => ?_
  refine congrArg (· ^ 2) (intervalIntegral.integral_congr fun u hu => ?_)
  rw [uIcc_of_le (sub_nonneg.mpr hs.2)] at hu
  exact h ((insertNth_mem_simplexR m 1 u s).mpr ⟨hu.1, hs.1, by linarith [hu.2]⟩)

/-- `insertNth` on a pair. -/
lemma insertNth_two (u a : ℝ) :
    (0 : Fin 2).insertNth (α := fun _ => ℝ) u ![a] = ![u, a] ∧
    (1 : Fin 2).insertNth (α := fun _ => ℝ) u ![a] = ![a, u] := by
  refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i <;> rfl)

/-- `insertNth` on a triple. -/
lemma insertNth_three (u a b : ℝ) :
    (0 : Fin 3).insertNth (α := fun _ => ℝ) u ![a, b] = ![u, a, b] ∧
    (1 : Fin 3).insertNth (α := fun _ => ℝ) u ![a, b] = ![a, u, b] ∧
    (2 : Fin 3).insertNth (α := fun _ => ℝ) u ![a, b] = ![a, b, u] := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> rfl)

/-- `insertNth` on a quadruple. -/
lemma insertNth_four (u a b c : ℝ) :
    (0 : Fin 4).insertNth (α := fun _ => ℝ) u ![a, b, c] = ![u, a, b, c] ∧
    (1 : Fin 4).insertNth (α := fun _ => ℝ) u ![a, b, c] = ![a, u, b, c] ∧
    (2 : Fin 4).insertNth (α := fun _ => ℝ) u ![a, b, c] = ![a, b, u, c] ∧
    (3 : Fin 4).insertNth (α := fun _ => ℝ) u ![a, b, c] = ![a, b, c, u] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> rfl)

variable {r : ℝ}

/-- The simplex in dimension one is an interval. -/
lemma integral_simplexR_one (hr : 0 ≤ r) {H : (Fin 1 → ℝ) → ℝ} (hH : Continuous H) :
    ∫ s in simplexR 1 r, H s = ∫ u in (0 : ℝ)..r, H ![u] := by
  refine (integral_simplexR_succ (k := 0) 0 hr hH.continuousOn).trans ?_
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hr] at hu
  have h0 : simplexR 0 (r - u) = univ := by
    ext t; simp [simplexR, hu.2]
  have hv : (volume (univ : Set (Fin 0 → ℝ))).toReal = 1 := by
    rw [volume_pi, Measure.pi_univ]; simp
  have hpt : ∀ s : Fin 0 → ℝ, (0 : Fin 1).insertNth (α := fun _ => ℝ) u s = ![u] := by
    intro s; funext i; rw [Subsingleton.elim (α := Fin 1) i 0]
    exact Fin.insertNth_apply_same (α := fun _ => ℝ) 0 u s
  simp only [hpt, h0, Measure.restrict_univ, integral_const, Measure.real, hv, one_smul]

/-- Dimension two, the last coordinate outermost. -/
lemma integral_simplexR_two_last (hr : 0 ≤ r) {H : (Fin 2 → ℝ) → ℝ} (hH : Continuous H) :
    ∫ s in simplexR 2 r, H s = ∫ b in (0 : ℝ)..r, ∫ a in (0 : ℝ)..(r - b), H ![a, b] := by
  refine (integral_simplexR_succ (k := 1) 1 hr hH.continuousOn).trans ?_
  refine intervalIntegral.integral_congr fun b hb => ?_
  rw [uIcc_of_le hr] at hb
  refine (integral_simplexR_one (sub_nonneg.mpr hb.2)
    (hH.comp (continuous_insertNth_left 1 b))).trans ?_
  simp only [Function.comp_apply, insertNth_two]

/-- Dimension two, the first coordinate outermost. -/
lemma integral_simplexR_two_first (hr : 0 ≤ r) {H : (Fin 2 → ℝ) → ℝ} (hH : Continuous H) :
    ∫ s in simplexR 2 r, H s = ∫ a in (0 : ℝ)..r, ∫ b in (0 : ℝ)..(r - a), H ![a, b] := by
  refine (integral_simplexR_succ (k := 1) 0 hr hH.continuousOn).trans ?_
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [uIcc_of_le hr] at ha
  refine (integral_simplexR_one (sub_nonneg.mpr ha.2)
    (hH.comp (continuous_insertNth_left 0 a))).trans ?_
  simp only [Function.comp_apply, insertNth_two]

/-- Dimension three, the last coordinate outermost, then the second. -/
lemma integral_simplexR_three_last (hr : 0 ≤ r) {H : (Fin 3 → ℝ) → ℝ} (hH : Continuous H) :
    ∫ s in simplexR 3 r, H s
      = ∫ c in (0 : ℝ)..r, ∫ b in (0 : ℝ)..(r - c), ∫ a in (0 : ℝ)..(r - c - b), H ![a, b, c] := by
  refine (integral_simplexR_succ (k := 2) 2 hr hH.continuousOn).trans ?_
  refine intervalIntegral.integral_congr fun c hc => ?_
  rw [uIcc_of_le hr] at hc
  refine (integral_simplexR_two_last (sub_nonneg.mpr hc.2)
    (hH.comp (continuous_insertNth_left 2 c))).trans ?_
  simp only [Function.comp_apply, insertNth_three]

/-- Dimension three, the first coordinate outermost, then the second. -/
lemma integral_simplexR_three_first (hr : 0 ≤ r) {H : (Fin 3 → ℝ) → ℝ} (hH : Continuous H) :
    ∫ s in simplexR 3 r, H s
      = ∫ a in (0 : ℝ)..r, ∫ b in (0 : ℝ)..(r - a), ∫ c in (0 : ℝ)..(r - a - b), H ![a, b, c] := by
  refine (integral_simplexR_succ (k := 2) 0 hr hH.continuousOn).trans ?_
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [uIcc_of_le hr] at ha
  refine (integral_simplexR_two_first (sub_nonneg.mpr ha.2)
    (hH.comp (continuous_insertNth_left 0 a))).trans ?_
  simp only [Function.comp_apply, insertNth_three]

/-- Dimension four, the last coordinate outermost, then the third, then the second. -/
lemma integral_simplexR_four_last (hr : 0 ≤ r) {H : (Fin 4 → ℝ) → ℝ} (hH : Continuous H) :
    ∫ s in simplexR 4 r, H s
      = ∫ d in (0 : ℝ)..r, ∫ c in (0 : ℝ)..(r - d), ∫ b in (0 : ℝ)..(r - d - c),
          ∫ a in (0 : ℝ)..(r - d - c - b), H ![a, b, c, d] := by
  refine (integral_simplexR_succ (k := 3) 3 hr hH.continuousOn).trans ?_
  refine intervalIntegral.integral_congr fun d hd => ?_
  rw [uIcc_of_le hr] at hd
  refine (integral_simplexR_three_last (sub_nonneg.mpr hd.2)
    (hH.comp (continuous_insertNth_left 3 d))).trans ?_
  simp only [Function.comp_apply, insertNth_four]

/-! ## `k = 2, 3, 4`: no weight -/

/-- The upper limit of the marginal at `k = 2`. -/
lemma one_sub_sum_one (a : ℝ) : 1 - ∑ i, (![a] : Fin 1 → ℝ) i = 1 - a := by simp

/-- No continuous weight passes the gate at `k = 2`. -/
theorem no_weight_simplex_two {F : (Fin 2 → ℝ) → ℝ} (hF : Continuous F)
    (h0 : 0 < ∫ t in simplexR 2 1, F t ^ 2) :
    ¬ 2 * ∫ t in simplexR 2 1, F t ^ 2 < ∑ m : Fin 2, ∫ s in simplexR 1 1,
        (∫ u in (0 : ℝ)..(1 - ∑ i, s i), F (m.insertNth (α := fun _ => ℝ) u s)) ^ 2 := by
  intro h
  have hI : ∫ t in simplexR 2 1, F t ^ 2 = I₂ fun a b => F ![a, b] :=
    integral_simplexR_two_last zero_le_one (hF.pow 2)
  have h1 := integral_simplexR_one zero_le_one (continuous_marginal_sq (j := 1) 0 hF)
  have h2 := integral_simplexR_one zero_le_one (continuous_marginal_sq (j := 1) 1 hF)
  simp only [one_sub_sum_one, insertNth_two] at h1 h2
  rw [Fin.sum_univ_two] at h
  refine maynard_closed_at_two ⟨fun a b => F ![a, b], ?_, hI ▸ h0, ?_⟩
  · exact (hF.comp (continuous_pi fun i => by
      fin_cases i; exacts [continuous_fst, continuous_snd])).continuousOn
  · rw [← hI]
    exact h.trans_eq (congrArg₂ (· + ·) h1 h2)

/-- No continuous weight passes the gate at `k = 3`. -/
theorem no_weight_simplex_three {F : (Fin 3 → ℝ) → ℝ} (hF : Continuous F)
    (h0 : 0 < ∫ t in simplexR 3 1, F t ^ 2) :
    ¬ 2 * ∫ t in simplexR 3 1, F t ^ 2 < ∑ m : Fin 3, ∫ s in simplexR 2 1,
        (∫ u in (0 : ℝ)..(1 - ∑ i, s i), F (m.insertNth (α := fun _ => ℝ) u s)) ^ 2 := by
  intro h
  have hI : ∫ t in simplexR 3 1, F t ^ 2 = I₃ fun a b c => F ![a, b, c] :=
    integral_simplexR_three_last zero_le_one (hF.pow 2)
  have e1 : ∀ a b : ℝ, 1 - ∑ i, (![a, b] : Fin 2 → ℝ) i = 1 - b - a := by
    intro a b; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have e2 : ∀ a b : ℝ, 1 - ∑ i, (![a, b] : Fin 2 → ℝ) i = 1 - a - b := by
    intro a b; rw [e1]; ring
  have h1 := integral_simplexR_two_last zero_le_one (continuous_marginal_sq (j := 2) 0 hF)
  have h2 := integral_simplexR_two_last zero_le_one (continuous_marginal_sq (j := 2) 1 hF)
  have h3 := integral_simplexR_two_first zero_le_one (continuous_marginal_sq (j := 2) 2 hF)
  simp only [e1, insertNth_three] at h1 h2
  simp only [e2, insertNth_three] at h3
  rw [Fin.sum_univ_three] at h
  refine maynard_closed_at_three ⟨fun a b c => F ![a, b, c], ?_, hI ▸ h0, ?_⟩
  · exact (hF.comp (continuous_pi fun i => by
      fin_cases i
      exacts [continuous_fst, continuous_fst.comp continuous_snd,
        continuous_snd.comp continuous_snd])).continuousOn
  · rw [← hI]
    exact h.trans_eq (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3)

/-- No continuous weight passes the gate at `k = 4`. -/
theorem no_weight_simplex_four {F : (Fin 4 → ℝ) → ℝ} (hF : Continuous F)
    (h0 : 0 < ∫ t in simplexR 4 1, F t ^ 2) :
    ¬ 2 * ∫ t in simplexR 4 1, F t ^ 2 < ∑ m : Fin 4, ∫ s in simplexR 3 1,
        (∫ u in (0 : ℝ)..(1 - ∑ i, s i), F (m.insertNth (α := fun _ => ℝ) u s)) ^ 2 := by
  intro h
  have hI : ∫ t in simplexR 4 1, F t ^ 2 = I₄ fun a b c d => F ![a, b, c, d] :=
    integral_simplexR_four_last zero_le_one (hF.pow 2)
  have e1 : ∀ a b c : ℝ, 1 - ∑ i, (![a, b, c] : Fin 3 → ℝ) i = 1 - c - b - a := by
    intro a b c; rw [Fin.sum_univ_three]; change 1 - (a + b + c) = _; ring
  have e2 : ∀ a b c : ℝ, 1 - ∑ i, (![a, b, c] : Fin 3 → ℝ) i = 1 - a - b - c := by
    intro a b c; rw [e1]; ring
  have h1 := integral_simplexR_three_last zero_le_one (continuous_marginal_sq (j := 3) 0 hF)
  have h2 := integral_simplexR_three_last zero_le_one (continuous_marginal_sq (j := 3) 1 hF)
  have h3 := integral_simplexR_three_first zero_le_one (continuous_marginal_sq (j := 3) 2 hF)
  have h4 := integral_simplexR_three_first zero_le_one (continuous_marginal_sq (j := 3) 3 hF)
  simp only [e1, insertNth_four] at h1 h2
  simp only [e2, insertNth_four] at h3 h4
  rw [Fin.sum_univ_four] at h
  refine maynard_closed_at_four ⟨fun a b c d => F ![a, b, c, d], ?_, hI ▸ h0, ?_⟩
  · exact (hF.comp (continuous_pi fun i => by
      fin_cases i
      exacts [continuous_fst, continuous_fst.comp continuous_snd,
        continuous_fst.comp (continuous_snd.comp continuous_snd),
        continuous_snd.comp (continuous_snd.comp continuous_snd)])).continuousOn
  · rw [← hI]
    exact h.trans_eq (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3) h4)

/-! ## The one statement -/

/-- **The least-k theorem in one carrier.** With `k = j + 1` and `2 ≤ k ≤ 5`: a weight that is
continuous on the simplex, has a positive mass and has twice its mass below the sum of its `k`
marginal squares exists exactly when `k = 5`. Nothing is said for `k ≥ 6`. -/
theorem least_k_simplex {j : ℕ} (h1 : 1 ≤ j) (h4 : j ≤ 4) :
    (∃ F : (Fin (j + 1) → ℝ) → ℝ, ContinuousOn F (simplexR (j + 1) 1) ∧
      0 < ∫ t in simplexR (j + 1) 1, F t ^ 2 ∧
      2 * ∫ t in simplexR (j + 1) 1, F t ^ 2 < ∑ m : Fin (j + 1), ∫ s in simplexR j 1,
        (∫ u in (0 : ℝ)..(1 - ∑ i, s i), F (m.insertNth (α := fun _ => ℝ) u s)) ^ 2)
      ↔ j + 1 = 5 := by
  constructor
  · rintro ⟨F, hF, h0, h⟩
    obtain ⟨G, hG, hGF⟩ := exists_continuous_eqOn (isCompact_simplexR _ _) hF
    have hI : ∫ t in simplexR (j + 1) 1, G t ^ 2 = ∫ t in simplexR (j + 1) 1, F t ^ 2 :=
      setIntegral_congr_fun (isCompact_simplexR _ _).measurableSet
        fun t ht => congrArg (· ^ 2) (hGF ht)
    rw [← hI] at h0 h
    rw [← Finset.sum_congr rfl fun m _ => integral_marginal_sq_congr m hGF] at h
    obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    · exact (no_weight_simplex_two hG h0 h).elim
    · exact (no_weight_simplex_three hG h0 h).elim
    · exact (no_weight_simplex_four hG h0 h).elim
    · rfl
  · intro hj
    obtain rfl : j = 4 := by omega
    exact exists_weight_at_five

end Salt.TwinBar
