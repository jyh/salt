/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.LS.GaussSum
import Salt.LS.Dist

/-!
# V2.PV — the Pólya–Vinogradov inequality

Design: `docs/blueprints/bv.md`, node `V2.PV`. A page for readers who do not know Lean:
`docs/readable/4-polya.md`.

For a *primitive* Dirichlet character `χ` mod `f`, `f ≥ 2`, and every length `t`:
`|∑_{m < t} χ(m)| ≤ √f · (1 + log f)`.

## The argument

Write `ψ(j) = exp(2πi j/f)` and `τ = ∑_a χ⁻¹(a) ψ(a)`, the Gauss sum of `χ⁻¹`.

1. **From `χ` to exponentials** (`charSum_eq`). As `χ` is primitive,
   `χ(m) = τ⁻¹ ∑_a χ⁻¹(a) ψ(m a)` for every `m`. Sum over `m < t` and exchange the sums:
   `∑_{m<t} χ(m) = τ⁻¹ ∑_a χ⁻¹(a) ∑_{m<t} ψ(a)^m`.
2. **Each inner sum is geometric** (`geom_e_bound`), hence at most `1/(2·dist(a/f))` for every `t`,
   where `dist` is the distance to the nearest integer. Here `t` disappears.
3. **Sum over `a`** (`sum_H_le`). `1/(2·dist(a/f)) ≤ (f/2)(1/a + 1/(f−a))`, so the sum over `a` is
   at most `f` times a harmonic sum: `f(1 + log f)`.
4. **Divide by `|τ| = √f`** (`polya_vinogradov`).

The values `χ⁻¹(a)` are only estimated by `1`. The cancellation is all in step 2, and the
character enters only through `|τ| = √f`.

When this was written (2026-07-11) we knew of no other machine-checked
Pólya–Vinogradov in any library. The priority surveys (`docs/priority-survey-*.md`)
did not check this claim, so it is not a priority statement.
-/

namespace Salt.BV

open scoped BigOperators
open Salt.LS

/-! ### Step 1: from the character to exponentials -/

/-- **Step 1.** `∑_{m<t} χ(m) = τ⁻¹ · ∑_a χ⁻¹(a) · ∑_{m<t} ψ(m a)`: the inversion formula for each
`χ(m)`, then the two sums exchanged. The inversion holds for every `m`, also for `m` not prime to
`f`, because `χ` is primitive. -/
private lemma charSum_eq {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (t : ℕ) :
    ∑ m ∈ Finset.range t, χ (m : ZMod f)
      = (gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod f) ℂ))⁻¹
        * ∑ a : ZMod f, χ⁻¹ a * ∑ m ∈ Finset.range t, ZMod.stdAddChar ((m : ZMod f) * a) := by
  have inversion (m : ℕ) : χ (m : ZMod f)
      = (gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod f) ℂ))⁻¹
        * ∑ a : ZMod f, χ⁻¹ a * ZMod.stdAddChar ((m : ZMod f) * a) :=
    dirichlet_inversion' χ hχ (m : ZMod f)
  rw [Finset.sum_congr rfl (fun m _ => inversion m), ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)

/-! ### Step 2: the geometric sums

`e θ = exp(2πiθ)` and `dist₁ θ 0` is the distance of `θ` to the nearest integer. -/

/-- **The chord.** `|e(θ) − 1| = 2|sin(πθ)| ≥ 4·dist₁(θ, 0)`. The distance from `1` to a point of
the unit circle is at least `2/π` times the arc (Jordan's inequality). -/
lemma chord (θ : ℝ) : 4 * dist₁ θ 0 ≤ ‖e θ - 1‖ := by
  have dist_eq : dist₁ θ 0 = |θ - (round θ : ℝ)| := by
    unfold dist₁; simp only [sub_zero]
  -- The length of the chord is `2|sin(πθ)|`.
  have chord_eq_sin : ‖e θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    have he : e θ = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
      unfold e; congr 1; push_cast; ring
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one,
        show (2 * Real.pi * θ) / 2 = Real.pi * θ from by ring,
        Real.norm_eq_abs, abs_mul, abs_two]
  -- `|sin(πθ)|` does not change when an integer is taken from `θ`. So we may take `θ` in `[−½, ½]`,
  have sin_mod_one :
      |Real.sin (Real.pi * (θ - (round θ : ℝ)))| = |Real.sin (Real.pi * θ)| := by
    rw [show Real.pi * (θ - (round θ : ℝ)) = Real.pi * θ - (round θ : ℝ) * Real.pi from by ring,
        Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  -- where the angle is at most `π/2`, and Jordan's inequality `|sin x| ≥ (2/π)|x|` applies.
  have angle_le : |Real.pi * (θ - (round θ : ℝ))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have hh : |θ - (round θ : ℝ)| ≤ 1 / 2 := by rw [← dist_eq]; exact dist₁_le_half θ 0
    nlinarith [Real.pi_pos, hh]
  have jordan : 2 * |θ - (round θ : ℝ)| ≤ |Real.sin (Real.pi * θ)| := by
    have hj := Real.mul_abs_le_abs_sin angle_le
    have two_div_pi_mul :
        2 / Real.pi * |Real.pi * (θ - (round θ : ℝ))| = 2 * |θ - (round θ : ℝ)| := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [abs_mul, abs_of_pos Real.pi_pos]
      field_simp
    rwa [two_div_pi_mul, sin_mod_one] at hj
  rw [chord_eq_sin, dist_eq]; linarith [jordan]

/-- **Step 2.** If `θ` is not an integer, `|∑_{m<t} e(θ)^m| ≤ 1/(2·dist₁(θ, 0))` for every `t`. The
sum is `(z^t − 1)/(z − 1)` with `z = e(θ)`. The numerator is at most `2`, whatever `t` is; the
denominator is the chord. -/
lemma geom_e_bound (θ : ℝ) (t : ℕ) (hd : 0 < dist₁ θ 0) :
    ‖∑ m ∈ Finset.range t, (e θ) ^ m‖ ≤ 1 / (2 * dist₁ θ 0) := by
  have denominator_pos : 0 < ‖e θ - 1‖ := lt_of_lt_of_le (by linarith) (chord θ)
  have z_ne_one : e θ ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at denominator_pos; exact lt_irrefl 0 denominator_pos
  have numerator_le : ‖(e θ) ^ t - 1‖ ≤ 2 := by
    calc ‖(e θ) ^ t - 1‖ ≤ ‖(e θ) ^ t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  rw [geom_sum_eq z_ne_one t, norm_div]
  calc ‖(e θ) ^ t - 1‖ / ‖e θ - 1‖ ≤ 2 / (4 * dist₁ θ 0) :=
        div_le_div₀ (by norm_num) numerator_le (by linarith) (chord θ)
    _ = 1 / (2 * dist₁ θ 0) := by field_simp; norm_num

/-! ### Step 3: the sum over `a`

For `0 < k < f` the distance of `k/f` to the nearest integer is `min(k, f−k)/f`. The bound below is
smaller, by a factor of at most `2`, but its reciprocal splits into partial fractions, and then
the sum over `k` needs no cut at `f/2`. -/

/-- For `0 < k < f`: `dist₁(k/f, 0) ≥ k(f−k)/f²`. In fact `k(f−k)/f²` is below the distance of `k/f`
to every integer: it is at most `k/f` (integers `≤ 0`) and at most `(f−k)/f` (integers `≥ 1`). -/
lemma dist_lb (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ dist₁ ((k : ℝ) / (f : ℝ)) 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hf0 : (0 : ℝ) < f := by linarith
  have ratio_pos : (0 : ℝ) < (k : ℝ) / (f : ℝ) := div_pos hkR hf0
  have ratio_lt_one : (k : ℝ) / (f : ℝ) < 1 := by rw [div_lt_one hf0]; exact hkfR
  have le_left : (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ (k : ℝ) / (f : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hf0 2) hf0]
    nlinarith [mul_nonneg (sq_nonneg (k : ℝ)) hf0.le]
  have le_right : (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ 1 - (k : ℝ) / (f : ℝ) := by
    rw [show 1 - (k : ℝ) / (f : ℝ) = ((f : ℝ) - k) / (f : ℝ) by field_simp,
      div_le_div_iff₀ (pow_pos hf0 2) hf0]
    nlinarith [mul_nonneg (sq_nonneg ((f : ℝ) - k)) hf0.le]
  have le_every_integer : ∀ n : ℤ,
      (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 ≤ |(k : ℝ) / (f : ℝ) - (n : ℝ)| := by
    intro n
    rcases le_or_gt n 0 with hn | hn
    · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith)]; linarith
  have dist_eq : dist₁ ((k : ℝ) / (f : ℝ)) 0
      = |(k : ℝ) / (f : ℝ) - (round ((k : ℝ) / (f : ℝ)) : ℝ)| := by
    unfold dist₁; simp only [sub_zero]
  rw [dist_eq]
  exact le_every_integer _

/-- `dist₁(k/f, 0) > 0` for `0 < k < f`. -/
lemma dist_pos (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    0 < dist₁ ((k : ℝ) / (f : ℝ)) 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkfR : (k : ℝ) < f := by exact_mod_cast hkf
  have hfkR : (0 : ℝ) < (f : ℝ) - k := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hBpos : (0 : ℝ) < (k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2 :=
    div_pos (mul_pos hkR hfkR) (pow_pos hf0 2)
  exact lt_of_lt_of_le hBpos (dist_lb f k hk hkf)

/-- **One term.** `1/(2·dist₁(k/f, 0)) ≤ (f/2)·(1/k + 1/(f−k))`: the bound `dist_lb`, turned over,
and the partial fractions `f²/(k(f−k)) = f(1/k + 1/(f−k))`. -/
lemma term_le (f k : ℕ) (hk : 0 < k) (hkf : k < f) :
    1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hfkR : (0 : ℝ) < (f : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkf)
  have hf0 : (0 : ℝ) < f := by linarith
  calc 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ 1 / (2 * ((k : ℝ) * ((f : ℝ) - k) / (f : ℝ) ^ 2)) := by
        apply one_div_le_one_div_of_le
        · positivity
        · linarith [dist_lb f k hk hkf]
    _ = ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
        rw [eq_comm]; field_simp; ring

/-- **Step 3.** `∑_{0<k<f} 1/(2·dist₁(k/f, 0)) ≤ f·(1 + log f)`. By `term_le` the sum is at most
`f/2` times two sums, `∑ 1/k` and `∑ 1/(f−k)`. They are equal (put `f − k` for `k`), and each is at
most `1 + log f`. -/
lemma sum_H_le (f : ℕ) (hf : 2 ≤ f) :
    ∑ k ∈ Finset.range f,
        (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
      ≤ (f : ℝ) * (1 + Real.log f) := by
  -- The harmonic sum up to `f − 1`.
  have harmonic_le : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k ≤ 1 + Real.log f := by
    have as_harmonic : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k = ((harmonic (f - 1) : ℚ) : ℝ) := by
      have hIco : Finset.Ico 1 f = Finset.Icc 1 (f - 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco, harmonic_eq_sum_Icc]; push_cast
      exact Finset.sum_congr rfl (fun k _ => one_div _)
    have h01 : (0 : ℝ) < ((f - 1 : ℕ) : ℝ) := by
      have : 0 < f - 1 := by omega
      exact_mod_cast this
    have hle : ((f - 1 : ℕ) : ℝ) ≤ (f : ℝ) := by exact_mod_cast Nat.sub_le f 1
    linarith [as_harmonic, harmonic_le_one_add_log (f - 1), Real.log_le_log h01 hle]
  -- The same sum in the other direction, `k ↦ f − k`.
  have reflected : ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k)
      = ∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k := by
    apply Finset.sum_nbij' (fun k => f - k) (fun k => f - k)
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Nat.cast_sub hk.2.le]
  -- The term `k = 0` counts as `0`, so the sum starts at `k = 1`.
  have drop_zero :
      ∑ k ∈ Finset.range f,
          (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0))
        = ∑ k ∈ Finset.Ico 1 f, 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0) := by
    simp_rw [← ite_not (_ = 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [drop_zero]
  calc ∑ k ∈ Finset.Ico 1 f, 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)
      ≤ ∑ k ∈ Finset.Ico 1 f, ((f : ℝ) / 2) * (1 / (k : ℝ) + 1 / ((f : ℝ) - k)) := by
        apply Finset.sum_le_sum; intro k hk
        rw [Finset.mem_Ico] at hk
        exact term_le f k hk.1 hk.2
    _ = ((f : ℝ) / 2)
        * ((∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / k)
            + (∑ k ∈ Finset.Ico 1 f, (1 : ℝ) / ((f : ℝ) - k))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ((f : ℝ) / 2) * (2 * (1 + Real.log f)) := by
        rw [reflected]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [harmonic_le]
    _ = (f : ℝ) * (1 + Real.log f) := by ring

/-- Steps 2 and 3 for one residue `a` with its character value. For `a ≠ 0` this is
`|χ⁻¹(a)| ≤ 1` and the geometric bound. For `a = 0` the inner sum is `t`, which has no bound; but
this term is not there, as `χ⁻¹(0) = 0`. That needs `f ≥ 2`: mod `1` the class `0` is a unit. -/
private lemma residue_term_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (hf : 2 ≤ f) (t : ℕ)
    (a : ZMod f) :
    ‖χ⁻¹ a * ∑ m ∈ Finset.range t, ZMod.stdAddChar ((m : ZMod f) * a)‖
      ≤ if a.val = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0) := by
  haveI : Fact (1 < f) := ⟨hf⟩
  by_cases ha : a.val = 0
  · have a_eq_zero : a = 0 := (ZMod.val_eq_zero a).mp ha
    have char_zero : χ⁻¹ a = 0 := a_eq_zero ▸ MulChar.map_nonunit χ⁻¹ not_isUnit_zero
    simp [ha, char_zero]
  · -- `ψ(m a) = ψ(a)^m` and `ψ(a) = e(a/f)`: the inner sum is geometric.
    have inner_geometric : (∑ m ∈ Finset.range t, (ZMod.stdAddChar ((m : ZMod f) * a) : ℂ))
        = ∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m := by
      apply Finset.sum_congr rfl; intro m _
      rw [show ((m : ZMod f) * a) = m • a from by rw [nsmul_eq_mul],
          AddChar.map_nsmul_eq_pow, stdAddChar_eq_e]
    have geometric_le := geom_e_bound ((a.val : ℝ) / (f : ℝ)) t
      (dist_pos f a.val (Nat.pos_of_ne_zero ha) (ZMod.val_lt a))
    rw [if_neg ha, norm_mul, inner_geometric]
    calc ‖χ⁻¹ a‖ * ‖∑ m ∈ Finset.range t, (e ((a.val : ℝ) / (f : ℝ))) ^ m‖
        ≤ 1 * (1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) :=
          mul_le_mul (χ⁻¹.norm_le_one a) geometric_le (norm_nonneg _) (by norm_num)
      _ = 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0) := one_mul _

/-- The sum over all residues `a` is at most `f(1 + log f)`: the triangle inequality, then
`residue_term_le`, then `sum_H_le` with the residues written as `0, …, f − 1`. -/
private lemma residue_sum_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (hf : 2 ≤ f) (t : ℕ) :
    ‖∑ a : ZMod f, χ⁻¹ a * ∑ m ∈ Finset.range t, ZMod.stdAddChar ((m : ZMod f) * a)‖
      ≤ (f : ℝ) * (1 + Real.log f) := by
  calc ‖∑ a : ZMod f, χ⁻¹ a * ∑ m ∈ Finset.range t, ZMod.stdAddChar ((m : ZMod f) * a)‖
      ≤ ∑ a : ZMod f,
          (if a.val = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((a.val : ℝ) / (f : ℝ)) 0)) :=
        norm_sum_le_of_le _ (fun a _ => residue_term_le χ hf t a)
    _ = ∑ k ∈ Finset.range f,
          (if k = 0 then (0 : ℝ) else 1 / (2 * dist₁ ((k : ℝ) / (f : ℝ)) 0)) := by
        apply Finset.sum_nbij' (fun a : ZMod f => a.val) (fun k : ℕ => (k : ZMod f))
        · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
        · intro k _; exact Finset.mem_univ _
        · intro a _; exact ZMod.natCast_zmod_val a
        · intro k hk; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hk)
        · intro a _; rfl
    _ ≤ (f : ℝ) * (1 + Real.log f) := sum_H_le f hf

/-! ### Step 4: the theorem -/

/-- **Pólya–Vinogradov (primitive characters).** For a primitive Dirichlet
character `χ` mod `f` with `2 ≤ f` (hence `χ ≠ 1`), the partial character sums
are bounded, uniformly in `t`, by `√f · (1 + log f)`. -/
theorem polya_vinogradov {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t : ℕ) :
    ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖ ≤ Real.sqrt f * (1 + Real.log f) := by
  -- `|τ| = √f`. With `χ`, its inverse is primitive too, and this is what the Gauss sum needs.
  have norm_tau : ‖gaussSum χ⁻¹ (ZMod.stdAddChar : AddChar (ZMod f) ℂ)‖ = Real.sqrt f := by
    rw [← Real.sqrt_sq (norm_nonneg _), gaussSum_normSq χ⁻¹ (isPrimitive_inv χ hχ)]
  -- Steps 1 to 3 give `f(1 + log f)`; dividing by `√f` leaves `√f(1 + log f)`.
  calc ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖
      = (Real.sqrt f)⁻¹
        * ‖∑ a : ZMod f, χ⁻¹ a * ∑ m ∈ Finset.range t, ZMod.stdAddChar ((m : ZMod f) * a)‖ := by
        rw [charSum_eq χ hχ t, norm_mul, norm_inv, norm_tau]
    _ ≤ (Real.sqrt f)⁻¹ * ((f : ℝ) * (1 + Real.log f)) :=
        mul_le_mul_of_nonneg_left (residue_sum_le χ hf t) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = Real.sqrt f * (1 + Real.log f) := by
        rw [← mul_assoc, inv_mul_eq_div, Real.div_sqrt]

/-- **Prefix-max form** (consumed by V2a). Since the Pólya–Vinogradov bound is
uniform in the prefix length `t`, the maximum of `‖∑_{m<t} χ(m)‖` over all
`t ≤ T` obeys the same bound. -/
theorem polya_vinogradov_sup' {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (T : ℕ) :
    (Finset.range (T + 1)).sup' Finset.nonempty_range_add_one
        (fun t => ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖)
      ≤ Real.sqrt f * (1 + Real.log f) := by
  rw [Finset.sup'_le_iff]
  intro t _
  exact polya_vinogradov χ hχ hf t

end Salt.BV
