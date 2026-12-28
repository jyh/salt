/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib

/-!
# L9.1 — Vaughan's identity

Design: `docs/blueprints/largesieve.md`, node `L9.1`. A page for readers who do not know Lean:
`docs/readable/2-vaughan.md`.

`Λ` is the von Mangoldt function, `μ` the Möbius function. For cutoffs `U`, `V` and `n > V`:

  `Λ n = ∑_{d ∣ n, d ≤ U} μ d · log (n/d)`                      (first sum)
       `− ∑_{d ∣ n, d ≤ U} ∑_{c ∣ n/d, c ≤ V} μ d · Λ c`        (second sum)
       `+ ∑_{d ∣ n, d > U} ∑_{c ∣ n/d, c > V} μ d · Λ c`.       (third sum)

## The argument

Look at all pairs `(d, c)` with `d ∣ n` and `c ∣ n/d`, each with the weight `μ d · Λ c`.

1. Over all pairs the sum is `Λ n`, because `Λ = μ * log` and `log m = ∑_{c ∣ m} Λ c`.
2. Over the pairs with `c ≤ V` the sum is `0`: it is the value at `n` of `Λ` cut off at `V`, and
   `n > V`. This is the only step that is more than sorting terms.
3. So `Λ n` is the sum over the pairs with `c > V`. Those with `d > U` are the third sum. Those
   with `d ≤ U` are the first sum (all `c`) minus the second (`c ≤ V`).

`vaughan_sum` is the same identity summed over `V < n ≤ x` against any weight.
-/

namespace Salt.LS

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- A sum over `s` is its part over the elements `≤ P` plus its part over those `> P`. Used for
`c` with the cutoff `V`, and for `d` with the cutoff `U`. -/
private theorem sum_small_add_sum_large (P : ℕ) (s : Finset ℕ) (g : ℕ → ℝ) :
    (∑ c ∈ s.filter (· ≤ P), g c) + (∑ c ∈ s.filter (P < ·), g c) = ∑ c ∈ s, g c := by
  have h : s.filter (P < ·) = s.filter (fun c => ¬ c ≤ P) :=
    Finset.filter_congr (fun c _ => by rw [not_le])
  rw [h, Finset.sum_filter_add_sum_filter_not]

/-! ### Step 2: the pairs with `c ≤ V` cancel

The sum over them is a double Dirichlet convolution. To use the algebra of convolutions, `Λ` cut
off at `V` has to be an arithmetic function of its own. -/

/-- `Λ` cut off at `V`: the value at `c` is `Λ c` if `c ≤ V`, and `0` if not. -/
private noncomputable def cutΛ (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun c => if c ≤ V then Λ c else 0, by simp⟩

/-- The value of `cutΛ`, by definition. -/
@[simp] private theorem cutΛ_apply (V c : ℕ) : cutΛ V c = if c ≤ V then Λ c else 0 := rfl

/-- Möbius inversion: `μ * (cutΛ * 1) = cutΛ * (μ * 1) = cutΛ`, since `μ * 1` is the unit of
convolution. (`ζ` is mathlib's name for the constant function `1`.) Any function could stand in
the place of `cutΛ`. -/
private theorem moebius_mul_cutΛ_mul_one (V : ℕ) :
    (μ : ArithmeticFunction ℝ) * (cutΛ V * ζ) = cutΛ V := by
  rw [← mul_assoc, mul_comm (μ : ArithmeticFunction ℝ) (cutΛ V), mul_assoc,
      coe_moebius_mul_coe_zeta, mul_one]

/-- The pairs with `c ≤ V`, over all `d ∣ n`, sum to `cutΛ V n`; this is `0`, as `n > V`. Here,
and nowhere else, `n > V` is used. -/
private theorem sum_small_eq_zero {n : ℕ} (V : ℕ) (hn : V < n) :
    (∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c) = 0 := by
  -- The double sum, read as a convolution at `n`.
  have as_convolution :
      (∑ d ∈ n.divisors, (μ d : ℝ) * ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c)
        = ((μ : ArithmeticFunction ℝ) * (cutΛ V * ζ)) n := by
    rw [mul_apply,
        Nat.sum_divisorsAntidiagonal
          (fun a b => (μ : ArithmeticFunction ℝ) a * (cutΛ V * ζ) b)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [coe_mul_zeta_apply, intCoe_apply, Finset.sum_filter]
    simp only [cutΛ_apply]
  -- By Möbius inversion this is `cutΛ V n`, and `n > V` is beyond the cutoff.
  rw [as_convolution, moebius_mul_cutΛ_mul_one, cutΛ_apply, if_neg (by omega)]

/-! ### The identity -/

/-- **L9.1 — Vaughan's identity** (exact finite-sum form), for `n > V`. The first sum is the
"Type I" term, the third the bilinear "Type II" term. The pairs `(d, c)` with `d·c ∣ n` are
written as nested divisor sums, `d ∣ n` and `c ∣ n/d`.

The hypotheses `1 ≤ U` and `1 ≤ V` are not used in the proof (hence the underscores). -/
theorem vaughan {U V : ℕ} (_hU : 1 ≤ U) (_hV : 1 ≤ V) {n : ℕ} (hn : V < n) :
    Λ n
      = (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
      - (∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
            (μ d : ℝ) * Λ c)
      + (∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
            (μ d : ℝ) * Λ c) := by
  -- For a divisor `d` of `n`: the sum of `Λ c` over all `c ∣ n/d`, over the small `c`, the large
  -- `c`.
  let all : ℕ → ℝ := fun d => ∑ c ∈ (n / d).divisors, Λ c
  let small : ℕ → ℝ := fun d => ∑ c ∈ (n / d).divisors.filter (· ≤ V), Λ c
  let large : ℕ → ℝ := fun d => ∑ c ∈ (n / d).divisors.filter (V < ·), Λ c
  have all_eq_add (d : ℕ) : all d = small d + large d := (sum_small_add_sum_large V _ _).symm
  have all_eq_log (d : ℕ) : all d = Real.log ((n / d : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
  -- Step 1. Over all pairs the sum is `Λ n`: this is `Λ = μ * log`, with `log (n/d)` written as
  -- `all d`.
  have over_all : Λ n = ∑ d ∈ n.divisors, (μ d : ℝ) * all d := by
    conv_lhs => rw [← moebius_mul_log_eq_vonMangoldt, mul_apply]
    rw [Nat.sum_divisorsAntidiagonal
          (fun a b => (μ : ArithmeticFunction ℝ) a * ArithmeticFunction.log b)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [intCoe_apply, ArithmeticFunction.log_apply, all_eq_log]
  -- Step 2. The small `c` contribute nothing, so only the large `c` are left.
  have over_small : ∑ d ∈ n.divisors, (μ d : ℝ) * small d = 0 := sum_small_eq_zero V hn
  have over_large : Λ n = ∑ d ∈ n.divisors, (μ d : ℝ) * large d := by
    rw [over_all]
    simp only [all_eq_add, mul_add, Finset.sum_add_distrib]
    rw [over_small, zero_add]
  -- Step 3. For `d ≤ U`: all `c` (first sum) minus the small `c` (second sum) leaves the large `c`.
  have first_sub_second :
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ))
        - (∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V), (μ d : ℝ) * Λ c)
      = ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * large d := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.mul_sum, ← all_eq_log, all_eq_add]
    ring
  -- For `d > U` the third sum has the large `c` already; only `μ d` is taken out of the inner sum.
  have third :
      (∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·), (μ d : ℝ) * Λ c)
      = ∑ d ∈ n.divisors.filter (U < ·), (μ d : ℝ) * large d :=
    Finset.sum_congr rfl (fun d _ => (Finset.mul_sum _ _ _).symm)
  -- Together: all `d`, large `c`. By step 2 this is `Λ n`.
  rw [first_sub_second, third,
      sum_small_add_sum_large U n.divisors (fun d => (μ d : ℝ) * large d)]
  exact over_large

/-- **L9.1, summed form.** The linear-functional version: Vaughan's identity
weighted by an arbitrary `f : ℕ → ℂ` and summed over `n ∈ Ioc V x`. The three
pieces become three outer sums (Type I term, minus `≤U × ≤V`, plus `>U × >V`),
ready for the Type I/II reduction. The range starts at `V` because the identity needs `n > V`. -/
theorem vaughan_sum {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (x : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc V x, (Λ n : ℂ) * f n)
      = (∑ n ∈ Finset.Ioc V x,
          ((∑ d ∈ n.divisors.filter (· ≤ U),
              (μ d : ℝ) * Real.log ((n / d : ℕ) : ℝ) : ℝ) : ℂ) * f n)
      - (∑ n ∈ Finset.Ioc V x,
          ((∑ d ∈ n.divisors.filter (· ≤ U), ∑ c ∈ (n / d).divisors.filter (· ≤ V),
              (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n)
      + (∑ n ∈ Finset.Ioc V x,
          ((∑ d ∈ n.divisors.filter (U < ·), ∑ c ∈ (n / d).divisors.filter (V < ·),
              (μ d : ℝ) * Λ c : ℝ) : ℂ) * f n) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn' : V < n := (Finset.mem_Ioc.mp hn).1
  rw [vaughan hU hV hn']
  push_cast
  ring

end Salt.LS
