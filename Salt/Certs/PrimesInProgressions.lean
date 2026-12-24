/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.SW.BombieriVinogradov
import Salt.SW.BombieriVinogradovMax
import Salt.Twelve.GapsUncond
import Salt.Twelve.GapsOfLevel
import Salt.Maynard.Complete
import Salt.Maynard.GehWindowPnt
import Salt.LS.BDH

/-!
# COMPREHENSIBILITY CERTIFICATE — primes in progressions, on average over the modulus

Campaign: the certificate layer (`Salt/Certs/All.lean`). Landed theorems certified:
* `Salt.SW.hasLevel_half` — Bombieri–Vinogradov at level 1/2;
* `Salt.SW.pi_BV_choice`, `Salt.SW.psi_BV_choice` — the same with the maximum over `y ≤ x` inside
  the sum, for `π` and for `ψ`;
* `Salt.Twelve.gaps_le_twelve` — prime gaps of at most 12, from the Elliott–Halberstam conjecture;
* `Salt.Twelve.gaps_le_twelve_of_hasLevel` — the same from one case of it, `θ = 3999/4000`;
* `Salt.Maynard.bounded_gaps_from_eh_complete` — bounded gaps from the case `θ = 1/2` of it alone;
* `Salt.LS.bdh` — a bound for the variance over all residues.

## WHAT THEY SAY
1. **For most moduli `q` up to nearly `√x`, the primes up to `x` are spread evenly over the
   residues prime to `q`.** The error, summed over `q ≤ √x/(log x)^B` with the worst residue for
   each `q`, is smaller than `x` by any power of `log x`. The bound still holds when each `q` has a
   `y_q ≤ x` of its own and the primes are counted up to `y_q`; and it holds for `ψ`, where a prime
   power `p^k` counts `log p` and the main term is `y_q/φ(q)`.
2. **If the same held up to `x^θ` for every `θ < 1`, there would be infinitely many pairs of primes
   at most 12 apart.** One case is enough: `θ = 3999/4000`, with a power of `log x` taken off.
3. **The case `θ = 1/2` alone gives infinitely many pairs of primes within some fixed distance.**
4. The square of the error, summed over all residues and all `q ≤ Q`, is at most
   `6000·(Qx + x²)·(log x)²`.

## HOW THE WORST RESIDUE IS WRITTEN
The landed statement takes, for each `q`, the maximum of `|π(x; q, a) − π(x)/φ(q)|` over `a`.
Here a residue `a_q` is chosen for each `q`, and the bound holds for every such choice. The two are
the same, with the same constants: `sum_max_iff` below proves it in both directions. A choice of one
`y_q ≤ x` for each `q` stands for the maximum over `y ≤ x` in the same way; the landed statements
with `y` have this choice already.

## WHAT THEY DO NOT SAY
* **No value of `C` in the first.** It rests on Siegel's theorem, whose constant cannot be computed.
* **`cert_bombieri_vinogradov` is a statement about `x` alone.** The classical theorem's maximum
  over `y ≤ x` is in `cert_bombieri_vinogradov_max` and `cert_bombieri_vinogradov_psi`.
* **The hypothesis of the second is an open conjecture**, its case `θ = 3999/4000` is open too, and
  nothing here bears on them. The first
  theorem is weaker than its case `θ = 1/2`, because of the factor `(log x)^B`.
* **The hypothesis of the third is not proved in the corpus**: the first theorem has the factor
  `(log x)^B`, and it has none. The first theorem is enough for the conclusion of the third:
  `cert_bounded_gaps` (`Salt/Certs/BoundedGaps.lean`).
* **The fourth saves nothing when `Q ≤ x`**: `x²` is then the larger term, and it is of the order of
  the trivial bound. It is not the Barban–Davenport–Halberstam theorem.

## DIRECTION (rule 3)
* `cert_bombieri_vinogradov`: **same proposition**, by `sum_max_iff`; the landed `x^(1/2)` is
  written `√x`.
* `cert_bombieri_vinogradov_max`, `cert_bombieri_vinogradov_psi`: **same propositions**, the first
  by `sum_max_iff`, the second with `ψ` written out as its sum.
* `cert_gaps_le_twelve`: **an implication from the landed theorem**. Its first hypothesis, a
  lower bound for the number of primes in `(N, 64N]`, is proved in the corpus
  (`Salt.Maynard.windowPNT_holds`) and left out. Its pair `p ≠ q` with `|q − p| ≤ 12` is put in
  order.
* `cert_gaps_le_twelve_of_level`: **an implication from the landed theorem**, in the same way. Its
  hypothesis asks less than that of `cert_gaps_le_twelve`.
* `cert_bounded_gaps_of_half`: **an implication from the landed theorem**, with the hypothesis
  written out (`x^(1/2)` as `√x`) and the pair put in order.
* `cert_variance_in_progressions`: **same inequality**, written with real numbers: the landed one
  has a complex norm, and the principal character where this has the condition that `n` be prime to
  `q`.

## WITNESS (rule 6)
The first has only the condition `0 < A`, and its forms with `y` the choice, for example `y_q = x`
and `a_q = 1`. The fourth holds for example at `x = Q = 2`. The
second and the third have hypotheses that are not proved, so there is no witness to give, and none
is claimed.

## AXIOMS
`[propext, Classical.choice, Quot.sound]` — the standard three.
-/

namespace Salt.Certs

open ArithmeticFunction Finset

/-- One modulus: `primesCount x q (a % q)` counts the primes `p ≤ x` with `p ≡ a (mod q)`. -/
private theorem primesCount_eq (x q a : ℕ) :
    primesCount x q (a % q) = #{p ∈ Icc 1 x | p.Prime ∧ p ≡ a [MOD q]} := by
  rw [primesCount, Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [mem_filter, mem_range, mem_Icc, Nat.ModEq]
  constructor
  · rintro ⟨h, hp, hm⟩; exact ⟨⟨hp.pos, by omega⟩, hp, hm⟩
  · rintro ⟨⟨-, h⟩, hp, hm⟩; exact ⟨by omega, hp, hm⟩

private theorem primesCount_one (x : ℕ) : primesCount x 1 0 = Nat.primeCounting x := by
  rw [primesCount, Nat.primeCounting, Nat.primeCounting']
  congr 1
  funext p
  simp [Nat.mod_one]

/-- The sum of the maxima is at most `K` exactly when the sum is at most `K` for every choice of
one residue to each modulus. The primes are counted up to `x q`. -/
private theorem sum_max_iff (x : ℕ → ℕ) (N : ℕ) (K : ℝ) :
    ∑ q ∈ Icc 1 N, maxDiscrepancy (x q) q ≤ K ↔
      ∀ a : ℕ → ℕ, (∀ q, (a q).Coprime q) →
        ∑ q ∈ Icc 1 N, |(#{p ∈ Icc 1 (x q) | p.Prime ∧ p ≡ a q [MOD q]} : ℝ)
          - (Nat.primeCounting (x q) : ℝ) / q.totient| ≤ K := by
  constructor
  · intro h a ha
    refine le_trans (sum_le_sum fun q hq => ?_) h
    have hq0 : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
    rw [maxDiscrepancy, dif_neg hq0, ← primesCount_eq, ← primesCount_one]
    refine le_sup'
      (fun a => |(primesCount (x q) q a : ℝ) - (primesCount (x q) 1 0 : ℝ) / (Nat.totient q : ℝ)|)
      (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)), ?_⟩)
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ha q
  · intro h
    have key : ∀ q : ℕ, ∃ a : ℕ, a.Coprime q ∧ (q ≠ 0 → maxDiscrepancy (x q) q
        = |(#{p ∈ Icc 1 (x q) | p.Prime ∧ p ≡ a [MOD q]} : ℝ)
          - (Nat.primeCounting (x q) : ℝ) / q.totient|) := by
      intro q
      rcases eq_or_ne q 0 with rfl | hq0
      · exact ⟨1, Nat.coprime_one_left 0, fun h => absurd rfl h⟩
      · obtain ⟨a, ha, he⟩ := exists_mem_eq_sup' (exists_coprime_lt hq0)
          (fun a =>
            |(primesCount (x q) q a : ℝ) - (primesCount (x q) 1 0 : ℝ) / (Nat.totient q : ℝ)|)
        obtain ⟨har, hac⟩ := mem_filter.mp ha
        refine ⟨a, hac, fun _ => ?_⟩
        rw [maxDiscrepancy, dif_neg hq0, he, ← primesCount_eq,
          Nat.mod_eq_of_lt (mem_range.mp har), primesCount_one]
    choose a hac hae using key
    refine le_trans (le_of_eq (sum_congr rfl fun q hq => hae q ?_)) (h a hac)
    have := (mem_Icc.mp hq).1; omega

/-- **Bombieri–Vinogradov.** For every `A > 0` there are `B ≥ 0` and `C` such that for every
`x ≥ 2`, whatever residue `a_q` prime to `q` is chosen for each modulus `q`,
`∑_{q ≤ √x/(log x)^B} |π(x; q, a_q) − π(x)/φ(q)| ≤ C · x/(log x)^A`. -/
theorem cert_bombieri_vinogradov (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, (a q).Coprime q) →
      ∑ q ∈ Icc 1 ⌊√(x : ℝ) / Real.log x ^ B⌋₊,
          |(#{p ∈ Icc 1 x | p.Prime ∧ p ≡ a q [MOD q]} : ℝ)
            - (Nat.primeCounting x : ℝ) / q.totient|
        ≤ C * x / Real.log x ^ A := by
  obtain ⟨B, C, hB, h⟩ := Salt.SW.hasLevel_half A hA
  refine ⟨B, C, hB, fun x hx => ?_⟩
  have := h x hx
  rw [← Real.sqrt_eq_rpow] at this
  exact (sum_max_iff (fun _ => x) _ _).mp this

/-- **Bombieri–Vinogradov, with the maximum over `y ≤ x` inside the sum.** For every `A > 0` there
are `B, C ≥ 0` such that for every `x ≥ 2`, whatever `y_q ≤ x` and whatever residue `a_q` prime to
`q` are chosen for each modulus `q`,
`∑_{q ≤ √x/(log x)^B} |π(y_q; q, a_q) − π(y_q)/φ(q)| ≤ C · x/(log x)^A`. -/
theorem cert_bombieri_vinogradov_max (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y a : ℕ → ℕ,
      (∀ q, y q ≤ x) → (∀ q, (a q).Coprime q) →
      ∑ q ∈ Icc 1 ⌊√(x : ℝ) / Real.log x ^ B⌋₊,
          |(#{p ∈ Icc 1 (y q) | p.Prime ∧ p ≡ a q [MOD q]} : ℝ)
            - (Nat.primeCounting (y q) : ℝ) / q.totient|
        ≤ C * x / Real.log x ^ A := by
  obtain ⟨B, C, hB, hC, h⟩ := Salt.SW.pi_BV_choice A hA
  exact ⟨B, C, hB, hC, fun x hx y a hy ha => (sum_max_iff y _ _).mp (h x hx y hy) a ha⟩

/-- **Bombieri–Vinogradov for `ψ`, with the maximum over `y ≤ x` inside the sum.** As
`cert_bombieri_vinogradov_max`, with `ψ(y; q, a)`, the sum of `Λ(n)` over `n ≤ y` with
`n ≡ a (mod q)`, and the main term `y/φ(q)`:
`∑_{q ≤ √x/(log x)^B} |ψ(y_q; q, a_q) − y_q/φ(q)| ≤ C · x/(log x)^A`. -/
theorem cert_bombieri_vinogradov_psi (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y a : ℕ → ℕ,
      (∀ q, y q ≤ x) → (∀ q, (a q).Coprime q) →
      ∑ q ∈ Icc 1 ⌊√(x : ℝ) / Real.log x ^ B⌋₊,
          |(∑ n ∈ Icc 1 (y q) with n ≡ a q [MOD q], Λ n) - (y q : ℝ) / q.totient|
        ≤ C * x / Real.log x ^ A :=
  Salt.SW.psi_BV_choice A hA

/-- **The Elliott–Halberstam conjecture gives prime gaps of at most 12.** The hypothesis is the
bound of `cert_bombieri_vinogradov` with `x^θ` in the place of `√x/(log x)^B`, for every `θ < 1`.
It is an open conjecture. -/
theorem cert_gaps_le_twelve
    (hEH : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, (a q).Coprime q) →
        ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊,
            |(#{p ∈ Icc 1 x | p.Prime ∧ p ≡ a q [MOD q]} : ℝ)
              - (Nat.primeCounting x : ℝ) / q.totient|
          ≤ C * x / Real.log x ^ A)
    (N : ℕ) : ∃ p q : ℕ, N < p ∧ p < q ∧ q ≤ p + 12 ∧ p.Prime ∧ q.Prime := by
  have hE : EHall := fun θ h0 h1 A hA => by
    obtain ⟨C, hC⟩ := hEH θ h0 h1 A hA
    exact ⟨C, fun x hx => (sum_max_iff (fun _ => x) _ _).mpr (hC x hx)⟩
  obtain ⟨p, q, hp, hq, hne, hpp, hqp, hlo, hhi⟩ :=
    Salt.Twelve.gaps_le_twelve Salt.Maynard.windowPNT_holds hE N
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p, q, hp, h, by omega, hpp, hqp⟩
  · exact ⟨q, p, hq, h, by omega, hqp, hpp⟩

/-- **One level gives prime gaps of at most 12.** The hypothesis is the bound of
`cert_bombieri_vinogradov` with `x^(3999/4000)` in the place of `√x`. It is open. -/
theorem cert_gaps_le_twelve_of_level
    (hLoD : ∀ A : ℝ, 0 < A →
      ∃ B C : ℝ, 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, (a q).Coprime q) →
        ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ (3999 / 4000 : ℝ) / Real.log x ^ B⌋₊,
            |(#{p ∈ Icc 1 x | p.Prime ∧ p ≡ a q [MOD q]} : ℝ)
              - (Nat.primeCounting x : ℝ) / q.totient|
          ≤ C * x / Real.log x ^ A)
    (N : ℕ) : ∃ p q : ℕ, N < p ∧ p < q ∧ q ≤ p + 12 ∧ p.Prime ∧ q.Prime := by
  have hL : HasLevel (3999 / 4000) := fun A hA => by
    obtain ⟨B, C, hB, hC⟩ := hLoD A hA
    exact ⟨B, C, hB, fun x hx => (sum_max_iff (fun _ => x) _ _).mpr (hC x hx)⟩
  obtain ⟨p, q, hp, hq, hne, hpp, hqp, hlo, hhi⟩ :=
    Salt.Twelve.gaps_le_twelve_of_hasLevel Salt.Maynard.windowPNT_holds hL N
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p, q, hp, h, by omega, hpp, hqp⟩
  · exact ⟨q, p, hq, h, by omega, hqp, hpp⟩

/-- **The level `1/2` alone gives bounded gaps.** The hypothesis is the bound of
`cert_bombieri_vinogradov` with every modulus up to `√x`, no power of `log x` taken off. It is not
proved in the corpus. The conclusion holds without it: `cert_bounded_gaps`
(`Salt/Certs/BoundedGaps.lean`). -/
theorem cert_bounded_gaps_of_half
    (hEH : ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, (a q).Coprime q) →
        ∑ q ∈ Icc 1 ⌊√(x : ℝ)⌋₊,
            |(#{p ∈ Icc 1 x | p.Prime ∧ p ≡ a q [MOD q]} : ℝ)
              - (Nat.primeCounting x : ℝ) / q.totient|
          ≤ C * x / Real.log x ^ A) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ p < q ∧ q ≤ p + C ∧ p.Prime ∧ q.Prime := by
  have hE : EH (1 / 2) := fun A hA => by
    obtain ⟨C, hC⟩ := hEH A hA
    refine ⟨C, fun x hx => ?_⟩
    rw [← Real.sqrt_eq_rpow]
    exact (sum_max_iff (fun _ => x) _ _).mpr (hC x hx)
  obtain ⟨C, h⟩ := Salt.Maynard.bounded_gaps_from_eh_complete hE
  refine ⟨C, fun N => ?_⟩
  obtain ⟨p, q, hp, hq, hne, hpp, hqp, hlo, hhi⟩ := h N
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p, q, hp, h, by omega, hpp, hqp⟩
  · exact ⟨q, p, hq, h, by omega, hqp, hpp⟩

/-- **The variance over all residues.** For `2 ≤ Q ≤ x`, the sum over `q ≤ Q` and over the residues
`a` prime to `q` of `(ψ(x; q, a) − ψ_q(x)/φ(q))²` is at most `6000·(Qx + x²)·(log x)²`, where
`ψ(x; q, a)` is the sum of `Λ(n)` over `n ≤ x` with `n ≡ a (mod q)`, and `ψ_q(x)` the sum of `Λ(n)`
over `n ≤ x` prime to `q`. -/
theorem cert_variance_in_progressions {x Q : ℕ} (hx : 2 ≤ x) (hQ : 2 ≤ Q) (hQx : Q ≤ x) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ range q with q.Coprime a,
        ((∑ n ∈ Icc 1 x with n ≡ a [MOD q], Λ n)
          - (∑ n ∈ Icc 1 x with n.Coprime q, Λ n) / q.totient) ^ 2
      ≤ 6000 * ((Q : ℝ) * x + (x : ℝ) ^ 2) * Real.log x ^ 2 := by
  refine le_trans (le_of_eq ?_) (Salt.LS.bdh hx hQ hQx)
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
  have h1 : Salt.LS.psiChi x (1 : DirichletCharacter ℂ q)
      = ((∑ n ∈ Icc 1 x with n.Coprime q, Λ n : ℝ) : ℂ) := by
    rw [Salt.LS.psiChi, sum_filter, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n.Coprime q
    · rw [if_pos h, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h), mul_one]
    · rw [if_neg h, MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n q).mp hu)),
        mul_zero, Complex.ofReal_zero]
  have h2 : Salt.LS.psiAP x q a = ∑ n ∈ Icc 1 x with n ≡ a [MOD q], Λ n := rfl
  rw [h1, h2, ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Salt.Certs
