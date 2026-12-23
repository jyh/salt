/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.DoorFailsWitnesses
import Salt.Entropy.Chowla.AffineFork
import Salt.Maynard.GehPiSeam
import Salt.BV.AbelCore
import Salt.SW.Gate
import Salt.HB.L2cERT3
import Salt.HB.L2cERTsw
import Salt.HB.L2cELTsw
import Salt.Maynard.Complete
import Salt.MR.CapFreeArm
import Salt.MR.CapFreeArm3
import Salt.MR.CofactorSupplier
import Salt.MR.CofactorBall
import Salt.MR.S13CapGrid
import Salt.MR.DoorLinear
import Salt.MR.KLever
import Salt.MR.ArithPageLinear
import Salt.MR.S16Budget

/-!
# O114 inhabitants, batch 37: ten hypothesis bundles at their producers' points

PURELY ADDITIVE: no landed declaration is touched.

This is an O114 INHABITANT file. Each theorem below is a closed witness of one hypothesis bundle
at a stated point, obtained by composing landed producers there (a short composition or a small
computation, never a new estimate). Its theorems are witnesses, not producers: none is consumed
by the corpus, and none bears on the open content of the bundle it inhabits.

Where a landed theorem gives the point only inside an `∃` (a regime from a builder, a constant
from a collision window), the witness keeps the `∃`.

The helpers stated here are local to the witnesses: the π-seam read in the reverse direction
(`seqDiscrepancy_prime_le_maxDiscrepancy`), the values of `χ₄` read in `ℂ` and the `±` split of
`p ^ a * r` under it, the sieve floor `Zz z ≤ 1` below `2 ^ 16`, and the ceiling `c ≤ 200` on a
prime-supply constant (Chebyshev's explicit bound at `64N`).
-/

namespace Salt.MR

open Salt.Entropy.Chowla

/-! ## The prime-indicator level at `θ = 1/2` -/

/-- The π-seam read in the reverse direction: the prime indicator's coprime-mean discrepancy is
at most the π-based `maxDiscrepancy` plus the seam cost `ω(q)/φ(q)`. The mirror of
`maxDiscrepancy_le_seqDiscrepancy_prime`, from the same two landed pieces
(`residueSum_prime_eq_primesCount`, `primeMean_gap_le`). -/
theorem seqDiscrepancy_prime_le_maxDiscrepancy (x q : ℕ) (hq : 0 < q) :
    seqDiscrepancy (fun n => if n.Prime then (1 : ℝ) else 0) x q
      ≤ maxDiscrepancy x q + (q.primeFactors.card : ℝ) / (q.totient : ℝ) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold seqDiscrepancy
  rw [dif_neg hq0]
  apply Finset.sup'_le
  intro a ha
  have hterm : |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / (q.totient : ℝ)|
      ≤ maxDiscrepancy x q := by
    unfold maxDiscrepancy
    rw [dif_neg hq0]
    exact Finset.le_sup'
      (fun a => |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ)|) ha
  have hgap := primeMean_gap_le x q hq0
  change |(∑ n ∈ Finset.Icc 1 x, if n % q = a then (if n.Prime then (1 : ℝ) else 0) else 0)
      - (∑ n ∈ Finset.Icc 1 x,
          if Nat.Coprime n q then (if n.Prime then (1 : ℝ) else 0) else 0)
        / (q.totient : ℝ)| ≤ _
  rw [residueSum_prime_eq_primesCount x q a]
  set φ : ℝ := (q.totient : ℝ) with hφ
  set MEAN : ℝ := ∑ n ∈ Finset.Icc 1 x,
      if Nat.Coprime n q then (if n.Prime then (1 : ℝ) else 0) else 0 with hMEAN
  calc |(primesCount x q a : ℝ) - MEAN / φ|
      = |((primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / φ)
          + ((primesCount x 1 0 : ℝ) / φ - MEAN / φ)| := by congr 1; ring
    _ ≤ |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / φ|
          + |(primesCount x 1 0 : ℝ) / φ - MEAN / φ| := abs_add_le _ _
    _ ≤ maxDiscrepancy x q + (q.primeFactors.card : ℝ) / φ := by
        apply add_le_add hterm
        rw [div_sub_div_same, abs_div, abs_of_pos hφpos, div_le_div_iff_of_pos_right hφpos]
        exact hgap

/-- `PiLevel` holds at `θ = 1/2`: the landed `HasLevel (1/2)`
(`hasLevel_half_of_siegelWalfisz siegelWalfisz_holds`) carried across the reverse π-seam, the
seam sum absorbed by `seam_le_polylog` and `absorb_nat`, the small-`x` range folded into a
constant. The mirror of `hasLevel_of_piLevel`. -/
theorem piLevel_witness : PiLevel (1 / 2) := by
  have hH : HasLevel (1 / 2) :=
    Salt.BV.hasLevel_half_of_siegelWalfisz Salt.SW.siegelWalfisz_holds
  intro A hA
  obtain ⟨B, C, hB, hbnd⟩ := hH A hA
  have habs := Salt.BV.absorb_nat (θ := (0 : ℝ)) (k := (2 : ℝ)) (A := A) (M := (6 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x₀, hx₀⟩ :=
    Filter.eventually_atTop.mp (habs.and (Filter.eventually_ge_atTop 3))
  set Csm : ℝ := ∑ x' ∈ Finset.Icc 2 x₀,
      (∑ q ∈ Finset.Icc 1 ⌊(x' : ℝ) ^ (1 / 2 : ℝ) / Real.log x' ^ B⌋₊,
          seqDiscrepancy (fun n => if n.Prime then (1 : ℝ) else 0) x' q)
        * Real.log x' ^ A / x' with hCsmdef
  have hterm_nn : ∀ x' ∈ Finset.Icc 2 x₀,
      0 ≤ (∑ q ∈ Finset.Icc 1 ⌊(x' : ℝ) ^ (1 / 2 : ℝ) / Real.log x' ^ B⌋₊,
          seqDiscrepancy (fun n => if n.Prime then (1 : ℝ) else 0) x' q)
        * Real.log x' ^ A / x' := by
    intro x' _
    have hlog : (0 : ℝ) ≤ Real.log x' := Real.log_natCast_nonneg x'
    exact div_nonneg
      (mul_nonneg (Finset.sum_nonneg fun q _ => seqDiscrepancy_nonneg _ _ _)
        (Real.rpow_nonneg hlog A)) (Nat.cast_nonneg _)
  refine ⟨B, max (C + 1) Csm, hB, fun x hx => ?_⟩
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLApos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hLpos A
  set t : ℝ := (x : ℝ) / Real.log x ^ A with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  rw [show max (C + 1) Csm * (x : ℝ) / Real.log x ^ A = max (C + 1) Csm * t by rw [htdef]; ring]
  by_cases hxx : x₀ ≤ x
  · obtain ⟨habsx, hx3⟩ := hx₀ x hxx
    rw [Real.rpow_zero, mul_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at habsx
    have hmax := hbnd x hx
    have hseam := seam_le_polylog (θ := (1 / 2 : ℝ)) (by norm_num) hx3 B hB
    have hsum : (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊,
          seqDiscrepancy (fun n => if n.Prime then (1 : ℝ) else 0) x q)
        ≤ (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊, maxDiscrepancy x q)
          + (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊,
              (q.primeFactors.card : ℝ) / (q.totient : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun q hq => ?_)
      rw [Finset.mem_Icc] at hq
      exact seqDiscrepancy_prime_le_maxDiscrepancy x q (by omega)
    have hcombine : (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊,
          seqDiscrepancy (fun n => if n.Prime then (1 : ℝ) else 0) x q)
        ≤ (C + 1) * t := by
      refine le_trans hsum ?_
      rw [htdef]
      have e : (C + 1) * ((x : ℝ) / Real.log x ^ A)
          = C * (x : ℝ) / Real.log x ^ A + (x : ℝ) / Real.log x ^ A := by ring
      rw [e]
      exact add_le_add hmax (le_trans hseam habsx)
    exact le_trans hcombine (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0)
  · have hxmem : x ∈ Finset.Icc 2 x₀ := Finset.mem_Icc.mpr ⟨hx, by omega⟩
    have hsingle : (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊,
          seqDiscrepancy (fun n => if n.Prime then (1 : ℝ) else 0) x q)
        * Real.log x ^ A / x ≤ Csm := by
      rw [hCsmdef]
      exact Finset.single_le_sum hterm_nn hxmem
    have hLne : Real.log x ^ A ≠ 0 := hLApos.ne'
    have hxne : (x : ℝ) ≠ 0 := hxpos.ne'
    calc (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊,
          seqDiscrepancy (fun n => if n.Prime then (1 : ℝ) else 0) x q)
        = ((∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 2 : ℝ) / Real.log x ^ B⌋₊,
            seqDiscrepancy (fun n => if n.Prime then (1 : ℝ) else 0) x q)
            * Real.log x ^ A / x) * t := by rw [htdef]; field_simp
      _ ≤ Csm * t := mul_le_mul_of_nonneg_right hsingle ht0
      _ ≤ max (C + 1) Csm * t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht0

/-! ## The affine failure predicate at a finite window -/

/-- `logChowlaFailsAff` holds at `(a, b, h, ε, x, ω) = (1, 0, 1, 1/5, 8, 8)`: at `(1, 0)` it is
the landed shift-`1` Prop (`logChowlaFailsAff_one_zero`), the window sum is `-121/280`
(`liouville_corr_sum_eight`), and `(1/5)·log 8 < 0.416 < 121/280` (`log_eight_lt`). -/
theorem logChowlaFailsAff_witness : logChowlaFailsAff 1 0 1 (1 / 5) 8 8 := by
  rw [logChowlaFailsAff_one_zero]
  change logChowla2Fails (1 / 5) 8 8
  unfold logChowla2Fails
  rw [liouville_corr_sum_eight]
  have := log_eight_lt
  rw [show |(-121 / 280 : ℝ)| = 121 / 280 by norm_num]
  push_cast
  linarith

/-! ## The `E_R` / `E_L` family predicates at `χ₄` -/

/-- `χ₄`, read in `ℂ`, has real part `-1` at `p ≡ 3 (mod 4)`. -/
theorem chiRe_chi4C_of_three {p : ℕ} (hp : p % 4 = 3) :
    Salt.TwinBar.chiRe (MulChar.ringHomComp ZMod.χ₄ (Int.castRingHom ℂ)) p = -1 := by
  simp only [Salt.TwinBar.chiRe, MulChar.ringHomComp_apply, ZMod.χ₄_nat_three_mod_four hp]
  simp

/-- `χ₄`, read in `ℂ`, has real part `1` at `p ≡ 1 (mod 4)`. -/
theorem chiRe_chi4C_of_one {p : ℕ} (hp : p % 4 = 1) :
    Salt.TwinBar.chiRe (MulChar.ringHomComp ZMod.χ₄ (Int.castRingHom ℂ)) p = 1 := by
  simp only [Salt.TwinBar.chiRe, MulChar.ringHomComp_apply, ZMod.χ₄_nat_one_mod_four hp]
  simp

/-- The `±` split under `χ₄` of `p ^ a * r`, for primes `p ≡ 3`, `r ≡ 1 (mod 4)`:
`(p ^ a * r)₊ = r` and `(p ^ a * r)₋ = p ^ a`. -/
theorem chi4C_split {p r a : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (ha : a ≠ 0)
    (hp3 : p % 4 = 3) (hr1 : r % 4 = 1) :
    Salt.HB.nPlus (MulChar.ringHomComp ZMod.χ₄ (Int.castRingHom ℂ)) (p ^ a * r) = r ∧
      Salt.HB.nMinus (MulChar.ringHomComp ZMod.χ₄ (Int.castRingHom ℂ)) (p ^ a * r)
        = p ^ a := by
  have hpa0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hpf : Nat.primeFactors (p ^ a * r) = {p, r} := by
    rw [Nat.primeFactors_mul hpa0 hr.ne_zero, Nat.primeFactors_prime_pow ha hp,
      hr.primeFactors]
    exact (Finset.insert_eq p {r}).symm
  have hfac : Nat.factorization (p ^ a * r) = Finsupp.single p a + Finsupp.single r 1 := by
    rw [Nat.factorization_mul hpa0 hr.ne_zero, hp.factorization_pow, hr.factorization]
  have hfp : Nat.factorization (p ^ a * r) p = a := by
    rw [hfac, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpr,
      add_zero]
  have hfr : Nat.factorization (p ^ a * r) r = 1 := by
    rw [hfac, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpr.symm,
      zero_add]
  have hcp := chiRe_chi4C_of_three hp3
  have hcr := chiRe_chi4C_of_one hr1
  have hcp1 : ¬ Salt.TwinBar.chiRe (MulChar.ringHomComp ZMod.χ₄ (Int.castRingHom ℂ)) p = 1 := by
    rw [hcp]; norm_num
  have hcr1 :
      ¬ Salt.TwinBar.chiRe (MulChar.ringHomComp ZMod.χ₄ (Int.castRingHom ℂ)) r = -1 := by
    rw [hcr]; norm_num
  constructor
  · unfold Salt.HB.nPlus
    rw [hpf, Finset.filter_insert, Finset.filter_singleton, if_neg hcp1, if_pos hcr,
      Finset.prod_singleton, hfr, pow_one]
  · unfold Salt.HB.nMinus
    rw [hpf, Finset.filter_insert, Finset.filter_singleton, if_pos hcp, if_neg hcr1]
    simp [hfp]

/-- The sieve floor `Zz z = ⌊z^{1/16}⌋₊` is at most `1` below `2 ^ 16` (`Zz_pow16_le`). -/
theorem zz_le_one_of_lt {z : ℕ} (hz : z < 2 ^ 16) : Salt.HB.Zz z ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ Salt.HB.Zz z := by omega
  have h1 : 2 ^ 16 ≤ Salt.HB.Zz z ^ 16 := Nat.pow_le_pow_left h2 16
  exact absurd (h1.trans Salt.HB.Zz_pow16_le) (not_le.mpr hz)

/-- `IsERT3'` holds at `χ₄` (in `ℂ`), `z = 3`, `n = 13`: `13` prime, `15 = 3 · 5` with
`(15)₊ = 5` prime and `(15)₋ = 3 ≥ z` a prime power, not a junk block (`Zz 3 = 1`). -/
theorem isERT3'_witness :
    Salt.HB.IsERT3' (MulChar.ringHomComp ZMod.χ₄ (Int.castRingHom ℂ)) 3 13 := by
  have hA := chi4C_split (p := 3) (r := 5) (a := 1) Nat.prime_three Nat.prime_five
    (by norm_num) one_ne_zero (by norm_num) (by norm_num)
  simp only [Nat.reducePow, Nat.reduceMul] at hA
  have hZz := zz_le_one_of_lt (z := 3) (by norm_num)
  unfold Salt.HB.IsERT3'
  simp only [Nat.reduceAdd]
  rw [hA.1, hA.2]
  refine ⟨by norm_num, Nat.prime_five, Nat.prime_three.isPrimePow, le_rfl, ?_⟩
  rintro ⟨p, e, hp, hpz, -⟩
  have := hp.two_le
  omega

/-- `IsERTsw` holds at `χ₄` (in `ℂ`), `z = 4`, `n = 13`: `13` prime, `(15)₋ = 3 < z` a prime
power, `(15)₊ = 5` prime, not a junk block (`Zz 4 = 1`). -/
theorem isERTsw_witness :
    Salt.HB.IsERTsw (MulChar.ringHomComp ZMod.χ₄ (Int.castRingHom ℂ)) 4 13 := by
  have hA := chi4C_split (p := 3) (r := 5) (a := 1) Nat.prime_three Nat.prime_five
    (by norm_num) one_ne_zero (by norm_num) (by norm_num)
  simp only [Nat.reducePow, Nat.reduceMul] at hA
  have hZz := zz_le_one_of_lt (z := 4) (by norm_num)
  unfold Salt.HB.IsERTsw
  simp only [Nat.reduceAdd]
  rw [hA.1, hA.2]
  refine ⟨by norm_num, Nat.prime_three.isPrimePow, by norm_num, Nat.prime_five, ?_⟩
  rintro ⟨p, e, hp, hpz, -⟩
  have := hp.two_le
  omega

/-- `IsTsw` holds at `χ₄` (in `ℂ`), `z = 9`, `n = 259 = 7 · 37`: `(259)₊ = 37` prime,
`(259)₋ = 7 ∈ (1, 9)`; `261 = 3² · 29` with `(261)₋ = 9 ≥ z`, its base `3 > Zz 9 = 1`, and
`(261)₊ = 29` prime; `7` is no junk block; `259` is odd. -/
theorem isTsw_witness :
    Salt.HB.IsTsw (MulChar.ringHomComp ZMod.χ₄ (Int.castRingHom ℂ)) 9 259 := by
  have hA := chi4C_split (p := 7) (r := 37) (a := 1) (by norm_num) (by norm_num)
    (by norm_num) one_ne_zero (by norm_num) (by norm_num)
  have hB := chi4C_split (p := 3) (r := 29) (a := 2) Nat.prime_three (by norm_num)
    (by norm_num) two_ne_zero (by norm_num) (by norm_num)
  simp only [Nat.reducePow, Nat.reduceMul] at hA hB
  have hZz := zz_le_one_of_lt (z := 9) (by norm_num)
  unfold Salt.HB.IsTsw
  simp only [Nat.reduceAdd]
  rw [hA.1, hA.2, hB.1, hB.2]
  refine ⟨by norm_num, (by norm_num : Nat.Prime 7).isPrimePow, by norm_num, by norm_num,
    ⟨3, 2, Nat.prime_three.prime, by norm_num, by norm_num⟩, le_rfl, by norm_num, ?_, ?_,
    ⟨129, by norm_num⟩⟩
  · intro p hp _
    have := hp.two_le
    omega
  · rintro ⟨p, e, hp, hpz, -⟩
    have := hp.two_le
    omega

/-! ## The Maynard analytic frontier -/

/-- A prime-supply constant is at most `200`: if `c·N/log N ≤ π(64N) − π(N)` for every
`N ≥ N_c`, then at one `N ≥ max N_c 2` Chebyshev's explicit bound
`π(x) ≤ log 4·x/log √x + √x` (`Chebyshev.pi_le_log4_mul_div`) at `x = 64N` caps `c` by
`128·log 4 + 16 < 200`. -/
theorem primeSupply_const_le_two_hundred {c : ℝ} {Nc : ℕ}
    (hckey : ∀ N : ℕ, Nc ≤ N → c * (N : ℝ) / Real.log N
      ≤ (Nat.primeCounting (64 * N) : ℝ) - (Nat.primeCounting N : ℝ)) : c ≤ 200 := by
  obtain ⟨N, hNc, hN2⟩ : ∃ N : ℕ, Nc ≤ N ∧ 2 ≤ N :=
    ⟨max Nc 2, le_max_left _ _, le_max_right _ _⟩
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have h1 := hckey N hNc
  have hpiN : (0 : ℝ) ≤ (Nat.primeCounting N : ℝ) := Nat.cast_nonneg _
  have hcheb := Chebyshev.pi_le_log4_mul_div (x := 64 * (N : ℝ)) (by linarith)
  have hfl : ⌊(64 * (N : ℝ))⌋₊ = 64 * N := by
    rw [show (64 * (N : ℝ)) = ((64 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have h64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hsq64 : Real.sqrt (64 * (N : ℝ)) = 8 * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), h64]
  have hlogsq : Real.log (Real.sqrt (64 * (N : ℝ))) = Real.log (64 * (N : ℝ)) / 2 :=
    Real.log_sqrt (by positivity)
  have hL64 : Real.log (N : ℝ) ≤ Real.log (64 * (N : ℝ)) :=
    Real.log_le_log hNpos (by linarith)
  rw [hfl, hlogsq, hsq64] at hcheb
  set s : ℝ := Real.sqrt (N : ℝ) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr hNpos
  have hss : s * s = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  have hLs : Real.log (N : ℝ) ≤ 2 * s := by
    have h := Real.log_le_sub_one_of_pos hs0
    have h' : Real.log s = Real.log (N : ℝ) / 2 := by rw [hsdef, Real.log_sqrt hNpos.le]
    linarith
  have hT0 : 0 ≤ Real.log 4 * (64 * (N : ℝ)) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  have hdiv : Real.log 4 * (64 * (N : ℝ)) / (Real.log (64 * (N : ℝ)) / 2)
      ≤ Real.log 4 * (64 * (N : ℝ)) / (Real.log (N : ℝ) / 2) :=
    div_le_div_of_nonneg_left hT0 (by linarith) (by linarith)
  have e1 : Real.log 4 * (64 * (N : ℝ)) / (Real.log (N : ℝ) / 2)
      = 128 * Real.log 4 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [div_div_eq_mul_div]; ring
  have hmain : c * (N : ℝ) / Real.log (N : ℝ)
      ≤ 128 * Real.log 4 * (N : ℝ) / Real.log (N : ℝ) + 8 * s := by
    linarith [h1, hcheb, hdiv, e1.le, hpiN]
  rw [div_add' _ _ _ hL.ne', div_le_div_iff_of_pos_right hL] at hmain
  have hlog4 : Real.log 4 < 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h8 : 8 * s * Real.log (N : ℝ) ≤ 16 * (N : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hLs (by linarith : (0 : ℝ) ≤ 8 * s)]
  by_contra hc
  have hc' : 200 < c := not_le.mp hc
  nlinarith [mul_lt_mul_of_pos_right hc' hNpos, mul_lt_mul_of_pos_right hlog4 hNpos]

/-- `AnalyticFrontier` holds (at the default tuple choice): for every `k₀` the bundle admits,
the dominance `282175488 ≤ c·log k₀` and the ceiling `c ≤ 200`
(`primeSupply_const_le_two_hundred`) put `log k₀ ≥ 1410877 ≥ 300`, the floor
`analyticFrontier_holds'` reads, and `compatFrontier_holds` supplies `hCompat` there. -/
theorem analyticFrontier_witness : Salt.Maynard.AnalyticFrontier := by
  intro k₀ c Nc hEH hk3072 hc0 hdom hckey N
  have hc200 := primeSupply_const_le_two_hundred hckey
  have hl0 : (0 : ℝ) ≤ Real.log k₀ := Real.log_natCast_nonneg k₀
  have hlogk : (300 : ℝ) ≤ Real.log k₀ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc200) hl0]
  exact Salt.Maynard.analyticFrontier_holds' k₀ c Nc hEH hk3072 hlogk hc0 hdom hckey
    (Salt.Maynard.compatFrontier_holds k₀ hk3072 hlogk) N

/-! ## The collision sockets -/

/-- `PocketSocket3` holds at `g ≡ 1`, `θ = θ₂₉₃`, `t₁ = 0`, `X = N_d`, `P = s13BandP N_d`,
`Q = s13BandQ N_d`, for an `N_d` past both the collision gate's threshold
(`collisionGate_discharged`) and `exp (exp 10²¹)`: `pocket_collision_window`, with the row
cap at `t₁ = 0` met because `𝔻(1, 1; N_d)² = 0`. -/
theorem pocketSocket3_witness :
    ∃ Nd : ℕ, PocketSocket3 (fun _ => (1 : ℂ)) (s13BandP Nd) (s13BandQ Nd) (Nd : ℝ)
      theta293 0 := by
  obtain ⟨C, hC⟩ := pocket_collision_window
  obtain ⟨X₀, -, hgate⟩ := collisionGate_discharged C
  obtain ⟨Nd, hNd⟩ : ∃ Nd : ℕ,
      max X₀ (Real.exp (Real.exp ((10 : ℝ) ^ (21 : ℕ)))) ≤ (Nd : ℝ) :=
    ⟨_, Nat.le_ceil _⟩
  refine ⟨Nd, ?_⟩
  have hX₀ : X₀ ≤ (Nd : ℝ) := le_trans (le_max_left _ _) hNd
  have hE : Real.exp (Real.exp ((10 : ℝ) ^ (21 : ℕ))) ≤ (Nd : ℝ) :=
    le_trans (le_max_right _ _) hNd
  have hlog : Real.exp ((10 : ℝ) ^ (21 : ℕ)) ≤ Real.log (Nd : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hE
    rwa [Real.log_exp] at h
  have hΛ : (10 : ℝ) ^ (21 : ℕ) ≤ Real.log (Real.log (Nd : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hlog
    rwa [Real.log_exp] at h
  have h1e : Real.exp 1 ≤ Real.exp ((10 : ℝ) ^ (21 : ℕ)) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hμ : (2000 : ℝ) ≤ Real.log (Nd : ℝ) := by
    have h1 := Real.add_one_le_exp ((10 : ℝ) ^ (21 : ℕ))
    have h2 : (2000 : ℝ) ≤ (10 : ℝ) ^ (21 : ℕ) + 1 := by norm_num
    linarith
  have hLX : Real.exp 1 ≤ Real.log (Nd : ℝ) := le_trans h1e hlog
  have hX : Real.exp 1 ≤ (Nd : ℝ) :=
    le_trans (Real.exp_le_exp.mpr (Real.one_le_exp (by positivity))) hE
  have hLL0 : (0 : ℝ) ≤ Real.log (Real.log (Nd : ℝ)) := by
    have : (0 : ℝ) ≤ (10 : ℝ) ^ (21 : ℕ) := by positivity
    linarith
  have hrow : pretDistSq (ellLin (fun _ => (1 : ℂ))) (costwist 0) (Nd : ℝ)
      ≤ (1 / 16) * Real.log (Real.log (Nd : ℝ)) := by
    rw [pretDistSq_ellLin_eq]
    have hzero : pretDistSq (fun _ => (1 : ℂ)) (costwist 0) (Nd : ℝ) = 0 := by
      unfold pretDistSq
      refine Finset.sum_eq_zero ?_
      intro q _
      have hc : costwist 0 q = 1 := by simp [costwist]
      rw [hc]
      norm_num
    rw [hzero]
    linarith
  intro x hx0 hx1 t₁' ht₁' hpock
  exact hC (fun _ => (1 : ℂ)) (fun _ _ => by simp) (s13BandP Nd) (s13BandQ Nd) (Nd : ℝ) x
    theta293 0 t₁' hX hLX theta293_pos theta293_lt_one_div_32.le hx0 hx1
    (s13CapGrid_P_low Nd) (s13CapGrid_Q_high Nd) (s13CapGrid_P_le_Q hμ hΛ)
    (by rw [abs_zero]; exact Nat.cast_nonneg Nd) ht₁' hrow hpock (hgate _ hX₀)

/-- `PocketSocket` holds at the point of `pocketSocket3_witness`: its box `|t₁'| ≤ N_d` sits
inside the `3N_d` box. -/
theorem pocketSocket_witness :
    ∃ Nd : ℕ, PocketSocket (fun _ => (1 : ℂ)) (s13BandP Nd) (s13BandQ Nd) (Nd : ℝ)
      theta293 0 := by
  obtain ⟨Nd, h3⟩ := pocketSocket3_witness
  refine ⟨Nd, fun x hx0 hx1 t₁' ht₁' hpock => h3 x hx0 hx1 t₁' ?_ hpock⟩
  have hX0 : (0 : ℝ) ≤ (Nd : ℝ) := Nat.cast_nonneg Nd
  linarith

/-- `PocketSocket3Gen` holds at `b ≡ 1`, at the point of `pocketSocket3_witness`:
`pretDistSq_dampDatum_eq` rewrites its pocket to the `ellLin (gxDatum 1 …)` slot. -/
theorem pocketSocket3Gen_witness :
    ∃ Nd : ℕ, PocketSocket3Gen (fun _ => (1 : ℂ)) (s13BandP Nd) (s13BandQ Nd) (Nd : ℝ)
      theta293 0 := by
  obtain ⟨Nd, h3⟩ := pocketSocket3_witness
  refine ⟨Nd, fun x hx0 hx1 t₁' ht₁' hpock => ?_⟩
  rw [pretDistSq_dampDatum_eq] at hpock
  exact h3 x hx0 hx1 t₁' ht₁' hpock

/-! ## The base-scale cap at the linear door -/

/-- `S16BaseScaleCapL_gk` holds at `M = 1`, `K = H₊`, at the flat regime of
`chowlaRegimeFlat_exists_param_head_gceil` (`A = 26`, `ε = 1/500`, `Hlo₀ = 0`, `g ≡ 1`): at
`M = 1` the two row floors agree, so the socket is the linear one and
`s16_baseScaleCapEnd_L_of_xceil` caps `loglog (A + s)` by `log H₊ + log 500 + 5`, which
`log 𝒫₂ / 24 = 2⁴⁵·2^{H₊}·log 2` exceeds. -/
theorem s16BaseScaleCapL_gk_witness :
    ∃ (R : ChowlaRegime) (K : ℕ), R.eps = 1 / 500 ∧ S16BaseScaleCapL_gk K R 1 := by
  obtain ⟨R, hReps, -, -, -, -, -, hx⟩ :=
    chowlaRegimeFlat_exists_param_head_gceil 26 le_rfl (1 / 500) (by norm_num) (by norm_num) 0
      (fun _ _ => 1) (by
        intro Hhi _
        simp only [Nat.cast_one, Real.log_one]
        positivity)
  have hEnd : S16BaseScaleCapEnd_L_gk R.toChowlaRegime 1 := by
    refine s16_baseScaleCapEnd_L_of_xceil ?_
    rw [hReps]
    exact hx
  have hfloor : doorRowFloorL 1 ≤ doorRowFloor 1 := by
    simp [doorRowFloorL, doorRowFloor, AdoorL, Adoor]
  refine ⟨R.toChowlaRegime, R.Hhi, hReps, ?_⟩
  intro H L q j A s hb
  have hbL : SocketBaseL R.toChowlaRegime 1 H L q j A s := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
    exact ⟨h1, h2, h3, h4, h5, h6, le_trans hfloor h7, h8⟩
  refine le_trans (hEnd H L q j A s hbL) ?_
  have hHhi : (4000000 : ℝ) ≤ ((R.Hhi : ℕ) : ℝ) := by
    have := le_trans R.hHlo_floor R.hHlohi
    exact_mod_cast this
  have hlogH : Real.log ((R.Hhi : ℕ) : ℝ) ≤ ((R.Hhi : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have heps : Real.log (1 / ((R.eps : ℚ) : ℝ)) ≤ 7 := by
    rw [hReps]
    push_cast
    rw [one_div_one_div]
    have h2 : Real.log (500 : ℝ) ≤ Real.log ((2 : ℝ) ^ (9 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith [Real.log_two_lt_d9]
  have hpow : ((R.Hhi : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ R.Hhi := by
    have := Nat.lt_two_pow_self (n := R.Hhi)
    exact_mod_cast this
  have hval : Real.log ((calP (AdoorL 1) (s13GK R.Hhi 1) 2 : ℕ) : ℝ) / 24
      = 2 ^ 45 * ((2 : ℝ) ^ R.Hhi * Real.log 2) := by
    rw [s16_logP2, AdoorL, s13GK]
    push_cast
    ring
  rw [hval]
  have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ R.Hhi := by positivity
  have hT : (2 : ℝ) ^ R.Hhi * 0.69 ≤ (2 : ℝ) ^ R.Hhi * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2 hT0
  linarith

/-! ## Two witnesses used (the vacuity gate's Tier B) -/

/-- `piLevel_witness` USED at `A = 1`: its one hypothesis, `0 < A`, holds there. The use shows
that the hypothesis is satisfiable, and nothing more. -/
theorem piLevel_witness_at : type_of% (piLevel_witness 1 one_pos) :=
  piLevel_witness 1 one_pos

/-- `analyticFrontier_witness` USED by its consumer `bounded_gaps_from_eh`. Its hypotheses
include `EH (1 / 2)`, which nothing in the corpus proves, so no point meets them all; this use
composes the witness into the theorem that reads `AnalyticFrontier`, and says nothing about
whether `EH (1 / 2)` holds. -/
theorem analyticFrontier_witness_at : BoundedGapsFromEH :=
  Salt.Maynard.bounded_gaps_from_eh analyticFrontier_witness

end Salt.MR

#audit_axioms Salt.MR.seqDiscrepancy_prime_le_maxDiscrepancy Salt.MR.piLevel_witness
  Salt.MR.logChowlaFailsAff_witness Salt.MR.chiRe_chi4C_of_three Salt.MR.chiRe_chi4C_of_one
  Salt.MR.chi4C_split Salt.MR.zz_le_one_of_lt Salt.MR.isERT3'_witness Salt.MR.isERTsw_witness
  Salt.MR.isTsw_witness Salt.MR.primeSupply_const_le_two_hundred
  Salt.MR.analyticFrontier_witness Salt.MR.pocketSocket3_witness Salt.MR.pocketSocket_witness
  Salt.MR.pocketSocket3Gen_witness Salt.MR.s16BaseScaleCapL_gk_witness
  Salt.MR.piLevel_witness_at Salt.MR.analyticFrontier_witness_at
