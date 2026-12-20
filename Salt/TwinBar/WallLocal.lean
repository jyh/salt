/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.TwinBar.WallUnconditional
import Salt.TwinBar.WallCorr

/-!
# The effective parity wall, with tolerance asked at ONE level

`parity_wall_effective` (Wall.lean) and `parity_wall_unconditional` (WallUnconditional.lean)
assume that the certificate `Φ` is `SieveAgree`-tolerant at EVERY level `D` and budget `B`. That
is too much to ask. At level `0` the Rosser remainder is an empty sum, so every sieve agrees with
the same sieve carrying zero weights, whose sifted sum is `0`. The hypotheses therefore force
`Φ s ≤ 0` at every sieve `s` (`tolerant_every_level_nonpos`), and the bound, whose right side is
nonnegative, follows with no analytic input (`parity_wall_every_level_elementary`). Those theorems
are true, and they say nothing about a certificate that certifies something. The same holds for
`SieveAgreeCorr`-tolerance at every level and both budgets (WallCorr.lean):
`tolerant_corr_every_level_nonpos`.

The proof of `parity_wall_effective` uses tolerance at one pair `(D, B)` only: level `⌊√x⌋` and
the budget the witness pair meets there. This file states the wall with that hypothesis.

* `parity_wall_effective_local`: the cap under `LambdaSummatory A`, the constants before `Φ`.
* `parity_wall_unconditional_local`: the same with `LambdaSummatory A` discharged. This is the
  form to cite, with `A > 2` (below).
* `exists_local_certificate_pos`: the control. At one level `D ≥ 2` a certificate can be tolerant
  at every budget, valid at every sieve, and positive at one, so the hypotheses of the local form
  do not force `Φ ≤ 0`.
* `exists_local_certificate_pos_at_sMinus`: the control at the sieve the cap speaks of. At any
  level and budget `B > 0`, `phiClamp B s = min s.siftedSum (2B)` is tolerant, valid at every
  sieve, and positive at `sMinus x` for `x ≥ 4`. Where `2B ≤ (sMinus x).siftedSum` it equals `2B`,
  within `2` of the cap `2 + 2B`: the cap is attained within `2`, so the local form is sharp for
  its class of certificates.

What the local form says: tolerance at budget `B` certifies at most `2 + 2B` at `sMinus x`. The
sifted sum there is `2(π(x) − π(⌊√x⌋))` (the survivors are `1`, of weight `0`, and the primes in
`(⌊√x⌋, x]`, of weight `2`; not stated in Lean here), and `B = ⌊√x⌋ + C·x·(1 + log x)/(log x)^A`
is of order `x/(log x)^(A−1)`. So the cap is guaranteed below the prime count only for `A > 2`:
cite the local form with `A > 2`. `phiClamp` is not a sieve-shaped certificate; whether one comes
near the cap is `phiLowerR`'s question.

What the local form does not say: it caps `Φ` at the one sieve `sMinus x`, and it is not a
statement about twin primes.
-/

open Finset

namespace Salt.TwinBar

/-! ## Why tolerance at every level is too much -/

/-- `s` with every weight zero: the same `prodPrimes`, `nu` and `totalMass`. -/
noncomputable def zeroWeights (s : BoundingSieve) : BoundingSieve :=
  { s with weights := fun _ => 0, weights_nonneg := fun _ => le_rfl }

/-- At level `0` the Rosser remainder is an empty sum. -/
theorem rosserRemainder_level_zero (s : BoundingSieve) :
    Salt.Chen.rosserRemainder s ((0 : ℕ) : ℝ) = 0 := by
  unfold Salt.Chen.rosserRemainder
  refine Finset.sum_eq_zero fun d _ => if_neg ?_
  exact not_lt.mpr (by push_cast; exact Nat.cast_nonneg d)

/-- **Tolerance at every level and budget makes a certificate nonpositive at EVERY sieve.** These
are the two hypotheses on `Φ` of `parity_wall_effective` and `parity_wall_unconditional`; only
`(D, B) = (0, 0)` is used. -/
theorem tolerant_every_level_nonpos (Φ : BoundingSieve → ℝ)
    (htol : ∀ (D : ℕ) (B : ℝ), ∀ s t, SieveAgree s t D B → |Φ s - Φ t| ≤ 2 * B)
    (hcert : ∀ s, Φ s ≤ s.siftedSum) (s : BoundingSieve) : Φ s ≤ 0 := by
  have hag : SieveAgree s (zeroWeights s) 0 0 :=
    ⟨rfl, rfl, rfl, (rosserRemainder_level_zero s).le, (rosserRemainder_level_zero _).le⟩
  have h := (abs_le.mp (htol 0 0 s (zeroWeights s) hag)).2
  have h2 : (zeroWeights s).siftedSum = 0 := by simp [BoundingSieve.siftedSum, zeroWeights]
  have h3 := hcert (zeroWeights s)
  rw [h2] at h3
  linarith

/-- The conclusion of `parity_wall_unconditional` from its own two hypotheses on `Φ`, at any `A`
and with no analytic input: no `LambdaSummatory` and no `MmuRate`. -/
theorem parity_wall_every_level_elementary (A : ℝ) (Φ : BoundingSieve → ℝ)
    (htol : ∀ (D : ℕ) (B : ℝ), ∀ s t, SieveAgree s t D B → |Φ s - Φ t| ≤ 2 * B)
    (hcert : ∀ s, Φ s ≤ s.siftedSum) :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
      Φ (sMinus x)
        ≤ 2 + 2 * ((Nat.sqrt x : ℝ) + C * x * (1 + Real.log x) / (Real.log x) ^ A) := by
  refine ⟨1, 1, one_pos, fun x _ => (tolerant_every_level_nonpos Φ htol hcert _).trans ?_⟩
  have hlog : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  positivity

/-- **The same collapse at correlation granularity.** `SieveAgreeCorr`-tolerance at every level
and both budgets, the hypothesis of `parity_wall_corr_stable` (WallCorr.lean), gives
`SieveAgree`-tolerance at every level by taking `B₂ := |corr2 s − corr2 t|`, so it too makes a
valid certificate nonpositive at every sieve. -/
theorem tolerant_corr_every_level_nonpos (Φ : BoundingSieve → ℝ)
    (htol : ∀ (D : ℕ) (B B₂ : ℝ), ∀ s t, SieveAgreeCorr s t D B B₂ → |Φ s - Φ t| ≤ 2 * B)
    (hcert : ∀ s, Φ s ≤ s.siftedSum) (s : BoundingSieve) : Φ s ≤ 0 :=
  tolerant_every_level_nonpos Φ
    (fun D B s t h => htol D B |corr2 s - corr2 t| s t ⟨h, le_rfl⟩) hcert s

/-! ## The wall at one level -/

/-- **The effective parity wall, tolerance at one level.** Under `LambdaSummatory A` there are a
constant `C` and a threshold `x₀`, chosen before the certificate, such that for `x ≥ x₀` every `Φ`
that is `SieveAgree`-tolerant at level `⌊√x⌋` and budget `B = ⌊√x⌋ + C·x·(1 + log x)/(log x)^A`,
and is a lower bound for the sifted sum at every sieve, satisfies `Φ (sMinus x) ≤ 2 + 2B`. The
proof is `parity_wall_effective`'s. -/
theorem parity_wall_effective_local (A : ℝ) (hA : 0 < A) (hLS : LambdaSummatory A) :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x → ∀ Φ : BoundingSieve → ℝ,
      (∀ s t, SieveAgree s t (Nat.sqrt x)
          ((Nat.sqrt x : ℝ) + C * x * (1 + Real.log x) / (Real.log x) ^ A) →
        |Φ s - Φ t| ≤ 2 * ((Nat.sqrt x : ℝ) + C * x * (1 + Real.log x) / (Real.log x) ^ A)) →
      (∀ s, Φ s ≤ s.siftedSum) →
      Φ (sMinus x)
        ≤ 2 + 2 * ((Nat.sqrt x : ℝ) + C * x * (1 + Real.log x) / (Real.log x) ^ A) := by
  obtain ⟨cLam, nLam, hcLam, hbd⟩ := hLS
  refine ⟨cLam * (4 : ℝ) ^ A, max 16 (nLam ^ 2), by positivity, ?_⟩
  intro x hx Φ htol hcert
  have hx16 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxl : nLam ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hplus := witness_rosserRemainder_le hA hcLam hbd x hx16 hxl (sPlus x)
    (sPlus_prodPrimes x) (sPlus_rem_bound x)
  have hminus := witness_rosserRemainder_le hA hcLam hbd x hx16 hxl (sMinus x)
    (sMinus_prodPrimes x) (sMinus_rem_bound x)
  exact parity_wall x (by omega) (Nat.sqrt x) _ hplus hminus Φ htol hcert

/-- **The effective parity wall, tolerance at one level, with no analytic hypothesis left**:
`parity_wall_effective_local` with `LambdaSummatory A` discharged by `lambdaSummatory_holds`.
Cite it with `A > 2`: below that the cap `2 + 2B` need not be under the prime count, and
`exists_local_certificate_pos_at_sMinus` shows the cap is attained within `2`. -/
theorem parity_wall_unconditional_local (A : ℝ) (hA : 0 < A) :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x → ∀ Φ : BoundingSieve → ℝ,
      (∀ s t, SieveAgree s t (Nat.sqrt x)
          ((Nat.sqrt x : ℝ) + C * x * (1 + Real.log x) / (Real.log x) ^ A) →
        |Φ s - Φ t| ≤ 2 * ((Nat.sqrt x : ℝ) + C * x * (1 + Real.log x) / (Real.log x) ^ A)) →
      (∀ s, Φ s ≤ s.siftedSum) →
      Φ (sMinus x)
        ≤ 2 + 2 * ((Nat.sqrt x : ℝ) + C * x * (1 + Real.log x) / (Real.log x) ^ A) :=
  parity_wall_effective_local A hA (lambdaSummatory_holds A hA)

/-! ## The control: the local hypotheses do not force `Φ ≤ 0` -/

/-- A certificate that reads only sieves with nothing to sift: there it is the total mass less the
Rosser remainder at level `D`, and elsewhere it is `0`. -/
noncomputable def phiUnsifted (D : ℕ) (s : BoundingSieve) : ℝ :=
  if s.prodPrimes = 1 then s.totalMass - Salt.Chen.rosserRemainder s (D : ℝ) else 0

/-- `phiUnsifted D` is tolerant at level `D`, at every budget. -/
theorem phiUnsifted_tolerant (D : ℕ) (s t : BoundingSieve) (B : ℝ) (h : SieveAgree s t D B) :
    |phiUnsifted D s - phiUnsifted D t| ≤ 2 * B := by
  obtain ⟨hpp, -, htm, hrs, hrt⟩ := h
  have hns := rosserRemainder_nonneg s (D : ℝ)
  have hnt := rosserRemainder_nonneg t (D : ℝ)
  unfold phiUnsifted
  rw [hpp, htm]
  split_ifs
  · rw [abs_le]
    constructor <;> linarith
  · rw [sub_zero, abs_zero]
    linarith

/-- `phiUnsifted D` is a lower bound for the sifted sum at every sieve, for `D ≥ 2`: level `2`
already counts the remainder at `d = 1`, the only one a sieve with nothing to sift has. -/
theorem phiUnsifted_certificate {D : ℕ} (hD : 2 ≤ D) (s : BoundingSieve) :
    phiUnsifted D s ≤ s.siftedSum := by
  unfold phiUnsifted
  split_ifs with h1
  · have hlt : ((1 : ℕ) : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 1 < D)
    have hR : Salt.Chen.rosserRemainder s (D : ℝ) = |s.rem 1| := by
      unfold Salt.Chen.rosserRemainder
      rw [h1, Nat.divisors_one, Finset.sum_singleton, if_pos hlt]
    have hsift : s.siftedSum = s.multSum 1 := by
      simp [BoundingSieve.siftedSum, BoundingSieve.multSum, h1]
    have hmain := s.multSum_eq_main_err 1
    rw [s.nu_mult.map_one, one_mul] at hmain
    have := neg_abs_le (s.rem 1)
    rw [hR, hsift, hmain]
    linarith
  · unfold BoundingSieve.siftedSum
    refine Finset.sum_nonneg fun n _ => ?_
    split_ifs
    · exact s.weights_nonneg n
    · exact le_rfl

/-- The sieve with the one element `1`, weight `1`, and nothing to sift. -/
noncomputable def unitSieve : BoundingSieve where
  support := {1}
  prodPrimes := 1
  prodPrimes_squarefree := squarefree_one
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := 1
  nu := nuDiv
  nu_mult := nuDiv_mult
  nu_pos_of_prime := fun p hp _ => nuDiv_pos_of_prime p hp
  nu_lt_one_of_prime := fun p hp _ => nuDiv_lt_one_of_prime p hp

/-- `phiUnsifted D` is `1` at the one-element sieve, whose remainder is `0`. -/
theorem phiUnsifted_unitSieve (D : ℕ) : phiUnsifted D unitSieve = 1 := by
  have hrem : unitSieve.rem 1 = 0 := by
    have hnu : unitSieve.nu 1 = 1 := unitSieve.nu_mult.map_one
    rw [BoundingSieve.rem, hnu]
    simp [BoundingSieve.multSum, unitSieve]
  have hP : unitSieve.prodPrimes = 1 := rfl
  unfold phiUnsifted Salt.Chen.rosserRemainder
  rw [if_pos hP, hP, Nat.divisors_one, Finset.sum_singleton, hrem, abs_zero, ite_self, sub_zero]
  rfl

/-- **The control.** At one level `D ≥ 2` there is a certificate that is tolerant at every budget,
is valid at every sieve, and is positive at one. So tolerance at one level, unlike tolerance at
every level (`tolerant_every_level_nonpos`), leaves certificates that certify something. -/
theorem exists_local_certificate_pos (D : ℕ) (hD : 2 ≤ D) :
    ∃ Φ : BoundingSieve → ℝ,
      (∀ s t (B : ℝ), SieveAgree s t D B → |Φ s - Φ t| ≤ 2 * B) ∧
      (∀ s, Φ s ≤ s.siftedSum) ∧ ∃ s, 0 < Φ s :=
  ⟨phiUnsifted D, phiUnsifted_tolerant D, phiUnsifted_certificate hD, unitSieve,
    by rw [phiUnsifted_unitSieve]; exact one_pos⟩

/-! ## The control at `sMinus x`: the cap is attained within `2` -/

/-- The sifted sum of a sieve is nonnegative: its weights are. -/
theorem siftedSum_nonneg (s : BoundingSieve) : 0 ≤ s.siftedSum := by
  unfold BoundingSieve.siftedSum
  refine Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · exact s.weights_nonneg n
  · exact le_rfl

/-- The sifted sum clamped at `2B`. -/
noncomputable def phiClamp (B : ℝ) (s : BoundingSieve) : ℝ := min s.siftedSum (2 * B)

/-- `phiClamp B` is tolerant at budget `B` between ANY two sieves: both values lie in `[0, 2B]`. -/
theorem phiClamp_tolerant (B : ℝ) (hB : 0 ≤ B) (s t : BoundingSieve) :
    |phiClamp B s - phiClamp B t| ≤ 2 * B := by
  unfold phiClamp
  have h1 := min_le_right s.siftedSum (2 * B)
  have h2 := min_le_right t.siftedSum (2 * B)
  have h3 : 0 ≤ min s.siftedSum (2 * B) := le_min (siftedSum_nonneg s) (by linarith)
  have h4 : 0 ≤ min t.siftedSum (2 * B) := le_min (siftedSum_nonneg t) (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- `phiClamp B` is a lower bound for the sifted sum at every sieve. -/
theorem phiClamp_certificate (B : ℝ) (s : BoundingSieve) : phiClamp B s ≤ s.siftedSum :=
  min_le_left _ _

/-- The sifted sum at `sMinus x` is positive for `x ≥ 4`: a Bertrand prime `p` in
`(⌊√x⌋, 2⌊√x⌋]` lies in `[1, x]`, is coprime to the primorial of `⌊√x⌋`, and has weight
`1 − λ(p) = 2`. -/
theorem sMinus_siftedSum_pos (x : ℕ) (hx : 4 ≤ x) : 0 < (sMinus x).siftedSum := by
  set m := Nat.sqrt x with hm
  have hm2 : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hmm : m * m ≤ x := Nat.sqrt_le x
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hpx : p ≤ x := by nlinarith
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hmem : p ∈ (sMinus x).support := by
    change p ∈ Finset.Icc 1 x
    exact Finset.mem_Icc.mpr ⟨hp1, hpx⟩
  have hcop : Nat.Coprime (sMinus x).prodPrimes p := by
    change Nat.Coprime (primorial m) p
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_)
    rw [hp.dvd_primorial_iff]
    omega
  have hterm : (if Nat.Coprime (sMinus x).prodPrimes p then (sMinus x).weights p else 0) = 2 := by
    rw [if_pos hcop]
    change 1 - (ArithmeticFunction.liouville p : ℝ) = 2
    rw [liouville_real_prime hp]
    norm_num
  have hle := Finset.single_le_sum
    (f := fun n => if Nat.Coprime (sMinus x).prodPrimes n then (sMinus x).weights n else 0)
    (fun n _ => by
      split_ifs
      · exact (sMinus x).weights_nonneg n
      · exact le_rfl) hmem
  have hsum : (sMinus x).siftedSum
      = ∑ n ∈ (sMinus x).support,
          (if Nat.Coprime (sMinus x).prodPrimes n then (sMinus x).weights n else 0) := rfl
  rw [hsum]
  linarith

/-- **The control at `sMinus x`.** At any level `D` and any budget `B > 0` there is a certificate
tolerant there, valid at every sieve, and positive at `sMinus x` (`x ≥ 4`), where it equals
`min (sMinus x).siftedSum (2B)`. Where `2B ≤ (sMinus x).siftedSum` that is `2B`, within `2` of
the cap `2 + 2B` of `parity_wall_unconditional_local`: the cap is attained within `2`. (The
control is from math's read of salt #1017.) -/
theorem exists_local_certificate_pos_at_sMinus (D : ℕ) (B : ℝ) (hB : 0 < B) (x : ℕ)
    (hx : 4 ≤ x) :
    ∃ Φ : BoundingSieve → ℝ,
      (∀ s t, SieveAgree s t D B → |Φ s - Φ t| ≤ 2 * B) ∧
      (∀ s, Φ s ≤ s.siftedSum) ∧ 0 < Φ (sMinus x) ∧
      Φ (sMinus x) = min (sMinus x).siftedSum (2 * B) :=
  ⟨phiClamp B, fun s t _ => phiClamp_tolerant B hB.le s t, phiClamp_certificate B,
    lt_min (sMinus_siftedSum_pos x hx) (by linarith), rfl⟩

/-! ## Each terminal theorem used at a point (the vacuity gate's Tier B) -/

/-- `parity_wall_unconditional_local` USED at `A = 3` on `phiUnsifted ⌊√x⌋`, a certificate that is
positive at some sieve: both hypotheses on `Φ` hold together at every `x ≥ 4`. At `sMinus x`
itself this certificate is `0`, so the use shows that the hypotheses are met, and nothing about
the cap's size. -/
theorem parity_wall_unconditional_local_at :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
      phiUnsifted (Nat.sqrt x) (sMinus x)
        ≤ 2 + 2 * ((Nat.sqrt x : ℝ) + C * x * (1 + Real.log x) / (Real.log x) ^ (3 : ℝ)) := by
  obtain ⟨C, x₀, hC, h⟩ := parity_wall_unconditional_local 3 three_pos
  refine ⟨C, max x₀ 4, hC, fun x hx => h x ((le_max_left _ _).trans hx) _ ?_ ?_⟩
  · exact fun s t => phiUnsifted_tolerant _ s t _
  · have h2 : 2 ≤ Nat.sqrt x := Nat.le_sqrt.mpr ((le_max_right x₀ 4).trans hx)
    exact phiUnsifted_certificate h2

/-- `exists_local_certificate_pos` USED at `D = 2`, the least level it covers. -/
theorem exists_local_certificate_pos_at : type_of% (exists_local_certificate_pos 2 le_rfl) :=
  exists_local_certificate_pos 2 le_rfl

/-- `parity_wall_every_level_elementary` USED at `A = 3` on the zero certificate. Its hypotheses
hold together, and by `tolerant_every_level_nonpos` only for certificates that are `≤ 0`. -/
theorem parity_wall_every_level_elementary_at :
    ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
      (0 : ℝ)
        ≤ 2 + 2 * ((Nat.sqrt x : ℝ) + C * x * (1 + Real.log x) / (Real.log x) ^ (3 : ℝ)) :=
  parity_wall_every_level_elementary 3 (fun _ => 0)
    (fun D B s t h => by
      rw [sub_zero, abs_zero]
      have := (rosserRemainder_nonneg s (D : ℝ)).trans h.2.2.2.1
      linarith)
    (fun s => by
      unfold BoundingSieve.siftedSum
      refine Finset.sum_nonneg fun n _ => ?_
      split_ifs
      · exact s.weights_nonneg n
      · exact le_rfl)

/-- `exists_local_certificate_pos_at_sMinus` USED at `D = 2`, `B = 1`, `x = 4`. -/
theorem exists_local_certificate_pos_at_sMinus_at :
    type_of% (exists_local_certificate_pos_at_sMinus 2 1 one_pos 4 le_rfl) :=
  exists_local_certificate_pos_at_sMinus 2 1 one_pos 4 le_rfl

/-- `tolerant_corr_every_level_nonpos` USED on the zero certificate at `unitSieve`. Its hypotheses
hold together, and by the theorem only for certificates that are `≤ 0`. -/
theorem tolerant_corr_every_level_nonpos_at : (fun _ : BoundingSieve => (0 : ℝ)) unitSieve ≤ 0 :=
  tolerant_corr_every_level_nonpos (fun _ => 0)
    (fun D B _ s _ h => by
      rw [sub_zero, abs_zero]
      have := (rosserRemainder_nonneg s (D : ℝ)).trans h.1.2.2.2.1
      linarith)
    siftedSum_nonneg unitSieve

end Salt.TwinBar

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.TwinBar.tolerant_every_level_nonpos
  Salt.TwinBar.parity_wall_every_level_elementary
  Salt.TwinBar.parity_wall_effective_local
  Salt.TwinBar.parity_wall_unconditional_local
  Salt.TwinBar.phiUnsifted_tolerant
  Salt.TwinBar.phiUnsifted_certificate
  Salt.TwinBar.phiUnsifted_unitSieve
  Salt.TwinBar.exists_local_certificate_pos
  Salt.TwinBar.parity_wall_unconditional_local_at
  Salt.TwinBar.exists_local_certificate_pos_at
  Salt.TwinBar.parity_wall_every_level_elementary_at
  Salt.TwinBar.tolerant_corr_every_level_nonpos
  Salt.TwinBar.siftedSum_nonneg
  Salt.TwinBar.phiClamp_tolerant
  Salt.TwinBar.phiClamp_certificate
  Salt.TwinBar.sMinus_siftedSum_pos
  Salt.TwinBar.exists_local_certificate_pos_at_sMinus
  Salt.TwinBar.exists_local_certificate_pos_at_sMinus_at
  Salt.TwinBar.tolerant_corr_every_level_nonpos_at
