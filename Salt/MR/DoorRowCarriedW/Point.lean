/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.M4DoorClose
import Salt.MR.S13CapGrid
import Salt.MR.S13FramesA
import Salt.MR.CofactorBulk
import Salt.MR.RegisterInhabit
import Salt.MR.FrameWitness
import Salt.MR.RegisterRepair
import Salt.MR.PinFamily
import Salt.MR.GradeConst
import Salt.MR.CofactorSupply
import Salt.MR.M4Band
import Salt.MR.T0Band
import Salt.Mertens.Third
import Salt.MR.ThmA2
import Salt.MR.VkTwistClose
import Salt.MR.M4RowSupply
import Salt.MR.USetGradedPrice
import Salt.MR.SieveGlue

/-!
# The witness point for `DoorRowCarried` (O114): its defs and its scale

The point: the door `M = 2^(2^115)`, the block `X_d = 2^(2^(2^150))`, `j = 0`, `q = 1`, the trivial
character, and every free outer constant `0` except `cq`, which is the K6 gate's own value at the
point (`wcq > 0`, so that gate holds with equality). The inner choices are the defs `w…` below.
-/

noncomputable section

open scoped BigOperators

namespace Salt.MR

open Salt.Entropy.Chowla

/-- The door of the witness point. -/
def w474M : ℕ := 2 ^ (2 ^ 115)
/-- The block of the witness point. -/
def w474Xd : ℕ := 2 ^ (2 ^ (2 ^ 150))
/-- The character of the witness point (`q = 1`). -/
def w474χ : DirichletCharacter ℂ 1 := 1

def wX : ℝ := (w474Xd : ℝ)
def wh : ℝ := 1
def wL : ℝ := Real.log wX
def wP : ℕ := s13BandP w474Xd
def wQ : ℕ := s13BandQ w474Xd - 1
def wMt : ℕ → ℕ := witMt (H83 wX theta293) w474Xd
def wKk : ℕ → ℕ := witKk (H83 wX theta293) w474Xd
def wDd : ℕ → ℕ := fun _ => ⌈Real.log wX⌉₊
def wXa : ℕ → ℝ := fun v => ramRbot (H83 wX theta293) w474Xd v
def wδ : ℝ := (Real.log wX) ^ (-(3 : ℝ))
def wV : ℝ := (Real.log wX) ^ (3 : ℝ)
def wVJ : ℝ := Real.exp (mrAlpha (1 / 12) 2
    * Real.log ((calQK (Adoor w474M) (3072 * w474M) w474M 2 : ℕ) : ℝ))
def wCb : ℝ := Classical.choose exists_shortIntervalDatum
def wkmin : ℝ := Real.exp ((1 - 1 / Real.log (Real.log wX)) * Real.log wX)
def wYmax : ℝ := wX
def wε : ℝ := theta293 - 1 / 500
def wI : ℝ := ∫ t in (-(seamT0 wX))..(seamT0 wX),
    ‖dpolyA (winCutH w474Xd (doorChiCoeff w474χ w474M)) (seamS0 (2 * w474Xd) wX) t‖ ^ 2
def wC₁ : ℝ := Real.sqrt wI
def wM₀ : ℝ := 0
def wcq : ℝ := 420 * wL * wL ^ ((3 : ℝ) / 4) * (Real.log wL) ^ 5 / (Real.log (wP : ℝ)) ^ 2
def wcg : ℝ := 1 / Real.exp 1
def wcW : ℝ := 1 / Real.exp 1
def wSW : ℝ := cofkRSconst wCb * (Real.log wX) ^ (-rho293)
def wRbar0 : ℝ := cofkRConst wCb * (Real.log wX) ^ (-rho293)
def wDmask : ℝ := ∑ i ∈ Finset.Icc 1 2,
    ∑ p ∈ blockWindowPrimes (calP (Adoor w474M) (3072 * w474M) i)
      (calQK (Adoor w474M) (3072 * w474M) w474M i) wX, (1 : ℝ) / (p : ℝ)

/-- The grade of the witness point: the envelope's own left side. -/
def wB : ℝ := 8448 * wC₁ ^ 2 * Real.exp (-(1 / Real.exp 1) * wM₀) + 1787702400 * a2Level1 w474M +
    188133 * (Real.log wX) ^ (-(1 : ℝ) / 500) + 304128 * ballSupC ^ 2 * ((Real.log wX) ^ (-(43 : ℝ)
    / 45) * (1 + Real.log (Real.log wX)) ^ 2) + 6315000 / wh

/-! ## The scale of the point (the interface every conjunct file reads)

TOWER HAZARD: never compare `w474Xd` (or `2 ^ (2 ^ 150)`) with a non-identical term. Everything
goes through lemmas generic in the exponent `k`, instantiated only by structural unification. -/

/-- The wrapper that lets `w474Xd` meet `2 ^ k` by `rfl` without the kernel reducing `2 ^ …`. -/
def w474_pow (k : ℕ) : ℕ := 2 ^ k

theorem w474_Xd_eq : w474Xd = w474_pow (2 ^ (2 ^ 150)) := rfl

theorem w474_pow_pos (k : ℕ) : 0 < w474_pow k := by
  unfold w474_pow; positivity

theorem w474_log_pow (k : ℕ) :
    Real.log ((w474_pow k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
  unfold w474_pow
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- `log X_d = 2^(2^150) · log 2`. -/
theorem w474_logX : Real.log wX = ((2 ^ (2 ^ 150) : ℕ) : ℝ) * Real.log 2 := by
  rw [wX, w474_Xd_eq]
  exact w474_log_pow (2 ^ (2 ^ 150))

/-- `log(2^k · log 2) = k · log 2 + log log 2`, generic in `k`. -/
theorem w474_loglog_pow (k : ℕ) :
    Real.log (((2 ^ k : ℕ) : ℝ) * Real.log 2)
      = (k : ℝ) * Real.log 2 + Real.log (Real.log 2) := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rw [Real.log_mul hpos.ne' hl2.ne', Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- `Λ = 2^150 · log 2 + log log 2`. -/
theorem w474_Λ_eq : Real.log (Real.log wX)
    = ((2 ^ 150 : ℕ) : ℝ) * Real.log 2 + Real.log (Real.log 2) := by
  rw [w474_logX]
  exact w474_loglog_pow (2 ^ 150)

/-- `−1 ≤ log log 2 < 0`. -/
theorem w474_loglog2 : -1 ≤ Real.log (Real.log 2) ∧ Real.log (Real.log 2) < 0 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hl2 : (0 : ℝ) < Real.log 2 := by linarith
  constructor
  · have hle : Real.log 2⁻¹ ≤ Real.log (Real.log 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_inv] at hle
    linarith
  · exact Real.log_neg hl2 (by linarith)

theorem w474_two150 :
    ((2 ^ 150 : ℕ) : ℝ) = 1427247692705959881058285969449495136382746624 := by
  norm_num

theorem w474_Λ_lo : (9 : ℝ) * 10 ^ 44 ≤ Real.log (Real.log wX) := by
  rw [w474_Λ_eq, w474_two150]
  have h1 := Real.log_two_gt_d9
  obtain ⟨h3, -⟩ := w474_loglog2
  have key : (9 : ℝ) * 10 ^ 44
      ≤ 1427247692705959881058285969449495136382746624 * 0.6931471803 - 1 := by norm_num
  linarith

theorem w474_Λ_hi : Real.log (Real.log wX) ≤ (10 : ℝ) ^ 45 := by
  rw [w474_Λ_eq, w474_two150]
  have h1 := Real.log_two_lt_d9
  obtain ⟨-, h3⟩ := w474_loglog2
  have key : 1427247692705959881058285969449495136382746624 * 0.6931471808
      ≤ (10 : ℝ) ^ 45 := by norm_num
  linarith

end Salt.MR
