/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.ThmA2
import Salt.MR.PinFamily2
import Salt.MR.DoorRowCarriedW.Band
import Salt.MR.DoorRowCarriedW.Floors

/-!
# `A2Frame` is false wherever its box can be read (O114)

PURELY ADDITIVE: no landed declaration is touched.

`A2Frame.box` (`ThmA2`) asks `|t| + T*₂(Mt j, log Mt j) ≤ X` for every `|t| ≤ X` and every block
`j ∈ ramI (H₈₃ X θ₂₉₃) P Q`. At `t = X` that is `X + T*₂ ≤ X`, and `T*₂ > 0` at every natural
scale (`Tstar2_pos` for `Mt j ≥ 1`; at `Mt j = 0` the rpow conventions give `T*₂ = 1`). So the
frame has no inhabitant once `0 ≤ X` and the block window is nonempty
(`not_a2Frame_of_nonneg`).

The window is nonempty under the side conditions that `thm_a2'` and its four twins, and the ten
rows `a2Rows_of_capfree`, `a2Rows_of_cap` and their twins, state beside their `A2Frame` premises
(`exp 1 ≤ X`, `2 ≤ H₈₃ X θ₂₉₃`, `P₈₃ X θ₂₉₃ ≤ P`, `P ≤ Q`), so under them that premise is false
(`not_a2Frame_of_thmA2Side`); `not_a2Frame_w474` reads it at the `DoorRowCarried` point, at
every `h`.

The corpus already records the defect in prose (`CapFreeArm3`'s `A2Frame3` docstring,
`ThmA2Rows` §6, and the 2026-07-27 flag `TLGATES-SCOPE` R2), and the sibling `A2Frame3`, whose
box reads `≤ 3X`, is the satisfiable frame. These theorems put the defect in the kernel. They
add no inhabitant: `A2Frame` keeps its baseline row.
-/

namespace Salt.MR

/-- `T*₂(k, log k) > 0` at every natural `k`, including `k = 0`, where `log 0 = 0`,
`η₂(0) = 0^(-2/5) = 0` and `0^0 = 1`. -/
private lemma tstar2_natCast_pos (k : ℕ) : 0 < Tstar2 (k : ℝ) (Real.log (k : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    have he : eta2 (Real.log ((0 : ℕ) : ℝ)) = 0 := by
      rw [Nat.cast_zero, Real.log_zero]
      unfold eta2
      exact Real.zero_rpow (by norm_num)
    have ht : Tstar2 ((0 : ℕ) : ℝ) (Real.log ((0 : ℕ) : ℝ))
        = ypin2 (Real.log ((0 : ℕ) : ℝ)) := by
      unfold Tstar2
      rw [he, Real.rpow_zero, mul_one]
    rw [ht]
    exact ypin2_pos _
  · exact Tstar2_pos (by exact_mod_cast h0)

/-- `A2Frame` has no inhabitant at any `X ≥ 0` whose block window `ramI (H₈₃ X θ₂₉₃) P Q` is
nonempty: its `box` field at `t = X` asks `X + T*₂ ≤ X`. -/
theorem not_a2Frame_of_nonneg {g cf a : ℕ → ℂ} {N Xd P Q A G M Jb : ℕ} {Ms Mt kk : ℕ → ℕ}
    {H1 X h δ' VJ L η Cb Rrad EP2 cq T₀ : ℝ} (hX : 0 ≤ X)
    (hI : (ramI (H83 X theta293) P Q).Nonempty) :
    ¬ A2Frame g cf a N Xd P Q A G M Jb Ms Mt kk H1 X h δ' VJ L η Cb Rrad EP2 cq T₀ := by
  intro F
  obtain ⟨j, hj⟩ := hI
  have hbox := F.box j hj X (le_of_eq (abs_of_nonneg hX))
  rw [abs_of_nonneg hX] at hbox
  have hpos := tstar2_natCast_pos (Mt j)
  linarith

/-- The block window `ramI H P Q` is nonempty once `0 ≤ H`, `0 < P` and `P ≤ Q`: it contains
its own bottom `⌊H log P⌋₊`. -/
theorem ramI_nonempty_of_le {H : ℝ} {P Q : ℕ} (hH : 0 ≤ H) (hP : 0 < (P : ℝ)) (hPQ : P ≤ Q) :
    (ramI H P Q).Nonempty := by
  refine ⟨⌊H * Real.log (P : ℝ)⌋₊, ?_⟩
  unfold ramI
  refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hP (by exact_mod_cast hPQ)) hH

/-- `A2Frame` is false under the side conditions that `thm_a2'`, its four siblings and the ten
rows `a2Rows_of_*` state: `exp 1 ≤ X`, `2 ≤ H₈₃ X θ₂₉₃`, `P₈₃ X θ₂₉₃ ≤ P` and `P ≤ Q`. -/
theorem not_a2Frame_of_thmA2Side {g cf a : ℕ → ℂ} {N Xd P Q A G M Jb : ℕ} {Ms Mt kk : ℕ → ℕ}
    {H1 X h δ' VJ L η Cb Rrad EP2 cq T₀ : ℝ} (hX : Real.exp 1 ≤ X)
    (hH : 2 ≤ H83 X theta293) (hP : P83 X theta293 ≤ (P : ℝ)) (hPQ : P ≤ Q) :
    ¬ A2Frame g cf a N Xd P Q A G M Jb Ms Mt kk H1 X h δ' VJ L η Cb Rrad EP2 cq T₀ := by
  have hP83 : 0 < P83 X theta293 := Real.exp_pos _
  exact not_a2Frame_of_nonneg (le_trans (Real.exp_pos 1).le hX)
    (ramI_nonempty_of_le (by linarith) (lt_of_lt_of_le hP83 hP) hPQ)

/-- `A2Frame` has no inhabitant at the `DoorRowCarried` point `X = X_d = w474Xd`, `P = wP`,
`Q = wQ`, at every `h` and every other argument: the point meets the side conditions of
`not_a2Frame_of_thmA2Side` (`w474_c03`, `w474_c25`, `w474_c20`, `w474_c22`). -/
theorem not_a2Frame_w474 (g cf a : ℕ → ℂ) (N Xd A G M Jb : ℕ) (Ms Mt kk : ℕ → ℕ)
    (H1 h δ' VJ L η Cb Rrad EP2 cq T₀ : ℝ) :
    ¬ A2Frame g cf a N Xd wP wQ A G M Jb Ms Mt kk H1 (w474Xd : ℝ) h δ' VJ L η Cb Rrad EP2 cq
      T₀ :=
  not_a2Frame_of_thmA2Side
    (le_trans (Real.exp_le_exp.mpr (Real.one_le_exp zero_le_one)) w474_c03) w474_c25 w474_c20
    w474_c22

end Salt.MR

#audit_axioms Salt.MR.not_a2Frame_of_nonneg Salt.MR.ramI_nonempty_of_le
  Salt.MR.not_a2Frame_of_thmA2Side Salt.MR.not_a2Frame_w474
