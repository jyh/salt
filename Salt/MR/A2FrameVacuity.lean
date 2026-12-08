/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Tactic.AuditAxioms
import Salt.MR.ThmA2
import Salt.MR.PinFamily2
import Salt.MR.DoorCapBasePerBlockW

/-!
# `A2Frame` is false wherever its box can be read (O114)

PURELY ADDITIVE: no landed declaration is touched.

`A2Frame.box` (`ThmA2`) asks `|t| + T*₂(Mt j, log Mt j) ≤ X` for every `|t| ≤ X` and every block
`j ∈ ramI (H₈₃ X θ₂₉₃) P Q`. At `t = X` that is `X + T*₂ ≤ X`, and `T*₂ > 0` at every natural
scale (`Tstar2_pos` for `Mt j ≥ 1`; at `Mt j = 0` the rpow conventions give `T*₂ = 1`). So the
frame has no inhabitant once `0 ≤ X` and the block window is nonempty
(`not_a2Frame_of_nonneg`), in particular at the `DoorRowCarried` point at every `h`
(`not_a2Frame_w474`, from `capw_ramI_nonempty`).

The corpus already records the defect in prose (`CapFreeArm3`'s `A2Frame3` docstring and
`ThmA2Rows` §6, flags `TLGATES-SCOPE` R2), and the sibling `A2Frame3`, whose box reads `≤ 3X`,
replaced it as the satisfiable frame. These two theorems put the defect in the kernel. They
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

/-- `A2Frame` has no inhabitant at the `DoorRowCarried` point `X = X_d = w474Xd`, `P = wP`,
`Q = wQ`, at every `h` and every other argument (the window is `capw_ramI_nonempty`). -/
theorem not_a2Frame_w474 (g cf a : ℕ → ℂ) (N Xd A G M Jb : ℕ) (Ms Mt kk : ℕ → ℕ)
    (H1 h δ' VJ L η Cb Rrad EP2 cq T₀ : ℝ) :
    ¬ A2Frame g cf a N Xd wP wQ A G M Jb Ms Mt kk H1 (w474Xd : ℝ) h δ' VJ L η Cb Rrad EP2 cq
      T₀ :=
  not_a2Frame_of_nonneg (Nat.cast_nonneg _) capw_ramI_nonempty

end Salt.MR

#audit_axioms Salt.MR.not_a2Frame_of_nonneg Salt.MR.not_a2Frame_w474
