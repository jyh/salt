/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.Twelve.FstarNorm

/-!
# Rung 4a — R1a: positivity of `Jcal m Fstar1` (`Salt/Twelve/JcalPos.lean`)

The ℓ¹-normalized certificate `Fstar1` (`Salt.Twelve.FstarNorm`) transports the
per-`m` sieve moment `Jcal m Fstar` by the positive scale factor
`(Qabs Fstar)⁻²`: since `Qabs Fstar = 1227` (`Qabs_Fstar_eq`) and
`Jcal m Fstar = 191881/119750400` for each concrete `m` (`J_Fstar_0` ..
`J_Fstar_4`, `Salt.Twelve.Certificate`), the closed form is
`Jcal m Fstar1 = 191881/119750400 · (1/1227)²`, manifestly positive.

The scaling lemmas `Jcal_scale`/`Fstar1_eq_scale` are read from
`Salt.Twelve.FstarNorm`.
-/

namespace Salt.Twelve

set_option linter.unusedSectionVars false
variable [Salt.Maynard.TupleChoice]

/-! ## `Jcal m Fstar1` -/

/-- `Jcal m Fstar1 = (Qabs Fstar)⁻²·Jcal m Fstar` (`Fstar1_eq_scale`, `Jcal_scale`). -/
private lemma Jcal_Fstar1_scale (m : Fin 5) :
    Jcal m Fstar1 = ((Qabs Fstar)⁻¹) ^ 2 * Jcal m Fstar := by
  rw [Fstar1_eq_scale]; exact Jcal_scale m Fstar _

omit [Salt.Maynard.TupleChoice] in
/-- The closed-form value of the per-`m` sieve moment at the ℓ¹-normalized
certificate `Fstar1`: transported from `Jcal m Fstar = 191881/119750400`
(`J_Fstar_0` .. `J_Fstar_4`) by the scale factor `(Qabs Fstar)⁻² = (1/1227)²`
(`Qabs_Fstar_eq`). -/
theorem Jcal_Fstar1_eq (m : Fin 5) :
    Jcal m Fstar1 = 191881 / 119750400 * (1 / 1227) ^ 2 := by
  rw [Jcal_Fstar1_scale, Qabs_Fstar_eq]
  match m with
  | 0 => rw [J_Fstar_0]; norm_num
  | 1 => rw [J_Fstar_1]; norm_num
  | 2 => rw [J_Fstar_2]; norm_num
  | 3 => rw [J_Fstar_3]; norm_num
  | 4 => rw [J_Fstar_4]; norm_num

omit [Salt.Maynard.TupleChoice] in
/-- `Jcal m Fstar1` is strictly positive for every `m`. -/
theorem Jcal_Fstar1_pos (m : Fin 5) : 0 < Jcal m Fstar1 := by
  rw [Jcal_Fstar1_eq]; norm_num

end Salt.Twelve
