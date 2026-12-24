import Salt.HB.CharTrio

open Filter Complex DirichletCharacter
open scoped Topology

namespace Salt.HB

/-- `hbL1 χ z = L(1, χ)`, from the Euler product at `s = 1`. -/
theorem hbL1_eq_LFunction_one_of_tendsto {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (z : ℝ)
    (hT : Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - χ (p : ZMod q) / (p : ℂ))⁻¹) atTop
      (𝓝 (LFunction χ 1))) :
    hbL1 χ z = (LFunction χ 1).re := by
  have hcast : ∀ Y : ℝ, ((hbEulerProdBelow χ Y : ℝ) : ℂ)
      = ∏ p ∈ (⌊Y⌋₊ + 1).primesBelow, (1 - χ (p : ZMod q) / (p : ℂ))⁻¹ := by
    intro Y
    rw [hbEulerProdBelow, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [chi_eq_ofReal_chiRe χ hsq p]
    push_cast
    rfl
  have hN : Tendsto (fun Y : ℝ => ⌊Y⌋₊ + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_nat_floor_atTop
  have hC : Tendsto (fun Y : ℝ => ((hbEulerProdBelow χ Y : ℝ) : ℂ)) atTop (𝓝 (LFunction χ 1)) :=
    (hT.comp hN).congr fun Y => (hcast Y).symm
  have hre : Tendsto (fun Y : ℝ => hbEulerProdBelow χ Y) atTop (𝓝 (LFunction χ 1).re) :=
    ((Complex.continuous_re.tendsto _).comp hC).congr fun Y => Complex.ofReal_re _
  have him : (LFunction χ 1).im = 0 :=
    tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp hC).congr
      fun Y => Complex.ofReal_im _) tendsto_const_nhds
  have hge : 0 ≤ (LFunction χ 1).re := ge_of_tendsto' hre fun Y =>
    Finset.prod_nonneg fun p hp =>
      inv_nonneg.mpr (one_sub_chiRe_div_pos χ (mem_Pz.mp hp).2).le
  have hpos : 0 < (LFunction χ 1).re := lt_of_le_of_ne hge fun h =>
    DirichletCharacter.LFunction_apply_one_ne_zero hχ (Complex.ext h.symm him)
  have hP := prod_one_sub_chiRe_div_Pz_pos χ z
  have hprod : Tendsto (fun Y : ℝ => hbEulerProd χ z Y) atTop
      (𝓝 ((∏ p ∈ Pz z, (1 - Salt.TwinBar.chiRe χ p / (p : ℝ))) * (LFunction χ 1).re)) := by
    refine (hre.const_mul _).congr' ?_
    filter_upwards [eventually_ge_atTop z] with Y hY
    rw [hbEulerProdBelow_split χ (Nat.floor_mono hY), mul_inv_cancel_left₀ hP.ne']
  have hlog := ((Real.continuousAt_log (mul_pos hP hpos).ne').tendsto.comp hprod).congr
    fun Y => log_hbEulerProd χ z Y
  exact hbL1_eq_of_tendsto χ hlog hre

end Salt.HB

#print axioms Salt.HB.hbL1_eq_LFunction_one_of_tendsto
#print axioms Lean.reduceBool
