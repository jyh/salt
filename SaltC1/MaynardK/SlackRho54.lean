/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MaynardK.LevelRange
import Salt.Maynard.FrontierDischarge

/-!
# B4.5c helpers — `k = 54` `Δπ` pinning at `R = ⌊N'^{9999/40000}⌋₊` (C1)

The six `k`-independent vanishing-rate helpers live in `Salt.MaynardK.SlackRho`; this file keeps
the two `k = 54` (`h_max ≤ 270`) lemmas (`delta_nonneg_54` and `eventually_DL_54`).

`eventually_DL_54` is the `Δπ` pinning: with the log-`R` pin
`4999/20000` and `c_DL = 15746/1000`, `c_DL · N' ≤ δ · log R` eventually, where
`δ = (63 − 1/1000)·N'/log N' − 270`. Nothing here bears on twin primes.
-/

namespace SaltC1.MaynardK

open Finset Filter Topology
open Salt.Maynard Salt.MaynardK

/-- `δ = (63 − 1/1000)·N'/log N' − 270 ≥ 0` eventually. -/
lemma delta_nonneg_54 :
    ∀ᶠ N' : ℕ in atTop, 0 ≤ (63 - 1 / 1000) * (N':ℝ) / Real.log N' - 270 := by
  have hbeat := eventually_poly_beats_polylog 1 1 310000 (by norm_num)
  have hbeatN := tendsto_natCast_atTop_atTop.eventually hbeat
  filter_upwards [hbeatN, eventually_ge_atTop 2] with N' hbeat hN2
  have hN1 : (1:ℝ) < (N':ℝ) := by exact_mod_cast (by omega : 1 < N')
  have hL : 0 < Real.log (N':ℝ) := Real.log_pos hN1
  simp only [pow_one, Real.rpow_one] at hbeat
  rw [sub_nonneg, le_div_iff₀ hL]
  linarith only [hbeat, hL]

/-- The `Δπ` lower-bound pinning `(15746/1000)·N' ≤ δ·log R` at k = 54 (v2 §2). -/
lemma eventually_DL_54 :
    ∀ᶠ N' : ℕ in atTop,
      (15746 : ℝ) / 1000 * N'
        ≤ ((63 - 1 / 1000) * (N':ℝ) / Real.log N' - 270)
            * Real.log (⌊(N':ℝ) ^ (9999 / 40000 : ℝ)⌋₊ : ℝ) := by
  have hpin := eventually_logR_lower_rho (4999 / 20000) (by norm_num) (by norm_num)
  have hbeat := eventually_poly_beats_polylog 1 1 310000 (by norm_num)
  have hbeatN := tendsto_natCast_atTop_atTop.eventually hbeat
  filter_upwards [hpin, hbeatN, eventually_ge_atTop 2] with N' hpin hbeat hN2
  set L := Real.log (N':ℝ) with hLdef
  set LR := Real.log (⌊(N':ℝ) ^ (9999 / 40000 : ℝ)⌋₊ : ℝ) with hLRdef
  have hN1 : (1:ℝ) < (N':ℝ) := by exact_mod_cast (by omega : 1 < N')
  have hL : 0 < L := Real.log_pos hN1
  simp only [pow_one, Real.rpow_one] at hbeat
  -- hbeat : 310000 * (1 + L) ≤ N'
  have hδ0 : 0 ≤ (63 - 1 / 1000) * (N':ℝ) / L - 270 := by
    rw [sub_nonneg, le_div_iff₀ hL]
    linarith only [hbeat, hL]
  set δ : ℝ := (63 - 1 / 1000) * (N':ℝ) / L - 270 with hδdef
  have hδL : δ * L = (63 - 1 / 1000) * (N':ℝ) - 270 * L := by
    rw [hδdef]; field_simp
  have hstep : δ * (4999 / 20000 * L) ≤ δ * LR :=
    mul_le_mul_of_nonneg_left hpin hδ0
  have hkey : δ * (4999 / 20000 * L) = 4999 / 20000 * ((63 - 1 / 1000) * (N':ℝ) - 270 * L) := by
    rw [show δ * (4999 / 20000 * L) = 4999 / 20000 * (δ * L) by ring, hδL]
  rw [hkey] at hstep
  linarith only [hstep, hbeat, hL]


end SaltC1.MaynardK
