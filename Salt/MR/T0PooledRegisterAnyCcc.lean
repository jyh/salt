/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.DoorRowCarriedT0W
import Salt.MR.M4RowAssemblyLinear

/-!
# The pooled and joined `T₀`-free registers are not emptied by `Ccc` (O114)

`T0RegisterEmpty` and `T0RegisterTwinsEmpty` show that `DoorRowCarriedT0` and its `_gk`, `_L`,
`_L_gk` twins have no instance at `Kbox ≥ 0` and `Ccc ≥ 10⁻⁸`. The eight pooled and joined
registers (`DoorRowCarriedT0Pool`, `DoorRowCarriedT0Join` and their twins) behave the other way:
if one holds at some `Cs`, `Ccc`, `B`, then at every `Cs'`, `Ccc'` it holds with some `B'`, at the
same point and at the same other constants.

The reason is one existential. In the base register the row sum with `Ccc` is bounded by
`(log X)^(−1/500)`. In the pooled forms it is bounded by an inner `π₀`, which is bounded above only
through the envelope `… + 188133·π₀ + … ≤ B`. `Cs` occurs in one conjunct and `Ccc` in one, both of
the form `… ≤ π₀`, so a larger `π₀` admits them and `B` pays.

What this does not say: nothing here bounds `B'`, so nothing here says that the `B'` is small enough
for the wave theorems' grade gates; and the other constants (`Kbox`, `X₀w`, `Cq`, `cq`, `T₀`,
`Xcap`, `Kfl`, `Xsk`, `Kcf`, `Ctail`) stay where the given instance has them.
-/

noncomputable section

namespace Salt.MR

/-- A number is at most its maximum with two others. -/
theorem T0Pooled.le_raise (a b c : ℝ) : a ≤ max (max a b) c :=
  (le_max_left a b).trans (le_max_left _ c)

set_option maxHeartbeats 1600000 in
-- the register is a 99-conjunct existential, destructured and rebuilt whole; no tactic search
-- happens below, every step is a projection
/-- The pooled register, held at one pair `(Cs, Ccc)`, holds at every pair
`(Cs', Ccc')` with some envelope `B'`. -/
theorem doorRowCarriedT0Pool_raise
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    {q : ℕ} {χ : DirichletCharacter ℂ q} {M Xd j : ℕ} {B : ℝ}
    (hreg : DoorRowCarriedT0Pool Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B)
    (Cs' Ccc' : ℝ) :
    ∃ B', DoorRowCarriedT0Pool Kbox X₀w Cq cq T₀ Xcap Cs' Ccc' Kfl Xsk Kcf Ctail
      χ M Xd j B' := by
  obtain ⟨P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW, SW,
    Rbar0, Dmask, π₀, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
    d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55,
    d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74,
    d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93,
    d94, -, -, d97, d98, -⟩ := hreg
  exact ⟨_, P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW,
    SW, Rbar0, Dmask, max (max π₀ _) _, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13,
    d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32,
    d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51,
    d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70,
    d71, d72, d73, d74, d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89,
    d90, d91, d92, d93, d94.trans (T0Pooled.le_raise _ _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
    d97.trans (T0Pooled.le_raise _ _ _), d98.trans (T0Pooled.le_raise _ _ _), le_rfl⟩

set_option maxHeartbeats 1600000 in
-- the register is a 99-conjunct existential, destructured and rebuilt whole; no tactic search
-- happens below, every step is a projection
/-- The joined register, held at one pair `(Cs, Ccc)`, holds at every pair
`(Cs', Ccc')` with some envelope `B'`. -/
theorem doorRowCarriedT0Join_raise
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    {q : ℕ} {χ : DirichletCharacter ℂ q} {M Xd j : ℕ} {B : ℝ}
    (hreg : DoorRowCarriedT0Join Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B)
    (Cs' Ccc' : ℝ) :
    ∃ B', DoorRowCarriedT0Join Kbox X₀w Cq cq T₀ Xcap Cs' Ccc' Kfl Xsk Kcf Ctail
      χ M Xd j B' := by
  obtain ⟨P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW, SW,
    Rbar0, Dmask, π₀, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
    d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55,
    d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74,
    d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93,
    d94, -, -, d97, d98, -⟩ := hreg
  exact ⟨_, P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW,
    SW, Rbar0, Dmask, max (max π₀ _) _, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13,
    d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32,
    d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51,
    d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70,
    d71, d72, d73, d74, d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89,
    d90, d91, d92, d93, d94.trans (T0Pooled.le_raise _ _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
    d97.trans (T0Pooled.le_raise _ _ _), d98.trans (T0Pooled.le_raise _ _ _), le_rfl⟩

set_option maxHeartbeats 1600000 in
-- the register is a 99-conjunct existential, destructured and rebuilt whole; no tactic search
-- happens below, every step is a projection
/-- The pooled levered register, held at one pair `(Cs, Ccc)`, holds at every pair
`(Cs', Ccc')` with some envelope `B'`. -/
theorem doorRowCarriedT0Pool_gk_raise {K : ℕ}
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    {q : ℕ} {χ : DirichletCharacter ℂ q} {M Xd j : ℕ} {B : ℝ}
    (hreg : DoorRowCarriedT0Pool_gk K Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B)
    (Cs' Ccc' : ℝ) :
    ∃ B', DoorRowCarriedT0Pool_gk K Kbox X₀w Cq cq T₀ Xcap Cs' Ccc' Kfl Xsk Kcf Ctail
      χ M Xd j B' := by
  obtain ⟨P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW, SW,
    Rbar0, Dmask, π₀, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
    d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55,
    d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74,
    d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93,
    d94, -, -, d97, d98, -⟩ := hreg
  exact ⟨_, P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW,
    SW, Rbar0, Dmask, max (max π₀ _) _, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13,
    d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32,
    d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51,
    d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70,
    d71, d72, d73, d74, d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89,
    d90, d91, d92, d93, d94.trans (T0Pooled.le_raise _ _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
    d97.trans (T0Pooled.le_raise _ _ _), d98.trans (T0Pooled.le_raise _ _ _), le_rfl⟩

set_option maxHeartbeats 1600000 in
-- the register is a 99-conjunct existential, destructured and rebuilt whole; no tactic search
-- happens below, every step is a projection
/-- The joined levered register, held at one pair `(Cs, Ccc)`, holds at every pair
`(Cs', Ccc')` with some envelope `B'`. -/
theorem doorRowCarriedT0Join_gk_raise {K : ℕ}
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    {q : ℕ} {χ : DirichletCharacter ℂ q} {M Xd j : ℕ} {B : ℝ}
    (hreg : DoorRowCarriedT0Join_gk K Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B)
    (Cs' Ccc' : ℝ) :
    ∃ B', DoorRowCarriedT0Join_gk K Kbox X₀w Cq cq T₀ Xcap Cs' Ccc' Kfl Xsk Kcf Ctail
      χ M Xd j B' := by
  obtain ⟨P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW, SW,
    Rbar0, Dmask, π₀, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
    d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55,
    d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74,
    d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93,
    d94, -, -, d97, d98, -⟩ := hreg
  exact ⟨_, P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW,
    SW, Rbar0, Dmask, max (max π₀ _) _, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13,
    d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32,
    d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51,
    d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70,
    d71, d72, d73, d74, d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89,
    d90, d91, d92, d93, d94.trans (T0Pooled.le_raise _ _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
    d97.trans (T0Pooled.le_raise _ _ _), d98.trans (T0Pooled.le_raise _ _ _), le_rfl⟩

set_option maxHeartbeats 1600000 in
-- the register is a 99-conjunct existential, destructured and rebuilt whole; no tactic search
-- happens below, every step is a projection
/-- The pooled linear register, held at one pair `(Cs, Ccc)`, holds at every pair
`(Cs', Ccc')` with some envelope `B'`. -/
theorem doorRowCarriedT0Pool_L_raise
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    {q : ℕ} {χ : DirichletCharacter ℂ q} {M Xd j : ℕ} {B : ℝ}
    (hreg : DoorRowCarriedT0Pool_L Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B)
    (Cs' Ccc' : ℝ) :
    ∃ B', DoorRowCarriedT0Pool_L Kbox X₀w Cq cq T₀ Xcap Cs' Ccc' Kfl Xsk Kcf Ctail
      χ M Xd j B' := by
  obtain ⟨P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW, SW,
    Rbar0, Dmask, π₀, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
    d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55,
    d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74,
    d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93,
    d94, -, -, d97, d98, -⟩ := hreg
  exact ⟨_, P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW,
    SW, Rbar0, Dmask, max (max π₀ _) _, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13,
    d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32,
    d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51,
    d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70,
    d71, d72, d73, d74, d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89,
    d90, d91, d92, d93, d94.trans (T0Pooled.le_raise _ _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
    d97.trans (T0Pooled.le_raise _ _ _), d98.trans (T0Pooled.le_raise _ _ _), le_rfl⟩

set_option maxHeartbeats 1600000 in
-- the register is a 99-conjunct existential, destructured and rebuilt whole; no tactic search
-- happens below, every step is a projection
/-- The joined linear register, held at one pair `(Cs, Ccc)`, holds at every pair
`(Cs', Ccc')` with some envelope `B'`. -/
theorem doorRowCarriedT0Join_L_raise
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    {q : ℕ} {χ : DirichletCharacter ℂ q} {M Xd j : ℕ} {B : ℝ}
    (hreg : DoorRowCarriedT0Join_L Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B)
    (Cs' Ccc' : ℝ) :
    ∃ B', DoorRowCarriedT0Join_L Kbox X₀w Cq cq T₀ Xcap Cs' Ccc' Kfl Xsk Kcf Ctail
      χ M Xd j B' := by
  obtain ⟨P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW, SW,
    Rbar0, Dmask, π₀, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
    d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55,
    d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74,
    d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93,
    d94, -, -, d97, d98, -⟩ := hreg
  exact ⟨_, P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW,
    SW, Rbar0, Dmask, max (max π₀ _) _, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13,
    d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32,
    d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51,
    d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70,
    d71, d72, d73, d74, d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89,
    d90, d91, d92, d93, d94.trans (T0Pooled.le_raise _ _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
    d97.trans (T0Pooled.le_raise _ _ _), d98.trans (T0Pooled.le_raise _ _ _), le_rfl⟩

set_option maxHeartbeats 1600000 in
-- the register is a 99-conjunct existential, destructured and rebuilt whole; no tactic search
-- happens below, every step is a projection
/-- The pooled linear levered register, held at one pair `(Cs, Ccc)`, holds at every pair
`(Cs', Ccc')` with some envelope `B'`. -/
theorem doorRowCarriedT0Pool_L_gk_raise {K : ℕ}
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    {q : ℕ} {χ : DirichletCharacter ℂ q} {M Xd j : ℕ} {B : ℝ}
    (hreg : DoorRowCarriedT0Pool_L_gk K Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B)
    (Cs' Ccc' : ℝ) :
    ∃ B', DoorRowCarriedT0Pool_L_gk K Kbox X₀w Cq cq T₀ Xcap Cs' Ccc' Kfl Xsk Kcf Ctail
      χ M Xd j B' := by
  obtain ⟨P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW, SW,
    Rbar0, Dmask, π₀, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
    d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55,
    d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74,
    d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93,
    d94, -, -, d97, d98, -⟩ := hreg
  exact ⟨_, P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW,
    SW, Rbar0, Dmask, max (max π₀ _) _, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13,
    d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32,
    d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51,
    d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70,
    d71, d72, d73, d74, d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89,
    d90, d91, d92, d93, d94.trans (T0Pooled.le_raise _ _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
    d97.trans (T0Pooled.le_raise _ _ _), d98.trans (T0Pooled.le_raise _ _ _), le_rfl⟩

set_option maxHeartbeats 1600000 in
-- the register is a 99-conjunct existential, destructured and rebuilt whole; no tactic search
-- happens below, every step is a projection
/-- The joined linear levered register, held at one pair `(Cs, Ccc)`, holds at every pair
`(Cs', Ccc')` with some envelope `B'`. -/
theorem doorRowCarriedT0Join_L_gk_raise {K : ℕ}
    {Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail : ℝ}
    {q : ℕ} {χ : DirichletCharacter ℂ q} {M Xd j : ℕ} {B : ℝ}
    (hreg : DoorRowCarriedT0Join_L_gk K Kbox X₀w Cq cq T₀ Xcap Cs Ccc Kfl Xsk Kcf Ctail
      χ M Xd j B)
    (Cs' Ccc' : ℝ) :
    ∃ B', DoorRowCarriedT0Join_L_gk K Kbox X₀w Cq cq T₀ Xcap Cs' Ccc' Kfl Xsk Kcf Ctail
      χ M Xd j B' := by
  obtain ⟨P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW, SW,
    Rbar0, Dmask, π₀, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
    d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36,
    d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55,
    d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74,
    d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89, d90, d91, d92, d93,
    d94, -, -, d97, d98, -⟩ := hreg
  exact ⟨_, P, Q, Ddis, Mt, kk, Dd, Xa, X, h, δ', V, VJ, L, Cb, kmin, Ymax, ε, Xw, cqS, cgS, cW,
    SW, Rbar0, Dmask, max (max π₀ _) _, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13,
    d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32,
    d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51,
    d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70,
    d71, d72, d73, d74, d75, d76, d77, d78, d79, d80, d81, d82, d83, d84, d85, d86, d87, d88, d89,
    d90, d91, d92, d93, d94.trans (T0Pooled.le_raise _ _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _,
    d97.trans (T0Pooled.le_raise _ _ _), d98.trans (T0Pooled.le_raise _ _ _), le_rfl⟩

/-- **NO `Ccc` EMPTIES THE EIGHT POOLED AND JOINED REGISTERS**: at the points of `DoorRowCarriedT0W`
(the lever at `K = 0`) each has an instance at every `Cs` and every `Ccc`. -/
theorem doorRowCarriedT0_pooled_inhabited_every_Ccc (Cs Ccc : ℝ) :
    (∃ B, DoorRowCarriedT0Pool 0 1 0 wcq 0 0 Cs Ccc 0 0 0 0 w474χ w474M w474Xd 0 B) ∧
    (∃ B, DoorRowCarriedT0Join 0 1 0 wcq 0 0 Cs Ccc 0 0 0 0 w474χ w474M w474Xd 0 B) ∧
    (∃ B, DoorRowCarriedT0Pool_gk 0 0 1 0 wcq 0 0 Cs Ccc 0 0 0 0 w474χ w474M w474Xd 0 B) ∧
    (∃ B, DoorRowCarriedT0Join_gk 0 0 1 0 wcq 0 0 Cs Ccc 0 0 0 0 w474χ w474M w474Xd 0 B) ∧
    (∃ B, DoorRowCarriedT0Pool_L 0 1 0 wcq 0 0 Cs Ccc 0 0 0 0 w474χ w474LM w474Xd 0 B) ∧
    (∃ B, DoorRowCarriedT0Join_L 0 1 0 wcq 0 0 Cs Ccc 0 0 0 0 w474χ w474LM w474Xd 0 B) ∧
    (∃ B, DoorRowCarriedT0Pool_L_gk 0 0 1 0 wcq 0 0 Cs Ccc 0 0 0 0 w474χ w474LM w474Xd 0 B) ∧
    (∃ B, DoorRowCarriedT0Join_L_gk 0 0 1 0 wcq 0 0 Cs Ccc 0 0 0 0 w474χ w474LM w474Xd 0 B) :=
  ⟨doorRowCarriedT0Pool_raise doorRowCarriedT0Pool_witness Cs Ccc,
    doorRowCarriedT0Join_raise doorRowCarriedT0Join_witness Cs Ccc,
    doorRowCarriedT0Pool_gk_raise doorRowCarriedT0Pool_gk_witness Cs Ccc,
    doorRowCarriedT0Join_gk_raise doorRowCarriedT0Join_gk_witness Cs Ccc,
    doorRowCarriedT0Pool_L_raise doorRowCarriedT0Pool_L_witness Cs Ccc,
    doorRowCarriedT0Join_L_raise doorRowCarriedT0Join_L_witness Cs Ccc,
    doorRowCarriedT0Pool_L_gk_raise doorRowCarriedT0Pool_L_gk_witness Cs Ccc,
    doorRowCarriedT0Join_L_gk_raise doorRowCarriedT0Join_L_gk_witness Cs Ccc⟩

end Salt.MR

/-! ## Axiom audit (the build is the receipt) -/

#audit_axioms Salt.MR.doorRowCarriedT0_pooled_inhabited_every_Ccc
  Salt.MR.doorRowCarriedT0Pool_raise
  Salt.MR.doorRowCarriedT0Join_raise
  Salt.MR.doorRowCarriedT0Pool_gk_raise
  Salt.MR.doorRowCarriedT0Join_gk_raise
  Salt.MR.doorRowCarriedT0Pool_L_raise
  Salt.MR.doorRowCarriedT0Join_L_raise
  Salt.MR.doorRowCarriedT0Pool_L_gk_raise
  Salt.MR.doorRowCarriedT0Join_L_gk_raise
