/-
Copyright (c) 2023 The Polynomial Freiman–Ruzsa (PFR) project contributors.
Released under the Apache License, Version 2.0; see the full license text in
`Salt/Entropy/LICENSE-PFR-Apache-2.0`.

Derivative work notice. This file is adapted from the Polynomial Freiman–Ruzsa
(PFR) project, upstream file
`PFR/Mathlib/Probability/Kernel/Composition/Comp.lean`, at commit
a177b2e4abe4b31c8024b9afebe646bf6bb8f91b (upstream toolchain
`leanprover/lean4:v4.33.0-rc1`).

Original authors: the 24 of its CITATION.cff; organized by Yaël Dillies and Terence Tao.

Modifications for Salt (ported to mathlib v4.32.0-rc1, toolchain
`leanprover/lean4:v4.32.0-rc1`):
- Converted the PFR module-system header (`module`; `public import`s of
  Mathlib.Probability.Kernel.Composition.Comp and
  PFR.Mathlib.Probability.Kernel.Disintegration; `public section`) to a plain
  `import Mathlib` plus `import Salt.Entropy.Mathlib.KernelDisintegration` (the
  Salt port of the upstream PFR import, providing `FiniteKernelSupport` and
  `AEFiniteKernelSupport`).
- Everything else is ported verbatim; drift v4.33-rc1 → v4.32.0-rc1 required no
  statement or proof changes in this file.
- Docstrings added by Salt (2026-11-01, the O83 documentation lane) to the 20 upstream
  declarations that carried none; names, statements and bodies are unchanged.
-/
import Mathlib
import Salt.Entropy.Mathlib.KernelDisintegration

open Function MeasureTheory Real
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory.Kernel

section
variable {α β γ δ ε : Type*} {_ : MeasurableSpace α} {_ : MeasurableSpace β}
    {_ : MeasurableSpace γ} {_ : MeasurableSpace δ} {_ : MeasurableSpace ε}

variable {Ω S T : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace γ]
  {κ : Kernel T S} {μ : Measure T} {X : Ω → S} {Y : Ω → β}

/-- `map (map κ f) g = map κ (g ∘ f)` for measurable `f`, `g`: `Measure.map_map` fibrewise under
`map_apply`. The rewrite every `deleteMiddle`/`deleteRight`/`reverse` identity below runs on,
and the `fst_eq`/`snd_eq` re-associations of the triple lemmas in `Kernel/MutualInfo`. -/
lemma map_map (κ : Kernel α β) {f : β → γ} (hf : Measurable f) {g : γ → δ} (hg : Measurable g) :
    map (map κ f) g = map κ (g ∘ f) := by
  ext x s _
  rw [map_apply _ hg, map_apply _ hf, map_apply _ (hg.comp hf), Measure.map_map hg hf]

/-- `map (swapRight κ) f = map κ (f ∘ Prod.swap)`: `swapRight_eq` and `map_map` when `f` is
measurable, both sides `0` otherwise (`map_of_not_measurable`). No consumer at 884bd7d7. -/
lemma map_swapRight (κ : Kernel α (β × γ)) {f : (γ × β) → δ} :
    map (swapRight κ) f = map κ (f ∘ Prod.swap) := by
  by_cases hf : Measurable f
  · rw [swapRight_eq, map_map _ measurable_swap hf]
  · have : ¬ Measurable (f ∘ Prod.swap) := by
      contrapose! hf
      exact hf.comp measurable_swap
    simp [map_of_not_measurable _ hf, map_of_not_measurable _ this]

/-- Given a kernel taking values in a product of three spaces, forget the middle one. -/
noncomputable
def deleteMiddle (κ : Kernel α (β × γ × δ)) :
    Kernel α (β × δ) :=
  mapOfMeasurable κ (fun p ↦ (p.1, p.2.2))
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

/-- `deleteMiddle κ = map κ (fun p ↦ (p.1, p.2.2))`: the `mapOfMeasurable` definition unfolded
to a `map`. The first rewrite of every `deleteMiddle` lemma below, of its two instances, and of
`swapRight_deleteMiddle_reverse`. -/
lemma deleteMiddle_eq (κ : Kernel α (β × γ × δ)) :
    deleteMiddle κ = map κ (fun p ↦ (p.1, p.2.2)) := by
  simp [deleteMiddle]

instance (κ : Kernel α (β × γ × δ)) [IsMarkovKernel κ] : IsMarkovKernel (deleteMiddle κ) := by
  rw [deleteMiddle_eq]; apply IsMarkovKernel.map _ (by fun_prop)

instance (κ : Kernel α (β × γ × δ)) [IsZeroOrMarkovKernel κ] :
    IsZeroOrMarkovKernel (deleteMiddle κ) := by
  rw [deleteMiddle_eq]; infer_instance

/-- `fst (deleteMiddle κ) = fst κ`: forgetting the middle coordinate keeps the first
(`fst_map_prod`). A `simp` lemma; no named consumer at 884bd7d7. -/
@[simp]
lemma fst_deleteMiddle (κ : Kernel α (β × γ × δ)) : fst (deleteMiddle κ) = fst κ := by
  rw [deleteMiddle_eq, fst_map_prod, fst_eq]
  exact measurable_snd.comp measurable_snd

/-- `snd (deleteMiddle κ) = snd (snd κ)`: the second coordinate of the deletion is the last
coordinate of `κ` (`snd_map_prod`, `map_map`). A `simp` lemma; no named consumer at 884bd7d7. -/
@[simp]
lemma snd_deleteMiddle (κ : Kernel α (β × γ × δ)) : snd (deleteMiddle κ) = snd (snd κ) := by
  rw [deleteMiddle_eq, snd_map_prod, snd_eq, snd_eq, map_map _ measurable_snd measurable_snd]
  · rfl
  · exact measurable_fst

/-- `deleteMiddle 0 = 0` (`simp [deleteMiddle_eq]`). A `simp` lemma; no named consumer at
884bd7d7. -/
@[simp] lemma deleteMiddle_zero : deleteMiddle (0 : Kernel α (β × γ × δ)) = 0 := by
  simp [deleteMiddle_eq]

/-- `deleteMiddle (map κ (fun b ↦ (f b, g b, g' b))) = map κ (fun b ↦ (f b, g' b))` for
measurable `g`: `map_map` when the kept pair is measurable, both sides `0` otherwise. A `simp`
lemma (`nolint simpNF`); no named consumer at 884bd7d7. -/
@[simp, nolint simpNF]
lemma deleteMiddle_map_prod (κ : Kernel α β) {f : β → γ} {g : β → δ} {g' : β → ε}
    (hg : Measurable g) :
    deleteMiddle (map κ (fun b ↦ (f b, g b, g' b)))
      = map κ (fun b ↦ (f b, g' b)) := by
  by_cases hfg' : Measurable (fun b ↦ (f b, g' b))
  · have : Measurable f := hfg'.fst
    have : Measurable g' := hfg'.snd
    rw [deleteMiddle_eq, map_map _ (by fun_prop) (by fun_prop)]
    rfl
  · have : ¬ (Measurable (fun b ↦ (f b, g b, g' b))) := by
      contrapose! hfg'
      have T : Measurable g' := hfg'.snd.snd
      have U : Measurable f := hfg'.fst
      exact U.prod T
    simp [map_of_not_measurable _ hfg', map_of_not_measurable _ this]

/-- `deleteMiddle (ξ ⊗ₖ κ) = ξ ⊗ₖ snd κ` for s-finite kernels: both sides evaluated on a
measurable set through `compProd_apply` and `snd_apply'`. Read by
`entropy_triple_add_entropy_le'` (`Kernel/MutualInfo`) to identify `deleteMiddle κ` with the
re-associated composition. -/
@[simp]
lemma deleteMiddle_compProd (ξ : Kernel α β) [IsSFiniteKernel ξ]
    (κ : Kernel (α × β) (γ × δ)) [IsSFiniteKernel κ] :
    deleteMiddle (ξ ⊗ₖ κ) = ξ ⊗ₖ snd κ := by
  ext x s hs
  rw [deleteMiddle_eq, map_apply' _ (by fun_prop) _ hs, compProd_apply hs, compProd_apply]
  swap; · exact measurable_fst.prodMk measurable_snd.snd hs
  congr with b
  rw [snd_apply']
  swap; · exact measurable_prodMk_left hs
  congr

/-- Given a kernel taking values in a product of three spaces, forget the last variable. -/
noncomputable
def deleteRight (κ : Kernel α (β × γ × δ)) : Kernel α (β × γ) :=
  mapOfMeasurable κ (fun p ↦ (p.1, p.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

/-- `deleteRight κ = map κ (fun p ↦ (p.1, p.2.1))`: the definition unfolded to a `map`. The
first rewrite of every `deleteRight` lemma below, of `swapRight_snd_reverse` and
`swapRight_deleteRight_reverse`, and of `entropy_triple_add_entropy_le'`
(`Kernel/MutualInfo`). -/
lemma deleteRight_eq (κ : Kernel α (β × γ × δ)) :
    deleteRight κ = map κ (fun p ↦ (p.1, p.2.1)) := by simp [deleteRight]

/-- `deleteRight 0 = 0` (`simp [deleteRight_eq]`). A `simp` lemma; no named consumer at
884bd7d7. -/
@[simp] lemma deleteRight_zero : deleteRight (0 : Kernel α (β × γ × δ)) = 0 := by
  simp [deleteRight_eq]

instance (κ : Kernel α (β × γ × δ)) [IsMarkovKernel κ] : IsMarkovKernel (deleteRight κ) := by
  rw [deleteRight_eq]; apply IsMarkovKernel.map _ (by fun_prop)

instance (κ : Kernel α (β × γ × δ)) [IsZeroOrMarkovKernel κ] :
    IsZeroOrMarkovKernel (deleteRight κ) := by
  rw [deleteRight_eq]; infer_instance

/-- `fst (deleteRight κ) = fst κ` (`fst_map_prod`). A `simp` lemma; no named consumer at
884bd7d7. -/
@[simp]
lemma fst_deleteRight (κ : Kernel α (β × γ × δ)) : fst (deleteRight κ) = fst κ := by
  rw [deleteRight_eq, fst_map_prod, fst_eq]
  exact measurable_fst.comp measurable_snd

/-- `snd (deleteRight κ) = fst (snd κ)`: the second coordinate of the deletion is the middle
coordinate of `κ` (`snd_map_prod`, `map_map`). A `simp` lemma; no named consumer at 884bd7d7. -/
@[simp]
lemma snd_deleteRight (κ : Kernel α (β × γ × δ)) : snd (deleteRight κ) = fst (snd κ) := by
  rw [deleteRight_eq, snd_map_prod, snd_eq, fst_eq, map_map _ measurable_snd measurable_fst]
  · rfl
  · exact measurable_fst

/-- `deleteRight (map κ (fun b ↦ (f b, g b, g' b))) = map κ (fun b ↦ (f b, g b))` for measurable
`g'`: `map_map` when the kept pair is measurable, both sides `0` otherwise. A `simp` lemma
(`nolint simpNF`); no named consumer at 884bd7d7. -/
@[simp, nolint simpNF]
lemma deleteRight_map_prod (κ : Kernel α β) {f : β → γ} {g : β → δ} {g' : β → ε}
    (hg' : Measurable g') :
    deleteRight (map κ (fun b ↦ (f b, g b, g' b)))
      = map κ (fun b ↦ (f b, g b)) := by
  by_cases hfg : Measurable (fun b ↦ (f b, g b))
  · have : Measurable f := hfg.fst
    have : Measurable g := hfg.snd
    rw [deleteRight_eq, map_map _ (by fun_prop) (by fun_prop)]
    rfl
  · have : ¬ (Measurable (fun b ↦ (f b, g b, g' b))) := by
      contrapose! hfg
      have T : Measurable g := hfg.snd.fst
      have U : Measurable f := hfg.fst
      exact U.prod T
    simp [map_of_not_measurable _ hfg, map_of_not_measurable _ this]

/-- Given a kernel taking values in a product of three spaces, reverse the order of the spaces. -/
noncomputable
def reverse (κ : Kernel α (β × γ × δ)) : Kernel α (δ × γ × β) :=
  mapOfMeasurable κ (fun p ↦ (p.2.2, p.2.1, p.1))
    ((measurable_snd.comp measurable_snd).prodMk
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst))

/-- `reverse κ = map κ (fun p ↦ (p.2.2, p.2.1, p.1))`: the definition unfolded to a `map`. The
first rewrite of the `reverse` lemmas below, of the two support lemmas at the end of this file,
and of `entropy_reverse` and `entropy_triple_add_entropy_le` (`Kernel/MutualInfo`). -/
lemma reverse_eq (κ : Kernel α (β × γ × δ)) : reverse κ = map κ (fun p ↦ (p.2.2, p.2.1, p.1)) := by
  simp [reverse]

/-- `reverse 0 = 0` (`simp [reverse_eq]`). No consumer at 884bd7d7. -/
lemma reverse_zero : reverse (0 : Kernel α (β × γ × δ)) = 0 := by simp [reverse_eq]

/-- `reverse (reverse κ) = κ`: the two coordinate reversals compose to `id` (`map_map`,
`map_id`). A `simp` lemma; read by `entropy_reverse` (`Kernel/MutualInfo`) for its second
inequality. -/
@[simp]
lemma reverse_reverse (κ : Kernel α (β × γ × δ)) :
    reverse (reverse κ) = κ := by
  have : ((fun p : δ × γ × β ↦ (p.2.2, p.2.1, p.1)) ∘ fun p ↦ (p.2.2, p.2.1, p.1)) = id := by
    ext1; simp
  rw [reverse_eq, reverse_eq, map_map _ (by fun_prop) (by fun_prop), this, map_id]

instance (κ : Kernel α (β × γ × δ)) [IsMarkovKernel κ] : IsMarkovKernel (reverse κ) := by
  rw [reverse_eq]; apply IsMarkovKernel.map _ (by fun_prop)

instance (κ : Kernel α (β × γ × δ)) [IsZeroOrMarkovKernel κ] :
    IsZeroOrMarkovKernel (reverse κ) := by
  rw [reverse_eq]; infer_instance

/-- `swapRight (deleteMiddle (reverse κ)) = deleteMiddle κ`: reversing, forgetting the middle
and swapping the pair back is forgetting the middle (`map_map` twice, then `rfl`). A `simp`
lemma; what `simp` reaches in `entropy_triple_add_entropy_le` (`Kernel/MutualInfo`) after
`← entropy_swapRight`. -/
@[simp]
lemma swapRight_deleteMiddle_reverse (κ : Kernel α (β × γ × δ)) :
    swapRight (deleteMiddle (reverse κ)) = deleteMiddle κ := by
  rw [swapRight_eq, reverse_eq, deleteMiddle_eq, map_map _ (by fun_prop) (by fun_prop),
    map_map _ (by fun_prop) (by fun_prop), deleteMiddle_eq]
  rfl

/-- `swapRight (snd (reverse κ)) = deleteRight κ`: the last two coordinates of the reversal,
swapped back, are the first two of `κ` (`map_map`). A `simp` lemma with no consumer at 884bd7d7:
`entropy_triple_add_entropy_le`'s `simp`s fire its `deleteMiddle`/`deleteRight` siblings. -/
@[simp]
lemma swapRight_snd_reverse (κ : Kernel α (β × γ × δ)) :
    swapRight (snd (reverse κ)) = deleteRight κ := by
  rw [swapRight_eq, reverse_eq, deleteRight_eq, snd_eq, map_map _ (by fun_prop) (by fun_prop),
    map_map _ (by fun_prop) (by fun_prop)]
  rfl

/-- `swapRight (deleteRight (reverse κ)) = snd κ`: the first two coordinates of the reversal,
swapped back, are the last two of `κ` (`map_map`). A `simp` lemma; what `simp` reaches in
`entropy_triple_add_entropy_le` (`Kernel/MutualInfo`) after `← entropy_swapRight`. -/
@[simp]
lemma swapRight_deleteRight_reverse (κ : Kernel α (β × γ × δ)) :
    swapRight (deleteRight (reverse κ)) = snd κ := by
  rw [swapRight_eq, reverse_eq, deleteRight_eq, snd_eq, map_map _ (by fun_prop) (by fun_prop),
    map_map _ (by fun_prop) (by fun_prop)]
  rfl

/-- Reversing preserves finite kernel support -/
lemma FiniteKernelSupport.reverse
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {κ : Kernel T (α × β × γ)} (hκ : FiniteKernelSupport κ) :
    FiniteKernelSupport (reverse κ) := by
  rw [reverse_eq]
  apply hκ.map

/-- Reversing preserves a.e.-finite kernel support: `reverse_eq`, then
`AEFiniteKernelSupport.map`. Read as `hκ.reverse` by `entropy_reverse` and
`entropy_triple_add_entropy_le` (`Kernel/MutualInfo`). -/
lemma AEFiniteKernelSupport.reverse
    [MeasurableSingletonClass S] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    {κ : Kernel T (S × β × γ)} {μ : Measure T}
    (hκ : AEFiniteKernelSupport κ μ) :
    AEFiniteKernelSupport (reverse κ) μ := by
  rw [reverse_eq]
  apply hκ.map

end
end ProbabilityTheory.Kernel
