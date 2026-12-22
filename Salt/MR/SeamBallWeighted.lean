/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Salt.MR.SeamSplit
import Salt.MR.SupF

/-!
# SeamBallWeighted — the WEIGHTED ball leg (`HSUP-REPAIR`)

The repair wave of `docs/exploration/hsup-design.md`'s ⟦SCOPE VERDICT + AMENDMENT V1⟧
(HSUP-SCOPE, 2026-07-24) and the flags entry *"ball_leg_of_sup divergence + the ball-centre
defect"*.  Everything here is ADDITIVE: the landed `SeamSplit` stones stay untouched as
heritage; this file supplies the honest replacements alongside them.

## The defect being repaired

`SeamSplit.ball_leg_of_sup` (:372) bounds the ball leg by `measure × sup²`, i.e.
`2r·(2S)²` with `r = seamRad X = (log X)^{1/46}`.  HSUP-SCOPE's numerics: at the live band
`1 ≤ M < (1/16)·loglog X` the `r`-factor DIVERGES against the `e^{−2cM}` gain (the exit is
`(log X)^{+0.0395}` at the top of the band).  MRT's Appendix A.7 never takes a sup: the
renormalisation factor `1/(1+|t−t₁|)` stays INSIDE the integral, and the ball leg is bounded
by an absolute multiple of `S²` with NO `r`-factor at all.

## What lands here

* `integral_ballWeight_le` [§1] — the honest Cauchy page:
  `∫_{−r}^{r} (1+|u|)^{−2} du ≤ 2` (two halves of `∫_0^∞ (1+u)^{−2} = 1`), PROPER interval
  integrals only (no improper/`Ioi` machinery): the half-line antiderivative is delivered by
  `integral_zpow` after the shift `v = 1+u`.  `integral_ballWeight_centred_le` is the
  translate `∫_{t₁−r}^{t₁+r} (1+|t−t₁|)^{−2} dt ≤ 2`.
* `ball_leg_of_sup_weighted` [W1] — THE REPAIR.  Under the WEIGHTED binder
  `hSup′ : ‖A_t(m)‖ ≤ S·m/(1+|t−t₁|)` (annulus-restricted per H-0: the two window
  hypotheses `seamT0 X ≤ |t|`, `|t| ≤ T` come free from the integration domain, so the
  binder is window-legal), the ball leg is
  `∫_{Ann ∩ ball} ‖spoly‖² ≤ 8·S²` — the honest constant of our page (MRT's grade is `16S²`;
  ours is a factor 2 better because the landed Abel exit is `2S`, not `3S`), with NO
  `r`-factor.  `spoly_abel_sup` is reused UNCHANGED: it is a per-`t` statement, so it is
  applied at each `t` with `S_t := S/(1+|t−t₁|)`.
* `prop_A3_T1_row_split_weighted` [W2] — the seam row rebuilt on the weighted leg, with the
  ball centre `t₁` a FREE parameter (defect #3: the honest centre is the GLOBAL minimizer of
  `M(f;X)` over `|t| ≤ X`, NOT the `M_range` near-minimizer the landed row produces; the
  centre semantics now live in the consumer, so no `∃t₁`/`M_range` clause appears here).
  All the partition machinery (`annulus_ball_far_split`, `seam_TU_split`) is landed and
  already `t₁`-free, so the repair is a re-assembly, not a re-proof.
* `sigma_cutoff_pretentious_gen` / `_half` / `_of_gen` [W3, H-2] — the σ-cutoff at a GENERAL
  exponent `c` with `2c < 1`.  `SupF.sigma_cutoff_pretentious` (:1005) is the `c = 1/e`
  instance; V1's defect #1 (the (A.13)/(A.14) square root halves the pointwise exponent)
  needs the `c = 1/(2e)` instance, which is `_half`.  Landing the general form (rather than
  the mechanical clone) means every future re-grade is one instantiation, not a new proof;
  `_of_gen` re-derives the landed `c = 1/e` statement from it as the cross-check.

## What is NOT repaired here

Not here: a supply of `hSup′` (since: `ball_sup_closed_star`) — H-4 (GS[10] Lemma 7.1, the
campaign's one `D`-node, un-retracted by V1's defect #4) plus H-5/H-6/H-7.  `hU` is
unchanged (the §8.3 interior).  Nothing in this file claims a supply it has not exhibited.

Source pins (D5): MR arXiv **v4** (`1501.04585v4`) §2, §8; MRT v3 Appendix A.6/A.7.
-/

noncomputable section

namespace Salt.MR

open MeasureTheory

/-! ## §1 — the Cauchy weight `∫_ℝ (1+|u|)^{−2} du = 2`

The only analytic input the weighted ball leg needs.  Kept PROPER: the ball is compact, so
the whole page is two interval integrals over `[0,r]` and `[−r,0]`, each `≤ 1` uniformly in
`r` — no improper integral, no `Ioi` integrability side-condition. -/

/-- The Cauchy-type weight `u ↦ (1+|u|)^{−2}` is continuous: its denominator is `≥ 1`. -/
lemma continuous_ballWeight : Continuous fun u : ℝ => 1 / (1 + |u|) ^ 2 :=
  continuous_const.div ((continuous_const.add continuous_abs).pow 2) fun _ => by positivity

/-- The weight is nonnegative. -/
lemma ballWeight_nonneg (u : ℝ) : 0 ≤ 1 / (1 + |u|) ^ 2 := by positivity

/-- **The right half** — `∫_0^r (1+|u|)^{−2} du = 1 − (1+r)^{−1} ≤ 1`.  On `[0,r]` the weight
is `(1+u)^{−2}`; the shift `v = 1+u` (`integral_comp_add_left`) turns it into `∫_1^{1+r}
v^{−2}`, whose closed form is `integral_zpow`'s. -/
lemma integral_ballWeight_right_le {r : ℝ} (hr : 0 ≤ r) :
    (∫ u in (0 : ℝ)..r, 1 / (1 + |u|) ^ 2) ≤ 1 := by
  have hz2 : ∀ v : ℝ, v ^ (2 : ℤ) = v ^ 2 := fun v => by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from by norm_num, zpow_natCast]
  have heq : Set.EqOn (fun u : ℝ => 1 / (1 + |u|) ^ 2)
      (fun u : ℝ => (fun v : ℝ => v ^ (-2 : ℤ)) (1 + u)) (Set.uIcc 0 r) := by
    intro u hu
    rw [Set.uIcc_of_le hr, Set.mem_Icc] at hu
    simp only [abs_of_nonneg hu.1]
    rw [zpow_neg, hz2, one_div]
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_comp_add_left (fun v : ℝ => v ^ (-2 : ℤ)) 1]
  have hnot : (0 : ℝ) ∉ Set.uIcc (1 + 0 : ℝ) (1 + r) := by
    rw [Set.uIcc_of_le (by linarith), Set.mem_Icc]
    rintro ⟨h1, -⟩
    linarith
  rw [integral_zpow (Or.inr ⟨by decide, hnot⟩)]
  have e1 : ((1 : ℝ) + r) ^ (-2 + 1 : ℤ) = (1 + r)⁻¹ := by norm_num
  have e2 : ((1 : ℝ) + 0) ^ (-2 + 1 : ℤ) = 1 := by norm_num
  rw [e1, e2, show (((-2 : ℤ) : ℝ)) + 1 = -1 from by norm_num, div_neg, div_one]
  have hinv : (0 : ℝ) ≤ (1 + r)⁻¹ := by positivity
  linarith

/-- **The left half** — the weight is even, so `∫_{−r}^0 = ∫_0^r ≤ 1`
(`integral_comp_neg` + `abs_neg`). -/
lemma integral_ballWeight_left_le {r : ℝ} (hr : 0 ≤ r) :
    (∫ u in (-r)..(0 : ℝ), 1 / (1 + |u|) ^ 2) ≤ 1 := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := r)
    (fun u : ℝ => 1 / (1 + |u|) ^ 2)
  simp only [abs_neg, neg_zero] at h
  rw [← h]
  exact integral_ballWeight_right_le hr

/-- **The Cauchy page** — `∫_{−r}^{r} (1+|u|)^{−2} du ≤ 2`, uniformly in `r ≥ 0`.  THIS is
what replaces the divergent `measure × sup²`: the `r`-factor of the crude leg is exactly the
mass the weight kills. -/
lemma integral_ballWeight_le {r : ℝ} (hr : 0 ≤ r) :
    (∫ u in (-r)..r, 1 / (1 + |u|) ^ 2) ≤ 2 := by
  have hsplit : (∫ u in (-r)..(0 : ℝ), 1 / (1 + |u|) ^ 2)
        + (∫ u in (0 : ℝ)..r, 1 / (1 + |u|) ^ 2)
      = ∫ u in (-r)..r, 1 / (1 + |u|) ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (continuous_ballWeight.intervalIntegrable _ _)
      (continuous_ballWeight.intervalIntegrable _ _)
  linarith [integral_ballWeight_left_le hr, integral_ballWeight_right_le hr]

/-- **The centred page** — the translate of `integral_ballWeight_le` to the ball about `t₁`:
`∫_{t₁−r}^{t₁+r} (1+|t−t₁|)^{−2} dt ≤ 2` (`integral_comp_sub_right`). -/
lemma integral_ballWeight_centred_le (t₁ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in (t₁ - r)..(t₁ + r), 1 / (1 + |t - t₁|) ^ 2) ≤ 2 := by
  have hcov : (∫ t in (t₁ - r)..(t₁ + r), 1 / (1 + |t - t₁|) ^ 2)
      = ∫ u in (-r)..r, 1 / (1 + |u|) ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_right (a := t₁ - r) (b := t₁ + r)
      (fun u : ℝ => 1 / (1 + |u|) ^ 2) t₁
    rw [show t₁ - r - t₁ = -r from by ring, show t₁ + r - t₁ = r from by ring] at h
    exact h
  rw [hcov]
  exact integral_ballWeight_le hr

/-! ## §2 — W1: the WEIGHTED ball leg -/

/-- **W1 — the weighted ball leg (`ball_leg_of_sup_weighted`).**  The honest replacement for
`SeamSplit.ball_leg_of_sup`:

  `∫_{Ann ∩ ball} ‖spoly N a t‖² ≤ 8·S²`   — NO `r`-factor.

**The binder.**  `hSup` carries MRT A.7's renormalisation INSIDE:
`‖A_t(m)‖ ≤ S·m/(1+|t−t₁|)`, and it is restricted to the annulus (`seamT0 X ≤ |t|`,
`|t| ≤ T`) — HSUP-SCOPE's H-0 free win, since the integration domain `Ann ∩ ball` supplies
both hypotheses at every point where the binder is used, and the supply side (the pointwise
Halász bound) is only ever window-legal.

**The page.**  Per `t`, the landed `spoly_abel_sup` (UNCHANGED — it is a per-`t` statement,
so it is instantiated at `S_t := S/(1+|t−t₁|)`) gives `‖spoly N a t‖ ≤ 2S/(1+|t−t₁|)`, whence
`‖spoly N a t‖² ≤ (2S)²·(1+|t−t₁|)^{−2}`.  Monotonicity into the full ball and the Cauchy
page `∫ (1+|u|)^{−2} ≤ 2` then give `(2S)²·2 = 8S²`.  (MRT's A.7 grade is `16S²`; ours is
better by the factor 2 the landed Abel constant already bought.) -/
theorem ball_leg_of_sup_weighted {N : ℕ} {a : ℕ → ℂ} {X T t₁ S : ℝ}
    (hX : 0 < X) (hXN : X ≤ (N : ℝ)) (hN2 : (N : ℝ) ≤ 2 * X) (hT : 0 ≤ T)
    (hL : 0 ≤ Real.log X)
    (hsupp : ∀ n : ℕ, (n : ℝ) ≤ X → a n = 0)
    (hSup : ∀ t : ℝ, seamT0 X ≤ |t| → |t| ≤ T → |t - t₁| ≤ seamRad X →
      ∀ m : ℕ, m ≤ N → ‖spolyA a t m‖ ≤ S * m / (1 + |t - t₁|)) :
    (∫ t in seamAnn X T ∩ seamBall X t₁, ‖spoly N a t‖ ^ 2) ≤ 8 * S ^ 2 := by
  have hrad : (0 : ℝ) ≤ seamRad X := seamRad_nonneg hL
  have hcont : Continuous fun t : ℝ => ‖spoly N a t‖ ^ 2 :=
    (continuous_spoly N a).norm.pow 2
  have hgcont : Continuous fun t : ℝ => (2 * S) ^ 2 * (1 / (1 + |t - t₁|) ^ 2) := by
    refine continuous_const.mul (continuous_const.div ?_ fun _ => by positivity)
    exact (continuous_const.add (continuous_id.sub continuous_const).abs).pow 2
  have hmeas : MeasurableSet (seamAnn X T ∩ seamBall X t₁) :=
    (measurableSet_seamAnn X T).inter (measurableSet_seamBall X t₁)
  have hsub : seamAnn X T ∩ seamBall X t₁ ⊆ Set.Icc (-T) T :=
    fun _ ht => seamAnn_subset_Icc X T ht.1
  have hint : IntegrableOn (fun t : ℝ => ‖spoly N a t‖ ^ 2)
      (seamAnn X T ∩ seamBall X t₁) volume :=
    integrableOn_of_continuous_subset_Icc hcont hT hmeas hsub
  have hgint : IntegrableOn (fun t : ℝ => (2 * S) ^ 2 * (1 / (1 + |t - t₁|) ^ 2))
      (seamAnn X T ∩ seamBall X t₁) volume :=
    integrableOn_of_continuous_subset_Icc hgcont hT hmeas hsub
  have hgball : IntegrableOn (fun t : ℝ => (2 * S) ^ 2 * (1 / (1 + |t - t₁|) ^ 2))
      (seamBall X t₁) volume := by
    rw [seamBall_eq_Icc]
    exact hgcont.integrableOn_Icc
  -- the pointwise weighted bound, through the landed (per-`t`) Abel inequality
  have hdom : ∀ t ∈ seamAnn X T ∩ seamBall X t₁,
      ‖spoly N a t‖ ^ 2 ≤ (2 * S) ^ 2 * (1 / (1 + |t - t₁|) ^ 2) := by
    intro t ht
    have hd : (0 : ℝ) < 1 + |t - t₁| := by positivity
    have hd' : (1 : ℝ) + |t - t₁| ≠ 0 := ne_of_gt hd
    have hA : ∀ m : ℕ, m ≤ N → ‖spolyA a t m‖ ≤ (S / (1 + |t - t₁|)) * m := by
      intro m hm
      have h := hSup t ht.1.1 ht.1.2 ht.2 m hm
      rwa [div_mul_eq_mul_div]
    have hpt : ‖spoly N a t‖ ≤ 2 * (S / (1 + |t - t₁|)) :=
      spoly_abel_sup hX hXN hN2 hsupp hA
    calc ‖spoly N a t‖ ^ 2 ≤ (2 * (S / (1 + |t - t₁|))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ = (2 * S) ^ 2 * (1 / (1 + |t - t₁|) ^ 2) := by field_simp
  -- the ball integral of the majorant
  have hballint : (∫ t in seamBall X t₁, (2 * S) ^ 2 * (1 / (1 + |t - t₁|) ^ 2))
      ≤ 8 * S ^ 2 := by
    rw [seamBall_eq_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : t₁ - seamRad X ≤ t₁ + seamRad X),
      intervalIntegral.integral_const_mul]
    calc (2 * S) ^ 2 * ∫ t in (t₁ - seamRad X)..(t₁ + seamRad X), 1 / (1 + |t - t₁|) ^ 2
        ≤ (2 * S) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left (integral_ballWeight_centred_le t₁ hrad) (sq_nonneg _)
      _ = 8 * S ^ 2 := by ring
  calc (∫ t in seamAnn X T ∩ seamBall X t₁, ‖spoly N a t‖ ^ 2)
      ≤ ∫ t in seamAnn X T ∩ seamBall X t₁, (2 * S) ^ 2 * (1 / (1 + |t - t₁|) ^ 2) :=
        setIntegral_mono_on hint hgint hmeas hdom
    _ ≤ ∫ t in seamBall X t₁, (2 * S) ^ 2 * (1 / (1 + |t - t₁|) ^ 2) :=
        setIntegral_mono_set hgball
          (Filter.Eventually.of_forall fun t => by positivity)
          (HasSubset.Subset.eventuallyLE Set.inter_subset_right)
    _ ≤ 8 * S ^ 2 := hballint

/-! ## §3 — W2: the seam row on the weighted ball leg -/

/-- **W2 — THE REPAIRED SEAM ROW (`prop_A3_T1_row_split_weighted`).**  `SeamSplit`'s
`prop_A3_T1_row_split` with BOTH V1 defects repaired, additively:

  `∫_{Ann} ‖spoly N a t‖² ≤ 8·S² + ∫_{(Ann\ball) ∩ 𝒯tot} ‖spoly N a t‖² + U`.

**(i) the ball leg** is the weighted `8S²` (no `r`-factor: the landed row's `2r(2S)²` diverges
at every live `M` — flags 2026-07-24).

**(ii) the centre `t₁` is a FREE parameter.**  The landed row PRODUCES `t₁` as a near-minimizer
of `M_range`'s window infimum; defect #3 says that is the wrong centre (counterexample `f ≡ 1`:
`M_range ≈ loglog X` while the true bound is `(log X)^{−1/15}`-grade only — the honest centre is
the GLOBAL minimizer of `M(f;X)` over `|t| ≤ X`, which for `f ≡ 1` sits BELOW `T₀`, making
`Ann ∩ ball = ∅` and the ball leg zero, exactly MRT's architecture: `M(f;X)` on `𝒯₀`,
`M_range` on `𝒯₁`).  So the `∃t₁`/`pretDistSq < M_range + 1` clause is DROPPED here and the
centre semantics move to the consumer.  No window fact about `t₁` itself is needed: the
weighted leg never uses one.  Consequently the `g`/`t₀` seam datum does not appear at all.

**(iii) the binder `hSup` is annulus-restricted** (H-0), so it is window-legal: the two extra
hypotheses are supplied free by the integration domain.

The partition machinery is the landed one verbatim — `annulus_ball_far_split` and
`seam_TU_split` are already stated at a free `t₁` — so this is a re-assembly, not a re-proof.
`hU` is unchanged; `hSup`: `ball_sup_closed_star`, at a minimal centre under the A-10 cap. -/
theorem prop_A3_T1_row_split_weighted
    (a : ℕ → ℂ) (N : ℕ)
    (fb : ℕ → ℂ) (Pseq Qseq : ℕ → ℕ) (δ : ℝ) (Jb : ℕ)
    (X T t₁ S U : ℝ)
    (hL : 0 ≤ Real.log X) (hT : 0 ≤ T)
    (hX : 0 < X) (hXN : X ≤ (N : ℝ)) (hN2 : (N : ℝ) ≤ 2 * X)
    (hsupp : ∀ n : ℕ, (n : ℝ) ≤ X → a n = 0)
    (hSup : ∀ t : ℝ, seamT0 X ≤ |t| → |t| ≤ T → |t - t₁| ≤ seamRad X →
      ∀ m : ℕ, m ≤ N → ‖spolyA a t m‖ ≤ S * m / (1 + |t - t₁|))
    (hU : (∫ t in (seamAnn X T \ seamBall X t₁) ∩ Uset fb Pseq Qseq δ Jb,
        ‖spoly N a t‖ ^ 2) ≤ U) :
    (∫ t in seamAnn X T, ‖spoly N a t‖ ^ 2)
      ≤ 8 * S ^ 2
        + (∫ t in (seamAnn X T \ seamBall X t₁) ∩ seamTtot fb Pseq Qseq δ Jb,
            ‖spoly N a t‖ ^ 2) + U := by
  have hcont : Continuous fun t : ℝ => ‖spoly N a t‖ ^ 2 :=
    (continuous_spoly N a).norm.pow 2
  have hR : MeasurableSet (seamAnn X T \ seamBall X t₁) :=
    (measurableSet_seamAnn X T).diff (measurableSet_seamBall X t₁)
  have hRsub : seamAnn X T \ seamBall X t₁ ⊆ Set.Icc (-T) T :=
    fun _ ht => seamAnn_subset_Icc X T ht.1
  -- 1. the ball / far split (landed, `t₁`-free)
  have h1 := annulus_ball_far_split (F := fun t : ℝ => ‖spoly N a t‖ ^ 2) hcont X T t₁ hT
  -- 2. the WEIGHTED ball leg
  have h2 := ball_leg_of_sup_weighted hX hXN hN2 hT hL hsupp hSup
  -- 3. the `𝒯tot / 𝒰` split of the far part (landed, `t₁`-free)
  have h3 := seam_TU_split (f := fb) (Pseq := Pseq) (Qseq := Qseq) (δ := δ) (J := Jb)
    (F := fun t : ℝ => ‖spoly N a t‖ ^ 2) hcont hT hR hRsub
  linarith [h1, h2, h3, hU]

/-- **W2′ — the crude far leg (`prop_A3_T1_row_split_weighted_crude`).**  The weighted row with
the `𝒯`-leg collapsed by the landed `far_leg_collapse` (ONE monotonicity, never a `Σⱼ` of `J`
copies — catch #253).  Deliberately crude, as in the landed `_crude` clone: at that collapse
the statement no longer beats the trivial `Ann ⊆ [-T,T]` monotonicity; it is the freeze's
stated exit SHAPE, kept so a consumer can read the row's `T`-structure off one line. -/
theorem prop_A3_T1_row_split_weighted_crude
    (a : ℕ → ℂ) (N : ℕ)
    (fb : ℕ → ℂ) (Pseq Qseq : ℕ → ℕ) (δ : ℝ) (Jb : ℕ)
    (X T t₁ S U : ℝ)
    (hL : 0 ≤ Real.log X) (hT : 0 ≤ T)
    (hX : 0 < X) (hXN : X ≤ (N : ℝ)) (hN2 : (N : ℝ) ≤ 2 * X)
    (hsupp : ∀ n : ℕ, (n : ℝ) ≤ X → a n = 0)
    (hSup : ∀ t : ℝ, seamT0 X ≤ |t| → |t| ≤ T → |t - t₁| ≤ seamRad X →
      ∀ m : ℕ, m ≤ N → ‖spolyA a t m‖ ≤ S * m / (1 + |t - t₁|))
    (hU : (∫ t in (seamAnn X T \ seamBall X t₁) ∩ Uset fb Pseq Qseq δ Jb,
        ‖spoly N a t‖ ^ 2) ≤ U) :
    (∫ t in seamAnn X T, ‖spoly N a t‖ ^ 2)
      ≤ 8 * S ^ 2 + (∫ t in (-T)..T, ‖spoly N a t‖ ^ 2) + U := by
  have hcont : Continuous fun t : ℝ => ‖spoly N a t‖ ^ 2 :=
    (continuous_spoly N a).norm.pow 2
  have hRsub : seamAnn X T \ seamBall X t₁ ⊆ Set.Icc (-T) T :=
    fun _ ht => seamAnn_subset_Icc X T ht.1
  have hfar : (∫ t in (seamAnn X T \ seamBall X t₁) ∩ seamTtot fb Pseq Qseq δ Jb,
      ‖spoly N a t‖ ^ 2) ≤ ∫ t in (-T)..T, ‖spoly N a t‖ ^ 2 :=
    far_leg_collapse hcont (fun _ => sq_nonneg _) hT (fun _ ht => hRsub ht.1)
  have hrow := prop_A3_T1_row_split_weighted a N fb Pseq Qseq δ Jb X T t₁ S U
    hL hT hX hXN hN2 hsupp hSup hU
  linarith [hrow, hfar]

/-! ## §4 — W3 (H-2): the σ-cutoff at a general exponent -/

/-- **W3 — the flat-regime pretentious σ-cutoff at a GENERAL exponent `c`**
(`sigma_cutoff_pretentious_gen`).  For `0 < c` with `2c < 1`, `L ≥ 3`, `M, C ≥ 0` and any
upper limit `b ≥ 1/L`:

  `∫_{1/L}^{b} σ^{−2}·exp(−c(M − 2log(σL) − C)) dσ ≤ (e^{cC}/(1−2c))·e^{−cM}·L`.

The page is `SupF.sigma_cutoff_pretentious`'s, with the exponent freed: the integrand is
`K·σ^{2c−2}` with `K = e^{−cM}e^{cC}L^{2c}`, `integral_rpow` gives the closed antiderivative
(the hypothesis `2c ≠ 1` is exactly `2c − 2 ≠ −1`), and `2c − 1 < 0` both kills the
top-endpoint term and turns `L^{2c}·(1/L)^{2c−1}` into `L`.

**Why general.**  V1's defect #1: the (A.13)/(A.14) square root HALVES the pointwise exponent,
so the landed `c = 1/e` arm must be re-run at `c = 1/(2e)` (`_half` below).  Landing the
general form makes every future re-grade an instantiation rather than a new proof — the
convergence condition `2c < 1` is the honest boundary of the method (at `2c = 1` the σ-integral
diverges logarithmically). -/
theorem sigma_cutoff_pretentious_gen {c L M C b : ℝ} (hc0 : 0 < c) (hc1 : 2 * c < 1)
    (hL : 3 ≤ L) (_hM : 0 ≤ M) (_hC : 0 ≤ C) (hb : 1 / L ≤ b) :
    (∫ σ in (1 / L)..b, (1 / σ ^ 2) * Real.exp (-c * (M - 2 * Real.log (σ * L) - C)))
      ≤ (Real.exp (c * C) / (1 - 2 * c)) * Real.exp (-(c * M)) * L := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hLinv0 : (0 : ℝ) < 1 / L := by positivity
  have hbpos : (0 : ℝ) < b := lt_of_lt_of_le hLinv0 hb
  have hsneg : (2 * c - 1 : ℝ) < 0 := by linarith
  have hσsq : ∀ σ : ℝ, σ ^ (2 : ℝ) = σ ^ 2 := fun σ => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
  set K : ℝ := Real.exp (-(c * M)) * Real.exp (c * C) * L ^ (2 * c : ℝ) with hKdef
  have hKnn : 0 ≤ K := by rw [hKdef]; positivity
  -- pointwise integrand identity for `σ > 0`
  have hpoint0 : ∀ σ : ℝ, 0 < σ →
      (1 / σ ^ 2) * Real.exp (-c * (M - 2 * Real.log (σ * L) - C))
        = K * σ ^ (2 * c - 2 : ℝ) := by
    intro σ hσpos
    have hσL : 0 < σ * L := mul_pos hσpos hLpos
    rw [show -c * (M - 2 * Real.log (σ * L) - C)
          = -(c * M) + Real.log (σ * L) * (2 * c) + c * C from by ring,
      Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hσL,
      Real.mul_rpow hσpos.le hLpos.le, hKdef,
      show σ ^ (2 * c - 2 : ℝ) = σ ^ (2 * c : ℝ) * (1 / σ ^ 2) from by
        rw [Real.rpow_sub hσpos, hσsq σ, div_eq_mul_one_div]]
    ring
  have hpoint : Set.EqOn
      (fun σ => (1 / σ ^ 2) * Real.exp (-c * (M - 2 * Real.log (σ * L) - C)))
      (fun σ => K * σ ^ (2 * c - 2 : ℝ)) (Set.uIcc (1 / L) b) := by
    intro σ hσ
    rw [Set.uIcc_of_le hb, Set.mem_Icc] at hσ
    exact hpoint0 σ (lt_of_lt_of_le hLinv0 hσ.1)
  -- integrate the rpow monomial
  rw [intervalIntegral.integral_congr hpoint, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by intro h; linarith, by
      rw [Set.uIcc_of_le hb, Set.mem_Icc]; rintro ⟨h1, -⟩; linarith⟩),
    show (2 * c - 2 : ℝ) + 1 = 2 * c - 1 from by ring]
  -- the closed-form bound
  have hbs : (0 : ℝ) < b ^ (2 * c - 1 : ℝ) := Real.rpow_pos_of_pos hbpos _
  have hLL : L ^ (2 * c : ℝ) * (1 / L) ^ (2 * c - 1 : ℝ) = L := by
    rw [one_div, Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le, ← Real.rpow_add hLpos,
      show (2 * c : ℝ) + -(2 * c - 1) = 1 from by ring, Real.rpow_one]
  have hKL : K * (1 / L) ^ (2 * c - 1 : ℝ)
      = Real.exp (-(c * M)) * Real.exp (c * C) * L := by
    rw [hKdef, mul_assoc, hLL]
  have hstep : (b ^ (2 * c - 1 : ℝ) - (1 / L) ^ (2 * c - 1 : ℝ)) / (2 * c - 1)
      ≤ (1 / L) ^ (2 * c - 1 : ℝ) / (1 - 2 * c) := by
    rw [show (1 : ℝ) - 2 * c = -(2 * c - 1) from by ring, div_neg, sub_div]
    have hAs : b ^ (2 * c - 1 : ℝ) / (2 * c - 1) ≤ 0 :=
      le_of_lt (div_neg_of_pos_of_neg hbs hsneg)
    linarith [hAs]
  calc K * ((b ^ (2 * c - 1 : ℝ) - (1 / L) ^ (2 * c - 1 : ℝ)) / (2 * c - 1))
      ≤ K * ((1 / L) ^ (2 * c - 1 : ℝ) / (1 - 2 * c)) :=
        mul_le_mul_of_nonneg_left hstep hKnn
    _ = (K * (1 / L) ^ (2 * c - 1 : ℝ)) / (1 - 2 * c) := by rw [mul_div_assoc]
    _ = (Real.exp (-(c * M)) * Real.exp (c * C) * L) / (1 - 2 * c) := by rw [hKL]
    _ = (Real.exp (c * C) / (1 - 2 * c)) * Real.exp (-(c * M)) * L := by ring

/-! ### The CRITICAL exponent `c = 1/2` — where `1/(1−2c)` is a log, not an infinity

`sigma_cutoff_pretentious_gen` carries `hc1 : 2*c < 1` because its integral evaluates as
`∫σ^{2c−2}dσ = (b^{2c−1} − (1/L)^{2c−1})/(2c−1)`, and `1/(1−2c)` is that antiderivative's
denominator.  **At `c = 1/2` the exponent `2c−1` is ZERO**, so the integral is not a power but a
logarithm — and the general lemma cannot be instantiated there, `hc1` forbidding exactly that value.

⭐ **THE CRITICAL CASE IS AN EQUALITY, NOT A BOUND.**  At `c = 1/2` the integrand collapses:
`(1/σ²)·exp(−½(M − 2log(σL) − C)) = exp(−M/2)·exp(C/2)·L·(1/σ)`, whose integral over `[1/L, b]` is
`exp(−M/2)·exp(C/2)·L·log(bL)` exactly.  ⇒ 🔑 ***A DIVERGENT CONSTANT AT A CRITICAL EXPONENT IS
USUALLY A LOG IN DISGUISE: `1/(1−2c)` is `0/0` at the wall, and the honest evaluation is `log`.***

📌 **Why this is wanted (A6, council item ④c):** A6 needs the SHARP `exp(−M/2)`, which the
sub-critical family cannot reach — `1/2 − δ` squares to `exp(−(1−2δ)M)`, short of A.3's `exp(−M)`.
The critical route reaches it at the cost of one `log L`; on `T₀` that is `loglog X`, **the same
scale as the factor `M` that A.3's own `exp(−M)·M` already carries.** -/

/-- **The σ-cutoff at the CRITICAL exponent `c = 1/2`, exactly.**  The sub-critical family's
`1/(1−2c)` is replaced by `log (b·L)`, and the identity is exact rather than an estimate.

⛔⛔ **WHICH FACE EACH CONSUMER TAKES — STATED BECAUSE THIS LEMMA MUST NOT BE SUBSTITUTED INTO
EITHER EXISTING ARM.**  The family is already partitioned by a live guard (freeze v2, verbatim at
`HalaszDirect.lean:396`): *"L3's arm cites `sigma_cutoff_pretentious_of_gen` (c = 1/e); the ball's
arm cites `_half` (c = 1/(2e)); a citation of `_half` in any §8.3 consumer is a STOP."*  Measured
by APPLICATION (not by prose citation):
```
  _of_gen  c = 1/e      HalaszDirect:422 (§8.3/L3 arm) · CenterCore:358
  _half    c = 1/(2e)   HalaszDirect:487 (ball arm)    · CenterCore:294
  _gen     parametric   PretSupply:474 (caller's own c) · SeamBallWeighted:450, :473
  _crit    c = 1/2      ⛔ NO CONSUMERS. New, and deliberately unwired.
```
⛔ **IT IS NOT A DROP-IN FOR ANY OF THEM, AND NOT A GENERALISATION OF `_gen`.**  `_gen`'s `hc1 :
2*c < 1` FORBIDS `c = 1/2`, so this is a SEPARATE lemma standing beside it, not a widening — and
its right-hand side has a **different SHAPE**: a factor `log (b·L)` where the sub-critical faces
carry the constant `1/(1−2c)`.  *Substituting it into `_half`'s or `_of_gen`'s call site would
silently change those bounds' shape, which is exactly what the guard exists to prevent.*
⇒ 🔑 ***A LEMMA THAT REACHES A FORBIDDEN PARAMETER IS NOT THE OLD LEMMA WITH A WIDER HYPOTHESIS —
IT IS A DIFFERENT THEOREM, AND THE GIVEAWAY IS THAT ITS CONCLUSION CHANGED SHAPE.***

📌 **Its intended consumer is the A6 wave** (council item ④c), which needs the SHARP `exp(−M/2)`
the sub-critical faces cannot reach; **nothing consumes it yet, and that is disclosed at landing
rather than left for a census.** -/
theorem sigma_cutoff_pretentious_crit {L M C b : ℝ} (hL : 3 ≤ L) (hb : 1 / L ≤ b) :
    (∫ σ in (1 / L)..b,
        (1 / σ ^ 2) * Real.exp (-(1 / 2 : ℝ) * (M - 2 * Real.log (σ * L) - C)))
      = Real.exp (C / 2) * Real.exp (-(M / 2)) * L * Real.log (b * L) := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hLinv : (0 : ℝ) < 1 / L := by positivity
  have hbpos : (0 : ℝ) < b := lt_of_lt_of_le hLinv hb
  -- on the interval the integrand is the constant `exp(−M/2)exp(C/2)L` times `1/σ`
  have hpt : ∀ σ ∈ Set.uIcc (1 / L) b,
      (1 / σ ^ 2) * Real.exp (-(1 / 2 : ℝ) * (M - 2 * Real.log (σ * L) - C))
        = (Real.exp (C / 2) * Real.exp (-(M / 2)) * L) * (1 / σ) := by
    intro σ hσ
    have hσpos : (0 : ℝ) < σ := by
      rcases Set.mem_uIcc.mp hσ with h | h
      · exact lt_of_lt_of_le hLinv h.1
      · exact lt_of_lt_of_le hbpos h.1
    have hσL : (0 : ℝ) < σ * L := mul_pos hσpos hLpos
    rw [show -(1 / 2 : ℝ) * (M - 2 * Real.log (σ * L) - C)
        = -(M / 2) + Real.log (σ * L) + C / 2 from by ring,
      Real.exp_add, Real.exp_add, Real.exp_log hσL]
    field_simp
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    integral_one_div_of_pos hLinv hbpos]
  rw [show b / (1 / L) = b * L from by field_simp]

/-- **H-2 — the HALVED σ-cutoff (`sigma_cutoff_pretentious_half`).**  The `c = 1/(2e)`
instance of `sigma_cutoff_pretentious_gen`:

  `∫_{1/L}^{b} σ^{−2}·exp(−(1/(2e))(M − 2log(σL) − C)) dσ
      ≤ (e^{C/(2e)}/(1 − 1/e))·e^{−M/(2e)}·L`.

This is the arm V1's defect #1 forces: the (A.13)/(A.14) square root halves the B-ladder's
`c = 1/e` pointwise exponent, so the honest σ-cutoff runs at `1/(2e)` and the convergence
margin is `2c = 1/e < 1` (comfortable; the method's wall is `2c = 1`).  The landed
`SupF.sigma_cutoff_pretentious` stays untouched as heritage. -/
theorem sigma_cutoff_pretentious_half {L M C b : ℝ} (hL : 3 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hb : 1 / L ≤ b) :
    (∫ σ in (1 / L)..b,
        (1 / σ ^ 2) * Real.exp (-(1 / (2 * Real.exp 1)) * (M - 2 * Real.log (σ * L) - C)))
      ≤ (Real.exp (C / (2 * Real.exp 1)) / (1 - 1 / Real.exp 1))
          * Real.exp (-(M / (2 * Real.exp 1))) * L := by
  have hEpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hE1 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h2c : 2 * (1 / (2 * Real.exp 1)) = 1 / Real.exp 1 := by
    field_simp
  have hc0 : (0 : ℝ) < 1 / (2 * Real.exp 1) := by positivity
  have hc1 : 2 * (1 / (2 * Real.exp 1)) < 1 := by
    rw [h2c, div_lt_one hEpos]
    linarith
  have h := sigma_cutoff_pretentious_gen (c := 1 / (2 * Real.exp 1)) hc0 hc1 hL hM hC hb
  have e1 : (1 / (2 * Real.exp 1)) * C = C / (2 * Real.exp 1) := by ring
  have e2 : (1 / (2 * Real.exp 1)) * M = M / (2 * Real.exp 1) := by ring
  rw [h2c, e1, e2] at h
  exact h

/-- **The cross-check (`sigma_cutoff_pretentious_of_gen`).**  The `c = 1/e` instance of
`sigma_cutoff_pretentious_gen` reproduces `SupF.sigma_cutoff_pretentious` (:1005) statement
for statement — the evidence that the general form really subsumes the landed one, so the
`_half` arm is an instantiation of the SAME page rather than a parallel proof. -/
theorem sigma_cutoff_pretentious_of_gen {L M C b : ℝ} (hL : 3 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hb : 1 / L ≤ b) :
    (∫ σ in (1 / L)..b,
        (1 / σ ^ 2) * Real.exp (-(1 / Real.exp 1) * (M - 2 * Real.log (σ * L) - C)))
      ≤ (Real.exp (C / Real.exp 1) / (1 - 2 / Real.exp 1))
          * Real.exp (-(M / Real.exp 1)) * L := by
  have hEpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hE1 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hc0 : (0 : ℝ) < 1 / Real.exp 1 := by positivity
  have h2c : 2 * (1 / Real.exp 1) = 2 / Real.exp 1 := by ring
  have hc1 : 2 * (1 / Real.exp 1) < 1 := by
    rw [h2c, div_lt_one hEpos]
    exact hE1
  have h := sigma_cutoff_pretentious_gen (c := 1 / Real.exp 1) hc0 hc1 hL hM hC hb
  have e1 : (1 / Real.exp 1) * C = C / Real.exp 1 := by ring
  have e2 : (1 / Real.exp 1) * M = M / Real.exp 1 := by ring
  rw [h2c, e1, e2] at h
  exact h

/-! ### A6 wave, node 2 — the σ-AVERAGED PRIME WEIGHT, with `p` still visible

⛔ **WHY THIS EXISTS.**  `hcut_p` (`SupF:733`) is SHARP: replacing `p^{−σ}` by its worst case `1/e`
on `p ≤ e^{1/σ}` is ATTAINED by a `g` whose `𝔻²`-mass sits at the top endpoint, so the constant
cannot be improved at that step.  The loss is not in the inequality — it is in the ORDER: our route
collapses to the distance FIRST (`dist_identification_sigma`) and integrates over `σ` afterwards
(`sigma_cutoff_*`), by which point the worst case is already paid.  GHS integrate first, while the
`p`-dependence is still there to average.

⇒ 🔑 ***WHEN A SHARP CONSTANT SITS IN THE MIDDLE OF A CHAIN, THE SLACK IS NOT IN THE STEP — IT IS IN
THE ORDER OF THE STEPS EITHER SIDE OF IT.***

This node supplies the object the reordered argument needs: the exact `σ`-average of the prime
weight `p^{−σ} = exp(−σ·log p)`, keeping `log p` explicit instead of collapsing it to its endpoint
value.  *Elementary and exact — an antiderivative, not an estimate.* -/

/-- **The σ-average of a prime weight, exactly.**  For `L > 0` (the intended `L = log p`),
`∫_a^b exp(−σL) dσ = (exp(−aL) − exp(−bL))/L`.

⭐ **`L` survives in the denominator**, which is the whole point: `hcut_p`'s uniform step discards
exactly this `1/log p`, and the reordered argument keeps it. -/
theorem integral_exp_neg_mul (L a b : ℝ) (hL : 0 < L) :
    (∫ σ in a..b, Real.exp (-(σ * L)))
      = (Real.exp (-(a * L)) - Real.exp (-(b * L))) / L := by
  have hderiv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => -Real.exp (-(u * L)) / L) (Real.exp (-(σ * L))) σ := by
    intro σ _
    have h0 : HasDerivAt (fun u : ℝ => u * (-L)) (-L) σ := by
      simpa using (hasDerivAt_id σ).mul_const (-L)
    have h1 : HasDerivAt (fun u : ℝ => -(u * L)) (-L) σ := by
      have hfun : (fun u : ℝ => u * (-L)) = fun u : ℝ => -(u * L) := by
        funext u; ring
      rwa [hfun] at h0
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(u * L)))
        (Real.exp (-(σ * L)) * -L) σ := h1.exp
    have h3 : HasDerivAt (fun u : ℝ => -Real.exp (-(u * L)))
        (-(Real.exp (-(σ * L)) * -L)) σ := h2.neg
    have h4 := h3.div_const L
    have hrw : -(Real.exp (-(σ * L)) * -L) / L = Real.exp (-(σ * L)) := by
      field_simp
    rwa [hrw] at h4
  have hcont : IntervalIntegrable (fun σ : ℝ => Real.exp (-(σ * L)))
      MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    exact (Real.continuous_exp.comp (by continuity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  field_simp
  ring

/-- ⭐ **A6 wave, node 3 — THE σ-AVERAGE BEATS THE ENDPOINT.**  The mean of the prime weight
`exp(−σL)` over `[a,b]` is at least its value at the MIDPOINT, not merely at the far endpoint:

    `(b − a)·exp(−((a+b)/2)·L)  ≤  ∫_a^b exp(−σL) dσ` .

⛔ **THIS IS THE QUANTITATIVE FORM OF WHY THE REORDERING GAINS.**  `hcut_p` (`SupF:733`) bounds
`p^{−σ}` below by its value at the WORST endpoint, and that is sharp *pointwise in `σ`* — an
adversarial `g` attains it.  But the argument does not need the pointwise bound; it needs the
`σ`-AVERAGE, and averaging a convex weight lands on the midpoint.  With `L = log p` the gap between
midpoint and endpoint is exactly the mass `hcut_p` discards.
⇒ 🔑 ***A BOUND CAN BE SHARP POINTWISE AND LOSSY UNDER THE INTEGRAL THAT ACTUALLY CONSUMES IT —
SHARPNESS IS A PROPERTY OF A STEP, NOT OF ITS ROLE IN THE CHAIN.***

*Proof: node 2 evaluates the integral exactly; writing `a = m−d`, `b = m+d` factors it as
`exp(−mL)·2·sinh(dL)/L`, and `dL ≤ sinh(dL)` is `Real.self_le_sinh_iff`.  Convexity, no
estimate.* -/
theorem exp_neg_mul_integral_ge_midpoint {L a b : ℝ} (hL : 0 < L) (hab : a ≤ b) :
    (b - a) * Real.exp (-((a + b) / 2 * L)) ≤ ∫ σ in a..b, Real.exp (-(σ * L)) := by
  rw [integral_exp_neg_mul L a b hL]
  set m : ℝ := (a + b) / 2 with hm
  set d : ℝ := (b - a) / 2 with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hdL : 0 ≤ d * L := mul_nonneg hd0 hL.le
  have hsinh : d * L ≤ Real.sinh (d * L) := Real.self_le_sinh_iff.mpr hdL
  have hfac : Real.exp (-(a * L)) - Real.exp (-(b * L))
      = Real.exp (-(m * L)) * (2 * Real.sinh (d * L)) := by
    rw [Real.sinh_eq]
    have ha : -(a * L) = -(m * L) + d * L := by rw [hm, hd]; ring
    have hb : -(b * L) = -(m * L) + -(d * L) := by rw [hm, hd]; ring
    rw [ha, hb, Real.exp_add, Real.exp_add]
    ring
  rw [hfac]
  have hbma : b - a = 2 * d := by rw [hd]; ring
  rw [hbma, le_div_iff₀ hL]
  have hpos : (0 : ℝ) < Real.exp (-(m * L)) := Real.exp_pos _
  nlinarith [hsinh, hpos, hL]

/-- ⭐⭐ **A6 wave, node 4 — THE REORDERING, AT THE LEVEL OF THE ACTUAL DISTANCE SUM.**  For a
finite prime set `s` with nonnegative weights `w` and positive `log`-data `Lf`,

    `(b − a)·∑_{p∈s} w p · exp(−((a+b)/2)·Lf p)  ≤  ∫_a^b ∑_{p∈s} w p · exp(−σ·Lf p) dσ` .

⭐ **THIS IS WHERE THE `1/e` WOULD HAVE BEEN PAID, AND IS NOT.**  Taking the `σ`-integral FIRST and
the collapse second, every prime is averaged at its OWN `Lf p = log p`; the route that collapses
first (`dist_identification_sigma`, via `hcut_p`) replaces each `exp(−σ·log p)` by the single
worst-case `1/e` before the integral ever runs.  **Same two operations, opposite order, different
constant.**

📌 **Tractable because `pretDistSq` is a FINITE sum** — `∑ p ∈ (Finset.range (⌊x⌋₊+1)).filter
Nat.Prime, …` — so the exchange is `intervalIntegral.integral_finset_sum`, not Fubini.  *The tsum
in `dist_identification_sigma`'s statement is upstream of the distance, not the distance itself;
noticing that is what made this node small.*

⛔ **SCOPE.**  This is the exchange plus the termwise midpoint gain (node 3), nothing more.  It does
NOT yet re-derive `head_sigma_bound` at a better constant: that needs this composed against the
peel, and the peel is `hcut_p`'s consumer.  **Nothing here consumes it yet.** -/
theorem finset_weighted_integral_ge_midpoint (s : Finset ℕ) (w Lf : ℕ → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hLf : ∀ p ∈ s, 0 < Lf p) {a b : ℝ} (hab : a ≤ b) :
    (b - a) * ∑ p ∈ s, w p * Real.exp (-((a + b) / 2 * Lf p))
      ≤ ∫ σ in a..b, ∑ p ∈ s, w p * Real.exp (-(σ * Lf p)) := by
  classical
  have hint : ∀ p ∈ s, IntervalIntegrable (fun σ : ℝ => w p * Real.exp (-(σ * Lf p)))
      MeasureTheory.volume a b := by
    intro p _
    have hc : Continuous fun σ : ℝ => w p * Real.exp (-(σ * Lf p)) :=
      continuous_const.mul (Real.continuous_exp.comp
        ((continuous_id.mul continuous_const).neg))
    exact hc.intervalIntegrable a b
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hterm : (b - a) * Real.exp (-((a + b) / 2 * Lf p))
      ≤ ∫ σ in a..b, Real.exp (-(σ * Lf p)) :=
    exp_neg_mul_integral_ge_midpoint (hLf p hp) hab
  have hconst : (∫ σ in a..b, w p * Real.exp (-(σ * Lf p)))
      = w p * ∫ σ in a..b, Real.exp (-(σ * Lf p)) :=
    intervalIntegral.integral_const_mul _ _
  rw [hconst]
  calc (b - a) * (w p * Real.exp (-((a + b) / 2 * Lf p)))
      = w p * ((b - a) * Real.exp (-((a + b) / 2 * Lf p))) := by ring
    _ ≤ w p * ∫ σ in a..b, Real.exp (-(σ * Lf p)) :=
        mul_le_mul_of_nonneg_left hterm (hw p hp)

/-! ### A6 wave, node 5 — ⭐⭐ THE `1/e` IS A PINNED PARAMETER, NOT A SHARP CONSTANT

⛔ **THIS NODE CORRECTS THE WAVE'S OWN ROUTE, AND IT DOES NOT GO THROUGH NODES 2–4.**
Nodes 2–4 build the σ-AVERAGE of the prime weight, on the reading that the slack lives in the
ORDER of "collapse to the distance" and "integrate over σ".  Traced to its consumer, that
reordering CANNOT PAY: the `1/e` sits inside `Real.exp` *pointwise in σ*
(`SupF.head_sigma_bound` :818 exponentiates `dist_identification_sigma`), and the σ-integral
runs OUTSIDE that exponential (`sigma_cutoff_pretentious_gen` :325).  Averaging the linear
defect sum and then exponentiating is Jensen in the wrong direction for an UPPER bound:
`∫ exp(−f) ≥ exp(−∫ f)` always.  ⇒ 🔑 ***A REORDERING GAIN IS ONLY COLLECTIBLE IF THE TWO
OPERATIONS ARE ADJACENT; AN `exp` BETWEEN THEM IS A ONE-WAY VALVE.***

✅ **WHERE THE SLACK ACTUALLY IS.**  `hcut_p` (`SupF:733`) is sharp — that finding stands, and
an adversarial `g` attains `1/e`.  But it is sharp *at the truncation scale the corpus pinned*.
The cut is `p^{−σ} ≥ (e^{θ/σ})^{−σ} = e^{−θ}` for `p ≤ e^{θ/σ}`, and `SupF.sigma_cut_lower`
instantiates `θ = 1` — a choice, never derived.  **Freeing `θ` moves the constant from `1/e` to
`e^{−θ}`, continuously, with no change to the argument.**
⇒ 🔑 ***A SHARPNESS PROOF PINS THE STEP, NOT THE STEP'S PARAMETERS: ASK WHICH NUMERAL IN THE
STATEMENT WAS CHOSEN RATHER THAN FORCED.***  `1/e` announces itself as a constant of nature
(it is `exp 1`); it is the value of `exp θ` at the `θ` nobody named.

⛔ **WHAT THIS NODE DOES AND DOES NOT ESTABLISH.**  It establishes the SUPPLY side at a free
`θ`: the exact `sigma_cut_lower`/`dist_identification_sigma` pair with `1/e ↦ e^{−θ}` and the
truncation at `e^{θ/σ}` instead of `e^{1/σ}`.  It does NOT yet price the DEMAND side: a smaller
`θ` truncates the prime sum EARLIER, so the scale floor (`SupF.scale_floor` :869, stated only at
`e^{1/σ}`) must be re-derived at `e^{θ/σ}`, and its cost is the object that decides whether the
gain is real.  **No consumer is re-aimed here; nothing downstream moves until that floor is
measured.** -/

/-- **A6 wave, node 5a — the θ-freed truncation cut** (`sigma_cut_lower_theta`).  For a
1-bounded `g`, `σ > 0` and ANY `θ`:
`e^{−θ}·𝔻²(1, g; e^{θ/σ}) ≤ ∑'_p (1 − Re g p)·p^{−1−σ}`.

`SupF.sigma_cut_lower` (:660) is the `θ = 1` instance.  The proof is that page verbatim with
one line changed: `Y ^ σ = exp θ` rather than `exp 1`, because `Y = e^{θ/σ}`.  ⭐ **`θ` carries
NO hypothesis** — the cut is monotonicity of `rpow` and holds for every real `θ`. -/
theorem sigma_cut_lower_theta {g : ℕ → ℂ} (hg : ∀ p, ‖g p‖ ≤ 1) {σ θ : ℝ} (hσ0 : 0 < σ) :
    (1 / Real.exp θ) * pretDistSq (fun _ => 1) g (Real.exp (θ / σ))
      ≤ ∑' p : Nat.Primes, (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ) := by
  have hσ1 : (-1 - σ : ℝ) < -1 := by linarith
  set Y : ℝ := Real.exp (θ / σ) with hYdef
  set N : ℕ := ⌊Y⌋₊ with hNdef
  have hYpos : (0 : ℝ) < Y := Real.exp_pos _
  have hre1 : ∀ n : ℕ, -1 ≤ (g n).re ∧ (g n).re ≤ 1 := fun n =>
    abs_le.mp (le_trans (Complex.abs_re_le_norm (g n)) (hg n))
  have hFnn : ∀ p : ℕ, 0 ≤ (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ) := fun p =>
    mul_nonneg (by linarith [(hre1 p).2]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hindF : Summable (Set.indicator {p : ℕ | Nat.Prime p}
      (fun p => (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun n => Set.indicator_nonneg (fun p _ => hFnn p) n) (fun n => ?_)
      ((summable_indicator_prime_rpow hσ0).mul_left 2)
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hn : n ∈ {p : ℕ | Nat.Prime p}
    · simp only [if_pos hn]
      exact mul_le_mul_of_nonneg_right (by linarith [(hre1 n).1])
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · simp only [if_neg hn, mul_zero, le_refl]
  have hfull : (∑' p : Nat.Primes, (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ))
      = ∑' n, Set.indicator {p : ℕ | Nat.Prime p}
          (fun p => (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ)) n := by
    rw [← tsum_subtype {p : ℕ | Nat.Prime p}
      (fun n : ℕ => (1 - (g n).re) * (n : ℝ) ^ (-1 - σ : ℝ))]; rfl
  have hsplit := (Summable.sum_add_tsum_nat_add (N + 1) hindF).symm
  have hhead : (∑ n ∈ Finset.range (N + 1), Set.indicator {p : ℕ | Nat.Prime p}
          (fun p => (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ)) n)
      = ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun n _ => by
      rw [Set.indicator_apply]; simp only [Set.mem_setOf_eq])
  have htail_nn : (0 : ℝ) ≤ ∑' i, Set.indicator {p : ℕ | Nat.Prime p}
      (fun p => (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ)) (i + (N + 1)) :=
    tsum_nonneg (fun i => Set.indicator_nonneg (fun p _ => hFnn p) _)
  have hge : (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ))
      ≤ ∑' p : Nat.Primes, (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ) := by
    rw [hfull, hsplit, hhead]; linarith [htail_nn]
  have hPD : pretDistSq (fun _ => 1) g Y
      = ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - (g p).re) / (p : ℝ) := by
    unfold pretDistSq
    refine Finset.sum_congr (by rw [hNdef]) (fun p _ => ?_)
    rw [one_mul, Complex.conj_re]
  have htermcut : ∀ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      (1 / Real.exp θ) * ((1 - (g p).re) / (p : ℝ))
        ≤ (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hpp : p.Prime := hp.2
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hpN : p ≤ N := by omega
    have hpY : (p : ℝ) ≤ Y := by
      calc (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN
        _ ≤ Y := Nat.floor_le hYpos.le
    have hYσ : Y ^ σ = Real.exp θ := by
      rw [hYdef, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        div_mul_cancel₀ θ hσ0.ne']
    have hpσpos : (0 : ℝ) < (p : ℝ) ^ σ := Real.rpow_pos_of_pos hp0 σ
    have hpσ_le : (p : ℝ) ^ σ ≤ Real.exp θ := by
      rw [← hYσ]; exact Real.rpow_le_rpow hp0.le hpY hσ0.le
    have hcut_p : 1 / Real.exp θ ≤ (p : ℝ) ^ (-σ : ℝ) := by
      rw [Real.rpow_neg hp0.le, ← one_div]
      exact one_div_le_one_div_of_le hpσpos hpσ_le
    have hsplitrpow : (p : ℝ) ^ (-1 - σ : ℝ) = (p : ℝ)⁻¹ * (p : ℝ) ^ (-σ : ℝ) := by
      rw [show (-1 - σ : ℝ) = (-1 : ℝ) + (-σ) from by ring, Real.rpow_add hp0,
        Real.rpow_neg_one]
    have hfac_nn : 0 ≤ (1 - (g p).re) * (p : ℝ)⁻¹ :=
      mul_nonneg (by linarith [(hre1 p).2]) (by positivity)
    calc (1 / Real.exp θ) * ((1 - (g p).re) / (p : ℝ))
        = (1 - (g p).re) * (p : ℝ)⁻¹ * (1 / Real.exp θ) := by rw [div_eq_mul_inv]; ring
      _ ≤ (1 - (g p).re) * (p : ℝ)⁻¹ * (p : ℝ) ^ (-σ : ℝ) :=
          mul_le_mul_of_nonneg_left hcut_p hfac_nn
      _ = (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ) := by rw [hsplitrpow]; ring
  rw [hPD, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum htermcut) hge

/-- **A6 wave, node 5b — the θ-freed distance identification** (`dist_identification_sigma_theta`).
For a 1-bounded `g` and `σ ∈ (0,1]`, with ANY `θ`:
`∑'_p Re(g p)·p^{−1−σ} ≤ (log(1/σ) + (log 4 + cpeel)) − e^{−θ}·𝔻²(1, g; e^{θ/σ})`.

`SupF.dist_identification_sigma` (:757) is the `θ = 1` instance.  The peel half
(`SupF.prime_sum_sigma`) is untouched — `θ` enters ONLY through the cut, which is the point:
**the two halves of B1 are independent, and the corpus pinned only one of them.** -/
theorem dist_identification_sigma_theta {g : ℕ → ℂ} (hg : ∀ p, ‖g p‖ ≤ 1)
    {σ θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (∑' p : Nat.Primes, (g p).re * (p : ℝ) ^ (-1 - σ : ℝ))
      ≤ (Real.log (1 / σ) + (Real.log 4 + cpeel))
        - (1 / Real.exp θ) * pretDistSq (fun _ => 1) g (Real.exp (θ / σ)) := by
  have hσ1' : (-1 - σ : ℝ) < -1 := by linarith
  have hre1 : ∀ n : ℕ, -1 ≤ (g n).re ∧ (g n).re ≤ 1 := fun n =>
    abs_le.mp (le_trans (Complex.abs_re_le_norm (g n)) (hg n))
  have hP : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-1 - σ : ℝ)) :=
    Nat.Primes.summable_rpow.mpr hσ1'
  have hQ : Summable (fun p : Nat.Primes => (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (by linarith [(hre1 (p : ℕ)).2])
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (fun p => ?_) (hP.mul_left 2)
    exact mul_le_mul_of_nonneg_right (by linarith [(hre1 (p : ℕ)).1])
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsplit_id : (∑' p : Nat.Primes, (g p).re * (p : ℝ) ^ (-1 - σ : ℝ))
      = (∑' p : Nat.Primes, (p : ℝ) ^ (-1 - σ : ℝ))
        - ∑' p : Nat.Primes, (1 - (g p).re) * (p : ℝ) ^ (-1 - σ : ℝ) := by
    rw [← Summable.tsum_sub hP hQ]
    exact tsum_congr (fun p => by ring)
  rw [hsplit_id]
  linarith [prime_sum_sigma hσ0 hσ1, sigma_cut_lower_theta (θ := θ) hg hσ0]

/-! ### A6 wave, nodes 6–7 — THE DEMAND SIDE, AND THE HEAD AT A FREE θ

Node 5 freed the SUPPLY constant to `e^{−θ}`.  The price is that the prime sum is truncated
EARLIER (`e^{θ/σ}` instead of `e^{1/σ}` when `θ < 1`), so the scale floor must be re-derived at
the new truncation.  ⭐ **It costs nothing new: `e^{θ/σ} = e^{1/σ′}` with `σ′ = σ/θ`, so the
θ-floor is `SupF.scale_floor` INSTANTIATED, not re-proved.**  The whole price appears as the
single additive term `2·log(1/θ)` inside the exponent — i.e. a MULTIPLICATIVE CONSTANT
`(1/θ)^{2c}` on the final bound, never a rate.
⇒ 🔑 ***BEFORE CALLING A CONSTANT IMMOVABLE, PRICE THE MOVE: a parameter that costs an ADDITIVE
term inside an exponent costs a CONSTANT FACTOR outside it, and a constant is not a wall.*** -/

/-- **A6 wave, node 6 — the θ-freed scale floor** (`scale_floor_theta`).  For 1-bounded `f, g`,
`0 < σ ≤ θ`, and `e^{θ/σ} ≤ X`:
`𝔻²(f,g;X) − 2·log((σ/θ)·log X) − 48 ≤ 𝔻²(f,g; e^{θ/σ})`.

`SupF.scale_floor` (:869) is the `θ = 1` instance, and this is that theorem re-aimed by the
substitution `σ′ = σ/θ` — **no new Mertens input**.  ⛔ The one genuinely new hypothesis is
`σ ≤ θ`: it is `σ′ ≤ 1`, i.e. the truncation must still sit above `e`. -/
theorem scale_floor_theta {f g : ℕ → ℂ} (hf : ∀ p, ‖f p‖ ≤ 1) (hg : ∀ p, ‖g p‖ ≤ 1)
    {σ θ X : ℝ} (hσ0 : 0 < σ) (hσθ : σ ≤ θ) (hYX : Real.exp (θ / σ) ≤ X) :
    pretDistSq f g X - 2 * Real.log (σ / θ * Real.log X) - 48
      ≤ pretDistSq f g (Real.exp (θ / σ)) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le hσ0 hσθ
  have hσ'0 : (0 : ℝ) < σ / θ := div_pos hσ0 hθ0
  have hσ'1 : σ / θ ≤ 1 := (div_le_one hθ0).mpr hσθ
  have hEq : 1 / (σ / θ) = θ / σ := by
    field_simp
  -- ⛔ `X` is PINNED explicitly: without it `rw [hEq]`'s trailing `rfl` closes the goal by
  -- `le_refl`, ASSIGNING the metavariable `?X := e^{θ/σ}` — a green sub-proof of the wrong
  -- statement.  ⇒ *a rewrite that ends in `rfl` can discharge a goal by INVENTING its
  -- right-hand side; pin every metavariable a `by` block could satisfy for free.*
  have h := scale_floor (X := X) hf hg hσ'0 hσ'1 (by rw [hEq]; exact hYX)
  rwa [hEq] at h

/-- ⭐⭐ **A6 wave, node 7 — THE HEAD BOUND AT A FREE θ** (`head_sigma_bound_theta`).  For a
globally 1-bounded `g`, `σ ∈ (0,1]`, any `t` and ANY `θ`:
`‖F(1+σ+it)‖ ≤ C·(1/σ)·exp(−e^{−θ}·𝔻²(1, g·p^{−it}; e^{θ/σ}))`, `C = exp(cpeel+(log 4+cpeel))`.

**`SupF.head_sigma_bound` (:818) is the `θ = 1` instance, and `1/e` is its `e^{−θ}`.**  Nothing
else in the page moves: the peel half (`prime_sum_sigma`), the Euler bound
(`euler_log_bound`) and the pin (`exponent_shift_eq`) are `θ`-blind.
⇒ 🔑 ***THE CONSTANT THAT LOOKED LIKE A CONSTANT OF NATURE WAS AN INSTANCE.*** -/
theorem head_sigma_bound_theta {g : ℕ → ℂ} (hg : ∀ p, ‖g p‖ ≤ 1)
    {σ θ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (t : ℝ) :
    ‖LSeries (ellLin g) (((1 + σ : ℝ) : ℂ) + (t : ℝ) * Complex.I)‖
      ≤ Real.exp (cpeel + (Real.log 4 + cpeel)) * (1 / σ)
        * Real.exp (-(1 / Real.exp θ)
            * pretDistSq (fun _ => 1) (fun n => g n * costwist (-t) n)
                (Real.exp (θ / σ))) := by
  set g' : ℕ → ℂ := fun n => g n * costwist (-t) n with hg'def
  have hg' : ∀ p, ‖g' p‖ ≤ 1 := by
    intro p
    have hgp : g' p = g p * costwist (-t) p := by rw [hg'def]
    rw [hgp, norm_mul, costwist_norm, mul_one]; exact hg p
  have hs : 1 < (((1 + σ : ℝ) : ℂ) + (t : ℝ) * Complex.I).re := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp; linarith
  have hterm : ∀ p : Nat.Primes,
      (g p * (p : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℝ) * Complex.I))).re
        = (g' p).re * (p : ℝ) ^ (-1 - σ : ℝ) := by
    intro p
    rw [hg'def]; exact exponent_shift_eq σ t p
  have hexp : (∑' p : Nat.Primes,
        (g p * (p : ℂ) ^ (-(((1 + σ : ℝ) : ℂ) + (t : ℝ) * Complex.I))).re)
      = ∑' p : Nat.Primes, (g' p).re * (p : ℝ) ^ (-1 - σ : ℝ) := tsum_congr hterm
  refine le_trans (euler_log_bound g (fun p _ => hg p) hs) ?_
  rw [hexp]
  have hid := dist_identification_sigma_theta (θ := θ) hg' hσ0 hσ1
  refine le_trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hid) (Real.exp_nonneg cpeel)) (le_of_eq ?_)
  rw [← Real.exp_add,
    show cpeel + ((Real.log (1 / σ) + (Real.log 4 + cpeel))
          - (1 / Real.exp θ) * pretDistSq (fun _ => 1) g' (Real.exp (θ / σ)))
        = ((cpeel + (Real.log 4 + cpeel)) + Real.log (1 / σ))
          + (-(1 / Real.exp θ) * pretDistSq (fun _ => 1) g' (Real.exp (θ / σ))) from by ring,
    Real.exp_add, Real.exp_add, Real.exp_log (show (0 : ℝ) < 1 / σ from by positivity),
    mul_assoc]

end Salt.MR
