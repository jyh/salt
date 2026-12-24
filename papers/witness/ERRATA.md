# Errata to the published manuscript (2026-10-25)

This manuscript (`main.tex` beside this file; *The Pearl and the Toll*, published on Zenodo 2026-09-24 as
10.5281/zenodo.22942698, sources 10.5281/zenodo.21828638) says more than its Lean proves in the places listed below.
No Lean statement is wrong. Each place is corrected by the statement shown, which names the declaration it
paraphrases. The manuscript itself is kept as published. Line numbers are `main.tex`'s.

## Credit that the manuscript leaves out (2026-12-22)

The Acknowledgments thank `mathlib` alone, and the introduction calls the proofs and their formalization "joint work of
the author and Claude". Part of the Lean under the theorems is other people's work:

- **The entropy library**: 15 files under `Salt/Entropy/` (`Basic.lean`, `Measure.lean`, `FiniteRange.lean`, `Kernel/`,
  `Mathlib/`) are adapted from the Polynomial Freiman–Ruzsa (PFR) project, organized by Yaël Dillies and Terence Tao
  (its 24 authors are listed in the `CITATION.cff` of `github.com/teorth/pfr`; upstream commit
  `a177b2e4abe4b31c8024b9afebe646bf6bb8f91b`; Apache 2.0, the text in `Salt/Entropy/LICENSE-PFR-Apache-2.0`). Shannon
  entropy, conditional entropy, the chain rule and submodularity in `Salt/Entropy/Basic.lean` are that project's
  definitions and proofs, unchanged but for one notation (its pair `⟨X, Y⟩` is written out as a function). The entropy
  decrement under the witnessed-scale theorem (`logChowla2_witnessed_scale_flat_L_v2`), under its recut form in Theorem
  thm:pearl-recut (`logChowla2_witnessed_scale_flat_L_v2_uniform_win_xceil_cqhoist`), and under the six theorems
  `logChowla2_ineffective` to `logChowla2_ineffective_v6` uses them; the two bounds of the width law
  (`towerFlat_width_ge`, `towerFlat_width_le`) do not.
- **The Selberg sieve**: `Salt/Brun/SelbergPort.lean` is adapted from Arend Mellendijk's SelbergSieve project
  (`github.com/amellendijk/selberg-sieve4`, `Selberg.lean`, `AuxResults.lean` and `SieveLemmas.lean`; Apache 2.0). The
  same eight theorems use its upper bound for sifted sets.
- **Other declarations that the manuscript names**: the seven theorems of the hoist in §sec:limit (the six
  `flat_*_uniform` and `logChowla2_witnessed_scale_flat_L_v2_uniform`) use both libraries, `cofkR_cofactorSupply_L_gk`
  the sieve, and `entropy_per_symbol_le`, `entropy_nonneg_per_symbol` and `tower_telescopeFlat` the entropy library.

Corrected, the last sentence of the Acknowledgments (:1581–1582):
```text
The formalization builds on \textsf{mathlib}, on the entropy library of the Polynomial Freiman--Ruzsa project
(organized by Ya\"el Dillies and Terence Tao; its 24 authors are listed in the \texttt{CITATION.cff} of
\texttt{github.com/teorth/pfr}), which was ported for it, and on Arend Mellendijk's Lean formalization of the
Selberg sieve, which was adapted for it; this work stands on the shoulders of these communities.
```

Corrected, the sentence at :101–105:
```text
The mathematics---the designs, the proofs, and their formalization, apart from the parts credited in the
Acknowledgments---is joint work of the author and Claude (Anthropic's Fable~5 and Opus models), carried out under the
author's direction and ratification; the commit ledger records the collaboration line by line.
```

(The header of `SelbergPort.lean` has named its project since 2026-07-07, and the headers of the 15 entropy files theirs
since 2026-07-16, the days they were added. `AuxResults.lean`, `SieveLemmas.lean` and the credit to the 24 authors of the
PFR project came into them on 2026-12-22. The manuscript never repeated the notices. Which theorem uses which file was
asked on 2026-12-24 of the proof terms of two later builds (December 2026), and each use was found again in the Lean text
at the commit of the manuscript's last change (`37839339`, 2026-08-06). In those builds, no other declaration
that the manuscript names uses either library.
The Zenodo records 10.5281/zenodo.22942698 and 10.5281/zenodo.21828638 do not name the two projects either.)

## The entries

**W1. :571–574, §sec:toll, "What the toll means"**. The sentence:
```text
There is no slack to find: the entire price of crossing $\log 2$ at design constant $A$ is $4^{A}$ in
doubly-logarithmic width, and both directions of that sentence are theorems.
```

Corrected:
```text
There is little slack to find: the price of crossing $\log 2$ at design constant $A$ lies between $4^{(20/21)A}$
and $\frac{21}{20}\,4^{A}$ in doubly-logarithmic width, and both bounds are theorems.
```

(The two bounds are `towerFlat_width_ge` and `towerFlat_width_le` (`Salt/Entropy/Chowla/TowerFlat.lean`), the
paper's Theorems thm:tollge and thm:tollle; no declaration states the price as exactly $4^{A}$. The manuscript's own
bracket, eq:bracket at :490–493, says so.)

(The same claim in short at :579–580, *"On the flat road the toll is a factor $4^{A}$ on the width"*: read it as the
bracket above.)

**W2. :97–100, abstract**. The sentence:
```text
Every theorem in this paper is verified by the Lean~4 kernel over \textsf{mathlib}, with axiom base exactly
$\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$; nothing rests on informal argument.
```

Corrected:
```text
Every theorem in this paper names a Lean~4 declaration that the kernel checks over \textsf{mathlib}, with the axiom
base Appendix~\ref{app:index} states for each. Where a theorem's wording says more than its declaration (the entries
here), the declaration is what is proved.
```

(The flagship's F28 corrects the same sentence, `papers/flagship/ERRATA.md`. Measured 2026-10-25: all 17 theorem,
proposition, corollary, lemma and definition environments of this manuscript name a declaration. The axiom column of
Appendix A is not re-measured here.)

**W3. :271–275, introduction**. The sentence:
```text
The hypotheses sort in \S\ref{sec:pearl-hyp}: the eight riders are six ceilings on constants the theorem itself
produces and two windows of Siegel genre, and it is the Siegel pair that survives every removal \S\ref{sec:limit}
performs.
```

Corrected:
```text
The hypotheses sort in \S\ref{sec:pearl-hyp}: the eight riders are six ceilings on constants the theorem itself
produces and two windows of Siegel genre. \S\ref{sec:limit} removes the two windows first; what survives every
removal is Siegel's ineffective constant, carried by the rider $e^{-100} \le K_s$ and the cushion.
```

(`logChowla2_ineffective_v6` (`Salt/MR/RegisterCompose.lean:322`), the end of §sec:limit's chain, has neither window
among its hypotheses: they are `x₀ ≤ e^{e^{3.2A}/10}` and `H_opq ≤ ⌈e^{e^{3.2A}}⌉`, and its statement binds no `x₀` or
`H_opq`. The manuscript's own §sec:limit, :1278, opens the chain with "Step 1: the Siegel pair, by the limit", and
:288–290 names the surviving pair as `K_s` and the cushion.)

**W4. :119–126, abstract**. The sentence:
```text
The second theorem, the \emph{pearl}, is conditional and we name its conditionality at the statement: at every design
constant $A$ above an explicit floor there is a Chowla regime whose window base is pinned at
$\lceil e^{e^{3.2A}}\rceil$, and for that regime the logarithmically averaged two-point Chowla correlation does not
fail at the witnessed scale, on a list of hypotheses given in full in \S\ref{sec:pearl}: one analytic constant of the
band lane, eight numeric riders on constants the theorem itself produces, and two carried predicates.
```

Corrected:
```text
The second theorem, the \emph{pearl}, is conditional and we name its conditionality at the statement: for every
floor $A_0 \ge 162$ there are a design constant $A \ge A_0$ and a Chowla regime whose window base is pinned at
$\lceil e^{e^{3.2A}}\rceil$, and for that regime the logarithmically averaged two-point Chowla correlation does not
fail at the witnessed scale, on a list of hypotheses given in full in \S\ref{sec:pearl}: one analytic constant of the
band lane, eight numeric riders on constants the theorem itself produces, and two carried predicates.
```

(`logChowla2_witnessed_scale_flat_L_v2` (`Salt/MR/S16FlatFinal.lean:131`), Theorem thm:pearl, takes `A₀` with
`162 ≤ A₀` and produces one `A` with `A₀ ≤ A`; the manuscript's own :1201–1202 says "the theorem produces, for every
`A₀`, some `A ≥ A₀`". The hoisted form of §sec:limit, `logChowla2_witnessed_scale_flat_L_v2_uniform`
(`Salt/MR/S16Uniform.lean:978`), does hold at every `A` with `162 ≤ A` and `budgetAFlat ε β ≤ A`, but
`budgetAFlat ε β = 2304·log 4/(ε⁶β²)` is computed from constants the theorem produces, and only `0 < β` is known of
`β`, so that floor is not explicit.)

(Copies, measured 2026-10-25: the same claim stands in `pi-overview-draft.md` beside this file, a draft, and in the
description of the Zenodo record 10.5281/zenodo.22942698, which reproduces the abstract. W2's sentence stands in both
too. This file corrects them; the record's metadata is left as published.)

**W5. :1437–1439, "The five riders, by nature", the $K_{\mathrm{vt}}$ item**. The sentence:
```text
This is the single point at which Siegel's ineffective constant enters, and the cushion is therefore carried by
name, with the trace behind it rather than a bound.
```

Corrected:
```text
This is the one leg of the cushion that is not effective in $q$: the minimum is the extreme-value theorem's, which
is where a Siegel-type ineffectivity would enter, and the cushion is therefore carried by name, with the trace
behind it rather than a bound.
```

(The declaration, `Salt.MR.LFunction_band_lower` (`Salt/MR/SiegelArm.lean:172`), uses no Siegel input. Its docstring
says the minimum "is NOT effective in `q`: that, and only that, is where Siegel's ineffective constant would enter".
Siegel's theorem itself enters the corollary elsewhere: `xiCarveWidth_of_siegel` (`Salt/MR/PortClose.lean:76`)
obtains `siegel_real_carve` (`Salt/MR/PortAssembly.lean:1211`), which obtains `Salt.SW.siegel_theorem`. The
sentence holds only inside its own paragraph. Found by math's reach census, salt #525.)

(The record over this sentence, measured 2026-11-28: `o88-2026-10-25-98` in `.prose-lean-reads` hashes one span,
because the claim splitter does not cut after `\leanname{…}`: the sentence before this one (the extreme-value
minimum, which holds) and this one. Its read stands for the first sentence; this entry governs the second.)

**W6. :949, Table tab:dials, the $\delta_0$ row**. The row:
```text
$\delta_0$ & the spine's budget decrement & $\tfrac{1}{838400}\le\delta_0$, attained exactly & exported witness \\
```

Corrected:
```text
$\delta_0$ & the spine's budget decrement & $\tfrac{1}{838400}\le\delta_0$, true at $\tfrac{1}{837783}$ & exported witness \\
```

(`logChowla2_witnessed_scale_flat_L_v2` (`Salt/MR/S16FlatFinal.lean:131`), Theorem thm:pearl, states only the lower
bound `1/838400 ≤ δ₀`. The witness its proof exports is the head's mint `δ₀ = cD3/(16·C)·ε/4`
(`Salt/Entropy/Chowla/HloExportFlat.lean:271`) at `cD3 = 1/4` (`Salt/Entropy/Chowla/HeadPinLeaves.lean:74`),
`C = 1 + 2·(2·log 4) = 1 + 8·log 2 ≈ 6.5452` (`HeadPinLeaves.lean:142`, called at `HloExportFlat.lean:247`) and
`ε = 1/500`, which is `1/(128000·(1 + 8·log 2)) ≈ 1/837782.7`, above the pin by 0.074 %. The pin is that mint's floor
at `1/4 ≤ cD3` and the cap `C ≤ 655/100`: `eps500_pin_facts` (`Salt/Entropy/Chowla/HeadPinEps.lean:30`) proves
`1/838400 ≤ cD3/(16·C)·ε/4` under those bounds. At `h`, `hδ₀le` (`Salt/MR/StridePairReceipt.lean:1865`) bounds the
same mint above by `1/(837782·h²)`. The $\varepsilon$ row's "attained exactly" holds: `eps500_pin_facts` gives
`ε = 1/500`. Found by kent's non-author read of salt's O88 records, 2026-11-28.)

(Copies, measured 2026-11-28: "attained exactly" stands only at :946 and :949 of `main.tex`; the abstract,
`pi-overview-draft.md`, `ARXIV-PACKAGE.md` and the description of the Zenodo record 10.5281/zenodo.22942698 do not
state δ₀'s pin.)

**W7. :271–275, introduction (W3's own corrected text)**. W3 kept the count from the sentence it corrected:
```text
the eight riders are six ceilings on constants the theorem itself produces and two windows of Siegel genre.
```

Corrected (in the manuscript's sentence and in W3's corrected text alike):
```text
the eight riders are four ceilings and two floors on constants the theorem itself produces, and two windows of
Siegel genre.
```

(`logChowla2_witnessed_scale_flat_L_v2`, `Salt/MR/S16FlatFinal.lean:131`, has eight rider arrows: the ceilings `Kc ≤ 2 ^ 539`,
`Ct ≤ 2 ^ 23`, `T₀ ≤ Real.exp (Real.exp 100)` and `Kq ≤ Real.exp 100`; the floors `Real.exp (-100) ≤ cs` and
`Real.exp (-100) ≤ Ks`; and the two windows on `x₀` and `H_opq`. W3's corrected text itself names the floor
`e^{-100} \le K_s`. Found by a read of the paper's baselined claim sentences against their statements, 2026-11-28.)

(Copies, measured 2026-11-28: "six ceilings" stands at :272 of `main.tex` and in W3; the abstract, `pi-overview-draft.md`,
`ARXIV-PACKAGE.md` and the Zenodo record's description do not state the riders' kinds.)

**W8. :89–91, the title footnote**. The sentence:
```text
This work was developed in collaboration with Claude (Anthropic's Fable~5 and Opus models); see \S\ref{sec:method} and the
repository's commit ledger, in which every commit is co-authored.
```

Corrected:
```text
This work was developed in collaboration with Claude (Anthropic's Fable~5 and Opus models); see \S\ref{sec:method} and the
repository's commit ledger, in which most commits carry a \texttt{Co-Authored-By} line naming Claude.
```

(Measured 2026-12-08 at salt `37839339`, the last commit to change `main.tex`, 2026-08-06, the Zenodo version's date:
1,881 of the 1,987 non-merge commits carry a `Co-Authored-By` line naming Claude; 106 carry none, 67 of them from July
and 39 from August. The same count at the flagship's `514fd3c5` reproduces its F33 figures, 1,962 of 2,135 and 173.)

(Copies, measured 2026-12-08: the same sentence is the flagship's F33, corrected in the flagship's errata on 2026-10-25 and
not carried here then; the Zenodo record's description, `pi-overview-draft.md` and `ARXIV-PACKAGE.md` do not state it.)

**W9. :1457–1459, the end of §sec:limit (and W3's corrected text)**. The sentence:
```text
The wall the campaign met in July, and did not pass, is the only hypothesis left standing inside the statement: Siegel's
ineffective constant, named twice.
```

Corrected:
```text
The wall the campaign met in July, and did not pass, is the only hypothesis left standing inside the statement: the
Siegel obstruction, met twice, as Siegel's ineffective constant in the rider $e^{-100} \le K_s$ and as an
extreme-value minimum, not effective in $q$, in the cushion.
```

W3's corrected text, likewise:
```text
\S\ref{sec:limit} removes the two windows first; what survives every removal is the Siegel obstruction, carried by
the rider $e^{-100} \le K_s$ (Siegel's ineffective constant) and by the cushion (an extreme-value minimum not
effective in $q$).
```

(Read 2026-12-09 at salt main `ec3185d6`. `logChowla2_ineffective_v6` (`Salt/MR/RegisterCompose.lean:322`) carries both
as hypotheses inside its statement. `Ks` is minted at one site, `siegel_real_carve` (`Salt/MR/PortAssembly.lean:1211`),
whose proof builds it from `Salt.SW.siegel_theorem`'s constant, obtained at :1216; the `Ks` trace in `Salt/MR/All.lean`
(its ⟦THE TRACE⟧ paragraph) names that site, and W5's note follows the same chain. The manuscript names
`LFunction_band_lower` for the cushion's third leg (:1436, and the table row at :1723–1724), at `SiegelArm.lean:161`,
its line at the manuscript's commit `37839339`; at main it is `Salt/MR/SiegelArm.lean:172`. That declaration applies the
extreme-value theorem on a compact box and uses no Siegel input. Its docstring says the minimum "is NOT effective in
`q`: that, and only that, is where Siegel's ineffective constant would enter". So the two places carry two different
constants, as W5 found for :1437–1439, and "named twice" counted one constant where there are two. The abstract
(:137–138), :297 and :1423 say "the Siegel obstruction" and "one obstruction", and they stand, because both places meet
that obstruction; so does the row label "Siegel leg" in Appendix A (:1723). Copies, measured 2026-12-09: the "constant"
form occurs only here and in W3's corrected text. `pi-overview-draft.md` and the Zenodo record's description carry the
abstract's "obstruction" sentence. The dated records `docs/blueprints/flags.md` and
`docs/exploration/summit-dossier-0802.md` say "the Siegel obstruction, named twice", and are left as written. Not
affected: the corollary's statement, both hypotheses, and every Lean name.)

**W10. :1005–1009, §sec:pearl-hyp's outer hypothesis (and :1291–1293 in §sec:chain, :1549–1553 in §sec:method)**. The
sentence:
```text
It is not of Siegel genre: the constant is effective, and a trace of every existential hop that mints it puts it at
$\log C_{\mathrm{band}} \approx 22\,661$, dominated by a literal double-exponential threshold in the zero-free-region
lane. So the numeral $40$ is not payable as stated.
```

Corrected:
```text
It is not of Siegel genre: the constant is effective. A trace of every existential hop that mints it puts it at
$\log C_{\mathrm{band}} \approx 22\,661$, dominated by a literal double-exponential threshold in the zero-free-region
lane, at a floor $\delta \ge 7.7\cdot10^{-16}$ on one compactness minimum in the $\zeta$ row. The corpus does not prove
that floor, and the route it has priced for that minimum, which is not built, would reach a far smaller one, so
$22\,661$ is a lower estimate of the value a trace at a proven floor would give. Either way the numeral $40$ is not
payable as stated.
```

(Added 2026-12-22. The last sentence of this correction is out of date. `Salt.MR.s16BandLaneCBoundedL_holds`
(`Salt/MR/BandRiderBoundedL.lean`), on main since 2026-12-21, proves the hypothesis with the numeral 40 at every `K`,
with the constant 129. The estimate is not sharper: the hypothesis leaves its threshold `x₀` free, and the proof takes a
larger one, which is not computed.)

:1291–1293. The sentence:
```text
The band constant is $A$-free and $K$-free, a property that Step 4 will need in the stronger form of one witness
$A_{\mathrm{win}} \approx 3.5\cdot10^{4}$ serving every lever.
```

Corrected:
```text
The band constant is $A$-free and $K$-free, a property that Step 4 will need in the stronger form of one witness
$A_{\mathrm{win}}$ serving every lever ($3.5\cdot10^{4}$ at the traced $22\,661$, which \S\ref{sec:pearl-hyp} records
as a lower estimate).
```

:1549–1553. The sentence:
```text
The band-lane constant is carried as a hypothesis whose stated numeral, $\log C_{\mathrm{band}} \le 40$, is not
payable as stated: the trace of every existential hop that mints it puts it near $22\,661$, and \S\ref{sec:limit}
records what the window that replaced it costs.
```

Corrected:
```text
The band-lane constant is carried as a hypothesis whose stated numeral, $\log C_{\mathrm{band}} \le 40$, is not
payable as stated: the trace of every existential hop that mints it puts it at $22\,661$, a lower estimate
(\S\ref{sec:pearl-hyp}), and \S\ref{sec:limit} records what the window that replaced it costs.
```

(Read 2026-12-09 at salt main `ec3185d6`. The trace is `docs/exploration/cmu-hunt-0802.md`, which calls 22 661 its
"honest ceiling on the constant the chain actually produces" (:4–5): a ceiling only at the floors in its §2, not a
bound the corpus proves. Its §2 names two leaves in the ζ row that are minima on a compact set and sit under a
division, and says "floors ε₀ ≥ 1.9e-5 and δ ≥ 7.7e-16 make them vanish into
existing literals — but without floors, no numeric discharge at any A". The ε₀ floor is now proven:
`Salt/SW/EpsilonZero.lean` §6 gives ε₀ = 2·10⁻⁵. The δ floor is not. `EpsilonZero.lean` §5 floors two of the three
pieces of the `Zc_patch_lower` rectangle and takes the third, the band `{a ≤ Re z ≤ 2, |Im z| ≤ 2, ‖z − 1‖ ≥ 1/5}`, as
a hypothesis (`Zc_patch_lower_of_band`, :413). The flag that landed it (`docs/blueprints/flags.md:19879`) says the
7.7·10⁻¹⁶ "is what the constant WOULD need to vanish into existing literals, not what this proof technique yields". It
estimates the floor its route (a), a "multi-wave" segment integration, would reach at "δ₀ ~ e^{−14000}", and :19881
expects about e^{−13000} after the ε₀ sharpening. `docs/exploration/one-wall-scout-dossier-0805.md` F3 (:15–16) finds
that estimate "wrong by a factor ~25 in the exponent" (its 757 is a Borel–Carathéodory constant, not a zero count) and
re-prices the route at "log(1/δ₀) ≈ 485". No floor on the band is proven, and each of these estimates lies far below
7.7·10⁻¹⁶ ≈ e^{−34.8}; the corrected sentence states the direction and no estimate. δ sits under a division in
`zeta_inv_shallow`'s constant, so a smaller floor gives a larger $C_{\mathrm{band}}$; the dossier's :208 prices the
δ-leaf's entry into that constant at about 530 and asks for the rest of the hop to $C_{\mathrm{band}}$ to be priced,
and it has not been. "Effective" stands: the flag calls its route "explicit, effective". :1293's 3.5·10⁴ is
(22 661 + 20)/0.64 = 35 439, the window's root at the traced figure (`FlatFloorBump.lean` §2b); in the Lean a `max`
over the constant discharges the window, so no theorem depends on the number. Copies, measured 2026-12-09: in the
manuscript, these three places only. Four docstring lines stated the figure as the constant's value: two in
`FlatFloorBump.lean` §2b (one called it "the traced ceiling"), one in `RiderTrace.lean`'s priced repair ("a true value
of `22 661`") and one in `All.lean`'s band-window block. Two in `S16Uniform.lean` (§9 and the docstring of
`s16_bandLaneWinL_holds_uniform`) stated its neighbours, `log C_mu ≈ 22 656` and `Awin ≈ 35439`, which the same trace
gives (`Cband = 2·C_mu·4³ + 1`, and the window's root), so they are lower estimates for the same reason. A later
docstring-only commit of 2026-12-09 marks each of the six as a lower estimate and points here. The dated records
`docs/exploration/cmu-hunt-0802.md:5` and :45, `summit-dossier-0802.md:97` and :108 and `docs/blueprints/flags.md:18847`
and :19851 state the figure, and `flags.md:18847` and :19255 its root 35 439; they are left as written. Not affected:
the hypothesis's statement, the numeral 40, the window that replaced it, and every Lean name.)

**W11. :869–930, Theorem thm:pearl, part (d), and its introduction form at :248–264; :1123–1167, Theorem
thm:pearl-recut; :1345–1390, Corollary cor:v6**. The three statements bind their constants themselves and then assume
bounds on them:
```text
there exist [...] $K_s$ [...] with [...] $0 < K_s$ [...] such that, under [...] $e^{-100} \le K_s$, [...]
```

Corrected: cite this in place of the three.
```text
For every $A_0$ there are a rational $\varepsilon$ with $\tfrac1{500} \le \varepsilon \le \tfrac12$, an $A \ge A_0$ and a
Chowla regime $R$ with margin $\varepsilon$ and $R.H_- = \mathrm{flatDesignBase}(A)$ such that
$\bigl|\sum_{x/\omega < n \le x} \lambda(n)\lambda(n+1)/n\bigr| \le \varepsilon\log\omega$ at $R$'s data.
```

(Read 2026-12-18 at salt main `6aeaa349`. **What is proved:** `logChowla2_v7_rated` (`Salt/MR/V7Rated.lean:896`,
2026-08-30), the statement above, with no hypothesis and no rider. It postdates the manuscript's text and is built by the
same construction, with every rider discharged inside. **What the three printed statements do not carry:** $K_s$ is
chosen by the statement, and only $0 < K_s$ is said of it. A choice $K_s < e^{-100}$ makes the rider false, so everything
after it holds whatever it says; the two theorems' band-lane hypotheses are not needed either. All three are true, and
their proofs build, under the riders, the regime they describe, but a reader who has only the statement cannot recover
it. The same holds of the steps of §sec:chain that end in a rider on $K_s$, and of the abstract's account of the second
theorem. §sec:limit's discussion of the riders' truth is about the constants of the proof, which the statements do not
name. Not affected: the toll theorems of §sec:toll, and every Lean name.)
