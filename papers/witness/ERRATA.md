# Errata to the published manuscript (2026-10-25)

This manuscript (`main.tex` beside this file; *The Pearl and the Toll*, published on Zenodo 2026-09-24 as
10.5281/zenodo.22942698, sources 10.5281/zenodo.21828638) says more than its Lean proves in the places listed below.
No Lean statement is wrong. Each place is corrected by the statement shown, which names the declaration it
paraphrases. The manuscript itself is kept as published. Line numbers are `main.tex`'s.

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
whose proof builds it from `Salt.SW.siegel_theorem`'s constant, obtained at :1216; the `Ks` trace in
`Salt/MR/All.lean:7910–7911` names that site, and W5's note follows the same chain. The manuscript names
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
