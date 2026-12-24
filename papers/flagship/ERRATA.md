# Errata to the submitted manuscript (2026-10-22)

This manuscript (`main.tex` beside this file; submitted to Forum of Mathematics, Pi on 2026-08-18; Zenodo
10.5281/zenodo.23106948) says more than its Lean proves in the places listed below. No Lean statement is wrong.
Each place is corrected by the statement shown, which names the declaration it paraphrases (salt `4844dbc6`).
Since submission, a later declaration (`logChowla2_v7_rated`, 2026-08-30) proves the window bound of Theorem
thm:spine with no hypothesis, at one opaque margin; see C1. A revised manuscript is in preparation. The
manuscript itself is kept as submitted.

## Credit that the manuscript leaves out (2026-12-22)

The Acknowledgments thank `mathlib` alone, and the introduction calls the proofs and their formalization "joint work of
the author and Claude". Part of the Lean under the theorems is other people's work:

- **The entropy library**: 15 files under `Salt/Entropy/` (`Basic.lean`, `Measure.lean`, `FiniteRange.lean`, `Kernel/`,
  `Mathlib/`) are adapted from the Polynomial Freiman–Ruzsa (PFR) project, organized by Yaël Dillies and Terence Tao
  (its 24 authors are listed in the `CITATION.cff` of `github.com/teorth/pfr`; upstream commit
  `a177b2e4abe4b31c8024b9afebe646bf6bb8f91b`; Apache 2.0, the text in `Salt/Entropy/LICENSE-PFR-Apache-2.0`). Shannon
  entropy, conditional entropy, the chain rule and submodularity in `Salt/Entropy/Basic.lean` are that project's
  definitions and proofs, unchanged but for one notation (its pair `⟨X, Y⟩` is written out as a function). The entropy
  decrement under `log_chowla_two_door_only` and `log_chowla_two_budget_head` uses them.
- **The Selberg sieve**: `Salt/Brun/SelbergPort.lean` is adapted from Arend Mellendijk's SelbergSieve project
  (`github.com/amellendijk/selberg-sieve4`, `Selberg.lean`, `AuxResults.lean` and `SieveLemmas.lean`; Apache 2.0). The
  same two theorems use its upper bound for sifted sets. So do the master estimate (`hb_l2c_master_unconditional`, through
  the pair sieve, and `glue_master`, which applies it), the gap theorem (`sufficient_true_not_parityInv`), and two entries
  of the parity census: Brun's theorem (`parityInv_N6_2`) and the upper bound for the number of twin primes
  (`parityInv_N5_3`).
- **A sieve file of mathlib**: `Salt/BrunLower/LowerMoebius.lean` follows the proofs of two theorems of mathlib's
  `Mathlib/NumberTheory/SelbergSieve.lean` (Arend Mellendijk, Apache 2.0), with the inequality reversed.
  `LowerMoebius.lean` is used by `twin_almost_prime`, by `chen_omega_prod_le_three`, and by three entries of the parity
  census: the twin almost-prime bound (`parityInv_twin_almost_prime`) and Chen's two theorems
  (`parityInv_chen_headline`, `parityInv_chen_second`).

Corrected, the last sentence of the Acknowledgments (:1017–1018):
```text
The formalization builds on \textsf{mathlib}, on the entropy library of the Polynomial Freiman--Ruzsa project
(organized by Ya\"el Dillies and Terence Tao; its 24 authors are listed in the \texttt{CITATION.cff} of
\texttt{github.com/teorth/pfr}), which was ported for it, and on Arend Mellendijk's Lean formalization of the
Selberg sieve, which was adapted for it; this work stands on the shoulders of these communities.
```

Corrected, the sentence at :190–194:
```text
The mathematics---the designs, the proofs, and their formalization, apart from the parts credited in the
Acknowledgments---is joint work of the author and Claude (Anthropic's Fable~5 and Opus models), carried out under the
author's direction and ratification; the commit ledger records the collaboration line by line.
```

(The header of `SelbergPort.lean` has named its project since 2026-07-07, and the headers of the 15 entropy files theirs
since 2026-07-16, the days they were added. `AuxResults.lean`, `SieveLemmas.lean` and the credit to the 24 authors of the
PFR project came into them on 2026-12-22. The manuscript never repeated the notices. Which theorem uses which file was
asked on 2026-12-24 of the proof terms of two later builds (December 2026), and each use was found again in the Lean text
at the commit of the manuscript's last change (`514fd3c5`, 2026-08-18). In those builds, no other declaration
that the manuscript names uses either library or `LowerMoebius.lean`.
The Zenodo record 10.5281/zenodo.23106948 does not name the two projects either.)

## A claim dated after submission: the 7/8 claim (2026-10-22)

OpenAI's preprints dated 2026-09-30 and 2026-10-01 (published with Lean sources at `github.com/openai/math` from
2026-10-06) claim that no Dirichlet L-function has a zero with real part above 7/8, for every modulus and every
character, and that there are no Siegel zeros. The Lean proof of the 7/8 claim was kernel-checked on our machine,
2026-10-22, from OpenAI's pinned source (`openai/math` 1581d4cbdd69): the full environment of 561,427 declarations
replayed by `leanchecker --fresh`, and the theorem depends on the three standard axioms only (`#print axioms`). The
statement was matched by elaboration, not by OpenAI's comparator; OpenAI's 23 patches to third-party packages were
applied as their build applies them, and their content was not read (mathlib is not patched); and this checks their
Lean proof, not the preprint's argument. The steps of that run are written down as
`scripts/replay_openai_seven_eighths.sh`, with checks added since the run; the script as it stood that day was then run
end to end, from a fresh directory on 2026-10-22, and exited 0 with its planted control rejected. This repository does
not import that proof. It restates the 7/8 statement over its own mathlib as `DirichletSevenEighths` and proves that it
implies `NoSiegelZeros` (`noSiegelZeros_of_sevenEighths`, in `Salt/TwinBar/SevenEighthsClaim.lean`). OpenAI's mathlib
(`d13f23b7`) and this repository's (`360da6fa`) agree on the six definitions compared at the top of the statement's
chain (`DirichletCharacter.LFunction`, `ZMod.LFunction`, `DirichletCharacter`, `MulChar`, `ZMod`, `Complex.re`); below
them, 591 definitions differ structurally, and their equivalence has not been checked. So OpenAI's theorem does not
discharge `DirichletSevenEighths` here. If `DirichletSevenEighths` holds (the 7/8 statement over this repository's
mathlib, `360da6fa`), the fulcrum hypothesis F(C) is false at every C > 0, including the C⋆ of the manuscript: a
witness of modulus q with C log q > 8 has a zero ρ with |1 − ρ| < 1/8, so Re ρ > 7/8, which the claim excludes, since
the character is nontrivial. The dichotomy TPC ∨ NoSiegelZeros is then decided through its NoSiegelZeros side and says
nothing about twin primes; the manuscript's twin horn, "Siegel zeros produce infinitely many twin primes", is an
implication whose hypothesis would be false, so it would hold vacuously; and the reality theorem at C ≥ 253696 and the
Deuring–Heilbronn repulsion contract hold vacuously. The deductions about F(C) and the vacuous horns are short and are
not formalized here; the step to `NoSiegelZeros` is. The claim makes no Lean statement the manuscript cites false. The
manuscript's framing of F(C) as a live hypothesis is what the claim, if it holds, overtakes.

## The five corrected statements (what the Lean proves)

**C1, log-Chowla.** `log_chowla_two_door_only` (Salt/Entropy/Chowla/SpineFinal.lean:950) proves: there are δ₀ > 0
and one regime R (one x, one ω, one ε) such that, if `MRTUniformity R δ` holds for some 0 < δ ≤ δ₀, then
|Σ_{x/ω < n ≤ x} λ(n)λ(n+1)/n| ≤ ε·log ω (that inequality is `¬ logChowla2Fails`, ChowlaFailure.lean:59).
`log_chowla_two_budget_head` (SpineFinal.lean:751) gives, at one fixed ε, such a regime above every floor on
`R.Hlo`, under the weaker hypothesis `MRTUniformityXi` (`mrtUniformity_implies_xi`, MRTDoor.lean:121). Neither
states the logarithmic two-point Chowla statement (the limit as x → ∞, which is Tao's theorem), and the hypothesis
is assumed at the constructed regime, not proved.
**Added 2026-12-18:** cite the head version. `log_chowla_two_door_only` chooses δ₀ together with R, and at every regime
the hypothesis is false for small δ, so that statement holds whatever its conclusion says (F49).
**Added 2026-10-21:** a later declaration, `logChowla2_v7_rated`
(Salt/MR/V7Rated.lean:896, landed 2026-08-30, in MR/All.lean's `#audit_axioms` list, no `sorry`), proves the same
window inequality **with no hypothesis**: for every floor `A₀`, at an opaque ε ≥ 1/500 (which the statement lets
depend on `A₀`) and a regime above `A₀`. It is still a
single-scale bound and does not state the limit. So the short form below is exact for `log_chowla_two_door_only`
and the 08-18 manuscript's Theorem thm:spine; a sentence about **the corpus's** Chowla result now reads "a
single-scale bound on the two-point logarithmic Chowla sum, proved with no hypothesis at one opaque margin
(2026-08-30); the limit statement is not formalized".
*Short form:* "a single-scale bound on the two-point logarithmic Chowla sum, at one constructed regime, assuming a
Matomäki–Radziwiłł–Tao-type uniformity hypothesis at that regime".

**C2, minimality.** `FulcrumQualityMin C` (Salt/Fulcrum/Basic.lean:61) is a definition. No Lean declaration states
that it is minimal, weakest, or the weakest hypothesis for any engine. "Weakest" describes how it was found.
*Short form:* "the fulcrum hypothesis F(C)", with no superlative.

**C3, strengthened / effective.** `fulcrum_dichotomy` (Salt/Fulcrum/Dichotomy.lean:102) assumes `hC : 0 < C` and
`hEngine : FulcrumQualityMin C → TwinPrimeConjecture` and concludes `HeathBrownDichotomy`, i.e. TPC ∨
NoSiegelZeros (SiegelTwin.lean:97). Infinitely many Siegel zeros give F(C) for every C > 0
(`imsz_gives_fulcrum_witnesses`, Gadget.lean:128), so the hypothesis implies Heath-Brown's statement, which is
equivalent to the conclusion (`heathBrown_iff_dichotomy`, SiegelTwin.lean:136; the composition is not itself a named
lemma). The theorem is not stronger than Heath-Brown's; it says an engine that starts from F(C) would suffice. The
¬F horn, `not_fulcrum_implies_noSiegelZeros` (Dichotomy.lean:82), is unconditional (given `0 < C`), and its constant
is a bare existential reached by contradiction; no numeral is extracted (its docstring, Dichotomy.lean:79–81:
"effective-in-(Q, c(Q)) only in principle, no extracted numeral").
*Short form:* "a conditional form of Heath-Brown's dichotomy, with the engine as a named hypothesis; the ¬F horn is
unconditional, its constant not computed".

**C4, rate / census.** `neutrality_rate` (Salt/HB/SignRate.lean:53) proves S₁ ≤ S₂(f) for every sign function f
(`S1_le_S2Gen`, SignChain.lean:516) and returns its own hypothesis `hbudget` as the upper bound, through the ring
identity `S2Gen_sub_S1_eq` (SignChain.lean:524). For a general sign function no upper bound on S₂ − S₁ is proved
(the generic master `hb_l2c_masterGen` exists only in a comment, SignRate.lean:66–78). For real characters,
`hb_l2c_master_unconditional` (Salt/HB/L2cMasterUncond.lean:85) bounds S₂ − S₁ unconditionally, in the range
100¹⁶ ≤ z, Lwin(x)⁸ ≤ z, z³ ≤ x, by a row that does
not involve the pretense sum, plus a row proportional to `PretenseSum χ`, plus an error row; so no Lean statement
makes the price "exactly a pretense sum". At f = λ the difference is zero (`S2Gen_lamR_eq_S1`,
SignLiouville.lean:97; λ's pretense sum is zero, `PretenseSumGen_lamR_eq_zero`, :109). The census
(Salt/Parity/Instances.lean) applies `parityInv_of_closed` (Salt/Parity/Z.lean:120), which holds for every true
proposition, to ten theorems; it carries no information about them (Instances.lean:25–28).
*Short form:* "the transfer inequality S₁ ≤ S₂(f)"; the census is not cited as a result.

**C5, VMVT.** `vmvt` (Salt/Vmvt/Summit2.lean:151) proves `VmvtBound k r x` (Vmvt/MeanValue.lean:172):
J_k(x, kr) ≤ k^{24k²r} · x^{2rk − k(k+1)/2 + η}, η = ½k²(1 − 1/k)^r, for k ≥ 2, r ≥ 1, x ≥ 1. That is the classical
Vinogradov mean value bound (Vaughan's notes, Thm 24.5), with an explicit constant, not the main conjecture proved by Bourgain–Demeter–Guth and
by Wooley. *Short form:* "the classical Vinogradov mean value bound".

## The entries

Line numbers are `main.tex`'s; page numbers are the submitted PDF's where known. Each entry quotes the sentence
as submitted and the sentence that corrects it, both as TeX source.

**F1. :157–158, abstract, p. 1 [C2].** The sentence:
```text
the zero's reality is derived rather than assumed, and the fulcrum is proved minimal for the engine that consumes it.
```

Corrected:
```text
the zero's reality is derived rather than assumed.
```

**F2. :159–160, abstract, p. 1 [C4].** The sentence:
```text
Around it we prove kernel-checked zero-free regions for $\zeta$, a Deuring--Heilbronn repulsion contract, an
exchange-rate neutrality theorem pricing transfer-based routes to twins, and the parity gap as a mathematical object.
```

Corrected:
```text
Around it we prove kernel-checked zero-free regions for $\zeta$, a Deuring--Heilbronn repulsion contract, the
transfer inequality $S_1 \le S_2(f)$ for every real sign function $f$, and the parity gap as a mathematical object.
```

**F3. :198–201, overview, pp. 1–2 [C2].** The sentence:
```text
Siegel zeros produce infinitely many twin primes; the fulcrum is proved minimal for the engine that consumes it,
with the zero's reality \emph{derived} rather than assumed.
```

Corrected:
```text
Siegel zeros produce infinitely many twin primes, with the zero's reality \emph{derived} rather than assumed.
```

**F4. :211–213, overview, p. 2 [C4].** The sentence:
```text
the \emph{exchange-rate wall}, a neutrality theorem over arbitrary real sign functions that prices every
transfer-based route to twins;
```

Corrected:
```text
the \emph{exchange-rate wall}: the transfer inequality $S_1 \le S_2(f)$ over arbitrary real sign functions, with
equality at $f = \lambda$, and for real Dirichlet characters, in a stated range, an unconditional upper bound on
$S_2 - S_1$;
```

**F5. :215–217, overview, p. 2 [C4].** The sentence:
```text
a predicate $Z$ with a kernel-checked theorem that no twin-sufficient, parity-invariant completion exists,
together with a census placing ten headline theorems of the corpus inside the parity-invariant cone.
```

Corrected:
```text
a predicate $Z$ with a kernel-checked theorem that no twin-sufficient, parity-invariant completion exists.
```

**F6. :217–220, overview, p. 2 [C1].** The sentence:
```text
As a byproduct, the logarithmic two-point Chowla statement---a theorem of Tao---is machine-checked conditionally
on a single named uniformity hypothesis.
```

Corrected:
```text
As a byproduct, at one constructed regime the two-point logarithmic Chowla sum over one window is bounded by
$\varepsilon\log\omega$, assuming a Matom\"aki--Radziwi\l\l--Tao-type uniformity hypothesis at that regime. This
is a single-scale bound, not Tao's theorem, which is the limit statement. (A later declaration removes the
hypothesis at one opaque margin; see the erratum's C1.)
```

**F7. :248–250, p. 2 [C2].** The sentence:
```text
The fixed point of that process is the weakest twin-producing Siegel hypothesis in the surveyed record
(Definition~\ref{def:fulcrum});
```

Corrected:
```text
The fixed point of that process is the hypothesis $F(C)$ (Definition~\ref{def:fulcrum}); no Lean statement asserts
that it is the weakest;
```

**F8. :263, the roadmap [C2].** The sentence:
```text
the minimized hypothesis, the kernel-checked dichotomy it induces,
```

Corrected:
```text
the hypothesis $F(C)$, the kernel-checked dichotomy it induces,
```

**F9. :446–458, Remark rem:vmvtdate, p. 5 [C5].** The sentence:
```text
For this theorem the as-of dating requires more than the survey's default as-of form---a dated adversary
citation: the \texttt{lean-lang.org} evaluation board records its Vinogradov-mean-value problem---stated there in
full main-conjecture form---as solved on 2026-08-16 by a third-party submission (an automated system), verified
by the board's own same-statement comparator (kernel-accepted, axioms within the standard three), with the
solution source private and its publication announced for 2026-08-31. No public artifact proves the theorem as of
2026-08-17, but a kernel-grade, dated counter-attestation exists and its artifact is expected to be public before
review of this paper completes. We therefore attach no priority weight to Theorem~\ref{thm:vmvt}: it appears here
as the input that Theorem~\ref{thm:pow} consumes,
```

Corrected:
```text
Theorem~\ref{thm:vmvt} is the classical Vinogradov mean value bound (Vaughan's notes, Thm 24.5), with an explicit
constant and exponent $2kr - k(k+1)/2 + \eta$, $\eta = \tfrac12 k^2(1-1/k)^r$; it is not the main conjecture of
Bourgain--Demeter--Guth and Wooley. The \texttt{lean-lang.org} evaluation board records its Vinogradov-mean-value
problem, stated there in main-conjecture form, as solved on 2026-08-16 by a third-party submission whose source was
private as of 2026-08-17. The two exponents agree at $s = k$, and for every $s = kr$ with $r \ge 2$ the main
conjecture's is strictly smaller, so a public proof of it would supersede the exponent of Theorem~\ref{thm:vmvt}. We
therefore attach no priority weight to Theorem~\ref{thm:vmvt}: it appears here as the input that
Theorem~\ref{thm:pow} consumes,
```

**F10. :524–527, p. 6 [C2].** The sentence:
```text
this is the weakest shape for which the engine of \S\ref{sec:keystone} can run, and the demand audit certifies
that \emph{this} engine leaves nothing weaker on the table.
```

Corrected:
```text
this is the shape the engine of \S\ref{sec:keystone} consumes; the demand audit found nothing weaker that it could
consume, and no Lean statement asserts minimality (Appendix~A).
```

**F11. :597–600, p. 6 [C3].** The sentence:
```text
The second horn is thus the Heath-Brown dichotomy, machine-checked and strengthened: strengthened because the
hypothesis feeding its twin horn is the minimized fulcrum rather than the 1983 hypothesis, and because the
$\lnot F$ horn is unconditional and effective.
```

Corrected:
```text
The second horn is thus a conditional form of the Heath-Brown dichotomy, machine-checked, with the engine as a
named hypothesis. It is not stronger than Heath-Brown's statement: infinitely many Siegel zeros give $F(C)$ for
every $C > 0$, so the engine hypothesis implies Heath-Brown's. The $\lnot F$ horn is unconditional (for $C > 0$);
its constant is a bare existential reached by contradiction, and no numeral is extracted.
```

**F12. :689–691, p. 8 [C4].** The sentence:
```text
The wall states: this exchange is \emph{never free, and its price is exactly a pretense sum}---and it says so for
arbitrary real sign functions, a class strictly wider than Dirichlet characters.
```

Corrected:
```text
What is proved: for every sign function $f$ (Definition~\ref{def:sign}; the class carries no modulus and contains no
Dirichlet character of modulus $> 1$), the exchange never lowers the sum ($S_1 \le S_2(f)$); for real Dirichlet
characters, in the range of Theorem~\ref{thm:master}, $S_2 - S_1$ is bounded above unconditionally by a row free of
the pretense sum, a row proportional to $\mathrm{PS}_\chi$, and an error row; and at $f = \lambda$ the exchange is
free ($S_2(\lambda) = S_1$). No Lean statement makes the price exactly a pretense sum.
```

**F13. :722–725, p. 8 [C4].** The sentence:
```text
Read together: any route that would extract twins from a transfer must pay in pretense, the currency
$\mathrm{PS}_f$; the one sign function with $\mathrm{PS} = 0$ is the one at which the transfer returns exactly the
twin sum it was fed.
```

Corrected:
```text
Read together: no transfer lowers the twin sum, and $\lambda$, whose pretense sum is zero, is a sign function at
which the transfer returns exactly the twin sum it was fed. An upper bound on the price is proved for real
characters (in a stated range) and, trivially, at $f = \lambda$; for a general sign function none is proved.
```

**F14. :802–818, Proposition prop:census [C4].** The sentence:
```text
\begin{proposition}[The census]\label{prop:census} Ten headline theorems of the corpus lie inside the
parity-invariant cone: the transfer's unconditional leg $S_1 \le S_2$; [… the ten listed …] and Chen's second
theorem (every sufficiently large even $N$ is $p + q$ with $p$ prime and $q$ a $P_2$). [the \leanname line] \end{proposition}
```

Corrected (a remark, not a proposition):
```text
\begin{remark}[The closure schema]\label{rem:closure} The schema \leaninline{parityInv\_of\_closed} applies to ten
headline theorems of the corpus: [the same ten]. The schema makes any proved statement that does not mention a
completion parity-invariant, as a constant predicate, so this carries no arithmetic information about them.
\leanname{Salt/Parity/Instances.lean (ten declarations, one per theorem)} \end{remark}
```

**F15. :821–825, p. 9 [C4].** The sentence:
```text
The three results triangulate the frontier exactly: the corpus's censused headline theorems live inside the cone
(Proposition~\ref{prop:census}); the twin prime conjecture is equivalent to a demand $Z$ (Theorem~\ref{thm:ziff});
and that demand cannot be met inside the cone (Theorem~\ref{thm:gap}).
```

Corrected:
```text
Two results locate the frontier: the twin prime conjecture is equivalent to a demand $Z$
(Theorem~\ref{thm:ziff}), and that demand cannot be met inside the cone (Theorem~\ref{thm:gap}).
```

**F16. :835–838 [C1].** The sentence:
```text
Independently of the Siegel-zero tracks, the corpus carries a full formalization of the entropy-decrement route to
the logarithmic two-point Chowla statement, proved by Tao~\cite{TaoChowla}; the content here is the
machine-checked reduction, not the truth of the statement.
```

Corrected:
```text
Independently of the Siegel-zero tracks, the corpus formalizes the entropy-decrement argument of
Tao~\cite{TaoChowla} at one finite scale: at one constructed regime it bounds the two-point logarithmic Chowla sum
over one window, assuming a Matom\"aki--Radziwi\l\l--Tao-type uniformity hypothesis there. It does not formalize
Tao's theorem, which is the limit statement. (A later declaration removes the hypothesis at one opaque margin; see
the erratum's C1.)
```

**F17. :845–851, Theorem thm:spine, p. 10 [C1].** The sentence:
```text
There exist $\delta_0 > 0$ and a regime $R$ such that a single hypothesis ---the Matom\"aki--Radziwi\l\l--Tao
uniformity door $\mathrm{MRTUniformity}\,R\,\delta$ at any $0 < \delta \le \delta_0$--- implies the logarithmic
two-point Chowla statement at $R$. A $\forall$-quantified head version places the regime floor above any
prescribed threshold.
```

Corrected:
```text
There exist $\delta_0 > 0$ and a regime $R$ (fixing, among other data, a scale $x$, a window $\omega$, a margin
$\varepsilon$ and a range $[H_-, H_+]$ of window lengths) such that, if $\mathrm{MRTUniformity}\,R\,\delta$ holds for
some $0 < \delta \le \delta_0$, then $\bigl|\sum_{x/\omega < n \le x} \lambda(n)\lambda(n+1)/n\bigr| \le
\varepsilon\log\omega$. A head version, at one fixed $\varepsilon$ and under the weaker hypothesis
$\mathrm{MRTUniformityXi}$, gives such a regime above any prescribed floor.
```

**F18. :331–335, p. 3 [C4]**. The sentence:
```text
Non-vacuity is proved by witness: the fulcrum's zero-reality is derived from our own zero-free region
(Theorem~\ref{thm:fulcrumreal}); the parity census instantiates its cone with ten corpus theorems; classical
corollaries are re-derived from our statements, which a misstated premise would break.
```

Corrected:
```text
Non-vacuity is proved by witness: the fulcrum's zero-reality is derived from our own zero-free region
(Theorem~\ref{thm:fulcrumreal}); classical corollaries are re-derived from our statements, which a misstated premise
would break.
```

**F19. :588–590, p. 6 [C3]**. The sentence:
```text
i.e.\ some single effective constant pushes every real zero of every primitive quadratic character---all moduli, no
exceptions---away from $s = 1$ at the scale $1/\log q$.
```

Corrected:
```text
i.e.\ some single constant pushes every real zero of every primitive quadratic character---all moduli, no
exceptions---away from $s = 1$ at the scale $1/\log q$ (an existential constant; where it is produced below, no
numeral is extracted).
```

**F20. :725–728, p. 8 [C4]**. The sentence:
```text
The wall is falsifiable---exhibit a sign function with bounded pretense sum and an $S_2$-evaluation that does not
route through $S_1$---and it is stated over the full sign-function cone precisely so that its scope is a theorem
rather than an impression.
```

Corrected:
```text
The lower inequality $S_1 \le S_2(f)$ is a theorem over the full sign-function cone. The pricing is not: inside the
cone an upper bound on $S_2(f) - S_1$ is proved only at $f = \lambda$, and the unconditional bound of
Theorem~\ref{thm:master} is stated for real Dirichlet characters, not for sign functions.
```

**F21. :856–863, p. 10 [C1]**. The sentence:
```text
Here the logarithmic two-point Chowla statement at scale $x$ is the standard one, \[ \frac{1}{\log x} \sum_{n \le x}
\frac{\lambda(n)\,\lambda(n+1)}{n} \;\longrightarrow\; 0, \] rendered in the corpus as the failure of a quantified
$\varepsilon$-deviation over the regime's windows.
```

Corrected:
```text
The logarithmic two-point Chowla statement is the limit \[ \frac{1}{\log x} \sum_{n \le x}
\frac{\lambda(n)\,\lambda(n+1)}{n} \;\longrightarrow\; 0; \] the corpus does not state it. Theorem~\ref{thm:spine},
under its hypothesis, bounds one regime's window: $\bigl|\sum_{x/\omega<n\le x}\lambda(n)\lambda(n+1)/n\bigr| \le
\varepsilon\log\omega$.
```

**F22. :876–880, p. 10 [C1]**. The sentence:
```text
The door is the exact target of the corpus's staged Matom\"aki--Radziwi\l\l\ program \cite{MR2016} (whose first
stones, including the closure of a long-flagged Euler-oscillation bridge, landed the same day); the conjecture's
entire residual is thus one named seam between two formalized campaigns.
```

Corrected:
```text
The door is the target of the corpus's staged Matom\"aki--Radziwi\l\l\ program \cite{MR2016} (whose first stones,
including the closure of a long-flagged Euler-oscillation bridge, landed the same day). Between
Theorem~\ref{thm:spine} as stated and Tao's theorem stand two things: the uniformity hypothesis at the regime, and
the passage from one window at one margin $\varepsilon$ to the limit, which no declaration states. A later
declaration, \leaninline{Salt.MR.logChowla2\_v7\_rated} (2026-08-30), removes the first: it proves such a window
bound, at one opaque $\varepsilon \ge 1/500$ and at regimes above any floor, with no hypothesis. The second remains.
```

**F23. :1437, Appendix A [C4]**. The sentence:
```text
\textbf{Proposition~\ref{prop:census}} (the census).
```

Corrected:
```text
\textbf{Remark~\ref{rem:closure}} (the closure schema).
```

**F24. :445 and :259–261, the remark's title and its pointer [C5]** (follows F9). The sentence:
```text
\begin{remark}[A dated qualification]\label{rem:vmvtdate}

(The Vinogradov mean value theorem that feeds the latter carries its own dated qualification, stated at
Remark~\ref{rem:vmvtdate}.)
```

Corrected:
```text
\begin{remark}[The classical bound]\label{rem:vmvtdate}

(The Vinogradov mean value bound that feeds the latter is the classical one; see Remark~\ref{rem:vmvtdate}.)
```

**F25. :733–734, p. 8 [C4]**. The sentence:
```text
that the deletion is sound is itself part of the formal content: the character was never necessary.
```

Corrected:
```text
that the deletion is sound is itself part of the formal content: for the inequality $S_1 \le S_2(f)$ the character
was never necessary. No upper bound on $S_2(f) - S_1$ is proved for a sign function other than $\lambda$.
```

**F26. :1450–1451, Appendix A [C4]**. The sentence:
```text
so the census is one lemma about where a closed proposition sits, instantiated ten times.
```

Corrected:
```text
so the ten are one lemma about closed propositions, instantiated ten times, and carry no arithmetic information.
```

**F27. :863–866, p. 10 [C1]**. The sentence:
```text
The door is the Matom\"aki--Radziwi\l\l--Tao uniformity property restricted to the bounded large-spectrum
frequency set $\Xi_H$ (of size $\le K$, independent of $H$):
```

Corrected:
```text
The head version's hypothesis, $\mathrm{MRTUniformityXi}$, is the Matom\"aki--Radziwi\l\l--Tao uniformity property
restricted to the bounded large-spectrum frequency set $\Xi_H$ (of size $\le K$ for every $H \ge H_0$, where $K$
and $H_0$ depend on $\varepsilon$); Theorem~\ref{thm:spine} itself assumes the unrestricted $\mathrm{MRTUniformity}$,
which implies it. The restricted form reads:
```

(Amended 2026-12-08, read at salt main `64b13c7a`: the corrected text first kept "(of size ≤ K, independent of H)".
`bigXi_bounded` (`Salt/Entropy/Chowla/GoldbachEnergyFinal.lean:502`) gives, for each ε, constants C and H₀ with
|Ξ_H| ≤ C for every H ≥ H₀, so the size bound holds from H₀ on, and both constants depend on ε.)


**F28. :187–189, overview, p. 1 [C1–C5]**. The sentence:
```text
Every theorem in this paper is verified by the Lean~4 kernel over \textsf{mathlib}, with axiom base exactly
$\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$; nothing rests on informal argument.
```

Corrected:
```text
Every theorem in this paper names a Lean~4 declaration that the kernel checks over \textsf{mathlib}, and each named
declaration depends on exactly the axioms $\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$.
Where a theorem's wording says more than its declaration (the entries above), the declaration is what is proved.
```

(The abstract, :150–153, carries the same sentence; this correction applies there too. So does the description of the
Zenodo record 10.5281/zenodo.23106948, which reproduces the abstract; the record's metadata is left as published.)

(Measured 2026-10-25 at salt `4fbea900`: the manuscript's 16 theorem, proposition and definition environments each
name a declaration, and `#print axioms` on the 33 declarations its theorems and its prose name returns exactly those
three axioms for each.)

**F29. :777–780, Definition def:z**. The sentence:
```text
No Dirichlet character, $L$-function, or exceptional-zero oracle appears in any of these inputs; in the formal
corpus this is enforced syntactically---the defining file imports nothing from the Siegel-zero or sieve tracks,
checkable by its import list alone.
```

Corrected:
```text
No Dirichlet character, $L$-function, or exceptional-zero oracle appears in any of these inputs; in the formal
corpus this is enforced syntactically---the defining file imports nothing from the Siegel-zero tracks
(\texttt{Salt.HB}, \texttt{Salt.TwinBar}), checkable by its import list alone. Its one corpus import beyond
\texttt{Salt.Basic} is the Brun-sieve twin bound \texttt{Salt.Brun.M5BigO}.
```

(Measured 2026-10-25: `Salt/Parity/Z.lean` imports exactly `Mathlib`, `Salt.Basic` and `Salt.Brun.M5BigO`, at salt
`514fd3c5`, the submitted manuscript's commit, and at `4fbea900`; its own header claims only the Siegel-zero half.)

**F30. :1058–1063, Appendix A, reading convention**. The sentence:
```text
Each entry below pairs a numbered statement of \S\S\ref{sec:banners}--\ref{sec:spine} with the declaration that
carries it, transcribed from the source at the cited \leaninline{file:line} with the proof body removed and nothing
else changed: implicit binders, instance binders, coercions and numerals stand as Lean writes them, and where a
section-level \leaninline{variable} supplies a binder the entry says so.
```

Corrected:
```text
Each entry below pairs a numbered statement of \S\S\ref{sec:banners}--\ref{sec:spine} with the declaration that
carries it, transcribed from the source at the cited \leaninline{file:line} with the proof body removed and nothing
else changed: implicit binders, instance binders, coercions and numerals stand as Lean writes them, and where a
section-level \leaninline{variable} supplies a binder the entry says so, except in three entries: the sign function
$f$ of \leaninline{S1\_le\_S2Gen} is the variable at \leaninline{Salt/HB/SignChain.lean:33}, and the modulus $q$ of
\leaninline{l2cWindow} and of \leaninline{S2} is the variable at \leaninline{Salt/HB/L2cCore.lean:49} and
\leaninline{Salt/HB/Transfer.lean:54}.
```

(Measured 2026-10-25 at salt `514fd3c5`, the submitted manuscript's commit: the 63 declarations in Appendix A's 24
code blocks were compared with their source declarations after whitespace normalisation. 62 equal the source with
the proof removed. `ChowlaRegime` shows its 8 data fields and omits its 19 proof fields, which its entry names and
locates (`Regime.lean` lines 73–141, `hx` through `hxbig`). The three entries above use a section variable that their
entries do not name.)

**F31. :312–315, p. 3 [C1–C5]**. The sentence:
```text
One consequence for the reader: every numbered statement in this paper---theorem, proposition,
corollary---is kernel-checked; the labels grade importance, never epistemic status.
```

Corrected:
```text
One consequence for the reader: every numbered statement in this paper---theorem, proposition,
corollary---names a declaration the kernel checks, and where its wording says more than that declaration, the
declaration is what is proved; the labels grade importance, never epistemic status.
```

(The same claim as F28's sentence, made a second time.)

**F32. :264–268, the roadmap [C4]**. The sentence:
```text
Third, the \emph{negative space} (\S\S\ref{sec:walls}--\ref{sec:parity}): the exchange-rate wall and the parity gap,
which together map---as theorems, not folklore---why the obvious routes die.
```

Corrected:
```text
Third, the \emph{negative space} (\S\S\ref{sec:walls}--\ref{sec:parity}): the exchange-rate wall and the parity gap.
Each is stated as a theorem where it is formalized, with the scope F12 and F13 give the wall; three of the wall
series' four refutations are ledger records (\S\ref{sec:walls}).
```

(The manuscript's own §sec:walls, :684, says *"Three are ledger-grade records; the fourth is a theorem series,
formalized here."*)

**F33. :1553–1555, author contributions**. The sentence:
```text
Developed in collaboration with Claude (Anthropic's Fable~5 and Opus models); see \S\ref{sec:method} and the
repository's commit ledger, in which every commit is co-authored.
```

Corrected:
```text
Developed in collaboration with Claude (Anthropic's Fable~5 and Opus models); see \S\ref{sec:method} and the
repository's commit ledger, in which most commits carry a \texttt{Co-Authored-By} line naming Claude.
```

(Measured 2026-10-25 at salt `514fd3c5`, the submitted manuscript's commit: 1,962 of the 2,135 non-merge commits
carry a `Co-Authored-By` line naming Claude; 173 carry none, 67 of them from July and 106 from August.)

(The manuscript's own Appendix A, :1155–1157, already says *"no declaration in the corpus asserts the minimality
claimed for it in §sec:fulcrum"*; F1, F3, F7, F8 and F10 are where the body contradicts it.)

**F34. :161–162 (abstract), :220–221 (overview), :287–288 (§ how do we know), the corpus size**. The sentences:
```text
The corpus is $324{,}724$ lines of Lean across $751$ files, ...
The corpus is $324{,}724$ lines of Lean~4 over \textsf{mathlib} \cite{mathlib}, in $751$ files, built by $1034$ commits; ...
```

Corrected, at the manuscript's own key:
```text
The corpus is $633{,}618$ lines of Lean across $1{,}109$ files (at the key commit 244ba62; 666,378 lines across 1,167
files at the submitted commit 514fd3c5), ...
The corpus is $633{,}618$ lines of Lean~4 over \textsf{mathlib} \cite{mathlib}, in $1{,}109$ files, built by $1{,}855$
commits (at the key commit 244ba62; 666,378 lines, 1,167 files and 2,141 commits at the submitted commit 514fd3c5); ...
```

(Counted 2026-11-28 by `git archive <commit> Salt | tar -x` and `wc -l` over the `.lean` files under `Salt/`, and
again by a second script; the commits by `git rev-list --count <commit>`, which gives 1,034 at the parent of 3f551ee6,
and 1,035 at 3f551ee6 itself. The key commit is 244ba622907f8824f9326a074b05320f65efdf2a, which is not on main's history.
The printed figures are exact at 3f551ee6, 2026-07-20, whose commit message includes
"number-refresh 324724 ln/751 files/1034 commits/255 catches"; they were not refreshed for 244ba62 or for submission,
although the staleness was recorded before submission (at 514fd3c5: docs/exploration/pi-prep-0731.md:399, item G6,
"MISSING (refresh)", and docs/exploration/pi-package-0803.md:298, 1,847 commits then). The "256 numbered entries"
beside them, :221–222 with copies at :274 and :920, is the ledger's highest catch number rather than a count;
CAMPAIGNS.md at 244ba62 says 255, and later catches reuse numbers below 256. Copies: the three places above and the
Zenodo record 10.5281/zenodo.23106948's description, which quotes 324,724 and 751 and gives no commit count; the
record is his to change.)

**F35. :306–309, how do we know**. The sentence:
```text
The kernel itself is the one residual mechanical trust, and it is checkable: before submission every declaration is
replayed through \texttt{leanchecker}, the toolchain's standalone proof checker, independently of the elaborator and
build cache that produced it.
```

Corrected:
```text
The kernel itself is the one residual mechanical trust, and it is checkable: on 2026-08-02 the corpus's 1,097 content
modules were replayed through \texttt{leanchecker}, the toolchain's standalone checker, with no rejection. The replay
of \texttt{Salt.Maynard} ran out of memory, so its declarations were checked by the build's kernel and not replayed by
\texttt{leanchecker}; the root module, which declares nothing, also ran out of memory. The re-run at the submitted
commit is not recorded.
```

(At salt 514fd3c5: docs/blueprints/flags.md:18960 ("1097/1097 content modules PASS") and :19459 (the Salt-root and
Maynard solo replays "OOM-killed AGAIN"); docs/exploration/pi-package-0803.md:397 lists the posting-head re-run as a
step to do; docs/reports/lean4checker-local-1.md:76 says default-mode `leanchecker <module>` replays only the
declarations the module itself adds, so the 10 declarations of Salt/Maynard.lean were not replayed, and the replays of
the modules that import it do not replay them either. flags.md:19459 records Salt.Maynard as validated "TRANSITIVELY"
because its importers' replays passed; by lean4checker-local-1.md:76 that reading does not hold. At the submitted commit
514fd3c5, Salt/Maynard.lean was last changed on 2026-07-07 (`git log 514fd3c5 -- Salt/Maynard.lean`; main has changed it
since, on 2026-10-26), so its 10 declarations are the same at the replay and at submission; Salt.lean
has no line but its header comment and its imports. No workflow or script under .github/ or scripts/ runs leanchecker
on this corpus. Copies: :308 only; the Zenodo description does not mention leanchecker.)

**F36. :637–639, :643–644, :664–666 and :667, the master estimate's inputs**. The sentences:
```text
Formalization exposed that the classical route's $\tau$-crude majorant is \emph{provably} insufficient at the needed
generality (its concentration pattern is unexcludable by pattern-blind tools; ledger entry \#251), so the corpus proves
the required conclusion directly on an exact identity: [...] its support is classified, and eleven family estimates
(each with explicit absolute constants; nine landed at first attempt) price every class.
[...] both counts route through the already-established pair-count engine \emph{character-blind}, landing in the
leading budget row, so the estimate holds from its four explicit hypotheses alone.
The cover of the eleven families is itself a kernel-checked theorem---no case can have been forgotten---[...]
```

Corrected:
```text
Formalization exposed that the classical route's $\tau$-crude majorant cannot be shown sufficient at the needed
generality by pattern-blind tools (ledger entry \#251, a provability-level argument: those tools cannot exclude its
worst concentration pattern), so the corpus proves the required conclusion directly on an exact identity: [...] its
support is classified, and thirteen row estimates and three class bounds (each with explicit absolute constants) price
every class.
[...] both counts route through the already-established pair-count engine \emph{character-blind}, landing in the
leading and third budget rows, so the estimate holds from its four explicit hypotheses alone.
The cover of those thirteen rows and three classes is itself kernel-checked---no case can have been
forgotten---[...]
```

(Read 2026-11-28 at salt main `9a14110f`, where `main.tex` is byte-identical to the submitted `514fd3c5`. The proof of
`hb_l2c_master_unconditional` (`Salt/HB/L2cMasterUncond.lean:85`) consumes thirteen row estimates, `r1` to `r13`, and
`EL_uncov_bound_unconditional`, which bounds the `E_L` residual over the cover `ELodd_cover'` by three class bounds
(`EL_TmirrorT2_bound`, `L2cMid_bound`, `cPairSum_bound_unconditional`). The cover is three lemmas, `ELodd_cover`,
`E_R_cover` and `ELodd_cover'` (for the residual), with the parity split `EL_le_ELodd_add_even`, which routes the even
class to `r7`; hence "kernel-checked" in place of "a kernel-checked theorem". Each of the sixteen bounds states a
numeral constant (in `EL_T1_bound` it is `T1Cmain`, defined as `2 ^ 30`). The "eleven" was already stale when the master
landed: the landing commit `ff33b1d1` (2026-07-19) says "from all eleven rows", and its proof consumes thirteen. Two of
the thirteen were added by amendment that day: `r13` (`ER_wJunk_bound`) and `r7` (`EL_evenCorner_bound`). By the
arithmetic that closes, the eleven are the freeze's §S4 table (`docs/exploration/l2c-freeze.md:58`) without its
T2-mirror row, which never landed as a row; no record states this. The "nine landed at first attempt" clause counts
within those eleven, and it is dropped here rather than re-measured. No Lean statement asserts that the majorant is
insufficient. Ledger entry \#251 (`docs/blueprints/flags.md:11542`) calls its argument "provability-level". The freeze's
wording guard (`l2c-freeze.md:146`) calls such claims "worst-pattern PROVABILITY claims, not truth-level lower bounds"
and allows "no strengthening", and it records that the Siegel pattern's existence is open. The emphasised *provably*
reads as a proof of insufficiency, and a main clause without the tools' scope reads as one too, so the scope sits in the
main clause. Not affected: the theorem's statement, its constants and every Lean name. Copies: :643–644 and :667 here.
`Salt/HB/L2cMaster.lean:23` ("the eleven landed `E_L`/`E_R` rows") and `docs/reports/dichotomy-day-report.md:31`
("eleven family rows") are corrected by a separate change. The facts are from math's read of 2026-11-28; the author of
this entry checked each at the object. Amended 2026-12-08 for :664–666, read at salt main `64b13c7a`: the two counts
are bounded by `ER_Tsw'_bound_unconditional` (`Salt/HB/L2cEngineRoute.lean:396`) and `cPairSum_bound_unconditional`
(`L2cEngineRoute.lean:600`), each by 2²¹·x/z₀ + x^{9/10}·Lwin(x)³; the second term has the shape of Theorem
thm:master's third row, so each count lands in the leading row and the third.)

**F37. :1364–1369, the appendix's reading of Definition~\ref{def:z}**. The sentence:
```text
Two features claimed in \S\ref{sec:parity} are checkable here by inspection: \leaninline{typeISum} is the only
functional through which \leaninline{Completion} reads the weighting, so no bilinear datum is expressible in the class;
and \leaninline{twinRho} is a fixed function, not a quantified one, so every completion carries the same main term.
```

Corrected:
```text
Two features claimed in \S\ref{sec:parity} are checkable here by inspection: apart from its pointwise sign condition
$a(n) \ge 0$, \leaninline{Completion} reads the weighting only through \leaninline{typeISum}, so no bilinear datum is
expressible in the class; and \leaninline{twinRho} is a fixed function, not a quantified one, so every completion
carries the same main term.
```

(Read 2026-11-30 at salt main `225dfee9`, where `main.tex` is byte-identical to the submitted `514fd3c5`.
`Completion` (`Salt/Parity/Z.lean:61`) is the conjunction of `∀ n, 0 ≤ a n` and a bound on `typeIError`, whose body
reads `a` only through `typeISum`. The first conjunct reads the weighting at every `n` and passes through no
`typeISum`. Evaluation at `n` is a functional, and the appendix invites the check by inspection directly above the
definition that shows the conjunct, so "the only functional" says more than the definition does. What the sentence
concludes still holds: the sign condition is pointwise and not bilinear, so the class's definition carries no bilinear
datum, and `twinRho` is a closed definition. §sec:parity's own statement is not affected, because it defines the class
as the nonnegative weightings (:755–758). Copies: the docstring of `typeISum` (`Salt/Parity/Z.lean:48`) said the same
and is corrected in the same change, with its line count kept. `docs/exploration/wall3-d4-ratified.md:300` quotes that
docstring as it stood in a dated design record and is left as written. Found by kent's read of a proposed read record
for this sentence; the record was dropped, and the sentence stays baselined.)

**F38. :872–876, p. 10 [C1]**. The sentence:
```text
where $\mu_{\log}$ is the logarithmic measure of the regime --- the
short-interval uniformity of $\lambda$ that
Matom\"aki--Radziwi\l\l--Tao's Proposition~2.4 \cite{MRT} provides in prose
mathematics, at finitely many frequencies only, which is all the proof
fires.
```

Corrected:
```text
where $\mu_{\log}$ is the logarithmic measure of the regime. This is a short-interval uniformity of $\lambda$ at
finitely many frequencies only, which is all the proof fires; the theorems take it, or its unrestricted form (see
the erratum's F27), as a hypothesis at the regime. Tao's Proposition~2.4 \cite{TaoChowla}, which he proves from
Lemma~2.2 and Theorem~2.3 of Matom\"aki--Radziwi\l\l--Tao \cite{MRT}, is a uniformity of this kind over all
frequencies under the assumptions of his \S2, among them $\omega \le x/\log x$ and $H_-$, then $H_+$, then $\omega$
sufficiently large, each depending on $\varepsilon$ and the ones before; it does not state the hypothesis at a given
regime. (A later declaration removes the hypothesis at one opaque margin; see the erratum's C1.)
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`. [MRT] has
its own Proposition 2.4 (arXiv:1503.05121v3, p. 10, "Completely multiplicative exponential sum estimate"), stated in
this repository as `MRTProp24` (`Salt/MR/MRTProp24.lean:271`). It is a different statement: it bounds an integral over
x of short exponential sums of a completely multiplicative function, restricted by 1_S to a set S of integers with a
prime factor in each of a sequence of ranges (its Definition 2.1), and it takes no logarithmic average over
x/ω < n ≤ x. The uniformity the sentence describes is Tao's Proposition 2.4 (arXiv:1509.05422v4, p. 13), which he
proves by applying [MRT]'s Lemma 2.2 and Theorem 2.3 with W := log⁵ H, for every H₋ ≤ H ≤ H₊. It holds under the
assumptions of Tao's §2 (pp. 11–13), among them ω ≤ x/log x and ω ≥ A, where H₋, then H₊, then A are sufficiently
large, each depending on ε and the ones before (his a, b, h are 1, 0, 1 here), and its bound carries an implied
constant. `Salt/Entropy/Chowla/MRTDoor.lean:7–10` says that the proposition is Tao's, proven from [MRT] (citing v2,
p. 12); it records neither the assumptions nor the constant. `MRTUniformity` (`MRTDoor.lean:53`) and `MRTUniformityXi`
(`MRTDoor.lean:114`) are statements about one regime's x and ω and every H in its range, and
`log_chowla_two_door_only` (`Salt/Entropy/Chowla/SpineFinal.lean:950`) and `log_chowla_two_budget_head`
(`SpineFinal.lean:751`) take them as hypotheses. Not affected: the display above the sentence and every Lean name.
Copies: `docs/exploration/pi-package-0803.md:172`, a citation map in a dated design record, carries the attribution
"Matomäki–Radziwiłł–Tao's Proposition 2.4" and is left as written. The header at `MRTDoor.lean:5` reads
"Prop 2.4 = Matomäki–Radziwiłł–Tao" beside "Tao 1509.05422"; the lines under it (:7–10) give the proposition to Tao,
proven from [MRT], and it is left as written.
The clause falls between F27, which ends at :866, and F22, which starts at :876.)

**F39. :1484–1486, Appendix A [C1]**. The sentence:
```text
The negated predicate is
Tao's two-point statement at shift $1$: the display of \S\ref{sec:spine} is
\leaninline{logChowla2Fails} with the inequality reversed.
```

Corrected:
```text
Negated, the predicate is one inequality on one window,
$\bigl|\sum_{x/\omega<n\le x}\lambda(n)\lambda(n+1)/n\bigr| \le \varepsilon\log\omega$ at the regime's data. It is
not Tao's two-point statement at shift $1$, which is the limit displayed in \S\ref{sec:spine} (see the erratum's
F21) and which the corpus does not state.
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`.
`logChowla2Fails` (`Salt/Entropy/Chowla/ChowlaFailure.lean:59`) is the strict inequality
ε·log ω < |Σ_{x/ω < n ≤ x} λ(n)λ(n+1)/n| for one ε, x and ω; the theorems conclude its negation at the regime's data,
which is C1's window bound. As submitted, §sec:spine displays the limit (:856–863, corrected by F21), so neither
clause of the sentence holds: the display is not `logChowla2Fails` reversed, and the negated predicate is not Tao's
statement. Not affected: the listings around the sentence and every Lean name. No other copy in this repository: its
first clause, searched over every tracked text file at `64b13c7a`, occurs only here. Found by comparing the
corrections recorded for the revised manuscript with this erratum.)

**F40. :391–394, §3, the inputs of the two zero-free regions [C5]**. The sentence:
```text
The proofs formalize the Vinogradov mean
value theorem (\leaninline{Salt.Vmvt.vmvt}) and route it through an
exponential-sum-to-growth bridge (\leaninline{Salt.Vk.vk\_block\_core}),
with an explicit strip family at absolute constant $C = 4096$.
```

Corrected:
```text
The proof of Theorem~\ref{thm:pow} formalizes the Vinogradov mean value theorem (\leaninline{Salt.Vmvt.vmvt}) and
routes it through an exponential-sum-to-growth bridge (\leaninline{Salt.Vk.vk\_block\_core}). The proof of
Theorem~\ref{thm:litt} uses neither: it rests on a family of growth bounds for $\zeta$ in strips near the line
$\mathrm{Re}\,s = 1$, with an absolute constant (the proof takes $C = 4096$).
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`. The import
closure of `Salt/Vk/Littlewood.lean`, which declares `zeta_zero_free_region_littlewood` (`Salt/Vk/Littlewood.lean:395`),
has 51 modules, none under `Salt/Vmvt/` and not `Salt/Vk/Core.lean`, where `vk_block_core` (`Salt/Vk/Core.lean:263`)
is declared. The closure of `Salt/Vk/GrowthPow.lean`, which declares `zeta_zero_free_region_pow`
(`Salt/Vk/GrowthPow.lean:424`), has 17 modules under `Salt/Vmvt/` and `Salt/Vk/Core.lean`. The constant 4096 is the
witness of `zeta_strip_family` (`Salt/ExpSum/Strip.lean:1296`), whose statement is ∃ C, 1 ≤ C ∧ …; the proof of
Theorem thm:litt obtains it there (`Littlewood.lean:398`). Not affected: the two theorems' statements and every Lean
name.)

**F41. :397 and :408–410, Theorem thm:rep**. The sentences:
```text
There are explicit constants $b = 680$, $k = 14$ and $c > 0$ such that: for
[...]
The closer the real zero sits to $1$, the farther every companion zero is
pushed from the $1$-line: the Deuring--Heilbronn repulsion phenomenon, in
ordered two-zero contract form with every constant explicit.
```

Corrected:
```text
There are constants $b$, $k$ and $c > 0$ (the proof takes $b = 680$, $k = 14$) such that: for
[...]
The closer the real zero sits to $1$, the farther every companion zero is
pushed from the $1$-line: the Deuring--Heilbronn repulsion phenomenon, in
ordered two-zero contract form.
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`.
`dh_repulsion_tall` (`Salt/SW/TBalTall.lean:1348`) states ∃ b c k : ℝ, 0 < b ∧ 0 < c ∧ 0 ≤ k ∧ …, and its proof
supplies ⟨680, c, 14, …⟩ (`TBalTall.lean:1452`), with c the minimum of ten arms (`TBalTall.lean:1395`), two of which
carry the zero-free-region constant c₀ that the proof obtains from `zero_free_region_all`. Appendix A (:1106–1112)
already says that b = 680 and k = 14 are proof data, not statement data; as with F33's note on Appendix A's
:1155–1157, the appendix does not correct the theorem's display. "With every constant explicit" (:410) is dropped for
the same reason. A later declaration, `dh_repulsion_tall_of_floor` (`TBalTall.lean:1484`), has 680 and 14 in its
conclusion but takes the zero-free floor as a hypothesis on each zero, and the theorem does not name it. Not
affected: the displayed inequality and every Lean name. Copies, in dated records left as written:
`docs/exploration/pi-prep-0731.md:585–586` lists the theorem "with every constant explicit, b = 680, k = 14";
`docs/exploration/pi-package-0803.md:665–666` quotes :397 and calls it true of the proof; and
`docs/exploration/o13-rung4-census-2026-10-24.md:143` quotes :410 and says only that its census does not contradict
it.)

**F42. :418–420 and :428–430 (Remark rem:repc), :1112–1116 (Appendix A)**. The sentences:
```text
The constant $c$ is not a
single symbol but an explicit minimum of ten arms, each the price of one row
of the underlying estimate; in the unrestricted form every arm is free of the
[...]
two
sharpening waves (replacing a uniform exponent by each row's own H\"older
floor, and retiring a $2^{-250}$ arm) brought it to the value above
[...]
the same $b$ and $k$ over an
eleven-arm tower whose extra arm carries the auxiliary $\zeta$-growth constant,
which is why that form does not price numerically and this one does.
```

Corrected:
```text
The constant $c$ is not a single symbol but an explicit minimum of ten arms: six are thresholds of the five rows
of the underlying estimate (one row gives two), three discharge guard conditions of the proof, and one serves the
trivial range; in the unrestricted form every arm is free of the
[...]
two sharpening waves (replacing a uniform exponent by each row's own floor exponent, and retiring a $2^{-250}$ arm)
brought it to the value above
[...]
the same $b$ and $k$ over an eleven-arm tower, four of whose arms carry the auxiliary $\zeta$-growth constant,
which is why that form does not price numerically and this one does.
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`. The c that
the proof of `dh_repulsion_tall` sets at TBalTall.lean:1395 is the minimum of ten arms, which `dh_repulsion_inst_tall`
(`Salt/SW/TBalTall.lean:486`) takes as its binders `hc_t1` to `hc_t10`. In its proof arm 1 (1/40) serves the trivial
branch, arms 2 to 7 give the thresholds of five rows (`hgρ`, `hg1A` and `hg2A`, `hg1x`, `hgEβ`, `hgEρ`; the A row
takes two), and arms 8 to 10 are the "guard thresholds". The source calls each row's floor its "γ-floor"
(`TBalTall.lean:1375`); no Hölder inequality is involved. In the height-bounded twin, `dh_repulsion_ordered`
(`Salt/SW/TBalR8.lean:2555`), arms 6, 7, 8 and 11 carry `Z₀`, as the arm table there says (`TBalR8.lean:2579`):
`KEβ`, `KEρ` and `A₀` are defined from `Z₀`, and arm 11 is 1/(Z₀ + 1). Four arms carry it, not one; the conclusion
that this form does not price numerically stands. Not affected: log(1/c) = 86.2267, which the arm table at
`TBalTall.lean:1372` gives at c₀ = 1/126848; the two statements; every Lean name. Copies, in a dated record left as
written: `docs/exploration/pi-package-0803.md:748` ("each row's own Hölder floor") and `:838` ("TS-2's per-row Hölder
floors").)

**F43. :511–515, Theorem thm:fulcrumreal**. The theorem:
```text
Any zero witnessing the fulcrum at quality $C^\star$ is real, and lies in
the exceptional position of Siegel-zero theory.
\leanname{Salt.Fulcrum.fulcrum\_zero\_real}
```

Corrected:
```text
Any zero $\rho$ witnessing the fulcrum at quality $C^\star$ at a modulus $q \ge 3$ is real, with
$\tfrac12 \le \mathrm{Re}\,\rho < 1$; it lies in the exceptional position of Siegel-zero theory.
\leanname{Salt.Fulcrum.fulcrum\_zero\_real\_numeral}
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`. The
theorem is stated with no hypothesis, but `fulcrum_zero_real` (`Salt/Fulcrum/Basic.lean:93`) takes the zero-free
region as the hypothesis `hZFR`, with 0 < c₀ ≤ 1 and 2 ≤ C·c₀, and requires 3 ≤ q; it concludes Im ρ = 0 ∧
1/2 ≤ Re ρ ∧ Re ρ < 1. `fulcrum_zero_real_numeral` (`Salt/Fulcrum/CZeroNumeral.lean:88`) discharges the region at
c₀ = 1/126848 through `zero_free_region_all_numeral` and asks C ≥ 253696, the 2/c₀ arm of C⋆, so it holds at C⋆;
it keeps 3 ≤ q, which a witness at a modulus q > Q meets once Q ≥ 2. Definition def:fulcrum (:504–507) already names
it. "The exceptional position" is not a Lean conjunct; it restates that the zero lies within 1/(C⋆ log q) of 1,
which is the witness's own condition. Not affected: Definition def:fulcrum and every Lean name.)

**F44. :616–617, §sec:keystone**. The clause:
```text
a majorant-with-sign of $\Lambda$ that agrees with it when $\chi$ is
$\lambda$-like on the divisors of $n$; over a finite window $A$,
```

Corrected:
```text
a majorant of $\Lambda$ ($0 \le \Lambda \le \tilde\Lambda$) that agrees with it at every prime and at every $n$
coprime to $q$ with $\chi(p) = -1$ for each prime $p \mid n$; over a finite window $A$,
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`. `LamTilde`
(`Salt/HB/TwistChain.lean:98`) is the display's formula. For χ² = 1, `vonMangoldt_le_LamTilde`
(`Salt/HB/TwistChain.lean:377`) proves Λ ≤ Λ̃ at every n and `LamTilde_nonneg` (`Salt/HB/Transfer.lean:114`) proves
0 ≤ Λ̃, so Λ̃ is a nonnegative majorant and "with sign" names no property it has; "λ-like" is not defined in the
manuscript. The agreements the Lean proves: `lamTilde_sub_vonMangoldt_eq_zero_of_prime` (`Salt/HB/L2cCore.lean:92`) at
every prime, `lamTilde_sub_vonMangoldt_eq_zero_of_one` (`L2cCore.lean:101`) at 1,
`lamTilde_sub_vonMangoldt_eq_zero_of_pure_minus` (`L2cCore.lean:110`) when n₊ = 1 and n₋ is a prime power, and
`lamTilde_sub_vonMangoldt_eq_zero_of_two_le_card` (`L2cCore.lean:121`) when n₋ has two distinct prime factors, where
both sides vanish; the last two take n coprime to q, and n₊, n₋ are the parts of n made of the primes with
χ(p) = +1 and χ(p) = −1. When χ(p) = −1 for every prime p | n, n = n₋ and one of the last three applies, which gives
the corrected clause. Not affected: the display and every Lean name.)

**F45. :700–711, Theorem thm:wall [C4]**. The theorem:
```text
For every sign function $f$: $S_1 \le S_2(f)$ on the generalized window
(unconditionally), and the difference obeys the budget
\[
S_2(f) - S_1 \;\le\; \mathrm{EngineBound}(C_{\mathrm{main}}, z, x,
\mathrm{PS}_f)
\]
whenever the overshoot budget holds---the three-row bound of
Theorem~\ref{thm:master} with the character's pretense sum replaced by
$f$'s.
```

Corrected:
```text
For every sign function $f$: $S_1 \le S_2(f)$ on the generalized window
(unconditionally). The difference $S_2(f) - S_1$ is the window's overshoot sum, so for any $C_{\mathrm{main}}$, $z$
and $x$ it obeys
\[
S_2(f) - S_1 \;\le\; \mathrm{EngineBound}(C_{\mathrm{main}}, z, x,
\mathrm{PS}_f)
\]
whenever that sum does. The right-hand side has the shape of the three-row bound of Theorem~\ref{thm:master}, with
the character's pretense sum replaced by $f$'s; for a general sign function no such bound is proved (see the
erratum's C4).
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`.
`neutrality_rate` (`Salt/HB/SignRate.lean:53`) takes the budget `hbudget`, that the window's overshoot sum is at most
`EngineBound Cmain z x (PretenseSumGen f (2 * x + 2))` for its arbitrary `Cmain`, `z` and `x`, and returns it through
the ring identity `S2Gen_sub_S1_eq` (`Salt/HB/SignChain.lean:524`), so the theorem's second clause restates its
hypothesis. Theorem thm:master's bound carries 2³¹ and the ranges 100¹⁶ ≤ z, L⁸ ≤ z and z³ ≤ x, and is proved for
characters with χ² = 1 only. This entry places C4 at the theorem's lines; C4 is unchanged. Not affected: the first
clause (`S1_le_S2Gen`, `SignChain.lean:516`) and every Lean name.)

**F46. :788–789, Theorem thm:gap**. The clause:
```text
Brun-grade argument (using the corpus's explicit
$\pi_2(x) \ll x/\log^2 x$ bound) places $a^- \in
```

Corrected:
```text
Brun-grade argument (using the corpus's bound $\pi_2(x) \le 25700\,x/\log^2 x$, which holds beyond a threshold
that is not computed) places $a^- \in
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`.
`nat_absorb` (`Salt/Brun/M5BigO.lean:229`) states ∃ N1, ∀ N ≥ N1, π₂(N) ≤ 25700·N/(log N)²; its proof takes N1 as
the maximum of four thresholds, three of them obtained from existential statements, so the constant is explicit and
the threshold is not computed. `twinCount_absorb` (`Salt/Parity/Z.lean:554`) folds the bound into the class's
∃ C slot. Not affected: the theorem's statement and every Lean name.)

**F47. :838–843, §sec:spine [C1]**. The sentence:
```text
Late in the
campaign its residual collapsed: the
prior interface (three coupled analytic witnesses) was \emph{proven
unsatisfiable} at its recorded constants---a freeze-panel finding,
confirmed four independent ways, ledger \#249---and the corrected
budget was proven through, leaving:
```

Corrected:
```text
Late in the campaign its residual collapsed: the prior interface (three coupled analytic witnesses) was found
unsatisfiable at its recorded constants by an argument recorded in ledger entry \#249 (a freeze-panel finding that
both panel refuters and a judge confirmed; it is not a Lean theorem), and the corrected budget was proven through,
leaving:
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`. No Lean
declaration proves the unsatisfiability: under `Salt/Entropy/`, "unsatisfiable" occurs only in three docstrings of
`Salt/Entropy/Chowla/SpineFinal.lean` (:400, :494, :746), and "#249" also at `TowerDischarge.lean:90`, inside the
docstring of `log_chowla_two_of_door` (`TowerDischarge.lean:97`).
Ledger entry \#249 (`docs/blueprints/flags.md:11540`) gives the argument: the residual of `log_chowla_two_final` and
`log_chowla_two_final_xi` fixes c₀ = 1, and at the landed witnesses the first term alone exceeds the margin. It
records the finding as "Confirmed independently by both panel refuters and by judge witness-extraction". "Proven"
reads as a kernel-checked result, as F36's "provably" did. `log_chowla_two_budget_head` (`SpineFinal.lean:751`) is
the corrected budget, so "proven through" stands. Not affected: Theorem thm:spine and every Lean name. Copies: :925
lists "one unsatisfiable recorded interface" among faults "caught by the layers below the kernel", which matches the
ledger, and is not changed. The freeze record `docs/exploration/spine-budget-freeze.md` (:54, :66), a dated record
left as written, also says "proven unsatisfiable" of the same interface. The sentence falls between F16, which ends
at :838, and F17, which starts at :845.)

**F48. :501, Definition def:fulcrum**. The clause:
```text
for the single explicit constant $C^\star = \max(C^{(1)}, 2/c_0)$, where
```

Corrected:
```text
for the single fixed constant $C^\star = \max(C^{(1)}, 2/c_0)$, effective but not explicit
(Remark~\ref{rem:arms}), where
```

(Read 2026-12-08 at salt main `64b13c7a`, where `main.tex` is byte-identical to the submitted `514fd3c5`, against
[HB1983] (Proc. London Math. Soc. (3) 47 (1983), 193–224). Its Corollary 2 (p. 195) gives C⁽¹⁾ = C⁽¹⁾(α_i, β_i)
as "an effectively computable positive constant", and §8 (p. 223) takes C⁽¹⁾ = exp exp{2A(𝔖C(α))⁻¹}, with A the
implied constant of Corollary 1, which Corollary 1 (p. 195) calls effective. Neither place states a value for A, so
C⁽¹⁾, and with it C⋆, is computable in principle but is not a stated number. Remark rem:arms (:531) already says
that only the 2/c₀ arm is a numeral; "explicit" said more. C⋆ is not a Lean constant (:1155), and Theorem thm:dich
is stated for every C > 0 (:544–545). Not affected: :154, :196–197 and :486, which call C⋆ "fixed"; Remark rem:arms;
and every Lean name.)

**F49. :845–851, Theorem thm:spine [C1], and F17's corrected text**. The theorem's first sentence, as F17 corrects it:
```text
There exist $\delta_0 > 0$ and a regime $R$ [...] such that, if $\mathrm{MRTUniformity}\,R\,\delta$ holds for some
$0 < \delta \le \delta_0$, then [the window bound at $R$].
```

Corrected: the theorem is its head version, and the first sentence is dropped.
```text
There exist $\varepsilon > 0$ and $\delta_0 > 0$ such that above every prescribed floor there is a regime $R$ with
margin $\varepsilon$ at which $\mathrm{MRTUniformityXi}\,R\,\delta$, for any $0 < \delta \le \delta_0$, implies
$\bigl|\sum_{x/\omega < n \le x} \lambda(n)\lambda(n+1)/n\bigr| \le \varepsilon\log\omega$.
```

(Read 2026-12-18 at salt main `6aeaa349`. **What is proved:** `log_chowla_two_budget_head` (SpineFinal.lean:751), the head version
above, where ε and δ₀ are fixed before the floor and the regime; and, since 2026-08-30, `logChowla2_v7_rated`, the same
window bound with no hypothesis (this page's C1). **What the first sentence does not carry:** it is
`log_chowla_two_door_only` (SpineFinal.lean:950), which chooses δ₀ together with R. At every regime the uniformity at δ
forces δ ≥ 1/(H₋ + 1), because a window of odd length sums to an odd number of ±1 terms; so a δ₀ below that makes the
hypothesis false and the sentence holds whatever the bound says. The theorem is true and its proof is not at fault. The
argument does not apply to the head version. Not affected: every Lean name.)

**F65. :357–361, §sec:banners, the priority clause**. The sentence:
```text
As of 2026-08-17 no
public artifact other than the present corpus proves unconditional
Bombieri--Vinogradov; Siegel--Walfisz is the wall---a declared axiom on all
four branches of the canonical repository and in a second project, a
\texttt{sorry} or a self-described scaffold in the others the survey read.
```

Corrected:
```text
We claim no priority for Bombieri--Vinogradov or for Siegel--Walfisz: the public repository
\texttt{frenzymath/FormalPantheon}, which neither survey has, proves both. In the projects that the survey did read,
Siegel--Walfisz was a declared axiom (on all four branches of the canonical repository and in a second project), a
\texttt{sorry} or a self-described scaffold.
```

(Read 2026-12-23 at `frenzymath/FormalPantheon` commit `972a91d3aa27`, folder `BoundedGaps`. **What it proves:**
`unconditional_weightedBombieriVinogradov`, with no hypothesis: for every A > 0 and all large x, the sum over the moduli q up to √x/(log x)^B of
the maximum of |ψ(y; q, a) − y/φ(q)| over the reduced residues a and over 2 ≤ y ≤ x is at most C·x/(log x)^A. `Salt.SW.psi_BV` has
the same range of moduli at each fixed y. It follows from their theorem on paper, after a change of the main term (ours is ψ(y, χ₀)/φ(q), theirs y/φ(q)) and of the
constants (ours holds for every x ≥ 2, theirs for all large x); we did not check that step in Lean. From FormalPantheon's theorem come
`unconditional_bombieriVinogradov` (every level below 1/2) and `unconditional_boundedGapsStatement`, prime
gaps of at most 600. `exists_siegelWalfisz_norm_twistedChebyshevSum_le` is Siegel–Walfisz for nonprincipal
characters; the form for progressions is one term of the sum above. The files of these four names, under `BoundedGaps/BoundedGaps` there and in this order: `BombieriVinogradov/Proof/WeightedMainTheorem.lean`, `BombieriVinogradov/Proof/MainTheorem.lean`, `Proof/MainTheorem.lean`, `BombieriVinogradov/Analytic/SiegelWalfisz.lean`. A text scan of the 614 files behind the gaps theorem finds no `sorry` and no declared axiom, and only mathlib and Lean outside them; we did not build it. **The dates:** GitHub logged the push
at 2026-08-07T07:55:16Z. The repository was public by 2026-08-16T21:07:06Z at the latest, when GitHub logged a push to `plby/lean-proofs`, a public repository, that takes it as
a dependency (commit `2ba07289609e`; since a rewrite of that history the same change is `97ad13c48601`); from which day before that, we do not know. So the sentence was false on the day that
it names. The section's second sentence, that we do not assert that the four theorems were unformalized, stands. Comments in this repository still have claims of priority or absence on 2026-12-23: `Salt/BV/All.lean:39–40` ("the first
Bombieri–Vinogradov chain consumed by a downstream theorem, in any public artifact as of 2026-08-11"), and `Salt/BV/Defs.lean:13–14` and `:32–33` (Siegel–Walfisz "absent from every Lean artifact as of 2026-07"); they are
withdrawn here, and the comments change with the next change of the Lean files. Not
affected: every theorem and every Lean name. The numbers F50 to F64 are kept for entries that are written and not yet here.)

**F66. :206–209 (abstract), :256–259 (overview), :377–381 and :389–391 (§sec:banners), the two zero-free regions**. The sentences:
```text
the first formalization, in any
public artifact as of 2026-08-17,\footnote{[the footnote on the surveys]} of any zero-free region for
$\zeta$ of Littlewood strength (1922) and the first such power-saving region
($\theta = 3/4$) in any proof assistant;

unconditional analytic theorems, two of them
formalized for the first time in any public artifact as of 2026-08-17: a
Littlewood-strength zero-free region for $\zeta$ and the first such
power-saving region in any proof assistant.

As of the 2026-08-17 survey re-run, Theorem~\ref{thm:pow} is the first zero-free
region with a power saving in the exponent verified in any public
proof-assistant artifact, and Theorem~\ref{thm:litt} the first formalization
of the 1922 Littlewood region \cite{Littlewood1922}; the strongest previously formalized regions were of classical
de la Vall\'ee Poussin shape.

strictly between de la Vall\'ee Poussin and the classical
$2/3$, which on the same survey no public proof-assistant artifact attains;
we do not claim the $2/3$ exponent.
```

Corrected:
```text
two zero-free regions for $\zeta$, one of Littlewood strength (1922) and one with a power saving
($\theta = 3/4$);

unconditional analytic theorems, two of them zero-free regions for $\zeta$: one of
Littlewood strength and one with a power saving.

We claim no priority for Theorems~\ref{thm:litt} and~\ref{thm:pow}. The public repository
\texttt{michael-haufschild-gib/hgt}, which neither survey has, proves a zero-free region of the shape of the 1922 Littlewood
region \cite{Littlewood1922} and one with a power saving, at the exponent $9/10$; since 2026-10-03 it also has one at the exponent
$2/3$, which is wider than that of Theorem~\ref{thm:pow}.

strictly between de la Vall\'ee Poussin and the classical
$2/3$; we do not claim the $2/3$ exponent.
```

(Read 2026-12-23 at `michael-haufschild-gib/hgt` commit `3f5ec245dbde`, folder `formal/GaloisForLFunctions/RHTower/Sieve`. **What it proves,** with no
hypothesis but the height: `exists_littlewood_zero_free_region_abs`, a region 1 − c·loglog t/log t; and `exists_routeT_zero_free_region_abs`, a region whose width is
of the order of 1/((log t)^(9/10)·(loglog t)²). For large t the region of Theorem thm:pow is wider than both. A text scan of the files behind them (949; 1,103 and 1,419) finds no `sorry` and
no declared axiom, and only mathlib and Batteries outside them; we did not build it. **The dates:** GitHub logged the pushes at 2026-08-10T05:27:42Z (Littlewood) and at 2026-08-12T17:45:51Z and 18:15:12Z (the power saving).
The repository was created on 2026-06-19; from which day it was public, we do not know. Our own two regions are of 2026-07-18 by our commits, in a repository that was private until 2026-08-16. So we can not show that the
sentences were true on the day that they name, nor that they were false, and we take them back. Since 2026-10-03 (commit `6ec40efa437c`) the same repository has a region with the exponent 2/3 and the
factor (loglog t)^(−5/3), which is wider than ours. The footnote is deleted with its sentence; its sentences on the dates of this repository are added after the first corrected paragraph of §sec:banners. In the sentence
after the third place, "so that the claim is checkable" becomes "so that the comparison is checkable". The search is in `docs/priority-survey-2026-08-17-delta.md`, section 7. Comments in this repository still call our regions the first on 2026-12-23 (`Salt/Vk/Littlewood.lean:387`, `Salt/Vk/PowRegion.lean:15`, `Salt/Vk/GrowthPow.lean:19` and `:418`); they are withdrawn here and change with the next change of the Lean files. Not affected: every theorem and every Lean name.)
