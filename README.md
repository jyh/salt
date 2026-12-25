# salt

A formal mathematics project in Lean 4 / mathlib. **Objective: a machine-checked
proof of the Twin Prime Conjecture.**
<!-- claim-check: not-a-claim: states the objective; nothing is claimed achieved here, and the paragraphs below say what is -->

The conjecture is open, and the known method class (sieve theory) provably cannot
close it — Polymath8b showed gaps ≤ 6 is optimal for sieve-theoretic arguments even
under the generalized Elliott–Halberstam conjecture. So the project runs two layers:

1. **The ladder (formalization spine).** Formalize the known frontier, bottom-up:
   Brun's theorem → Siegel–Walfisz and the large sieve (the two axioms that
   one public Lean formalization, `amellendijk/lean-bombieri-vinogradov`, declared; its
   large sieve now has a proof, on a branch) → unconditional B–V → GPY →
   Maynard–Tao ("gaps ≤ 600", then Polymath8b's 246) → the conditional results
   (EH → 12, GEH → 6) → the parity obstruction itself. Some rungs have public
   formalizations elsewhere (among them `frenzymath/FormalPantheon`, public by 2026-08-16,
   for Siegel–Walfisz, Bombieri–Vinogradov and gaps ≤ 600; AxiomMath's PrimeGapsLib for Maynard–Tao, from Bombieri–Vinogradov),
   so the README makes no priority claim for the ladder. Dated, per-rung priority
   statements are in `docs/priority-survey-2026-08-11.md` and its 2026-08-17
   re-run, `docs/priority-survey-2026-08-17-delta.md`, whose sections 6 and 7 correct
   them as of 2026-12-23. The corpus is meant to be useful even if the summit is never reached.
2. **The hunt (research layer).** A barrier atlas (precise statements of why each
   known approach fails), a reduction DAG of candidate statements, and systematic
   <!-- claim-check: not-a-claim: a published human proof in the literature, not a machine-verification claim -->
   search on the live routes: function-field transfer (Sawin–Shusterman proved it in
   𝔽_q[T] for finite fields satisfying a condition on q), parity-breaking bilinear
   input for n(n+2), and the Chowla-program gap (Liouville/log-averaged → von Mangoldt).

`Salt/Basic.lean` states the target formally (`TwinPrimeConjecture`). The project
succeeds when a theorem of that type exists.

As of 2026-09-07, `Salt/HB/CrownTheorem1.lean` carries a machine-checked proof of
Heath-Brown's dichotomy, `HeathBrownDichotomy = TwinPrimeConjecture ∨ NoSiegelZeros`,
conditional on one open hypothesis: `N7Exit` (Heath-Brown's Lemma 5), which the
theorem takes as a binder and the corpus does not prove. Neither arm of the
dichotomy is decided in this corpus, so this is not a proof of the twin prime
conjecture. The
constants are not effective: the chain uses Siegel's ineffective threshold, and
B2's log-free density constant `n9CB2` is a `Classical.choose`.

*Dated 2026-10-22.* OpenAI's preprints dated 2026-09-30 and 2026-10-01 (published with
Lean sources at `github.com/openai/math` from 2026-10-06) claim that no Dirichlet
L-function has a zero with real part above 7/8, and that there are no Siegel zeros. The
Lean proof of the 7/8 claim was kernel-checked on our machine, 2026-10-22, from OpenAI's
pinned source (`openai/math` 1581d4cbdd69): the full environment of 561,427 declarations
replayed by `leanchecker --fresh`, and the theorem depends on the three standard axioms
only (`#print axioms`). The statement was matched by elaboration, not by OpenAI's
comparator; OpenAI's 23 patches to third-party packages were applied as their build
applies them, and their content was not read (mathlib is not patched); and this checks
their Lean proof, not the preprint's argument. The steps of that run are written down as
`scripts/replay_openai_seven_eighths.sh`, with checks added since the run; the script as
it stood that day was then run end to end, from a fresh directory on 2026-10-22, and
exited 0 with its planted control rejected. This repository does not import that proof.
It restates the 7/8 statement over its own mathlib as `DirichletSevenEighths` and proves
that it implies `NoSiegelZeros` (`noSiegelZeros_of_sevenEighths`, in
`Salt/TwinBar/SevenEighthsClaim.lean`). OpenAI's mathlib (`d13f23b7`) and this
repository's (`360da6fa`) agree on the six definitions compared at the top of the
statement's chain (`DirichletCharacter.LFunction`, `ZMod.LFunction`,
`DirichletCharacter`, `MulChar`, `ZMod`, `Complex.re`); below them, 591 definitions
differ structurally, and their equivalence has not been checked. So OpenAI's theorem
does not discharge `DirichletSevenEighths` here. If `DirichletSevenEighths` holds, it
decides the `NoSiegelZeros` arm: the dichotomy then holds outright, without the `N7Exit`
binder (`N7Exit` itself stays open), and says nothing about twin primes.

## Trust policy

- Everything on `main` compiles: `lake build` (the default target, `Salt`) builds every module under `Salt/`, and the C1 certificates workflow builds the 29 modules of the `SaltC1` library (`SaltC1.lean` and the 28 files under `SaltC1/`), which `Salt` does not import.
- No `sorry` on `main`.
- No axioms beyond mathlib's standard three (`propext`, `Quot.sound`,
  `Classical.choice`); in particular **no `native_decide`** — numerical
  certificates (e.g. Maynard-type variational bounds) are ordinary
  kernel-checked proofs, keeping the trusted base at the kernel. One is the `k = 54` certificate
  `cert54` (`SaltC1/Cert54/Forms.lean`), whose axioms `.github/workflows/c1_certificates.yml` audits.
- Proofs are checked by the kernel. It cannot check that a statement means what we say it means: that is left to
  structured opposition, agents set to refute a design before it is built, and to the author, whose attention goes to
  statements, designs and rulings ([the method](docs/SALT-METHOD.md)). By rule, no statement is weakened to admit a proof.
  The record does not show that a person read each statement.
- A sha cited as `seat` or `seat record` (in a docstring or a doc) names an object in
  the sessions' private record repository, which is not public. It is a provenance
  pointer: no Lean statement depends on it.

## Whose Lean this is

Most of the Lean here was written by Claude models of Anthropic under the author's direction; the co-author lines of the
commits name them. It is built on [mathlib](https://github.com/leanprover-community/mathlib4). Eighteen files are adapted from
other people's projects, and each says so in its header:

- `Salt/Entropy/`: 15 files (`Basic.lean`, `Measure.lean`, `FiniteRange.lean`, `Kernel/`, `Mathlib/`) from the
  [Polynomial Freiman–Ruzsa project](https://github.com/teorth/pfr), organized by Yaël Dillies and Terence Tao; its 24
  authors are listed in its [CITATION.cff](https://github.com/teorth/pfr/blob/a177b2e4abe4b31c8024b9afebe646bf6bb8f91b/CITATION.cff)
  (Apache 2.0, `Salt/Entropy/LICENSE-PFR-Apache-2.0`).
- `Salt/Brun/SelbergPort.lean` from Arend Mellendijk's
  [SelbergSieve](https://github.com/amellendijk/selberg-sieve4) (Apache 2.0).
- `Salt/ThreePrimes/Ramanujan.lean` and `SingularSeries.lean`, in part, from Gershon Bialer's
  [ternary-goldbach-lean](https://github.com/gersh/ternary-goldbach-lean) (Apache 2.0). From its NOTICE file:

  ```text
  Ternary Goldbach in Lean 4
  Copyright 2026 Gershon Bialer
  ```

Two more files, `Salt/TwinBar/SevenEighthsClaim.lean` and `RealZeroGapClaim.lean`, restate one statement each of
[openai/math](https://github.com/openai/math) (Apache 2.0) as a hypothesis; the proofs of these statements are not in this repository.
`Salt/BrunLower/LowerMoebius.lean` follows the proofs of two theorems of mathlib's `Mathlib/NumberTheory/SelbergSieve.lean`
(Arend Mellendijk, Apache 2.0), with the inequality reversed.

## Development

```sh
# one-time setup
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y
lake exe cache get   # download precompiled mathlib (~7 GB)

# build (kernel-checks every module under Salt/; SaltC1 has its own workflow, see Trust policy)
lake build
```

## GitHub configuration (template setup, once)

* Settings → Actions → General: check **Allow GitHub Actions to create and
  approve pull requests** (used by the mathlib auto-update workflow).
* Settings → Pages: set **Source** to "GitHub Actions" (used for docs, later).
