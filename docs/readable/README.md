# Readable pages for the main results

One page for each main result of this repository, for a mathematician who knows no Lean: the claim in ordinary notation, why it matters, the argument with its reasons, what each hypothesis does, and what is not covered. The Lean statement stands at the foot of each page.

Lean checks the Lean files. It does not check these pages. Each of the pages 01 to 32 was compared once with its Lean by a reader (a language model) that had not written it. If a page and the Lean disagree, the Lean is right.

"Leans on" names the pages whose result the argument uses. Most arguments also use facts that have no page here.

| | Theorem | In one line | Leans on |
|---|---|---|---|
| | **Sieves and almost-primes** | | |
| 01 | [Brun's theorem](01-brun.md) | ∑ 1/p over the twin primes p converges | 02 |
| 02 | [How many twin primes there can be](02-twin-count.md) | at most C x/(log x)² up to x | |
| 03 | [Selberg's constant for twin primes](03-twin-selberg.md) | the same with 16Π₂ + ε for C | 02 (its first steps) |
| 04 | [n(n + 2) with at most 20 prime factors](04-twin-almost-prime.md) | for infinitely many n | |
| 05 | [The linear sieve, in chain form](05-linear-sieve.md) | upper and lower; the main term is a hypothesis | |
| 06 | [Chen's theorem](06-chen.md) | infinitely many primes p with p + 2 prime or a product of two primes | 05, 16, 23, 25 |
| 07 | [Chen's theorem for even numbers](07-chen-goldbach.md) | large even N = prime + (prime or product of two primes) | 05, 06 (its plan), 16, 23, 25 |
| | **Mertens, zeta and L-functions** | | |
| 08 | [Mertens' second theorem](08-mertens.md) | ∑ 1/p = log log n + M + O(1/log n) | |
| 09 | [The density of the twin sieve](09-mertens-twin.md) | ∏ (1 − 2/p) ~ 2𝔖e^{−2γ}/(log n)² | 08 |
| 10 | [The classical zero-free region of ζ](10-zeta-zero-free.md) | width c/log(\|γ\| + 2) | |
| 11 | [The size of ζ in the strip](11-zeta-growth.md) | \|ζ(σ + it)\| ≤ C t^{1−σ}(1 + log t) for ½ ≤ σ ≤ 1 | |
| 12 | [Littlewood's zero-free region](12-littlewood.md) | width c log log\|γ\|/log\|γ\| | 11 (its formula) |
| 13 | [A lower bound for ζ](13-zeta-lower.md) | on and to the right of Re s = 1 | |
| 14 | [A zero-free region for L-functions](14-l-zero-free.md) | all zeros but the real ones of real characters | 10 (its bound), 19 |
| 15 | [Siegel's theorem](15-siegel.md) | those real zeros: β ≤ 1 − C(ε)/q^ε | 19 |
| 16 | [The Siegel–Walfisz theorem](16-siegel-walfisz.md) | primes in progressions, q up to a power of log x | 10, 14, 15 |
| 17 | [Sums of the Möbius function](17-mobius-rate.md) | \|∑_{n ≤ y} μ(n)\| ≤ C y/(log y)^A | 10 |
| 18 | [Liouville's function and n^{it}](18-liouville-twists.md) | they stay apart on the primes | 08, 13 |
| | **The large sieve, and primes on average** | | |
| 19 | [The Pólya–Vinogradov inequality](19-polya-vinogradov.md) | character sums are at most √f (1 + log f) | |
| 20 | [Vaughan's identity](20-vaughan.md) | splits Λ into sums that can be bounded | |
| 21 | [The analytic large sieve](21-large-sieve.md) | a trigonometric sum at separated points | |
| 22 | [Hilbert's inequality](22-hilbert.md) | for separated points, with the constant π/δ | |
| 23 | [The large sieve for characters](23-character-sieve.md) | all primitive characters up to Q at once | 21 |
| 24 | [A variance bound](24-variance.md) | weaker than Barban–Davenport–Halberstam | 23 |
| 25 | [The Bombieri–Vinogradov theorem](25-bombieri-vinogradov.md) | primes in progressions on average, q up to nearly √x | 16, 19, 20, 23 |
| | **Gaps, sums of primes, and one more** | | |
| 26 | [Bounded gaps between primes](26-bounded-gaps.md) | some bound C for infinitely many gaps | 25 |
| 27 | [Gaps of at most 600](27-gaps-600.md) | the same with C = 600 | 16, 25, 26 (its sieve) |
| 28 | [Gaps of at most 270](28-gaps-270.md) | the same with C = 270 | 16, 25, 27 (its sieve) |
| 29 | [Gaps of at most 12](29-gaps-12.md) | **only if** the Elliott–Halberstam conjecture holds | 26 (its sieve) |
| 30 | [The three-primes theorem](30-three-primes.md) | large odd numbers are sums of three primes | 16 |
| 31 | [Siegel–Walfisz without Siegel](31-without-siegel.md) | **under a hypothesis** on real zeros | 10, 14 |
| 32 | [A counterexample to the Jacobian conjecture](32-keller.md) | in three variables | |

**Where to begin.** 32 and 20 are short and need nothing; 01 takes one bound from 02. The longest road here is 21 → 23 → 25 → 26 → 28, with 19 → 15 → 16 joining it at 25.

**Six shorter pages.** They came first, and the Lean files they belong to point to them. Each has the same argument as the longer page whose number stands after it, but does not quote the Lean statement: [1-keller](1-keller.md) (32), [2-vaughan](2-vaughan.md) (20), [3-brun](3-brun.md) (01), [4-polya](4-polya.md) (19), [5-largesieve](5-largesieve.md) (21), [6-threeprimes](6-threeprimes.md) (30).

**Not proved here:** that there are infinitely many twin primes. No page claims it.
