# The Bombieri–Vinogradov theorem

**Theorem.** For every real A > 0 there are real numbers B, C ≥ 0 such that the following holds for every whole number x ≥ 2. For each q choose a whole number y_q with 0 ≤ y_q ≤ x, and a whole number a_q ≥ 0 prime to q. Then, whatever the choice,

  ∑_{q ≤ √x/(log x)^B} |ψ(y_q; q, a_q) − y_q/φ(q)| ≤ C x/(log x)^A.

Here ψ(y; q, a) is the sum of Λ(n) over the n ≤ y with n ≡ a mod q; Λ is the von Mangoldt function (log p at the powers of a prime p, else 0) and φ is Euler's function.

**Where the maximum sits.** B and C are fixed before x, y and a, and y_q and a_q may change with q. So at each q one may take the worst pair, and the theorem says the same as

  ∑_{q ≤ √x/(log x)^B} max_{y ≤ x} max_{(a,q)=1} |ψ(y; q, a) − y/φ(q)| ≤ C x/(log x)^A,

y a whole number. Both maxima are inside the sum. This is stronger than a bound for each fixed y, where one y serves for all q.

**Two forms for π.** Let π(y; q, a) count the primes p ≤ y with p ≡ a mod q. With the same quantifiers and the same range of q (B and C may be other numbers):

| Lean name | counts | y | a | main term |
|---|---|---|---|---|
| `psi_BV_choice` | ψ | any y_q ≤ x | any a_q | y_q/φ(q) |
| `pi_BV_choice` | π | any y_q ≤ x | maximum | π(y_q)/φ(q) |
| `hasLevel_half` | π | y = x only | maximum | π(x)/φ(q) |

So `hasLevel_half` has the maximum over a inside the sum and none over y. It is the case y_q = x of `pi_BV_choice`.

**Why this matters.** The primes are spread evenly over the classes a mod q with a prime to q, on average over q almost up to √x. No unproved hypothesis is used. The form `hasLevel_half` is what the proof of [bounded gaps between primes](26-bounded-gaps.md) needs.

## The proof

Write L = log x, and D(y, q) = max_{(a,q)=1} |ψ(y; q, a) − ψ(y, χ₀)/φ(q)|, where ψ(y, χ) = ∑_{n ≤ y} Λ(n)χ(n) and χ₀ is the principal character mod q.

### First part: one y for all q

*Claim:* for each A′ > 0, ∑ D(y, q) over q ≤ √x/L^{A′+6} is at most C′x/L^{A′}, with one C′ for all y ≤ x. (Small x go into C′.)

**1. Small y.** If y ≤ √x, then D(y, q) ≤ 2 ∑_{n ≤ y} Λ(n) ≤ 2√x L, for at most √x/L^{A′+6} values of q. That is enough. Now let y > √x.

**2. Characters.** The characters mod q can pick out one class (step 1 of [Siegel–Walfisz](16-siegel-walfisz.md)). This gives D(y, q) ≤ (1/φ(q)) ∑_{χ ≠ χ₀} |ψ(y, χ)|. The right side does not contain a, so the maximum over a costs nothing. Replace each χ by the primitive character from which it comes. Its modulus f divides q and is called the conductor. The two values of ψ(y, χ) differ only by the powers of primes that divide q. Then put together all q with the same f. (Steps 2 and 4 of [the variance bound](24-variance.md) do the same, with numbers.) Up to O(√x L²), it remains to bound

  4(1 + L) ∑_{2 ≤ f ≤ Q} (1/φ(f)) ∑ |ψ(y, χ)|, Q = √x/L^{A′+6},

where χ runs over the primitive characters mod f.

**3. Conductors f ≤ L^{A′+6}.** As χ ≠ χ₀, the values χ(a) add up to 0, the main terms y/φ(f) cancel, and the [Siegel–Walfisz theorem](16-siegel-walfisz.md) gives |ψ(y, χ)| ≤ Ky/(log y)^{2A′+7}. As log y ≥ L/2, these f contribute O(x/L^{A′}) in all.

**4. Conductors f > L^{A′+6}.** Apply [Vaughan's identity](20-vaughan.md) with U = V = x^{1/10}, rounded down. The part n ≤ V is trivial. In the Type I sums one variable is short, and the other, m, runs over a whole interval with the weight 1 or log m. The [Pólya–Vinogradov inequality](19-polya-vinogradov.md) says that the sum of χ(m) over an interval is at most 2√f (1 + log f), however long the interval is. In the Type II sums ∑ a_m b_n χ(mn) both variables are long. First the condition mn ≤ y is removed, at the cost of a logarithm. Then, as χ(mn) = χ(m)χ(n), we have products of a sum over m and a sum over n. The Cauchy–Schwarz inequality separates the two, and the [large sieve for characters](23-character-sieve.md) bounds each one. Summed over χ and f with the weight 1/φ(f), the Type II sums are at most

  2048 (√x Q + x/√U + x/√V + x/L^{A′+6})(1 + L)³.

The first term is why q stops at √x over a power of L; the last is why small f are treated apart. With the factor 4(1 + L), all this is O(x^{19/20}(1 + L)⁴ + x/L^{A′}).

### Second part: the maximum over y goes inside

**5. A grid.** Take A′ = 2A + 2, so B = 2A + 8. Let W = L^{A+2} and let h be x/W rounded up. For x ≥ 3 there are at most 2W points 0, h, 2h, … up to x. (x = 2 goes into C.) Between a grid point y₀ and y ≤ y₀ + h,

  D(y, q) ≤ D(y₀, q) + L(h/q + 1) + hL/φ(q),

by counting the n in the interval. So max_{y ≤ x} D(y, q) is at most the *sum* of D over the grid, plus the last two terms. Sum over q. The grid gives at most 2W · C′x/L^{2A+2} = 2C′x/L^A. The rest is O(hL² + √x L) = O(x/L^A).

**6. The main term.** For y ≤ x and a prime to q,

  |ψ(y; q, a) − y/φ(q)| ≤ D(y, q) + ω(q)L/φ(q) + |ψ(y) − y|/φ(q),

where ω(q) is the number of primes dividing q and ψ(y) = ∑_{n ≤ y} Λ(n). Siegel–Walfisz at q = 1 gives |ψ(y) − y| ≤ K(1 + x/L^{A+1}) for all y ≤ x. As ∑_{q ≤ Q} 1/φ(q) ≤ 4(1 + log Q), the last two terms add up to O(x/L^A). Put y = y_q, a = a_q and sum. ∎

**For π**, summation by parts gives for each q and y ≤ x

  max_a |π(y; q, a) − π(y)/φ(q)| ≤ 2 max_{t ≤ x} D(t, q) + (ω(q)/φ(q)) · L/log 2 + 2√x.

Sum over q; the terms 2√x need the range cut by a further L^A. (The Lean proves `hasLevel_half` separately, from the first part.)

## What the hypotheses do

- **a_q prime to q.** Without it the theorem fails. Take a₆ = 6 and y₆ = x: no prime power is divisible by 6, so the term q = 6 is x/φ(6) = x/2, too large once x is.
- **y_q ≤ x.** Without it the theorem fails at q = 1: from p − 1 to a prime p, ψ(y) − y changes by log p − 1, so |ψ(y) − y| is not bounded as y grows, for a fixed x.
- **x ≥ 2** makes log x positive.
- **A > 0** is no loss: for A ≤ 0 and log x ≥ 1 the bound is weaker than for A = 1.

## What is not covered

- Any q above √x/(log x)^B. So this is not the Elliott–Halberstam conjecture, nor `EH (1/2)`, which has q up to √x.
- Values of the constants. The statement says only that B exists (for ψ the proof takes 2A + 8). For C no value can be read off, since the proof rests on [Siegel's theorem](15-siegel.md).

## Where to find each step in Lean

`psi_BV_choice` and `pi_BV_choice` are in `Salt/SW/BombieriVinogradovMax.lean`, `hasLevel_half` in `Salt/SW/BombieriVinogradov.lean`. The steps are in `Salt/BV/`:

- `Dispersion.lean`: `smallY_bound` (step 1), `dispSum_le` (2), `smallEnergy_le` (3), `largeEnergy_le` (4).
- `DispersionClose.lean`: `psi_BV_of_siegelWalfisz'` (the claim).
- `DispersionMax.lean`: `psi_BV_max_of_siegelWalfisz` (5), `psi_BV_choice_of_siegelWalfisz` (6).
- `PrimesMax.lean`: `maxDiscrepancy_le_dispDiscMax` (π).

## The Lean statement

```lean
theorem psi_BV_choice :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y a : ℕ → ℕ,
      (∀ q, y q ≤ x) → (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
        |Salt.LS.psiAP (y q) q (a q) - (y q : ℝ) / q.totient| ≤ C * x / (Real.log x) ^ A

theorem pi_BV_choice :
    ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x → ∀ y : ℕ → ℕ,
      (∀ q, y q ≤ x) →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, maxDiscrepancy (y q) q
        ≤ C * x / (Real.log x) ^ A

theorem hasLevel_half : HasLevel (1 / 2)
```

with

```lean
noncomputable def psiAP (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), vonMangoldt n

noncomputable def maxDiscrepancy (x q : ℕ) : ℝ :=
  if hq : q = 0 then 0
  else ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup'
    (exists_coprime_lt hq)
    (fun a => |(primesCount x q a : ℝ) - (primesCount x 1 0 : ℝ) / (Nat.totient q : ℝ)|)

def primesCount (x q a : ℕ) : ℕ :=
  Nat.count (fun p => p.Prime ∧ p % q = a) (x + 1)

def HasLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (B C : ℝ), 0 ≤ B ∧ ∀ x : ℕ, 2 ≤ x →
    (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ / (Real.log x) ^ B⌋₊, maxDiscrepancy x q)
      ≤ C * (x : ℝ) / (Real.log x) ^ A
```

The page and the Lean agree for `psi_BV_choice`. Its form with two maxima is the page's reading; the Lean theorem `psi_BV_max` has written maxima, but the main term ψ(y, χ₀)/φ(q). In the Lean, y and a are functions on all whole numbers; at q outside the sum one may take y_q = 0, a_q = 1. `HasLevel` does not say C ≥ 0.
