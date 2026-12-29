# Chen's theorem for even numbers

**Theorem.** There is a number N₀ such that every even N ≥ N₀ can be written N = p + q, where p is a prime and q is a prime or a product of two primes. The two primes may be equal.

**Why this matters.** Goldbach's conjecture asks for both p and q prime, for every even N ≥ 4. Here q may have one extra prime factor, and N must be large. The Lean theorem gives one such sum for each N. The form usually called Chen's theorem also gives a lower bound for the number of sums (not in the Lean).

## Notation

As on the page on [primes p with p + 2 almost prime](06-chen.md), called "the twin case" below, with N in place of x:

- z = N^(1/8), y = N^(1/3), D = N^(1/2 − 0.00009), D′ = N^0.497, all rounded down;
- Q = the product of all primes below the same fixed constant w′;
- P₂ means a prime or a product of two primes.

## The proof

The plan is that of the twin case, with N − n in place of n + 2. We look for a prime n in [N/2, N − 2] with N − n in P₂, and take p = n, q = N − n. Each large even N needs its own prime, so every estimate must hold with constants that do not depend on N. The steps below say what changes.

**1. The class for the small primes.** In the twin case n ≡ −1 mod Q serves for every x. Now we need a class a mod Q such that neither a nor N − a is divisible by a prime ℓ < w′. For each such ℓ take a ≡ 1 mod ℓ, unless N ≡ 1 mod ℓ; then take a ≡ 2 mod ℓ. For ℓ = 2 the second case would give a ≡ 0, which is not allowed. It does not occur, because N is even.

So far these are separate wishes, one for each small prime. Different primes do not get in each other's way: by the Chinese remainder theorem there is one number a that fulfils all the wishes at once, and it is fixed up to multiples of Q.

*Example.* Let N = 100 and let the small primes be 2, 3 and 5, so Q = 30. N leaves the remainder 1 only at ℓ = 3. So a must leave 1 at ℓ = 2, 2 at ℓ = 3 and 1 at ℓ = 5, and the one such number below 30 is a = 11. For every n ≡ 11 mod 30, neither n nor 100 − n is divisible by 2, 3 or 5. (Here the first three n even give 11 + 89, 41 + 59 and 71 + 29, sums of two primes.)

**2. The primes that divide N.** We sift N − n only by primes ℓ in [w′, z) that do not divide N. The others need no sifting: if ℓ divides both N and N − n, then ℓ divides the prime n, so n = ℓ. But ℓ < z ≤ n. So all prime factors of N − n are at least z: step 1 excludes the primes below w′, and this step those from w′ up to z. For the same reason the sum over primes z ≤ p ≤ y in A₂ needs only the p that do not divide N. For the moduli d that remain, d | N − n puts n in the class of N mod d, and that class is prime to d. The estimates for primes in residue classes need this.

**3. A₁ and A₂.** The weight inequality is a statement about one number m < (y+1)³, so it holds for m = N − n unchanged. The weight on P₂ is again at least A₁ − ½A₂ − ½A₃ − ½A₄, with A₄ small. The [linear sieve](05-linear-sieve.md) and a form of the [Bombieri–Vinogradov theorem](25-bombieri-vinogradov.md) bound A₁ and A₂ as before. The class N mod d changes with N. This does no harm, because the theorem takes the worst class for each modulus.

**4. The switch.** Now n = N − p₁p₂p₃ with z ≤ p₁ ≤ y < p₂ ≤ p₃ and p₁p₂p₃ ≡ N − a mod Q. We sift n by the primes in [w′, y) that do not divide N. The condition d | n reads p₁p₂p₃ ≡ N mod d. For the error terms, the products p₁p₂p₃ must again be evenly spread over residue classes. As in the twin case, the [large sieve](23-character-sieve.md) gives this on average for the characters of large conductor, and the [Siegel–Walfisz theorem](16-siegel-walfisz.md) for those of small conductor.

In the twin case p₁p₂p₃ lies between x/2 and x. Now n ≥ N/2, so p₁p₂p₃ runs over all values up to N/2. The proof cuts this range at powers of 2 and adds the errors. The number of triples has the same main term, at most (c/2 + small) N/log N, with the same constant c < 0.363084.

**5. The margin.** The density product now runs only over primes that do not divide N, so it depends on N. But it is a common factor of the main terms of A₁, A₂ and A₃, and it cancels.

- It is at least as large as in the twin case, since factors below 1 were left out. So the errors do not grow in proportion.
- In A₃ the product runs up to y instead of z, which gave the factor 3/8. Leaving out the primes of [z, y) that divide N raises this factor. There are at most 8 of them, because N < z⁹, and the change is by at most 1 + 16/(z − 2).

So the final inequality is the one of the twin case: a main part of at least 1/100, against errors of at most 1/200 for large N. The weight on P₂ is positive, and the prime n exists. ∎

## What the hypotheses do

- **N even** is used in step 1, at ℓ = 2. If N is odd, one of n and N − n is even, and the proof has no class to start from. The question is then another one: p = 2 or q is even.
- **N ≥ N₀** is used throughout: the errors are controlled only for large N.

## What is not covered

- No value of N₀ is given. The proof takes it from several statements of the form "there is a constant", among them the Siegel–Walfisz theorem.
- No count of the representations.
- The proof finds p ≥ N/2 (rounded down), and q with all prime factors at least z. The theorem does not record this.

## Where to find each step in Lean

All in `Salt/Goldbach/`.

- Frame: `Asm4.lean`, `goldbach_of_hypotheses_W`.
- Step 1: `Residue.lean`, `goldbach_residue_witness`.
- Step 2: `Density.lean`, `goldPs`; `Omega.lean`, `gold_factors_ge_z_of_sift`.
- Step 3: `gold_hA1_bundle`, `gold_hA2_bundle` (`Asm6.lean`, `Asm5.lean`).
- Step 4: `Switch.lean`, `goldSwitchSieve`; `WindowSW.lean`, `goldCut`; `CountFinal.lean`; `Asm5.lean`, `gold_hA3_bundle`.
- Step 5: `Ledger.lean`, `gold_W_ge_twin`, `gold_hWy_at_op`; `Ledger3.lean`, `gold_hL_bundle`.
- The theorem: `ChenGoldbach.lean`.

## The Lean statement

```lean
def IsP2 (z m : ℕ) : Prop :=
  m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q ∧ z ≤ p ∧ z ≤ q

theorem chen_goldbach : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ p q : ℕ, N = p + q ∧ p.Prime ∧ IsP2 2 q
```

`IsP2` is defined in `Salt/Chen/WeightTrivia.lean`. With z = 2 its last two conditions hold for all primes, so `IsP2 2 q` says that q is a prime or a product of two primes. The page's theorem and the Lean agree.
