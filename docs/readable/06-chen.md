# Chen's theorem on primes p with p + 2 almost prime

**Theorem.** There are infinitely many primes p such that p + 2 is a prime or a product of two primes. The two primes may be equal.

**Why this matters.** The twin prime conjecture asks for infinitely many primes p with p + 2 prime. This theorem allows p + 2 one extra prime factor. The Lean theorem says only that the set is infinite. The form usually called Chen's theorem also gives a lower bound of order x/(log x)² for the number of such p ≤ x (not in the Lean).

## Notation

p, p₁, p₂, p₃ are primes, and Λ is the von Mangoldt function. A number is P₂ if it is a prime or a product of two primes. For large x put

- z = x^(1/8), y = x^(1/3), D = x^(1/2 − 0.00009), D′ = x^0.497, all rounded down;
- Q = the product of all primes below a large fixed constant w′;
- X = (∑ Λ(n) over x/2 ≤ n ≤ x − 2) / φ(Q) · ∏ (1 − 1/(p−1)), the product over w′ ≤ p < z.

## The proof

**1. The set-up.** Take primes n in [x/2, x − 2] with n ≡ −1 mod Q and n + 2 free of primes in [w′, z). Then n + 2 ≡ 1 mod Q, so n + 2 has no prime factor below z at all. Give n the weight Λ(n). We show that for every large x the n with n + 2 in P₂ have positive total weight. So for every large x there is such a prime n ≥ x/2, hence infinitely many.

The primes below w′ go by residue class, not by the sieve. For an odd prime p, the share of primes n with p | n + 2 is about 1/(p−1), and the sieve uses this as its density. At p = 2 the formula gives 1, which a sieve cannot take (the true share is 0, since n is odd). The other primes below w′ are too small for the error bounds used.

**2. The weights.** For m = n + 2 let ω be the number of primes p ≤ y dividing m, and S the number of primes p ≤ y with p² | m. Let T = 1 if m = p₁p₂p₃ with p₁ ≤ y < p₂ ≤ p₃, and T = 0 otherwise. Then

1 − ½ω − ½T − ½S ≤ 1 if m is P₂, and ≤ 0 if not.

The first part is clear. If m is not P₂, it has at least three prime factors. At most two exceed y, since m < (y+1)³. So ω ≥ 1. If ω ≥ 2, we are done. If ω = 1, let p₁ be the small prime. Either p₁² | m and S ≥ 1, or m is p₁ times two primes above y and T = 1.

*Example.* Let y = 10, so m < 1331. For m = 143 = 11 · 13 the left side is 1. For m = 1001 = 7 · 11 · 13 it is 1 − ½ − ½ = 0, by ω and T. For m = 539 = 7 · 7 · 11 it is 0, by ω and S.

Sum over n. The weight on P₂ is at least A₁ − ½A₂ − ½A₃ − ½A₄, where the four terms come from 1, ω, T, S. The last is small: A₄ ≤ x log x/(z − 1), because only primes p ≥ z occur here, and at most x/p² of the m are divisible by p².

**3. A₁ from below, A₂ from above.** Both use the [linear sieve](05-linear-sieve.md). It bounds the weight of the n that survive by the expected weight times a number. This number is the value of a *sieve function* at s, the logarithm of the level divided by log z. The price is one error term for each modulus d: the difference between the primes in one class mod d and their fair share, which is 1/φ(d) of all. The moduli go up to a constant times D. A form of the [Bombieri–Vinogradov theorem](25-bombieri-vinogradov.md) says that these errors are small on average over the moduli: their sum is at most x/(log x)¹⁰.

- *A₁.* The level is D, and log D/log z is close to 4. The lower sieve function there is at least 0.9779. So A₁ ≥ (0.9779 − small) X.
- *A₂.* Split it by the prime p = z^t, with 1 ≤ t ≤ 8/3. Each p costs a factor 1/(p−1) and lowers the level to D/p. The upper sieve function at s = log(D/p)/log z ≈ 4 − t is at most (3 + 43/75)/s. Summing over p, A₂ ≤ ((3 + 43/75) · I + small) X, where I = ∫ dt/(t(4−t)) over 1 ≤ t ≤ 8/3, which is (log 6)/4.

**4. A₃ from above, by switching.** Turn the problem round: run over the products p₁p₂p₃ in [x/2 + 2, x] with z ≤ p₁ ≤ y < p₂ ≤ p₃ and p₁p₂p₃ ≡ 1 mod Q. Put n = p₁p₂p₃ − 2, and ask only that n has no prime factor in [w′, y). Every prime n here passes, because n ≥ y. So A₃ is at most log x times the number of products that pass.

- *Sieve.* The condition d | n now reads p₁p₂p₃ ≡ 2 mod d. The level is D′, log D′/log y is near 1.49, and the upper sieve function is at most 2.43.
- *Error terms.* The products p₁p₂p₃ must be evenly spread over residue classes, on average over moduli. To test this, sum χ(p₁p₂p₃) over the products, for each Dirichlet character χ mod d. If these sums are small for all χ but the trivial one, the products are evenly spread. The *conductor* of χ is the smallest modulus from which χ comes. For large conductors, the [large sieve](23-character-sieve.md) says that the sums cannot be large for many χ at once. For small conductors, the [Siegel–Walfisz theorem](16-siegel-walfisz.md) says that the primes p₃ are evenly spread over the classes, and so each sum is small.
- *Count.* Without the condition mod Q, which costs the factor 1/φ(Q), the number of triples is at most (c/2 + small) x/log x, where c = ∫ log(2−3t)/(t(1−t)) dt over 1/8 ≤ t ≤ 1/3. Lean proves c < 0.363084.
- *Longer sieve.* Sieving up to y instead of z multiplies the density product by about log z/log y = 3/8.

Together A₃ ≤ (c · (3/8) · 2.43 + small) X.

**5. The margin.** Divide by X:

0.9779 − ½ · (3 + 43/75) · (log 6)/4 − ½ · c · (3/8) · 2.43 ≈ 0.9779 − 0.8003 − 0.1654 = 0.0122.

Lean proves that this is at least 1/100, and that for large x all errors together are at most 1/200. So the sum is positive. ∎

## What the hypotheses do

The theorem has none. The choices in the proof do this:

- **y about x^(1/3)** gives m < (y+1)³. Step 2 uses it to allow at most two primes above y.
- **D below x^(1/2)** is the range of moduli that Bombieri–Vinogradov allows.
- **"Or a product of two primes"** enters in step 2. The weights do not tell primes from products of two primes.

## What is not covered

- No count of such primes up to x, as said above.
- The proof gives such a prime in [x/2, x − 2] for each large x, with all prime factors of n + 2 at least z. The theorem does not record this, nor any value for "large".
- Only the shift 2 is treated. The form for even N is [the next page](07-chen-goldbach.md).

## Where to find each step in Lean

All in `Salt/Chen/`.

- Scales: `HeadlineW2.lean`. Step 1: `Assembly.lean`, `chen_of_hypotheses_W`.
- Step 2: `WeightTrivia.lean`, `chen_weight_le_indicator`.
- Step 3: `TwinA1W.lean`, `TwinA2W.lean`, `Headline4.lean` (`hA1_bundle`, `hA2_bundle`).
- Step 4: `SwitchW.lean`, `FinA3c.lean` (`hA3_bundle`); the constant c: `CbarCert.lean`, `cbar_lt`.
- Step 5: `RazorClose.lean`, `razor_scalar_margin`; `FinLed3.lean`, `hL_bundle`.
- The theorem: `ChenTheorem.lean`.

## The Lean statement

```lean
def IsP2 (z m : ℕ) : Prop :=
  m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q ∧ z ≤ p ∧ z ≤ q

theorem chen_headline : {p : ℕ | p.Prime ∧ IsP2 2 (p + 2)}.Infinite
```

With z = 2 the conditions z ≤ p and z ≤ q hold for all primes, so `IsP2 2 m` says that m is a prime or a product of two primes. The page's theorem and the Lean agree.
