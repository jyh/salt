# The large sieve for Dirichlet characters

**Theorem.** Let Q ≥ 2 and N ≥ 0 be integers, and let c₀, …, c_{N−1} be any complex numbers. Then

  ∑_{q ≤ Q} (q/φ(q)) ∑*_{χ mod q} |∑_{0 ≤ n < N} cₙ χ(n)|² ≤ (Q² + 13N) ∑_{0 ≤ n < N} |cₙ|².

Here q runs over 1 ≤ q ≤ Q, φ is Euler's function, and ∑* means that χ runs over the *primitive* Dirichlet characters mod q: those that do not come from a smaller modulus. For q = 1 the constant 1 counts as primitive.

**Why this matters.** For a single character, the Cauchy–Schwarz inequality gives |∑ cₙχ(n)|² ≤ N ∑|cₙ|². The theorem says that if Q² ≤ N, then all primitive characters to all moduli up to Q together cost at most 14N ∑|cₙ|². In salt this is used for primes in arithmetic progressions on average, for example in [the variance of primes in progressions](24-variance.md).

## Notation

e(x) = exp(2πix), and S(α) = ∑_{0 ≤ n < N} cₙ e(nα). For a character ψ mod q, τ(ψ) = ∑_{a mod q} ψ(a) e(a/q) is its Gauss sum. χ̄ is the complex conjugate of χ.

## The proof

### Part A: the large sieve at fractions

For Q ≥ 2,

  ∑_{q ≤ Q} ∑_{0 ≤ a < q, (a,q) = 1} |S(a/q)|² ≤ (Q² + 13N) ∑|cₙ|².

**1. The fractions are separated.** Let a/q and a′/q′ be two different fractions in [0, 1) with q, q′ ≤ Q. For every integer m, the number a/q − a′/q′ − m is k/(qq′) with an integer k. If k = 0, the two fractions differ by the integer m; as both are in [0, 1), m = 0 and they are equal. So |k| ≥ 1, and the distance between the fractions on the circle ℝ/ℤ is at least 1/(qq′) ≥ 1/Q².

**2. No fraction occurs twice,** since all are in lowest terms.

**3. Apply the analytic large sieve.** [The analytic large sieve](21-large-sieve.md) says that ∑|S(α_r)|² ≤ (1/δ + 13N) ∑|cₙ|² for points α_r at distance at least δ on the circle, if 0 < δ ≤ ½. Take δ = 1/Q². As Q ≥ 2, δ ≤ ¼.

### Part B: from characters to fractions

Let q ≥ 1. We show

  (q/φ(q)) ∑*_{χ mod q} |∑ cₙ χ(n)|² ≤ ∑_{0 ≤ a < q, (a,q) = 1} |S(a/q)|².

Summed over q ≤ Q, this and part A give the theorem. For each character χ mod q put

  T(χ) = ∑_{a mod q} χ̄(a) S(a/q).

**4. For primitive χ, T(χ) is the character sum times a Gauss sum.** If χ is primitive, then for every integer n

  ∑_{a mod q} χ̄(a) e(na/q) = χ(n) τ(χ̄).

This is from mathlib. For n prime to q it is a change of variable. For the other n it says that the left side is 0; this is where χ must be primitive. Multiply by cₙ and sum over n: T(χ) = τ(χ̄) ∑ cₙ χ(n).

**5. The size of the Gauss sum.** For primitive ψ mod q, |τ(ψ)|² = q, also when q is not prime. To see this, compute

  V = ∑_{n mod q} |∑_{a mod q} ψ(a) e(na/q)|²

in two ways. By step 4 (for ψ̄ in place of χ) it is |τ(ψ)|² ∑_n |ψ(n)|². If we expand the square and sum over n first, only the terms with equal a remain, and V = q ∑_a |ψ(a)|². Cancel the sum ∑|ψ(a)|²; it is not 0, since ψ(1) = 1.

The conjugate of a primitive character is primitive. So |T(χ)|² = q |∑ cₙ χ(n)|² for primitive χ.

**6. Sum over all characters.** Let χ run over *all* characters mod q. Expand |T(χ)|² as a double sum over a and b. By the orthogonality of characters (from mathlib), ∑_χ χ̄(a)χ(b) is φ(q) if a = b is prime to q, and 0 for other a and b with a prime to q. When a is not prime to q, χ̄(a) = 0. Hence

  ∑_{χ mod q} |T(χ)|² = φ(q) ∑_{(a,q) = 1} |S(a/q)|².

**7. Drop the characters that are not primitive.** Their terms are not negative. With step 5,

  q ∑*_χ |∑ cₙ χ(n)|² ≤ φ(q) ∑_{(a,q) = 1} |S(a/q)|².

Divide by φ(q). ∎

## What the hypotheses do

- **Primitive.** Without it the inequality is false. Let cₙ = 1 for the M primes n with Q < n < N, and cₙ = 0 for other n. The principal character mod q is 1 at all these primes. So these characters alone give at least QM² on the left, against (Q² + 13N)M on the right. Take Q about (log N)². Then QM is about N log N, as M is about N/log N. For large N this is more than Q² + 13N.
- **Q ≥ 2** is there because step 3 needs δ ≤ ½. The inequality is true for every Q: this is the case d = 1 of `char_LS_dvd`, which sums over the multiples q of d only and has Q²/d in place of Q².

## What is not covered

- **The constant 13** comes from the analytic large sieve and is not the best: 1 is known (not in the Lean).
- **Other intervals.** The sum over n starts at 0. For cₙ supported on M ≤ n < M + N, the theorem as stated gives only 13(M + N) in place of 13N.
- **Characters that are not primitive.**

## Where to find each step in Lean

| Step | Name | File in `Salt/LS/` |
|---|---|---|
| 1 | `farey_spacing_core`, `farey_spacing` | `Farey.lean` |
| 2, 3 | `sum_expSum_sq_le_of_spaced`, `arithmetic_LS` | `ArithmeticLS.lean` |
| 4 | `dirichlet_inversion` | `GaussSum.lean` |
| 5 | `gaussSum_normSq`, `isPrimitive_inv` | `GaussSum.lean` |
| 4 to 7 | `char_LS_perQ` | `CharLS.lean` |
| the theorem | `char_LS` | `CharLS.lean` |
| multiples of d | `char_LS_dvd` | `DvdLS.lean` |

## The Lean statement

```lean
theorem char_LS {N Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.range N, c n * χ (n : ZMod q)‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2
```

Part A is

```lean
theorem arithmetic_LS {N Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (Nat.Coprime q),
        ‖expSum N c ((a : ℝ) / q)‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 13 * N) * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2
```

with, from `Defs.lean`,

```lean
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

noncomputable def expSum (N : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * e (n * α)
```

`Finset.range N` is {0, …, N − 1}, `Finset.Icc 1 Q` is {1, …, Q}, `q.totient` is φ(q), and `IsPrimitive` (from mathlib) says that the conductor is q. The page and the Lean agree, for both statements.
