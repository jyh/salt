# A variance bound for primes in arithmetic progressions

**Theorem.** Let x and Q be whole numbers with 2 ≤ Q ≤ x. Then

  ∑_{q ≤ Q} ∑_a |ψ(x; q, a) − ψ(x, χ₀)/φ(q)|² ≤ 6000 (Qx + x²)(log x)²,

where a runs over the residues 0 ≤ a < q prime to q.

Here Λ is the von Mangoldt function (log p at the powers of a prime p, else 0), φ is Euler's function, and

- ψ(x; q, a) = ∑ Λ(n) over the n ≤ x with n ≡ a mod q;
- ψ(x, χ) = ∑_{n ≤ x} Λ(n)χ(n) for a Dirichlet character χ mod q;
- χ₀ is the principal character mod q, so ψ(x, χ₀) is the sum of Λ(n) over the n ≤ x prime to q.

The inner sum is φ(q) times the variance of ψ(x; q, a) over the reduced classes, because ψ(x, χ₀)/φ(q) is their mean.

**This is not the Barban–Davenport–Halberstam theorem.** That theorem has the same left side, up to the choice of mean, and a stronger right side: for each A > 0 and x/(log x)^A ≤ Q ≤ x the sum is O(Qx log x), with a constant that depends on A (not in the Lean). At Q = x/(log x)^A this is x²/(log x)^{A−1}, a saving of any power of log x over x². Here the term x² is always there. So the bound is never better than 6000 x²(log x)², and that order can be had without the large sieve, as shown below.

**Why this matters.** The proof shows how the large sieve reaches primes in progressions, with every constant written out and without the Siegel–Walfisz theorem. The interest is in the method, not in the size of the bound.

## The proof

**1. From classes to characters.** Fix q. We have ψ(x, χ) = ∑_a χ(a)ψ(x; q, a). By the orthogonality of the characters (mathlib) the inner sum equals

  (1/φ(q)) ∑_{χ ≠ χ₀} |ψ(x, χ)|².

In words: summed over *all* χ, |ψ(x, χ)|² gives φ(q) times the sum of the squares ψ(x; q, a)². The term of χ₀ belongs to the mean. To leave it out is to subtract the mean. *Example:* for q = 4 let u and v be the values of ψ(x; 4, a) at a = 1 and a = 3. There is one χ ≠ χ₀, and ψ(x, χ) = u − v. Both sides are (u − v)²/2.

**2. To primitive characters.** Each χ mod q comes from a primitive character χ* mod f, where f divides q; f is the conductor. The two differ only at n with a common factor with q. Such n count only if they are powers of a prime p | q. The powers of one p up to x weigh at most log x together, and there are at most log₂ q such p. So

  |ψ(x, χ) − ψ(x, χ*)| ≤ log₂ q · log x ≤ 2(log x)².

Now use |ψ(x, χ)|² ≤ 2|ψ(x, χ*)|² + 2|ψ(x, χ) − ψ(x, χ*)|².

**3. The error.** The second term is at most 8(log x)⁴ for each χ. There are at most φ(q) of them, with weight 1/φ(q). So the sum over q is at most 8Q(log x)⁴ ≤ 32Qx(log x)², since (log x)² ≤ 4x.

**4. Sort by conductor.** Let E(f) = ∑ |ψ(x, χ)|² over the primitive χ mod f. As χ ≠ χ₀, its conductor is at least 2. So the main term is at most

  ∑_{2 ≤ f ≤ Q} 2E(f) ∑_{q ≤ Q, f | q} 1/φ(q) ≤ 8(1 + log Q) ∑_{2 ≤ f ≤ Q} E(f)/φ(f).

The inner sum is at most 4(1 + log Q)/φ(f), because φ(fm) ≥ φ(f)φ(m) and ∑_{m ≤ Q} 1/φ(m) ≤ 4(1 + log Q).

**5. The large sieve.** The [large sieve for characters](23-character-sieve.md), with coefficients Λ(n), says for M ≥ 2

  ∑_{f ≤ M} (f/φ(f)) E(f) ≤ (M² + 13(x + 1)) S, S = ∑_{n ≤ x} Λ(n)².

Cut the range of f into blocks 2^j < f ≤ 2^{j+1}. In a block 1/φ(f) ≤ 2^{−j} · f/φ(f), so with M = 2^{j+1} the block gives at most (4 · 2^j + 13(x + 1)/2^j) S. These are geometric series. Their sum is at most (8Q + 39x) S.

**6. Put together.** Since Λ(n) ≤ log x, and ψ(x) = ∑_{n ≤ x} Λ(n) ≤ (log 4 + 4)x (Chebyshev's bound, from mathlib), S ≤ 6x log x. Also 1 + log Q ≤ 3 log x. So the main term is at most

  24 log x · (8Q + 39x) · 6x log x ≤ 5760(Qx + x²)(log x)².

With step 3 the total is at most 5792(Qx + x²)(log x)². ∎

*Where the x² comes from.* In step 5 the block at 2^j gives about 13x/2^j, so the x² is due to the small conductors. To save, one must treat these apart, by the Siegel–Walfisz theorem (not in this proof).

## The same order without the large sieve

(Not a Lean theorem; a remark at the end of the Lean file makes the same point.) For one q, the sum of squares about the mean is at most the sum of squares. So the inner sum is at most

  max_a ψ(x; q, a) · ∑_a ψ(x; q, a) ≤ (x/q + 1) log x · ψ(x) ≤ (2x/q) log x · 6x.

Sum over q ≤ Q, with ∑ 1/q ≤ 1 + log Q ≤ 3 log x: the total is at most 36x²(log x)², less than the theorem gives.

## What the hypotheses do

- **Q ≤ x** is used for log Q ≤ log x, in steps 2 and 6. The bound does not fail without it: for q ≥ x each class holds at most one n ≤ x, so the inner sum is at most S ≤ 6x log x.
- **Q ≥ 2** is used in step 5 and for 1 + log Q ≤ 3 log x. For Q = 1 the left side is 0: there is one class, and it equals its mean.
- **x ≥ 2** follows from the other two.

## What is not covered

- The saving of the Barban–Davenport–Halberstam theorem, for any Q.
- The mean x/φ(q) in place of ψ(x, χ₀)/φ(q).

## Where to find each step in Lean

`Salt/LS/BDH.lean`, theorem `bdh`. Step 1 is `variance_eq` (`BDHPrep.lean`); step 2 is `norm_psiChi_sub_primitiveCharacter_le_logb` (`Conductor.lean`); step 3 is `hErrNum` inside `bdh`; step 4 is `regroup` and `sum_inv_totient_dvd_le'` (`PhiSum.lean`); step 5 is `charLS_psi` and `dyadic`; the bound for S is `sum_vonMangoldt_sq_le` (`BDHPrep.lean`).

## The Lean statement

```lean
theorem bdh {x Q : ℕ} (hx : 2 ≤ x) (hQ : 2 ≤ Q) (hQx : Q ≤ x) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (Nat.Coprime q),
        ‖(psiAP x q a : ℂ) - psiChi x (1 : DirichletCharacter ℂ q) / (q.totient : ℂ)‖ ^ 2
      ≤ 6000 * ((Q : ℝ) * x + (x : ℝ) ^ 2) * (Real.log x) ^ 2
```

with

```lean
noncomputable def psiChi {q : ℕ} (x : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x, (vonMangoldt n : ℂ) * χ (n : ZMod q)

noncomputable def psiAP (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), vonMangoldt n
```

The page and the Lean agree. The page leaves out x ≥ 2, which follows from 2 ≤ Q ≤ x. The Lean writes the difference as a complex number; its value is real.
