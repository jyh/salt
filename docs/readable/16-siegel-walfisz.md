# The Siegel–Walfisz theorem

**Theorem.** For all real A > 0 and C > 0 there is a K ≥ 0 such that, for all whole numbers x ≥ 2 and q ≥ 1 with q ≤ (log x)^C, and every a prime to q,

  |ψ(x; q, a) − x/φ(q)| ≤ K · x/(log x)^A.

Here ψ(x; q, a) = ∑ Λ(n) over the n ≤ x with n ≡ a mod q; Λ is the von Mangoldt function (log p at the powers of a prime p, else 0) and φ is Euler's function. K depends on A and C only, and the proof gives no value for it.

**Why this matters.** The primes are spread evenly over the φ(q) classes prime to q, with one error bound for all q up to a fixed power of log x. The theorem is used in the [three-primes theorem](30-three-primes.md) and in the [Bombieri–Vinogradov theorem](25-bombieri-vinogradov.md).

**The case q = 1.** For x ≥ 3 we have log x ≥ 1, so q = 1 is allowed, and the statement reads |ψ(x) − x| ≤ Kx/(log x)^A, where ψ(x) = ∑_{n≤x} Λ(n): the prime number theorem for ψ, with an error term. In Lean this step is `siegelWalfisz_psiTot` in `Salt/BV/Defs.lean`, which takes the theorem as a hypothesis. It does not pass to the number of primes up to x.

## Notation

χ is a Dirichlet character mod q, χ₀ the principal one. The smoothed sums are

- ψ₁(x; q, a) = ∑ Λ(n)(x − n) over the n ≤ x with n ≡ a mod q,
- ψ₁(x, χ) = ∑_{n≤x} Λ(n)χ(n)(x − n).

The positive constants c and c′ do not depend on x, q or χ.

## The proof

**1. Split into characters.** The characters can pick out one class. For a prime to q, the mean of χ̄(a)χ(n) over all φ(q) characters χ mod q is 1 if n ≡ a mod q, and 0 if not. (*Example:* mod 4 there is one character besides χ₀, with χ(1) = 1 and χ(3) = −1. So (χ₀(n) + χ(n))/2 is 1 for n ≡ 1, and 0 for all other n.) Multiply by Λ(n)(x − n) and sum over n:

  φ(q) ψ₁(x; q, a) = ∑_χ χ̄(a) ψ₁(x, χ).

**2. Primitive characters are enough.** A character mod q may come from a character of a smaller modulus f that divides q. The two are equal at every n prime to q; at the other n the one mod q is 0. For the smallest such f the character is called primitive. Replace χ by this one. This changes only the terms at powers of primes dividing q, and ψ₁(x, χ) by at most q·x·log x.

**3. Move the line of integration.** For b > 1,

  ψ₁(x, χ) = (1/2πi) ∫_{Re s = b} x^{s+1}/(s(s + 1)) · (−L′/L)(s, χ) ds.

The smoothing makes this converge absolutely. The line may be moved as long as it does not cross a pole. The poles of L′/L are the zeros of L and, for χ₀, the point 1. Start at b = 1 + 1/log x and move the part with |Im s| ≤ T = exp(√log x) to the left, to about 1 − c/√log x. As q ≤ (log x)^C, for large x the zero-free regions for [ζ](10-zeta-zero-free.md) and [L(s, χ)](14-l-zero-free.md) are wide enough for this. They leave one possible obstacle: a real zero of a real character. By Landau's theorem, proved elsewhere in salt, each L(s, χ) has at most one so near to 1, and it is simple. The results:

- for χ₀, the pole at 1 gives the main term: |ψ₁(x, χ₀) − x²/2| is at most a constant times x² exp(−c√log x);
- for primitive χ ≠ χ₀, |ψ₁(x, χ)| has the same bound, **or** χ is real, L(s, χ) has a real zero β₁ with 9/10 ≤ β₁ < 1, and the bound holds for

  ψ₁(x, χ) + x^{β₁+1}/(β₁(β₁ + 1)).

**4. Siegel's theorem removes the extra term.** Apply [Siegel's theorem](15-siegel.md) with ε = 1/(4C), and call its constant S. The modulus f of χ is at most (log x)^C, so f^ε ≤ (log x)^{1/4} and

  1 − β₁ ≥ S/(log x)^{1/4}.

Hence x^{β₁+1} = x² exp(−(1 − β₁) log x) ≤ x² exp(−S(log x)^{3/4}), at most x² exp(−S√log x).

**5. Add up.** There are φ(q) ≤ (log x)^C characters, so φ(q)ψ₁(x; q, a) differs from x²/2 by at most a constant times

  (log x)^C x² exp(−c′√log x) + (log x)^{2C+1} x.

The exponential beats every power of log x. So for any A′ and C the difference is at most x²/(log x)^{A′} once x ≥ x₀(A′, C).

**6. Remove the smoothing.** ψ(x; q, a) grows with x, so for 0 < h ≤ x

  (ψ₁(x) − ψ₁(x − h))/h ≤ ψ(x; q, a) ≤ (ψ₁(x + h) − ψ₁(x))/h,

where ψ₁(x) is short for ψ₁(x; q, a). Take h = x/(log x)^{A+2}, and use step 5 with A′ = 2A + 4. (And C + 1 in place of C, since log(x − h) is a little smaller than log x.) The main terms give x/φ(q) up to h/2. The errors of step 5, divided by h, are at most a constant times x²/((log x)^{2A+4} h) = h. And h ≤ x/(log x)^A.

**7. Small x.** Below the point where step 6 begins, use 0 ≤ ψ(x; q, a) ≤ x log x and take K large enough. ∎

## Why there is no value for K

Siegel's constant S enters in step 4 only. It decides how large x₀ must be in step 5, and x₀ goes into K in step 7. As S is only known to exist, so is K.

[Another page](31-without-siegel.md) replaces Siegel's theorem by the hypothesis that real zeros satisfy β ≤ 1 − c/log q for a fixed c > 0.

## What the hypotheses do

- **a prime to q.** Otherwise it fails. For q = 2 and a = 0, ψ(x; 2, 0) counts only powers of 2, so it is at most log x, while x/φ(2) = x.
- **q ≤ (log x)^C** is used in steps 3, 4 and 5: for the zero-free regions, for Siegel's bound and for the number of characters.
- **x ≥ 2** makes log x positive. (At x = 2 no q is allowed, since log 2 < 1.)
- **A, C > 0** lose nothing: larger values give stronger statements.

## What is not covered

- A value for K.
- Moduli beyond a fixed power of log x.
- An error term like x exp(−c√log x). Step 3 has such bounds, but the theorem states only powers of log x.
- The same statement for the number of primes, π(x; q, a).

## Where to find each step in Lean

In `Salt/SW/`:

| Step | Name | File |
|---|---|---|
| 1 | `psi1_fold` | Defs.lean |
| 2 | `psi1_transfer` | Psi1Transfer.lean |
| 3 | `psi1_char_bound`, `psi1_trivchar_bound` | CharDispatch.lean |
| 3, Landau's theorem | `landau_one_exceptional_at` | LandauPage.lean |
| 4 and 5 | `psi1AP_main_bound` | Fold.lean |
| 6 | `psi1AP_sandwich`, `gate_arith` | Defs.lean, Gate.lean |
| 7 and the end | `siegelWalfisz_holds` | Gate.lean |

## The Lean statement

```lean
theorem siegelWalfisz_holds : Salt.BV.SiegelWalfisz

def SiegelWalfisz : Prop :=
  ∀ A C : ℝ, 0 < A → 0 < C → ∃ K : ℝ, 0 ≤ K ∧ ∀ x q a : ℕ, 2 ≤ x →
    0 < q → ((q : ℝ) ≤ (Real.log x) ^ C) → Nat.Coprime a q →
    |psiAP x q a - (x : ℝ) / q.totient| ≤ K * x / (Real.log x) ^ A

noncomputable def psiAP (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), vonMangoldt n
```

`n % q` is the remainder of n on division by q, and `q.totient` is φ(q). The theorem at the top and the Lean statement agree. In both, a need not be below q.
