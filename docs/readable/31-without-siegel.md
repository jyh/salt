# Siegel–Walfisz without Siegel's theorem, under a hypothesis on real zeros

**The hypothesis.** For a real number c, let S(c) be the statement:

> for every q > 1 and every real primitive Dirichlet character χ mod q, every real zero β < 1 of L(s, χ) satisfies β ≤ 1 − c/log q.

We call S(c) a *standoff*.

**Theorem.** Let c > 0, and suppose S(c) holds. Then for all A, C > 0 there is a K, depending on A, C and c, such that, for all integers x ≥ 2 and q ≥ 1 with q ≤ (log x)^C, and all a prime to q,

  |ψ(x; q, a) − x/φ(q)| ≤ K x/(log x)^A.

Here ψ(x; q, a) = ∑ Λ(n) over n ≤ x with n ≡ a mod q; Λ is the von Mangoldt function and φ is Euler's.

**S(c) is not proved here, for any c > 0.** The conclusion is the [Siegel–Walfisz theorem](16-siegel-walfisz.md), which salt also proves with no hypothesis. This proof does not use [Siegel's theorem](15-siegel.md).

**Why this matters.** Siegel's theorem comes with a constant that its proof gives no way to compute. Here a statement about real zeros takes its place, with one c for all A and C.

## The proof

Let L = log x. The constants c′, K′ > 0 do not depend on x, q or a. Up to step 6, x is large and q ≤ L^C. Take smoothed sums:

- ψ₁(x; q, a) = ∑ Λ(n)(x − n) over n ≤ x, n ≡ a mod q;
- ψ₁(x, χ) = ∑_{n ≤ x} Λ(n)χ(n)(x − n).

**1. Split into characters.** For a prime to q, φ(q)ψ₁(x; q, a) is the sum of χ̄(a)ψ₁(x, χ) over all characters χ mod q. (How characters pick out a class, with an example mod 4, is in step 1 of [Siegel–Walfisz](16-siegel-walfisz.md).)

**2. The principal character** gives the main term: x²/2, with an error of at most K′x²e^{−c′√L}. This rests on the [zero-free region for ζ](10-zeta-zero-free.md).

**3. The other primitive characters.** Write ψ₁(x, χ) as an integral, cut it at height e^{√L}, and move the line to the left of 1, by a distance of order 1/√L. The [zero-free region for L(s, χ)](14-l-zero-free.md) excludes every zero there, except a real zero of a real character. By a theorem of Landau, proved in salt, each χ has at most one of these so near to 1. So either

- |ψ₁(x, χ)| ≤ K′x²e^{−c′√L}, or
- χ is real, L(s, χ) has a real zero β with 9/10 ≤ β < 1, and this bound holds for ψ₁(x, χ) + x^{β+1}/(β(β+1)).

**4. The one place where the hypothesis is used.** Since β ≥ 9/10, β(β+1) > 1, so the extra term is at most x^{β+1} = x²e^{−(1−β)L}. The modulus q of χ is at most L^C, so S(c) gives

  (1 − β)L ≥ cL/log q ≥ cL/(C log L).

For large x this is at least c′√L. So the extra term is at most x²e^{−c′√L}.

*In the usual proof* Siegel's theorem stands here: 1 − β ≥ C_ε/q^ε for every ε > 0. Salt uses it with ε = 1/(4C), so that q^ε ≤ L^{1/4}. The other steps are the same.

**5. Imprimitive characters.** If χ mod q comes from a primitive character of smaller modulus, the two values of ψ₁ differ by at most qLx. Steps 3 and 4 apply to the primitive one.

**6. Add up.** There are at most q ≤ L^C characters. So

  |φ(q)ψ₁(x; q, a) − x²/2| ≤ (2K′ + 1)L^C x²e^{−c′√L} + L^{2C+1}x,

and for large x this is at most x²/L^A.

**7. Remove the smoothing.** Let h = x/L^{A+2}. As Λ ≥ 0, h·ψ(x; q, a) lies between ψ₁(x) − ψ₁(x−h) and ψ₁(x+h) − ψ₁(x), all for the same q and a. Use step 6 with 2A + 4 in place of A, and C + 1 in place of C, at x − h, x and x + h. This proves the theorem for large x. For smaller x use ψ(x; q, a) ≤ xL, and enlarge K. ∎

## What follows from it in salt

From S(c), for one c > 0, salt proves each of these without Siegel's theorem. The page named has the theorem without the hypothesis.

| Conclusion | Name | Page |
|---|---|---|
| Large odd numbers are sums of three primes | `three_primes_of_standoff` | [30](30-three-primes.md) |
| The Bombieri–Vinogradov theorem | `psi_BV_choice_of_standoff`, `pi_BV_choice_of_standoff`, `hasLevel_half_of_standoff` | [25](25-bombieri-vinogradov.md) |
| Infinitely many bounded gaps between primes; at most 600; at most 270 | `bounded_gaps_of_standoff`, `gaps_le_600_of_standoff`, `gaps_le_270_of_standoff` | [26](26-bounded-gaps.md), [27](27-gaps-600.md), [28](28-gaps-270.md) |
| Infinitely many primes p with p + 2 prime or a product of two primes | `chen_headline_of_standoff` | [06](06-chen.md) |
| Large even numbers are p + m, with p prime and m prime or a product of two primes | `chen_goldbach_of_standoff` | [07](07-chen-goldbach.md) |

**A stronger hypothesis.** Suppose no Dirichlet L-function has a zero with real part above 7/8. Then S(c) holds with c = (log 2)/8, because 7/8 ≤ 1 − c/log q for q ≥ 2. OpenAI's preprints of 2026 claim this 7/8 statement, with a Lean proof. The README of salt records a kernel check of that proof, and its limits. But salt does not import it, and whether all definitions underneath agree with salt's has not been checked. So here the 7/8 statement is a hypothesis too.

## What the hypotheses do

- **c > 0.** For c ≤ 0, S(c) is empty, since β < 1 already. Step 4 needs c > 0.
- **One c for all q** is the content. If c could depend on q, it would be trivial: there are finitely many χ mod q, and L(1, χ) ≠ 0 (not in the Lean).
- **c ≤ log 5.** For larger c, S(c) is false: for the real character mod 5, L(0, χ) = 0.
- **S(c) is stronger than what Siegel's theorem gives**, since log q ≤ q^ε/ε (not in the Lean).

## What is gained

A proof without Siegel's theorem. The statement does not show this. A check in `StandoffCert.lean` follows everything the proof uses, directly or not, and fails if it meets Siegel's theorem or either of two related bounds for L(1, χ).

## What is not covered

- **The hypothesis itself.** For 0 < c ≤ log 5, salt neither proves nor refutes S(c).
- **Computed constants.** K is only shown to exist, and no value of c is given for which S(c) is known.

## Where to find each step in Lean

In `Salt/SW/`: step 1 `psi1_fold`; step 2 `psi1_trivchar_bound`; step 3 `psi1_char_bound`, `landau_one_exceptional_at`; step 5 `psi1_transfer`; steps 4 and 6 `psi1AP_main_bound_of_standoff`; step 7 `siegelWalfisz_of_standoff`. The bound c ≤ log 5 is `not_noSiegelZerosAt_of_log_five_lt`. In `Salt/TwinBar/`: the 7/8 statement `DirichletSevenEighths`, and `noSiegelZerosAt_of_sevenEighths`.

## The Lean statement

```lean
def NoSiegelZerosAt (c : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    1 < q → χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
    ∀ β : ℝ, LFunction χ β = 0 → β < 1 →
      β ≤ 1 - c / Real.log q

noncomputable def psiAP (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q), vonMangoldt n

def SiegelWalfisz : Prop :=
  ∀ A C : ℝ, 0 < A → 0 < C → ∃ K : ℝ, 0 ≤ K ∧ ∀ x q a : ℕ, 2 ≤ x →
    0 < q → ((q : ℝ) ≤ (Real.log x) ^ C) → Nat.Coprime a q →
    |psiAP x q a - (x : ℝ) / q.totient| ≤ K * x / (Real.log x) ^ A

theorem siegelWalfisz_of_standoff {c : ℝ} (hc : 0 < c) (hS : NoSiegelZerosAt c) :
    Salt.BV.SiegelWalfisz
```

The page and the Lean agree. "Real character" is χ² = 1. The condition χ ≠ 1 is left out above, because a primitive character mod q > 1 is never the principal one. That the proof avoids Siegel's theorem is not in the statement, but in the check named above.
