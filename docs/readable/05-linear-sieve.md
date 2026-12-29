# The linear sieve in chain form, upper and lower

**The two theorems here are weaker than the textbook linear sieve.** The comparison of the main terms, the analytic half of that sieve, is a hypothesis here.

**Setting.** A is a finite set of natural numbers with weights a(n) ≥ 0. P is squarefree; we sift by its primes. X is real, and g is multiplicative with 0 < g(p) < 1 for the primes p | P. Define

- r(d) = ∑_{n ∈ A, d | n} a(n) − g(d)X, the error at d;
- S = ∑ a(n) over the n ∈ A prime to P;
- V = ∏_{p | P} (1 − g(p)).

*Example.* Let A be the numbers from 1 to 100, each with weight 1. Let P = 30, X = 100 and g(d) = 1/d. Then S is the number of n ≤ 100 not divisible by 2, 3 or 5, which is 26. And XV = 100 · 1/2 · 2/3 · 4/5 is about 26.67. As 33 of the n are divisible by 3, r(3) = 33 − 100/3 = −1/3.

**Admissible numbers.** Fix ν = 1 (upper) or ν = 2 (lower), and call some natural numbers admissible, by any property with three rules:

1. 1 is admissible.
2. Divisors of an admissible d ≠ 0 are admissible.
3. If t ≠ 0 is admissible, the number of primes dividing t has the parity of ν, and p is a prime below all of them, then pt is admissible.

Put λ(d) = μ(d) if d is admissible and 0 if not, and M = ∑_{d | P} λ(d)g(d).

**The functions.** Let f₁(s) = (3 − s)/s on [1, 3] and 0 elsewhere. For n ≥ 2 let s·fₙ(s) be the integral of f_{n−1}(t − 1) over t ≥ s, for even n and s ≥ 2; for odd n and s ≥ 1 the integral starts at max(s, 3). Below these ranges fₙ = 0. Put

  F_N = 1 + ∑ fₙ over odd n ≤ N, f_N = 1 − ∑ fₙ over even n with 2 ≤ n ≤ N.

Let h(s) be e^{−2} for s ≤ 2, e^{−s} for 2 < s ≤ 3, and 3e^{−s}/s for s > 3.

**Theorem.** Let X ≥ 0. Let N be a natural number, and B, s, ε, C any real numbers.

- **Upper (ν = 1).** Suppose every admissible d is less than B, and M ≤ V(F_N(s) + εCe²h(s)). Then

  S ≤ XV(F_N(s) + εCe²h(s)) + ∑_{d | P, d < B} |r(d)|.

- **Lower (ν = 2).** Suppose every admissible d | P is less than B, and M ≥ V(f_N(s) − εCe²h(s)). Then

  S ≥ XV(f_N(s) − εCe²h(s)) − ∑_{d | P, d < B} |r(d)|.

**Why this matters.** Exact inclusion and exclusion uses all divisors of P, and the errors r(d) can add up to too much. The theorem uses only those below B.

## The proof

**1. The sign.** Write [ … ] for 1 if the statement inside is true, and for 0 if not. For m ≥ 1, the sum of λ(d) over d | m is at least [m = 1] if ν = 1, and at most [m = 1] if ν = 2. For m = 1 it is λ(1) = 1. For m > 1 we may take m squarefree, since only squarefree d count. Let p be its smallest prime and m = pk. Pair t with pt, for t | k; as μ(pt) = −μ(t), the sum is

  ∑_{t | k} μ(t)([t admissible] − [pt admissible]).

By rule 2 no bracket is negative. If a bracket is 1, then t is admissible and pt is not, so by rule 3 the number of primes of t does not have the parity of ν. So μ(t) = 1 if ν = 1, and μ(t) = −1 if ν = 2. So every pair that counts has the sign we want.

*Example for ν = 2.* Call 1 and all primes admissible, and nothing else. The three rules hold. The sum of λ(d) over d | m is then 1 minus the number of primes dividing m. For m = 1 it is 1, and for every m > 1 it is at most 0.

**2. Sum over A.** Use step 1 with m = gcd(n, P), multiply by a(n), and add. For ν = 1 this gives

  S ≤ ∑_{d | P} λ(d)(g(d)X + r(d)) = XM + ∑_{d | P} λ(d)r(d).

For ν = 2 the inequality is reversed. The upper case is in mathlib, the lower one in salt.

**3. The errors.** |λ(d)| ≤ 1, and λ(d) = 0 unless d is admissible, hence below B. So the last sum is at most ∑_{d | P, d < B} |r(d)| in size.

**4. The main term.** As X ≥ 0, multiply the hypothesis on M by X and put it in. ∎

The proof uses nothing about F_N, f_N or h.

## What "chain form" leaves to the user

The textbook theorem (not in the Lean) takes primes below z and a level D, puts s = log D/log z, assumes that g(p) is about 1/p on average, and concludes, with R = ∑_{d | P, d < D} |r(d)|,

  XV(f(s) − small) − R ≤ S ≤ XV(F(s) + small) + R,

where F and f are the limits of F_N and f_N. The user of the chain form must still supply:

- **The weights:** a property with the three rules, and the bound B. Rosser's choice is squarefree d = p₁p₂⋯ with p₁ > p₂ > ⋯ and p₁⋯p_m · p_m² < D for all m of the parity of ν.
- **The comparison of M with V.** This is the main work. In the theorem N, s, ε and C are free, tied neither to B nor to P. As V and h(s) are positive, a suitable εC makes the bound for M any number at all, so its shape alone says nothing.
- **The link s = log D/log z,** the assumption on g, and the step from F_N, f_N to F, f or to numbers.
- **A bound for the errors r(d).** The textbook leaves this to the user too.

**What salt proves of this.** For Rosser's weights and large primes the comparison is proved too, and the result is `cert_linear_sieve_functions`. Let z and D be natural numbers, let 0 < ε ≤ 1/1000, and for each p | P let e^{40/log(1 + ε)} ≤ p < z and g(p) ≤ 1/(p − 1). Then with s = log D/log z, B = D and N the number of primes of P, the upper bound holds for s ≥ 1 and the lower one for s ≥ 2, with 140000ε in place of εCe²h(s) and no comparison assumed.

## What the hypotheses do

- **The three rules** are used in step 1.
- **Admissible d are below B:** used in step 3. The upper theorem asks it for all d, the lower only for d | P. For ν = 2 it can not hold for all d: rules 1 and 3 make every prime admissible.
- **a(n) ≥ 0** is used in step 2, and **X ≥ 0** in step 4.

## What is not covered

- The points in the list above.
- For s < 2 all even fₙ are 0 here, so f_N(s) = 1, while the textbook f(s) is 0 (not in the Lean). The lower theorem is meant for s ≥ 2.

## Where to find each step in Lean

- `Salt/Chen/LinearSieve.lean`: `TruncSieve.sum_nonneg` (step 1), `errSum_lam_le` (3), `linear_sieve_upper` and `linear_sieve_lower` (4).
- `Salt/BrunLower/LowerMoebius.lean`: step 2 for ν = 2.
- `Salt/Chen/RosserChain.lean`: the functions.
- `Salt/Chen/Buchstab.lean`: Rosser's weights.
- `Salt/Chen/SharpClose.lean`: the comparison (`bjs_theorem6_sharpB_final_upper`, `_lower`).
- `Salt/Certs/LinearSieve.lean`: the result without it as a hypothesis.

## The Lean statement

The comments are left out.

```lean
structure TruncSieve where
  P : ℕ → Prop
  decP : DecidablePred P
  side : ℕ
  hside : side = 1 ∨ side = 2
  one_mem : P 1
  dvd_closed : ∀ ⦃d t : ℕ⦄, d ≠ 0 → t ∣ d → P d → P t
  add_prime : ∀ ⦃p t : ℕ⦄, p.Prime → t ≠ 0 → (∀ q ∈ t.primeFactors, p < q) →
      t.primeFactors.card % 2 = side % 2 → P t → P (p * t)

attribute [instance] TruncSieve.decP

noncomputable def TruncSieve.lam (S : TruncSieve) (d : ℕ) : ℝ :=
  (μ d : ℝ) * (if S.P d then 1 else 0)

noncomputable def W (s : BoundingSieve) : ℝ :=
  ∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)

noncomputable def rosserRemainder (s : BoundingSieve) (bound : ℝ) : ℝ :=
  ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) < bound then |s.rem d| else 0

noncomputable def fseq : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | (n + 1) => fun s =>
      if n = 0 then
        if 1 ≤ s ∧ s ≤ 3 then (3 - s) / s else 0
      else if Even (n + 1) then
        if 2 ≤ s then (1 / s) * ∫ t in s..((n : ℝ) + 3), fseq n (t - 1) else 0
      else
        if 3 ≤ s then (1 / s) * ∫ t in s..((n : ℝ) + 3), fseq n (t - 1)
        else if 1 ≤ s then (1 / s) * ∫ t in (3 : ℝ)..((n : ℝ) + 3), fseq n (t - 1)
        else 0

noncomputable def Fchain (N : ℕ) (s : ℝ) : ℝ :=
  1 + ∑ n ∈ (Finset.range (N + 1)).filter (fun n => Odd n), fseq n s

noncomputable def fchain (N : ℕ) (s : ℝ) : ℝ :=
  1 - ∑ n ∈ (Finset.range (N + 1)).filter (fun n => Even n), fseq n s

noncomputable def hBJS (s : ℝ) : ℝ :=
  if s ≤ 2 then Real.exp (-2)
  else if s ≤ 3 then Real.exp (-s)
  else 3 * s⁻¹ * Real.exp (-s)

theorem linear_sieve_upper_chain (s : BoundingSieve) (S : TruncSieve) (hside : S.side = 1)
    {bound : ℝ} (hsupp : ∀ d, S.P d → (d : ℝ) < bound) (htm : 0 ≤ s.totalMass)
    (N : ℕ) (sparam ε C₁ : ℝ)
    (hmain : s.mainSum S.lam
      ≤ Salt.BrunLower.W s * (Fchain N sparam + ε * C₁ * Real.exp 2 * hBJS sparam)) :
    s.siftedSum
      ≤ s.totalMass * (Salt.BrunLower.W s * (Fchain N sparam + ε * C₁ * Real.exp 2 * hBJS sparam))
        + rosserRemainder s bound

theorem linear_sieve_lower_chain (s : BoundingSieve) (S : TruncSieve) (hside : S.side = 2)
    {bound : ℝ} (hsupp : ∀ d, d ∣ s.prodPrimes → S.P d → (d : ℝ) < bound)
    (htm : 0 ≤ s.totalMass)
    (N : ℕ) (sparam ε C₂ : ℝ)
    (hmain : Salt.BrunLower.W s * (fchain N sparam - ε * C₂ * Real.exp 2 * hBJS sparam)
      ≤ s.mainSum S.lam) :
    s.totalMass * (Salt.BrunLower.W s * (fchain N sparam - ε * C₂ * Real.exp 2 * hBJS sparam))
        - rosserRemainder s bound ≤ s.siftedSum
```

`BoundingSieve` is mathlib's structure for the setting: `support` is A, `prodPrimes` is P, `totalMass` is X, `nu` is g, `rem` is r, `siftedSum` is S and `mainSum S.lam` is M. The Lean's `S` is the property "admissible" with its rules and ν, `sparam` is s, and `bound` is B. `fseq n` is fₙ; its integral stops at n + 2, past which the integrand is 0. The page's claim and the Lean agree.
