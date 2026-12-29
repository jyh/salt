# The Pólya–Vinogradov inequality

**Theorem.** Let χ be a primitive Dirichlet character mod f, f ≥ 2. Then for every t

  |∑_{0 ≤ m < t} χ(m)| ≤ √f (1 + log f).

**Why this matters.** The trivial bound is t. Since χ sums to 0 over a full period, only t < f matters, and there the theorem says something new once t is larger than about √f log f: the values χ(m) cancel.

*Example.* Let f = 1009, which is a prime. For m not divisible by f let χ(m) be 1 if m is a square mod f, and −1 if not. The largest of these sums, over all t, is 18. The theorem allows 251.

## Notation

e(θ) = exp(2πiθ). ‖θ‖ is the distance from θ to the nearest integer. χ̄ is the inverse character (`χ⁻¹`). τ = ∑_a χ̄(a) e(a/f) is its Gauss sum, over the residues a mod f.

## What is taken from elsewhere

*Primitive* means that χ does not come from a character of a smaller modulus. For such χ (then χ̄ is primitive too):

- **Inversion:** χ(m) τ = ∑_a χ̄(a) e(ma/f), for *every* m.
- **Size:** |τ| = √f. In particular τ ≠ 0. (A proof is in step 5 of [the large sieve for characters](23-character-sieve.md).)

If m is prime to f, inversion is the substitution a → a/m and holds for any χ. If m is not prime to f, the left side is 0, and that the right side is 0 too is what "primitive" gives. For a character that is not primitive this can fail, and so can |τ| = √f.

## The proof

**1. From χ to exponentials.** Sum the inversion formula over m < t and exchange the sums:

  ∑_{m<t} χ(m) = τ⁻¹ ∑_a χ̄(a) ∑_{m<t} e(ma/f).  (1)

**2. The inner sum is geometric.** For a ≠ 0 let z = e(a/f) ≠ 1. Then

  |∑_{m<t} zᵐ| = |zᵗ − 1| / |z − 1| ≤ 2 / (4‖a/f‖) = 1 / (2‖a/f‖).

The numerator is at most 2 whatever t is: here t disappears. For the denominator, |e(θ) − 1| = 2|sin πθ| ≥ 4‖θ‖: we may move θ by an integer so that |θ| ≤ ½, and there |sin x| ≥ (2/π)|x| for x = πθ, as |x| ≤ π/2.

For a = 0 the inner sum is t, for which there is no bound. But this term has the factor χ̄(0) = 0. (For f = 1 it would not: then 0 is a unit, χ = 1, the sum is t, and the theorem is false.)

**3. The sum over a.** Estimate |χ̄(a)| by 1. For 0 < k < f, ‖k/f‖ is min(k, f − k)/f, and this is at least k(f − k)/f². We lose at most a factor 2, but gain partial fractions:

  1/(2‖k/f‖) ≤ f²/(2k(f − k)) = (f/2)(1/k + 1/(f − k)).

Summed over k, both parts give the same harmonic sum 1 + 1/2 + … + 1/(f − 1) ≤ 1 + log f. So the sum over a in (1) is at most f(1 + log f).

**4. Divide by |τ|.** f(1 + log f)/√f = √f(1 + log f). ∎

## Where the saving comes from

Not from any cancellation among the χ̄(a): they are estimated by 1. The cancellation is in the geometric sums. Of the character we use the inversion formula, |χ̄(a)| ≤ 1, χ̄(0) = 0, and the size √f of its Gauss sum. The log is the harmonic sum.

The inner sum over any interval M ≤ m < M + L is z^M times one that starts at 0, so the same proof gives the same bound for sums over any interval. (From the statement alone, as a difference of two sums, one gets twice the bound.) Lean states only the case M = 0.

## What the hypotheses do

- **χ primitive** gives both facts taken from elsewhere: inversion for every m, and |τ| = √f.
- **f ≥ 2** makes χ̄(0) = 0, which removes the term a = 0 in step 2.

## What is not covered

- Characters that are not primitive. (For those that are not principal, a bound of the same shape with a larger constant follows, but this theorem does not state it. For the principal character there is none: its sums grow like tφ(f)/f.)
- Better constants than 1 in front of √f log f.
- Any bound for short sums: for t below about √f log f the trivial bound t is as good.

## Where to find each step in Lean

`Salt/BV/PolyaVinogradov.lean`: step 1 is `charSum_eq`, from `dirichlet_inversion'`; step 2 is `chord` and `geom_e_bound`; step 3 is `dist_lb`, `term_le`, `sum_H_le`, and, with the character and the case a = 0, `residue_term_le` and `residue_sum_le`; step 4 is the theorem, `polya_vinogradov`, with |τ| = √f from `gaussSum_normSq`. ‖θ‖ is `dist₁ θ 0`. `polya_vinogradov_sup'` says the same for the maximum over all t ≤ T.

## The Lean statement

```lean
theorem polya_vinogradov {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f)
    (hχ : χ.IsPrimitive) (hf : 2 ≤ f) (t : ℕ) :
    ‖∑ m ∈ Finset.range t, χ (m : ZMod f)‖ ≤ Real.sqrt f * (1 + Real.log f)
```

`Finset.range t` is 0, 1, …, t − 1. The page's theorem and the Lean agree.
