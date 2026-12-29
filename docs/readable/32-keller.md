# A counterexample to the Jacobian conjecture

**Theorem.** Let F = (P, Q, R) be the polynomial map in three variables

- P = (1 + xy)³ z + y² (1 + xy)(4 + 3xy)
- Q = y + 3x(1 + xy)² z + 3xy² (4 + 3xy)
- R = 2x − 3x²y − x³z

Its Jacobian determinant is the constant polynomial −2, and F: ℚ³ → ℚ³ is not injective.

**Why this matters.** The Jacobian conjecture says that, in characteristic zero, a polynomial map with a nonzero constant Jacobian determinant has a polynomial inverse. A map with an inverse is injective. So F refutes the conjecture. (The Lean theorem is the displayed statement; this last inference is made here in words.)

## The proof

**First half: the determinant.** Differentiate P, Q and R formally, nine derivatives in all, multiply out the 3 × 3 determinant, and collect terms. Everything cancels except −2. Lean does exactly this. It is an identity between polynomials, not a check at some points, so it holds over every field of characteristic zero.

*A check by hand of the constant.* At the origin only three entries of the Jacobian matrix are not zero: ∂P/∂z = 1, ∂Q/∂y = 1, ∂R/∂x = 2. They lie on the antidiagonal, so the determinant there is −2. If the determinant is constant at all, it must be −2. That it is constant is the computation.

**Second half: the collision.** Two points have the same image:

- F(0, 0, −1/4) = (−1/4, 0, 0), since F(0, 0, z) = (z, 0, 0).
- F(1, −3/2, 13/2) = (−1/4, 0, 0). Here xy = −3/2, so 1 + xy = −1/2 and 4 + 3xy = −1/2. Then
  - P = (−1/8)(13/2) + (9/4)(−1/2)(−1/2) = −13/16 + 9/16 = −1/4,
  - Q = −3/2 + 3 · (1/4)(13/2) + 3 · (9/4)(−1/2) = −3/2 + 39/8 − 27/8 = 0,
  - R = 2 + 9/2 − 13/2 = 0.

The points differ, since their first coordinates are 0 and 1. So F is not injective. ∎

## Where such points come from (not needed for the proof)

Changing (x, y, z) to (−x, −y, z) keeps P and changes the signs of Q and R. So any point with Q = R = 0 and x ≠ 0 has the same image as its mirror point. Write t = xy. For x ≠ 0, R = 0 says x²z = 2 − 3t. Put this into xQ, and it becomes 6 + 4t, because the higher powers of t cancel. So t = −3/2, and x = 1 gives the point above. Its mirror point (−1, 3/2, 13/2) is a third point with the same image. The file checks it too, but the theorem does not use it.

## What the hypotheses do

- **Characteristic zero.** In characteristic 2 the determinant −2 is 0, so F is no longer a map of the kind the conjecture speaks of; and the points have denominators 2 and 4.
- **Over ℂ** the file proves in Lean that the map is not injective. That the determinant is −2 there too follows from the identity over ℚ, but it is not a separate Lean theorem.

## What is not covered

The file covers Theorem 3.1 of Alpöge's preprint, in dimension 3. It does not cover the preprint's geometry (Propositions 4.x, the incidence variety), the behaviour at infinity (Theorem 2.2, Corollary 2.3), or dimensions above 3.

## Where to find each step in Lean

`Salt/Keller/Counterexample.lean`: the determinant is `jacobian_det`; the two evaluations are `eval_point0` and `eval_point1`; the collision is `keller_not_injective`; the theorem is `jacobian_conjecture_counterexample`.

## The Lean statement

```lean
theorem jacobian_conjecture_counterexample :
    J.det = C (-2) ∧ ¬ Function.Injective Fmap
```

`J` is the 3 × 3 matrix of the formal partial derivatives of P, Q, R over ℚ, `C (-2)` is the constant polynomial −2, and `Fmap` is the map ℚ³ → ℚ³ that evaluates P, Q, R at a point. The page's theorem and the Lean agree. That this refutes the conjecture is said on the page in words, not in the Lean.
