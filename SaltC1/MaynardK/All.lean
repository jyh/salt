/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import SaltC1.MaynardK.Bridge54
import SaltC1.MaynardK.Frontier54
import SaltC1.MaynardK.SlackRho54
import SaltC1.MaynardK.WinCore54
import SaltC1.MaynardK.QFloor54
import SaltC1.MaynardK.Slack54
import SaltC1.MaynardK.Capstone54

/-!
# C1 · the k = 54 layer (`SaltC1`)

The k = 105 chain of `Salt/MaynardK/` re-mirrored at k = 54 (h_max ≤ 270, cutoff 271), closed as
`gaps_le_270` in `Gaps270` — Polymath 8b (arXiv:1407.4897v4) Thm 3.9(vii) (source M₅₄ > 4.00238,
p. 14; kernel-certified M₅₄ > 4.0015 via `ratio_cert_54`), Bombieri–Vinogradov (p. 14), and
H(54) = 270 (Figure 3, p. 75). Nothing here bears on twin primes.
-/
