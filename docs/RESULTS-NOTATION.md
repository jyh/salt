# The letters of the results page

[RESULTS.md](RESULTS.md) says each result in one line, and many of those lines use a letter or a
name of this library without saying what it is. This page says it, section by section. Four letters
change their meaning from row to row; they stand on the results page itself, under "Letters that
change meaning".

- Every entry ends with the Lean name of the definition and its file. The definition is the
  authority; the words here are a paraphrase.
- A row of the results page is named by the last part of its Lean name.
- Not listed: a letter that its own row explains, and the usual letters of the subject (`ζ`,
  `L(s, χ)`, `μ`, `ψ(x; q, a)`, `π(x)`, `Ω(n)`, `Re`, `Im`, `e(x) = e^{2πix}`,
  Euler's constant `γ`).

## 1. Sieve / Brun

- **`twinPrimeCounting N`**, also **`π₂(N)`**: the number of primes `p ≤ N` with `p + 2` prime.
  `twinPrimeCounting`, Salt/Brun.lean.

## 2. Chen / Goldbach

- **`P₂`**: a prime, or a product of two primes.
- **`(a₁, a₂, a₃, s)`** (`no_readable_certificate`): the values of the four carrier rows of Chen's
  weight, each within a fixed range. They leave open every twin mass `p₁ ≥ 0` for which some `e₂ ≥ 0`
  has `a₁ − a₂/2 − a₃/2 − s/2 ≤ p₁ + e₂ ≤ a₁`. `Feasible`, Salt/Chen/WeightNoGo.lean.

## 3. SW / BV / bounded gaps

- **`EH θ`**: for every `A > 0` there is a `C` such that, at every `x ≥ 2`, the largest error of
  `π(x; q, a)` against `π(x)/φ(q)` over reduced `a`, summed over `q ≤ x^θ`, is at most `C·x/(log x)^A`.
  `EH`, Salt/Maynard.lean. **`EHall`**: this at every `θ` in `(0, 1)`. `EHall`,
  Salt/Twelve/Params.lean.
- **`CompatFrontier`**: for a tuple of width `k₀`, a lower bound for the part of the prime sum of
  Maynard's sieve in which no two places collide, at each of the `k₀` places and all large `N`.
  `CompatFrontier`, Salt/Maynard/FrontierFinal.lean.
- **`DHL[54, 2]`** (`gaps_le_270`): for every admissible set of 54 integers, infinitely many translates
  of it hold at least two primes.
- **`WindowPNT`**: for every `ε > 0`, at least `(63 − ε)·N/log N` primes lie in `(N, 64N]` for all large
  `N`. `WindowPNT`, Salt/Twelve/Params.lean.
- **`M₁₀₅`, `M₅₄`**: Maynard's ratio `M_k`, the supremum of `(J₁F + … + J_kF)/I_kF` over weights `F` on
  the simplex in `k` variables; for a symmetric `F` the sum is `k·J₁F`. The certificate bounds it
  from below by one polynomial. `ratio_cert_105`, Salt/MaynardK/Ratio.lean.

## 5. VMVT / VK

- **`J_k(x, kr)`**: the number of pairs of `kr`-tuples of integers from `1` to `x` whose power sums
  agree in every degree from `1` to `k`. `JkI`, Salt/Vmvt/Defs.lean.
- **`E(k, r)`** `= 2rk − k(k+1)/2 + (k²/2)·(1 − 1/k)^r`. `vmvtExp`, Salt/Vmvt/MeanValue.lean.
- **`D(k, r)`** `= (k^{24k²})^r`. `vmvtConst`, Salt/Vmvt/MeanValue.lean.

## 6. Heath-Brown / Fulcrum / T-BAL

- **`FulcrumQualityMin C`**: beyond every bound there is a modulus `q` with a primitive real
  character `χ ≠ 1` and a zero `ρ` of `L(·, χ)`, real or complex, with `|1 − ρ|·C·log q ≤ 1`.
  `FulcrumQualityMin`, Salt/Fulcrum/Basic.lean.
- **`NoSiegelZeros`**: one `c > 0` with `β ≤ 1 − c/log q` for every real zero `β < 1` of every primitive
  real character `χ ≠ 1` mod `q`. `NoSiegelZeros`, Salt/TwinBar/SiegelTwin.lean.
- **`S⁽¹⁾`**: `Σ Λ(n)Λ(n+2)` over a finite set of `n`. `S1`, Salt/HB/Transfer.lean.
- **`S⁽²⁾_f`**: the same sum with `Λ` replaced by `Λ̃_f(n) = Σ_{d∣n} μ²(d)·f(d)·log(n/d)`. `S2Gen`,
  Salt/HB/SignChain.lean.
- **`EngineBound`**: an explicit bound with three terms, in `x`, `z`, one constant and one number
  `P`. `EngineBound`, Salt/HB/SignRate.lean.
- **`P`**, the pretense sum: `Σ (log p)/p` over the primes `p ≤ 2x + 2` with `f(p) = 1`.
  `PretenseSumGen`, Salt/HB/SignChain.lean; for a character `χ`, with `χ(p) = 1`: `PretenseSum`,
  Salt/HB/TransferFull.lean.
- **The `hb_lemma2` conclusion** (`hb_l2c_master_unconditional`): `S⁽²⁾ − S⁽¹⁾` over a window in
  `(x, 2x]`, with the character `χ` for `f`, is at most the same three terms. `hcount` and `hLz0` are
  hypotheses of earlier forms that this one does not take. `hb_l2c_master_unconditional`,
  Salt/HB/L2cMasterUncond.lean.
- **`N7Exit`**, and its **`z`**: Heath-Brown's Lemma 5 for every primitive real character mod `q ≥ 3`,
  and every `x` from `q^250` to `q^500`, with four constants fixed before the character; `z ≥ 2` is the
  sifting bound, with `z³ ≤ q`. `N7Exit`, Salt/HB/CrownTheorem1.lean.
- **`hbDataN8`**: the sieve data for the products `n(n+2)`. `hbDataN8`, Salt/HB/CrownAssembly.lean.
- **`hbDataHB`**: the sieve data for the products `(4k+1)(4k+3)`, the pairs of Heath-Brown's own
  lemma. `hbDataHB`, Salt/HB/CrownWireHB.lean.

## 7. TwinBar / Parity

- **`I₂F`**: the integral of `F²` over the triangle `t₁, t₂ ≥ 0`, `t₁ + t₂ ≤ 1`. `I₂`,
  Salt/TwinBar/Defs.lean.
- **`J₁F`, `J₂F`**: integrate `F` over that triangle in `t₁` (for `J₂F`, in `t₂`), square, and integrate
  in the other variable. `J₁`, Salt/TwinBar/Defs.lean; `J₂`, Salt/TwinBar/Defs.lean.
- **`M₂`, `M_k`**: the supremum of `(J₁F + J₂F)/I₂F`, and the same ratio in `k` variables. They are
  names of this page: the theorems state the bounds for `F` directly. `least_k_theorem`,
  Salt/TwinBar/LeastK.lean.
- **`LambdaSummatory A`**: `|Σ_{n≤y} λ(n)| ≤ C·y/(log y)^A` for some `C > 0` and all large `y`.
  `LambdaSummatory`, Salt/TwinBar/LambdaRate.lean.
- **`M_μ(y)`** `= Σ_{n≤y} μ(n)`. `Mmu`, Salt/TwinBar/LambdaRate.lean.
- **A sieve `s`**: Mathlib's `BoundingSieve`: a finite set of integers with weights, a set of sifting
  primes, a density and a total mass. `s.siftedSum` is the weight of the integers that no sifting
  prime divides.
- **A certificate `Φ`**: any function from sieves to real numbers.
- **`SieveAgree`** at level `D` and budget `B`: two sieves with the same sifting primes, density and
  total mass, each with its Rosser remainder at level `D` at most `B`. `Φ` is tolerant there when
  its values at two such sieves differ by at most `2B`. `SieveAgree`, Salt/TwinBar/ParityWall.lean.
- **`sMinus x`**, also `s₋ x`: the integers from `1` to `x` with weight `1 − λ(n)`, sifted by the
  primes up to `√x`. `sMinus`, Salt/TwinBar/ParityWall.lean.
- **`s₊`**: the same with weight `1 + λ(n)`. `sPlus`, Salt/TwinBar/ParityWall.lean.
- **`corr2 s`**: `Σ w(n)·w(n+2)` over the integers of the sieve `s`, `w` its weights. `corr2`,
  Salt/TwinBar/WallCorr.lean.
- **`SieveAgreeCorr`**: `SieveAgree`, and `corr2` of the two sieves within `B₂`. `SieveAgreeCorr`,
  Salt/TwinBar/WallCorr.lean.
- **`Φ`, `cap`, `u`, `w`, `B`** (`wall_of_indistinguishable`): two real functions on any type of
  configurations, two configurations, and a number. `wall_of_indistinguishable`,
  Salt/TwinBar/Separation.lean.
- **`Z θ A₀`**: some property of nonnegative sequences holds of the constant sequence `1` and gives
  unbounded twin mass to every sequence that has it at grade `(θ, A₀)`. A sequence has that grade
  when its type-I error up to level `x^θ` is at most `C·x/(log x)^{A₀}`. `Z`, Salt/Parity/Z.lean.
- **`w`** in the last rows of the section: a sequence of real numbers.
  - `PmNormalized`: `w(n) = ±1` for `n ≥ 1`, and `w(1) = 1`. `PmNormalized`,
    Salt/Entropy/Chowla/TransportWall.lean.
  - `PairCollapse`: `w(pN)·w(pN + p) = w(N)·w(N+1)` for every prime `p` and every `N ≥ 1`.
    `PairCollapse`, Salt/Entropy/Chowla/TransportWall.lean.
  - `TwinDetecting`: `w(m)·w(m+2) ≠ w(n)·w(n+2)` for some twin pair `m, m+2` and some `n` for which
    `n, n+2` is not one. `TwinDetecting`, Salt/Entropy/Chowla/TransportWall.lean. With a prime, `n ≥ 1`
    as well. `TwinDetecting'`, Salt/Entropy/Chowla/PinDichotomy.lean.

## 8. The MR / Chowla campaign

- **The names in the row of `thm_a2'`**:
  - `A2Frame`: a list of size conditions on the scales, false wherever `thm_a2'` asks for it.
    `A2Frame`, Salt/MR/ThmA2.lean.
  - `TannGate`: the height is at least `exp(30·(log X)^{1/2})`. `TannGate`, Salt/MR/USetPins.lean.
  - `ShortIntervalDatum Cb`: `Σ Λ(m) ≤ Cb·H` over `u < m ≤ u + H`, for `u ≥ 65536` and `u^{7/8} ≤ H ≤ u`.
    `ShortIntervalDatum`, Salt/MR/GradeConst.lean.
  - `collisionGate`: one inequality between slowly growing functions of `X`. `collisionGate`,
    Salt/MR/CofactorDist.lean.
  - `spolyA`: `Σ_{n≤m} a_n·n^{−it}`. `spolyA`, Salt/MR/SeamSplit.lean.
- **`R`**, a regime: a record of scales. The rows use `R.x`, the outer scale; `R.ω`, the width, so
  that the window is `(x/ω, x]`; `R.eps`, the margin `ε`; and `R.Hlo ≤ R.Hhi`, also written `H₋` and
  `H₊`, the range of the short length `H`. In these rows `x`, `ω` and `ε` are those of `R`.
  `ChowlaRegime`, Salt/Entropy/Chowla/Regime.lean.
- **`logChowla2Fails ε x ω`**: `|Σ_{x/ω<n≤x} λ(n)λ(n+1)/n| > ε·log ω`. With `¬` before it, the bound
  holds. `logChowla2Fails`, Salt/Entropy/Chowla/ChowlaFailure.lean.
- **`λ(an+b)λ(an+b+h)`**: the same sum with `n` in the class index: `logChowlaFailsAff a b h ε x ω`, and at
  `a = 1`, `b = 0` `logChowlaFails h ε x ω`. `logChowlaFailsAff`, Salt/Entropy/Chowla/AffineFork.lean.
- **`𝔻(f, g; x)²`** `= Σ_{p≤x} (1 − Re f(p)·conj g(p))/p`, the pretentious distance. `pretDistSq`,
  Salt/MR/Dist.lean.
- **`M_range f X T`**: the infimum of `𝔻(f, n^{it}; X)²` over the `t` with
  `(log X)^{1/45} ≤ |t| ≤ T + (log X)^{1/46}` and `|t| ≤ X`. `M_range`, Salt/MR/DistHalasz.lean.
- **`CapFreeFloor g X`**: `𝔻(g, n^{iv}; X)² > (1/32)·loglog X + 25` for every real `v` with `|v| ≤ X`.
  `CapFreeFloor`, Salt/MR/CapFreeArm.lean.
- **`Ξ_H`**: the frequencies `ξ` mod `H` at which `|Σ_p e(−pξ/H)/p|`, over the primes of a window that
  `ε` and `H` fix, is at least `ε²/log H`. `bigXi`, Salt/Entropy/Chowla/CircleMethod.lean.
- **`MRTUniformity R δ`**: for every `H` from `R.Hlo` to `R.Hhi` and every real `α`, the logarithmic
  mean over the window of the modulus of the exponential sum of `λ` over `H` consecutive integers is
  at most `δH`. `MRTUniformity`, Salt/Entropy/Chowla/MRTDoor.lean.
- **`MRTUniformityXi R δ`**: the same, asked only at the frequencies of `Ξ_H`. `MRTUniformityXi`,
  Salt/Entropy/Chowla/MRTDoor.lean.
- **`MRTUniformityXiL2 R ρ`**: for every `H` from `R.Hlo` to `R.Hhi`, the sum over the frequencies of `Ξ_H` of
  `1/H²` times the logarithmic mean square over the window of the exponential sum of `λ` over `H`
  consecutive integers is at most `ρ`, the grade. `MRTUniformityXiL2`, Salt/Entropy/Chowla/MRTDoor.lean.
- **`MRTUniformityXiL2AffW h R ρ`**: the same for blocks that start at multiples of the stride `a`, for the `H`
  from `a·R.Hlo` to `R.Hhi` that `a` divides, at the `ξ` for which `hξ`, moved by one of `a` offsets that `b`
  and `h` fix, is in `Ξ_H`.
  `MRTUniformityXiL2AffW`, Salt/Entropy/Chowla/StridePair.lean.
- **`primorial z`**: the product of the primes up to `z`. **`Ω(n)`**: the number of prime factors of `n`, each
  counted as often as it divides. **`twinLogWeight P n`**: `(1 − λ(n(n+2)))/n` if `gcd(n(n+2), P) = 1`,
  else 0. `twinLogWeight`, Salt/TwinBar/TwinParitySieve.lean.
- **`MRTDoorAllGrades`**: `MRTUniformityXi R δ` for every `δ > 0` and every `ε` in `(0, 1/2]`, at every
  regime with `R.eps = ε` whose `R.Hlo` is past a threshold. `MRTDoorAllGrades`,
  Salt/MR/DoorReceipt.lean.
- **The tower rows** define their letters on the page. `H_j` is `chowlaTowerFlat`,
  Salt/Entropy/Chowla/TowerFlat.lean, or for `towerShape_width_ge` `chowlaTowerShape`,
  Salt/Entropy/Chowla/TowerShape.lean.
- **`A₀` and `A`**: the caller's lower bound, and the design constant `A ≥ A₀` that the theorem
  produces. From `A`:
  - `flatDesignBase A` `= ⌈e^{e^{3.2A}}⌉`. `flatDesignBase`, Salt/Entropy/Chowla/TowerFlatBuilder.lean.
  - `flatDoorM A` `= ⌊e^{1.6A}/310301⌋`. `flatDoorM`, Salt/MR/S15SelLinear.lean.
  - `KlevF A` `= ⌈4·e^{1.6A}⌉`. `KlevF`, Salt/MR/KLever.lean.

The letters of the rows marked SUPERSEDED, from `logChowla2_witnessed_scale_flat_L_v2` to
`logChowla2_ineffective_v7_g0`, and of the two co-factor rows:

- **`cs`, `T₀`, `Ks`, `Kc`, `Ct`, `Kq`, `C_q`, `Mfl`, `x₀`, `Hopq`**: constants that the statement, or the one
  it is built on, produces. A rider is a condition that the statement asks after it has produced
  them.
- **`K_vt`**: a function of two natural numbers with values `≥ 0`, also produced; it is read at
  `KlevF A` and `Q_m = ⌈(log H₊)^{12}⌉`. In the cushion, `M` is `flatDoorM A`.
  `logChowla2_ineffective_v6`, Salt/MR/RegisterCompose.lean.
- **`g`** and **`XCeilRiderStrict ε g`**: `g(H₊, ω)` is a lower bound that the caller asks for the
  outer scale `x`. The rider says that `log g(H₊, ω) + ε²H₊ ≤ (31/ε)·H₊` wherever the width gate
  holds. `XCeilRiderStrict`, Salt/MR/XThread.lean.
- **`S16CofactorSupply_L_gk K C_q R M`**: a bound for the co-factor polynomial at every socket of
  `R`; a socket is a choice of lengths, a modulus and a block that `R` allows. **`Rbd`** and **`C_R`** are
  two numbers that it asks for: the bound is `Rbd`, with `Rbd ≤ C_R·(log X)^{−ρ₂₉₃}` and
  `1728·C_q·C_R² ≤ (log X)^{2θ₂₉₃}`. `S16CofactorSupply_L_gk`, Salt/MR/S13CapGateLinear.lean.
- **`CofactorBulkL`**: seventeen conditions meant to give that bound; false at the sockets, by
  `cofkL_bulk_false_at_socket`. `CofactorBulkL`, Salt/MR/CofactorBulk.lean.
- **`S16BaseScaleCap96_L_gk`**: at every socket, `loglog X` is at most a fixed fraction of the
  logarithm of one block. `S16BaseScaleCap96_L_gk`, Salt/MR/S13CapGateLinear.lean.
- **`S16BandLaneCBoundedL`**: a bound for an integral over a band, with a constant whose logarithm is
  at most `40`; `s16BandLaneCBoundedL_holds` proves it. `S16BandLaneCBoundedL`,
  Salt/MR/S16FlatTerminalLinear.lean.
- **`X`** in the two co-factor rows: the scale of the socket.
- **`θ₂₉₃`** `= 1/(32·(3e + 1))`. `theta293`, Salt/MR/CofactorDist.lean. **`ρ₂₉₃`** `= 3·θ₂₉₃`. `rho293`,
  Salt/MR/CofactorDist.lean.
- **`cSq`** `= 20736`. `cSq`, Salt/MR/SPartCore.lean.
- **`gradeCR2 Cb`**, **`cofkRConst Cb`**, **`cofkRThr`**: explicit functions of the constants in
  brackets. `gradeCR2`, Salt/MR/USetGradedPrice.lean; `cofkRConst`, Salt/MR/RegisterRepair.lean;
  `cofkRThr`, Salt/MR/RegisterRepair.lean.
- **`Tstar2`**: the height of a contour box, a function of two real numbers. `Tstar2`,
  Salt/MR/PinFamily.lean.
- **`D`**: the length of the dilations, a choice of the proof: `1` in the refuted register, `⌈log X⌉`
  in the repaired one. `B_v` and `k₀` are letters of the proof too: the bottom of a block, and a
  length in it.

## 9. Infrastructure firsts

- **`S_N(α)`** `= Σ_{n<N} a_n·e(nα)`. `expSum`, Salt/LS/Defs.lean.
- **`Σ*`**: a sum over primitive characters.
- **`ψ(x, χ₀)`**: `Σ_{n≤x} Λ(n)` over the `n` coprime to `q`; `χ₀` is the principal character mod `q`.
  `psiChi`, Salt/LS/PsiDefs.lean.
- **`F`**: three polynomials in three variables over `ℚ`. `F`, Salt/Keller/Counterexample.lean.
  **`Fmap`** is the map `ℚ³ → ℚ³` that they give. `Fmap`, Salt/Keller/Counterexample.lean. **`J`** is
  their Jacobian matrix, and `C(−2)` the constant polynomial `−2`. `J`,
  Salt/Keller/Counterexample.lean.

The two rows of the dimension-4 sieve, `fl_dim4_lower` and `hbSieve_fl_sandwich`:

- **`levelE Λ`** `= 2e^Λ/(e^Λ − 1)`. `levelE`, Salt/HB/RosserDim4FL.lean.
- **`flB s Λ`** `= ⌊(s + 2 − levelE Λ)/2⌋`, the depth of the sieve. `flB`, Salt/HB/RosserDim4FL.lean.
- **`c`** `= flRate λ = log(1/λ)`. `flRate`, Salt/HB/RosserDim4FL.lean.
- **`C`** `= flConst λ Λ`, a function of `λ` and `Λ` only. `flConst`, Salt/HB/RosserDim4FL.lean.
- **`W`**, also `W(z)`: the product of `1 − ν(p)` over the sifting primes, `ν` the density of the
  sieve. `W`, Salt/BrunLower/Defs.lean.
- **`S⁻`, `S⁺`**: the main sums of the lower and the upper sieve, Mathlib's `mainSum` at the two
  weights. **`S₁′⁻`, `S₁′⁺`**: the same at Heath-Brown's density. `lamSum`,
  Salt/HB/RosserDim4Instance.lean.
- **`hcorr`, `hWr`, `hps`**: three hypotheses, the block decomposition of the main sum and two bounds
  for the density over the blocks. `fl_dim4_lower`, Salt/HB/RosserDim4FL.lean.
- **`z`**: the sifting bound; every sifting prime is below it. `HBSieveData`,
  Salt/HB/RosserDim4Instance.lean. **`zThresh λ`** `= exp(exp(100/λ))`. `zThresh`,
  Salt/BrunLower/MertensDischarge.lean.
- **`G(d)/d`**, also `ρ₁`: the density of Heath-Brown's sieve: `G(d)` is the product of
  `G(p) = 2(2p − 1)/(p + 1)` over the primes `p` that divide `d`. `nuG`,
  Salt/HB/RosserDim4Instance.lean. `ρ₂` and `ρ₃` are any two further functions of `d`; the statement
  takes them one at a time.
- **`δ`**: a divisor that the sieve's weight discards while it keeps `δ` without its smallest prime.
  `failSet`, Salt/HB/RosserDim4FL.lean. **`B`**: at every such `δ` the partial sum for `ρ₂` or `ρ₃` is
  at most `B` times the one for `ρ₁`, in absolute value.
- **`Λ*(n)`** `= Σ χ(d)·log(n/d)` over the divisors `d` of `n` that no `p²` divides, `p < z` a prime
  with `χ(p) = −1`. `LamStar`, Salt/HB/TwistChain.lean. **`a_nonneg`** is the field that says the
  weights are `≥ 0`.

## 10. The Siegel-standoff ladder

Each row is the twin of a row above and uses that row's letters. The section's own head defines the
two hypotheses.

- **`extraFloor`**: the lower bound that the caller asks for `R.Hlo`.
- **`hband`**: the hypothesis `S16BandLaneCBoundedL 32000000` of the row above it.
