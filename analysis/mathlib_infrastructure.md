# Mathlib Number Theory Infrastructure for Bounded Gaps Between Primes

**Date:** 2026-11-24
**Mathlib version:** v4.36.0 (commit d7c8ad596c5ba8f4e365771d63f2462e40ccfa43)

---

## Executive Summary

Mathlib has substantial number theory infrastructure relevant to bounded gaps between primes, including the Selberg sieve, the Prime Number Theorem (PNT), Dirichlet L-functions, and arithmetic function theory. However, **none of the GPY/Maynard/Zhang specific machinery** (admissible tuple analysis, higher-dimension sieve asymptotics, the GPY sieve weight optimization) exists in Mathlib. This document catalogs what is available, what is missing, and recommends a formalization roadmap.

---

## 1. Infrastructure That Is Available

### 1.1 Arithmetic Functions (Core Building Blocks)

| File | Key Definitions | Key Lemmas |
|------|----------------|------------|
| `ArithmeticFunction/Defs.lean` | `ArithmeticFunction R` = `ZeroHom ℕ R`, Dirichlet convolution `*`, `IsMultiplicative` | `mul_apply`, `coe_mul_zeta_apply`, `mul_convolution` |
| `ArithmeticFunction/Moebius.lean` | `μ` (Möbius function), `zetaUnit` | `sum_eq_iff_sum_mul_moebius_eq` (Möbius inversion), `prodPrimeFactors_one_sub`, `coe_zeta_mul_coe_moebius = 1` |
| `ArithmeticFunction/VonMangoldt.lean` | `Λ` (von Mangoldt), `log` as arithmetic function | `vonMangoldt_mul_zeta = log`, `log * μ = Λ`, `vonMangoldt_sum` (∑ Λ(d) = log n), `vonMangoldt_le_log` |
| `ArithmeticFunction/Liouville.lean` | `liouville` (λ) | `liouville_apply`, `liouville_ne_zero` |
| `ArithmeticFunction/Misc.lean` | `ω` (distinct prime factors), `Ω` (prime factors with multiplicity), `σ_k` (sum of k-th divisor powers), `pow_k`, `prodPrimeFactors` | `prodPrimeFactors_one_add_of_squarefree`, `zeta * pow k = σ k`, `sum_Ioc_mul_eq_sum_sum` (Dirichlet convolution sums) |
| `ArithmeticFunction/Zeta.lean` | `ζ` (constant function 1) | `isMultiplicative_zeta` |
| `ArithmeticFunction/LFunction.lean` | `ofPowerSeries`, `eulerProduct` (Euler product construction) | — |

### 1.2 L-Series / Dirichlet Series (Complex Analytic Foundation)

| File | Key Definitions | Key Lemmas |
|------|----------------|------------|
| `LSeries/Basic.lean` | `LSeries.term`, `LSeries`, `LSeriesSummable`, `LSeriesHasSum`, `abscissaOfAbsConv` | `LSeriesSummable_of_bounded_of_one_lt_re` |
| `LSeries/Convolution.lean` | `f ⍟ g` (Dirichlet convolution of sequences) | `LSeries_convolution`: `L(f ⍟ g) = Lf · Lg`, `term_convolution` |
| `LSeries/Convergence.lean` | `abscissaOfAbsConv` definition and basic properties | — |
| `LSeries/RiemannZeta.lean` | `riemannZeta`, `completedRiemannZeta`, `completedRiemannZeta₀` | Functional equation `riemannZeta_one_sub`, entireness of Λ₀ |
| `LSeries/Dirichlet.lean` | L-series of Dirichlet characters, L-series of μ, Λ | `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`, `abscissaOfAbsConv_moebius = 1` |
| `LSeries/WienerIkehara.lean` | Wiener-Ikehara Tauberian theorem | `tendsto_sum_div`, `tendsto_sum_range_div` |
| `LSeries/WeakPNT.lean` | PNT, PNT in AP, and more | `isEquivalent_psi_id`, `isEquivalent_theta_id`, `isEquivalent_primeCounting`, `tendsto_sum_modEq_div_atTop` |
| `LSeries/PrimesInAP.lean` | Dirichlet's theorem on primes in AP | `Nat.infinite_setOfPred_prime_and_eq_mod`, `residueClass_eq` (orthogonality), `sum_le_sum` bounds |
| `LSeries/Nonvanishing.lean` | Nonvanishing of Dirichlet L-functions on Re(s) ≥ 1 | `LFunction_ne_zero_of_one_le_re`, `LFunction_apply_one_ne_zero`, `rootNumber_ne_zero` |
| `LSeries/Injectivity.lean` | Injectivity properties of L-functions | — |
| `LSeries/Positivity.lean` | Positivity lemmas for L-series | — |
| `LSeries/Linearity.lean` | Linearity of L-series | — |
| `LSeries/HardyZ.lean` | Hardy's Z-function | `continuous_hardyZ`, `hardyZ_eq_zero_iff` |

### 1.3 Selberg Sieve (406 lines)

This is the most relevant existing file. It provides a complete framework for the Selberg upper bound sieve.

**Core structures:**

- **`BoundingSieve`** — the sieve problem setup:
  - `support : Finset ℕ` (the set being sifted)
  - `prodPrimes : ℕ` (product of primes to sift by, squarefree)
  - `weights : ℕ → ℝ` (weight sequence, nonnegative)
  - `totalMass : ℝ` (size of unsifted set)
  - `nu : ArithmeticFunction ℝ` (multiplicative function, 0 < ν(p) < 1)
  - `level : ℝ ≥ 1` (controls error term size)

**Key definitions:**
- `multSum d` — sum of weights divisible by d
- `rem d` — error term: multSum d − ν(d) · totalMass
- `siftedSum` — sum of weights coprime to prodPrimes
- `mainSum` / `errSum` — the main term and error term in the sieve bound
- `IsUpperMoebius` — condition on μ⁺ coefficients making them an upper bound sieve
- `lambdaSquared` — Λ² sieve weights from underlying weights
- `selbergTerms` — Selberg's diagonalization terms (the eigenvalues)

**Key theorems:**

| Theorem | Description |
|---------|-------------|
| `siftedSum_le_mainSum_errSum_of_upperMoebius` | **The fundamental upper bound**: if μ⁺ is upper Möbius, siftedSum ≤ totalMass · mainSum + errSum |
| `upperMoebius_lambdaSquared` | Λ² weights with w(1) = 1 are always upper Möbius |
| `selbergTerms_pos` | Selberg terms are positive |
| `selbergTerms_isMultiplicative` | Selberg terms form a multiplicative function |
| `inv_selbergTerms_eq_sum_divisors_moebius_nu` | Inverse of selberg terms via Möbius inversion |
| `nu_inv_eq_sum_divisors_inv_selbergTerms` | ν⁻¹ as sum over divisors of selbergTerms⁻¹ |
| `sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv` | Convolution identity for selbergTerms |
| `mainSum_lambdaSquared_eq_sum_sum_mul` | Main sum of Λ² sieve as a quadratic form |
| `mainSum_lambdaSquared_eq_sum_mul_sum_sq` | Main sum of Λ² sieve as **diagonalized quadratic form** with eigenvalues (selbergTerms l)⁻¹ |

**What it does NOT have:**
- The **fundamental lemma** (asymptotic for large level of distribution)
- **Lower bound sieves** (complementary to Selberg)
- **Brun-Titchmarsh inequality**
- **Large sieve inequality**
- **Bombieri-Vinogradov theorem**
- Application to prime gaps (admissible tuples, GPY method)

### 1.4 Chebyshev Functions (978 lines)

| File | Key Definitions | Key Lemmas |
|------|----------------|------------|
| `Chebyshev.lean` | `θ(x) = ∑_{p≤x} log p`, `ψ(x) = ∑_{n≤x} Λ(n)`, `lcmUpto(n)` | |

**Key Chebyshev Theorems:**

- `theta_eq_log_primorial` — θ(x) = log(primorial ⌊x⌋₊)
- `psi_eq_log_lcmUpto` — ψ(n) = log(lcmUpto n)
- `theta_le_log4_mul_x` — **Explicit upper bound**: θ(x) ≤ (log 4) · x
- `psi_le_const_mul_self` — **Explicit upper bound**: ψ(x) ≤ (log 4 + 4) · x
- `theta_ge` / `psi_ge` — Chebyshev lower bounds
- `psi_eq_sum_theta` — ψ(x) = ∑_{k≥1} θ(x^{1/k})
- `psi_eq_theta_add_sum_theta` — ψ(x) = θ(x) + ∑_{k≥2} θ(x^{1/k})

**Costa-Pereira inequalities (critical for explicit bounds in GPY/Maynard):**

- `psi_sub_theta_le_psi_add_psi_add_psi` — Upper: ψ(x) − θ(x) ≤ ψ(x^{1/2}) + ψ(x^{1/3}) + ψ(x^{1/5})
- `psi_sub_theta_ge_psi_add_psi_add_psi` — Lower: ψ(x) − θ(x) ≥ ψ(x^{1/2}) + ψ(x^{1/3}) + ψ(x^{1/7})

**Other critical lemmas:**

- `psi_sub_theta_le_mul_sqrt` — ψ − θ = O(√x) with explicit constant (log 4 + 4) · 3
- `isLittleO_psi_sub_theta_id` — ψ(x) − θ(x) = o(x) (prime powers contribute sublinear error)
- `isLittleO_sum_vonMangoldt_with_sum_prime_log_with` — Generalization: restricting to any predicate preserves sublinear error
- `isLittleO_primeCounting_mul_log_sub_theta` — π(x) · log x − θ(x) = o(x)
- `primeCounting_eq_theta_div_log_add_integral` — Abel summation relating π and θ
- `theta_eq_primeCounting_mul_log_sub_integral` — Inverse Abel summation
- `eventually_primeCounting_le` — π(x) ≤ (log 4 + ε)·x/log x for large x
- `pi_le_log4_mul_div` — **Completely explicit weak bound**: π(⌊x⌋₊) ≤ log 4 · x / log √x + √x
- `pi_ge` / `pi_ge_of_four_le` — Explicit lower bounds on π

### 1.5 Prime Counting Functions (288 lines)

| File | Key Definitions | Key Lemmas |
|------|----------------|------------|
| `PrimeCounting.lean` | `π` (primeCounting), `π'` (primeCounting'), `primesBelow n`, `primesLE n` | `primesBelow_card_eq_primeCounting'`, `primeCounting'_nth_eq`, `prime_nth_prime`, `add_two_le_nth_prime` |
| | | `monotone_primeCounting`, `tendsto_primeCounting'`, `tendsto_primeCounting` |
| | | `primeCounting_add_le` — Linear upper bound via Euler totient |
| | | `surjective_primeCounting'`, `surjective_primeCounting` |

### 1.6 Primorial (152 lines)

| File | Key Definitions | Key Lemmas |
|------|----------------|------------|
| `Primorial.lean` | `primorial n` = ∏_{p≤n} p, notation `n#` | `primorial_eq_prod_primesLE`, `primeFactors_primorial`, `primorial_pos`, `primorial_le_four_pow` |

### 1.7 Smooth Numbers (483 lines)

| File | Key Definitions | Key Lemmas |
|------|----------------|------------|
| `SmoothNumbers.lean` | `factoredNumbers s`, `smoothNumbers n`, `smoothNumbersUpTo(N, k)`, `roughNumbersUpTo(N, k)` | |
| | `equivProdNatFactoredNumbers`, `equivProdNatSmoothNumbers` (bijections) | |

**Key Smooth Numbers Theorems:**

- `smoothNumbersUpTo_card_le` — |smooth k-numbers ≤ N| ≤ 2^{π(k-1)} · √N (fundamental smooth number bound)
- `smoothNumbersUpTo_subset_image` — Every k-smooth number ≤ N is of the form m² · P where m ≤ √N and P is a product of distinct primes < k
- `eq_prod_primes_mul_sq_of_mem_smoothNumbers` — Decomposition into square times squarefree
- `roughNumbersUpTo_card_le` — Bound on k-rough numbers via sum ⌊N/p⌋

### 1.8 Almost Primes (92 lines)

| File | Key Definitions | Key Lemmas |
|------|----------------|------------|
| `AlmostPrime.lean` | `IsAlmostPrime k n` (exactly k prime factors), `IsAtMostAlmostPrime k n`, `IsSemiprime` (2-almost-prime) | `isAlmostPrime_one_iff`, `isAlmostPrime_zero_iff`, `Prime.mul_isAlmostPrime_two`, `IsAlmostPrime.mul` |

### 1.9 Abel Summation (400 lines)

| File | Key Definitions | Key Lemmas |
|------|----------------|------------|
| `AbelSummation.lean` | General Abel summation formula | `sum_mul_eq_sub_integral_mul`, `tendsto_sum_mul_atTop_nhds_one_sub_integral`, `summable_mul_of_bigO_atTop` |

### 1.10 Divisors and Multiplicative Functions

| File | Content |
|------|---------|
| `Divisors.lean` | `divisors`, `divisorsAntidiagonal`, `primeFactors`, `factorization` |
| `TsumDivisorsAntidiagonal.lean` | Sums over divisor antidiagonals |

### 1.11 Dirichlet Characters

| File | Key Content |
|------|-------------|
| `DirichletCharacter/Basic.lean` | `DirichletCharacter R n`, `conductor`, `IsPrimitive`, `primitiveCharacter`, `FactorsThrough` |
| `DirichletCharacter/Orthogonality.lean` | Character sum orthogonality relations |
| `DirichletCharacter/Bounds.lean` | `‖χ a‖ ≤ 1` for normed field target |
| `DirichletCharacter/GaussSum.lean` | Gauss sums for Dirichlet characters |
| `MulChar/Basic.lean` | Multiplicative characters (abstract) |

### 1.12 Additional Supporting Files

| File | Content |
|------|---------|
| `GaussSum.lean` | Classical Gauss sums |
| `JacobiSum/Basic.lean` | Jacobi sums |
| `SumPrimeReciprocals.lean` | Divergence of ∑ 1/p (Erdős proof of infinitely many primes) |
| `ZetaValues.lean` | ζ(2k) values |
| `Bernoulli.lean` | Bernoulli numbers |
| `Harmonic/Defs.lean` | Harmonic numbers |
| `Harmonic/Bounds.lean` | Bounds on harmonic sums |
| `Harmonic/EulerMascheroni.lean` | Euler-Mascheroni constant |
| `Harmonic/ZetaAsymp.lean` | ζ asymptotic near s=1 |
| `Bertrand.lean` | Erdős proof of Bertrand's postulate: between n and 2n there is always a prime |
| `PrimesCongruentOne.lean` | Infinitely many primes p ≡ 1 (mod k) via cyclotomic polynomials |
| `ADEInequality.lean` | ADE inequality (advanced number theory) |

---

## 2. Infrastructure That Is MISSING (Must Be Formalized)

### 2.1 Admissible Tuples (GPY Foundation)

**Status: DEFINED in TwinPrime.lean but NOT integrated with Mathlib**

The project's `TwinPrime.IsAdmissible` defines admissibility for tuples `(h₁, ..., hₖ)`, but:

- **No Mathlib file** defines admissible tuples in the prime gap context (only ClassNumber has "admissible" — unrelated, about absolute values)
- The GPY definition: a set of k integers {h₁, ..., hₖ} is admissible if for every prime p, the set {h₁ mod p, ..., hₖ mod p} ≠ ℤ/pℤ
- **No Mathlib file** proves that admissible tuples exist for any k (e.g., via Chinese Remainder Theorem construction)
- **No Mathlib file** relates admissibility to local densities

**What to formalize:**
```lean
def IsAdmissibleTuple (k : ℕ) (h : Fin k → ℤ) : Prop :=
  h.Injective ∧ ∀ (p : ℕ), p.Prime →
    ¬(Set.range (fun i : Fin k => (h i % p : ZMod p)) = Set.univ)

-- Need theorems:
-- admissibleTuple_exists : ∀ k, ∃ h, IsAdmissibleTuple k h
-- admissibleTuple_shift (proven in TwinPrime.lean but not in Mathlib)
-- admissibleTuple_product_density (relates to local factors)
```

### 2.2 Higher-Dimensional Selberg Sieve / GPY Sieve

**Status: Only single-dimensional Selberg sieve exists**

Mathlib's `SelbergSieve` is the **single-dimensional** sieve for bounding ∑_{n ∈ A, (n,P)=1} a(n). The GPY/Maynard method requires:

- **Simultaneous sieve** for k-tuples (n+h₁, n+h₂, ..., n+hₖ)
- **Weighted sums** involving products of Λ(n+hᵢ) (for Maynard) or indicator functions (for GPY)
- **Multidimensional sieve weights** that depend on k

**What to formalize:**
```lean
-- GPY-Maynard sieve: simultaneous upper bound for
-- ∑_n (∑_i Λ(n+h_i) - log X)⁺ · w_n
-- where w_n are Selberg-type weights
--
-- This requires:
-- 1. A k-dimensional sieve framework
-- 2. Analysis of the k×k matrix M_{ij} = ∫∫ f(x)f(y) dμ(x,y)
-- 3. Eigenvalue bounds for the optimization
```

### 2.3 Local Densities for Prime Tuples

**Status: No Mathlib infrastructure for k-tuple local densities**

The sieve requires computing local factors:
```
∏_p (1 − ν(p)) / (1 − ν_p)^k
```
where ν depends on the tuple.

**What to formalize:**
- k-tuple singular series
- Local density calculations for admissible tuples
- Convergence of infinite products of local factors

### 2.4 Maynard's Key Analytic Estimates

**Status: NONE**

Maynard's paper relies on:

1. **The fundamental identity**: Expressing ∑_n S_α(n) · F(ω(n)) as an integral involving a symmetric function F on a simplex
2. **Asymptotics for the main term**: The integral ∫∫ f(x)f(y)... over the simplex
3. **Error term control**: For the level of distribution result with the given sieve
4. **The level of distribution estimate**: ψ(x; q, a) = li(x)/φ(q) + error for q ≤ x^θ

**Critical missing lemmas:**
- Asymptotic for ∑_{n≤x} Λ(n+h₁)Λ(n+h₂) (correlation of von Mangoldt)
- Multiple divisor sum estimates
- Multi-dimensional analogue of the Selberg sieve asymptotic
- The "sieve of dimension k" result: main term ∼ (log x)^{-k} · S · ∫∫...

### 2.5 Level of Distribution Results for Shifted Primes

**Status: Has PNT in AP (q up to x^{1/2+ε}), but NOT shifted versions**

Mathlib has Dirichlet's theorem and PNT in AP, which give:
- θ(x; q, a) ~ x/φ(q) for q ≤ x^{1/2}

But for the GPY/Maynard method, we need:
- **Bombieri-Vinogradov theorem** (or weaker version): ψ(x; q, a) = li(x)/φ(q) on average over q ≤ x^{1/2}
- **Shifted version**: Average over q ≤ x^θ of |ψ(x; q, a) − li(x)/φ(q)|

**What to formalize:**
```lean
-- Bombieri-Vinogradov theorem (average form):
theorem bombieri_vinogradov :
  ∀ A > 0, ∃ B, ∀ x ≥ 2,
    ∑_{q ≤ x^{1/2} / (log x)^B} sup_{a : (ℤ/qℤ)ˣ}
      |ψ (x : ℝ) (q : ℕ) a - (x : ℝ) / φ q| ≤ x / (log x) ^ A
```

### 2.6 Maynard's Weight Function and Optimization

**Status: No Mathlib infrastructure**

Maynard introduces a weight function F on the simplex Δ_k and an optimization problem:
```
C = sup { ∫_{Δ_k} F : F ∈ ℱ_k, ∫ F_i ≥ 1 }
```
where C controls the gap size.

**What to formalize:**
- Maynard's variational problem
- Construction of explicit test functions F achieving specific bounds
- Connection between C and the guaranteed number of primes in the tuple

### 2.7 Chen's Theorem

**Status: Not in Mathlib**

Chen's Theorem states that there are infinitely many primes p such that p+2 is either prime or a product of two primes (P₂).

**What to formalize:**
- The parity problem obstruction (Brun-Iwaniec)
- Chen's 2-sieve construction
- Formal proof that the 2-sieve gives infinitely many primes p with ω(p+2) ≤ 2

### 2.8 Brun-Titchmarsh Inequality and Large Sieve

**Status: Not in Mathlib**

- **Brun-Titchmarsh**: π(x; q, a) ≤ 2x / (φ(q) · log(x/q)) for q ≤ x
- **Large sieve inequality**: foundational tool for bounding character sums

### 2.9 Asymptotic Notation Conventions

**Status: Mathlib has some but not matched to GPY/Maynard notation**

Mathlib has `Asymptotics` from MeasureTheory (via `IsBigO`, `IsLittleO`) and the project defines its own:
```lean
-- Mathlib: `f =O[atTop] g` via `IsBigO`
-- Mathlib: `f =o[atTop] g` via `IsLittleO`
-- Mathlib: `f ∼[atTop] g` via `Filter.Tendsto (f / g) atTop (nhds 1)`
```

---

## 3. Recommended Order of Formalization Work

### Phase 1: Foundations (Prerequisites for Everything)

1. **Admissible tuples** — Define and prove basic properties:
   - `IsAdmissibleTuple` with k elements
   - Existence: for every k, there exists an admissible k-tuple (CRT construction)
   - Closure under translation (already in TwinPrime.lean as `isAdmissible_shift`)
   - Size lower bound: any admissible k-tuple has spread ≥ k − 1

2. **k-tuple local densities** — For each prime p and admissible tuple:
   - Define ω_k(p) = number of residue classes covered by {h₁, ..., hₖ} mod p
   - Define singular series S = ∏_p (1 − ω_k(p)/p) / (1 − 1/p)^k
   - Prove convergence of S for admissible tuples

3. **Generalize Selberg sieve to k dimensions** — This is the SINGLE BIGGEST GAP:
   - Create `KSelbergSieve` or `GPySieve` structure that handles k simultaneous linear forms
   - The key object is a k × k positive semi-definite weight matrix
   - The main term becomes a k-dimensional integral

### Phase 2: Sieve Asymptotics

4. **Selberg sieve asymptotic for dimension k** — Generalize `mainSum_lambdaSquared_eq_sum_mul_sum_sq`:
   - The diagonalized form generalizes to a quadratic form with matrix depending on the tuple
   - Need eigenvalue bounds for this matrix

5. **Error term analysis** — Bound the error terms in the k-dimensional sieve:
   - Control of remainder terms using the smooth numbers bounds already in Mathlib
   - Application of `smoothNumbersUpTo_card_le` for error estimation

6. **Sieve of dimension k theorem** — State and prove:
   - For admissible k-tuple {h₁, ..., hₖ}, the sifted count is ∼ C_k · X / (log X)^k

### Phase 3: Level of Distribution

7. **Bombieri-Vinogradov theorem** — This is a major formalization effort:
   - Average form over moduli q ≤ x^{1/2} / (log x)^B
   - Uses the large sieve (not yet in Mathlib?)
   - The Maynard approach only needs a version for q ≤ x^{1/3} (easier)

8. **Shifted Bombieri-Vinogradov** — Handle the shift h_i:
   - ψ(x; q, a + h) estimates
   - This is needed because we count n where n + h_i are prime

### Phase 4: Maynard's Method

9. **Maynard's fundamental identity** — The central identity connecting the sieve to the variational problem

10. **Maynard's variational problem** — Formalize the optimization on the simplex

11. **Maynard's main theorem** — Assemble the pieces: gap ≤ h_k for some explicit number

### Phase 5: Polymath Optimization (Optional, Long-term)

12. **Polymath8b-style optimization** — Optimize the test function F

13. **Twin prime specific version** — Specialize to h = {0, 2}

---

## 4. Key Mathlib Definitions That Align with Maynard's Notation

### 4.1 Direct Notation Correspondences

| Maynard's Paper | Mathlib Equivalent | File Location |
|----------------|-------------------|---------------|
| Λ(n) (von Mangoldt) | `ArithmeticFunction.vonMangoldt` / `Λ` | `ArithmeticFunction/VonMangoldt.lean` |
| π(x) (prime counting) | `Nat.primeCounting` / `π` | `PrimeCounting.lean` |
| ψ(x) (Chebyshev) | `Chebyshev.psi` / `ψ` | `Chebyshev.lean` |
| θ(x) (Chebyshev) | `Chebyshev.theta` / `θ` | `Chebyshev.lean` |
| ω(n) (number of prime factors) | `ArithmeticFunction.cardDistinctFactors` / `ω` | `ArithmeticFunction/Misc.lean` |
| ν(n) (sieve density) | `BoundingSieve.nu` | `SelbergSieve.lean` |
| P (product of sieving primes) | `BoundingSieve.prodPrimes` | `SelbergSieve.lean` |
| S (sifted sum) | `BoundingSieve.siftedSum` | `SelbergSieve.lean` |
| μ (Möbius) | `ArithmeticFunction.moebius` / `μ` | `ArithmeticFunction/Moebius.lean` |

### 4.2 Maynard's Key Identity vs. Mathlib

**Maynard's fundamental upper bound:**
```
S = ∑_{n ∈ A} w_n · 1_{(n,P)=1} ≤ X · V(z) + R
```

**Mathlib's equivalent** (SelbergSieve.lean, line 216):
```lean
theorem siftedSum_le_mainSum_errSum_of_upperMoebius
  (muPlus : ℕ → ℝ) (h : IsUpperMoebius muPlus) :
  s.siftedSum ≤ s.totalMass * s.mainSum muPlus + s.errSum muPlus
```

where:
- `siftedSum` = Maynard's S (sifted sum)
- `totalMass` = Maynard's X (main term of A)
- `mainSum` = Maynard's V(z) (sieve weight factor)
- `errSum` = Maynard's R (error term)

### 4.3 Maynard's Diagonalization vs. Mathlib

**Maynard's diagonalized quadratic form:**
```
mainSum = ∑_l (S_l)⁻¹ · (∑_{l|d} ν(d)·w_d)²
```

**Mathlib's equivalent** (SelbergSieve.lean, line 376):
```lean
theorem mainSum_lambdaSquared_eq_sum_mul_sum_sq (w : ℕ → ℝ) :
  s.mainSum (lambdaSquared w) =
    ∑ l ∈ divisors s.prodPrimes, (s.selbergTerms l)⁻¹ *
      (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2
```

This is **exactly** Maynard's diagonalization with:
- `selbergTerms` = Maynard's S_l
- `nu` = Maynard's ω(n)/n (the local density function)

### 4.4 Costa-Pereira Inequalities (Already in Mathlib!)

Mathlib has the Costa-Pereira bounds that are **critical for Maynard's error term estimates**:

```lean
-- Upper bound: ψ(x) - θ(x) ≤ ψ(x^{1/2}) + ψ(x^{1/3}) + ψ(x^{1/5})
theorem psi_sub_theta_le_psi_add_psi_add_psi (x : ℝ) :
  ψ x - θ x ≤ ψ (x ^ (2 : ℝ)⁻¹) + ψ (x ^ (3 : ℝ)⁻¹) + ψ (x ^ (5 : ℝ)⁻¹)

-- Lower bound: ψ(x^{1/2}) + ψ(x^{1/3}) + ψ(x^{1/7}) ≤ ψ(x) - θ(x)
theorem psi_sub_theta_ge_psi_add_psi_add_psi {x : ℝ} (hx : 0 ≤ x) :
  ψ (x ^ (2 : ℝ)⁻¹) + ψ (x ^ (3 : ℝ)⁻¹) + ψ (x ^ (7 : ℝ)⁻¹) ≤ ψ x - θ x
```

These are used in Maynard's paper to bound error terms coming from prime powers.

### 4.5 Smooth Number Bounds (Already in Mathlib!)

Maynard's error analysis requires bounding smooth numbers. Mathlib has:

```lean
-- |smooth k-numbers ≤ N| ≤ 2^{π(k-1)} · √N
theorem smoothNumbersUpTo_card_le (N k : ℕ) :
  #(smoothNumbersUpTo N k) ≤ 2 ^ (Nat.primeCounting' (k - 1)) * ⌊N.sqrt⌋₊ + 1
```

This bound is used repeatedly in Maynard's error term estimation.

---

## 5. Summary Table: What's Ready vs. What's Missing

| Component | Status | Key File(s) |
|-----------|--------|-------------|
| Arithmetic functions (μ, Λ, ω, Ω) | ✅ Complete | ArithmeticFunction/*.lean |
| Dirichlet convolution | ✅ Complete | ArithmeticFunction/Defs.lean, LSeries/Convolution.lean |
| L-series theory | ✅ Complete | LSeries/*.lean |
| PNT (ψ ~ x, θ ~ x, π ~ x/log x) | ✅ Complete | LSeries/WeakPNT.lean, Chebyshev.lean |
| PNT in AP (Dirichlet) | ✅ Complete | LSeries/PrimesInAP.lean |
| Selberg sieve (single dim) | ✅ Complete | SelbergSieve.lean |
| Chebyshev bounds (explicit) | ✅ Complete | Chebyshev.lean |
| Costa-Pereira inequalities | ✅ Complete | Chebyshev.lean |
| Smooth number bounds | ✅ Complete | SmoothNumbers.lean |
| Abel summation | ✅ Complete | AbelSummation.lean |
| Primorial | ✅ Complete | Primorial.lean |
| Prime counting functions | ✅ Complete | PrimeCounting.lean |
| Almost prime definitions | ✅ Complete | AlmostPrime.lean |
| Dirichlet characters | ✅ Complete | DirichletCharacter/*.lean |
| L-function nonvanishing | ✅ Complete | LSeries/Nonvanishing.lean |
| **Admissible tuples (gap context)** | ❌ MISSING | — |
| **k-dimensional sieve** | ❌ MISSING | — |
| **k-tuple singular series** | ❌ MISSING | — |
| **Bombieri-Vinogradov** | ❌ MISSING | — |
| **Shifted primes LDE** | ❌ MISSING | — |
| **Maynard's variational problem** | ❌ MISSING | — |
| **Maynard's fundamental identity** | ❌ MISSING | — |
| **Brun-Titchmarsh inequality** | ❌ MISSING | — |
| **Large sieve inequality** | ❌ MISSING | — |
| **Chen's Theorem** | ❌ MISSING | — |
| **Parity problem** | ❌ MISSING | — |

---

## 6. Immediate Next Steps

### For the current project (TwinPrime.lean):

1. **Delete the duplicate definitions** in `TwinPrime.lean` for `π`, `θ`, `ψ`, `Λ`, `μ`, `IsBigO`, `IsLittleO` — use Mathlib's versions directly.

2. **Import `Mathlib.NumberTheory.Chebyshev`** in `TwinPrime.lean` to get:
   - `theta`, `psi` notation
   - `psi_sub_theta_le_psi_add_psi_add_psi` (Costa-Pereira)
   - `isLittleO_psi_sub_theta_id` (prime powers = o(x))
   - All explicit Chebyshev bounds

3. **Add the admissible tuple formalization** to Mathlib (or keep in project):
   ```lean
   /-- A k-tuple (h₁, ..., hₖ) of distinct integers is admissible if for every prime p,
       the values h_i mod p do not cover all residue classes mod p. -/
   def IsAdmissibleTuple (k : ℕ) (h : Fin k → ℤ) : Prop :=
     h.Injective ∧ ∀ (p : ℕ), p.Prime →
       ¬(Set.range (fun i => (h i % p).toNat) = Finset.range p)
   ```

4. **Connect the Selberg sieve to the twin prime context** by writing a lemma:
   ```lean
   -- For {0, 2}: ν(p) = 2/p if p = 2, ν(p) = 1 - 2/p if p > 2
   -- The Selberg sieve captures the local density
   -- of numbers not divisible by any prime p, which is the probability
   -- that both n and n+2 are coprime to P.
   ```

5. **Begin the k-dimensional sieve** by generalizing `BoundingSieve` to handle a list of shifts:
   ```lean
   /-- A sieve for finding n where multiple linear forms n+h_i are simultaneously prime. -/
   structure KSelbergSieve (k : ℕ) where
     support : Finset ℕ
     prodPrimes : ℕ
     weights : ℕ → ℝ
     totalMass : ℝ
     nu : ArithmeticFunction ℝ  -- local density for the k-tuple
     level : ℝ
     ...
   ```

---

## 7. References

1. **Mathlib Selberg Sieve**: Heath-Brown's *Lectures on Sieves* (as documented in `SelbergSieve.lean`)
2. **Maynard's Paper**: "On the Twin Prime Conjecture" (arXiv:1910.14674)
3. **GPY Method**: Goldston, Pintz, Yildirim, "Primes in tuples V" (Adv. Math. 2010)
4. **Zhang's Theorem**: "Bounded gaps between primes" (Annals of Math. 2014)
5. **Koukoulopoulos**: "The Distribution of Prime Numbers" (cited in SelbergSieve.lean)
6. **Maynard's original method**: "Small gaps between primes" (Annals of Math. 2015)
7. **Polymath8**: "Summation of primes" (Polymath project notes)
8. **Davenport**: "Multiplicative Number Theory" (classical reference for sieve methods)
