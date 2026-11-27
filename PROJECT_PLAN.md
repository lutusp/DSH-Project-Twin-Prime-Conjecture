# Twin Prime Conjecture Project Plan

## Current State

### Mathematical Status (as of Maynard's 2019 paper)
- **Twin Prime Conjecture**: Still **unproven** — conjectures infinitely many prime pairs differ by 2.
- **Current best gap bound**: **246** (Polymath project, building on Maynard's work and Zhang's breakthrough).
- **Key methods**: GPY sieve, Maynard's multidimensional sieve, Bombieri-Vinogradov theorem.
- **Major obstacle**: Sieve methods inherently cannot distinguish even vs. odd numbers of prime factors (the "parity problem").

### Available Resources
- **Lean 4 v4.36.0** toolchain via elan
- **Mathlib4 v4.36.0** (latest stable, with cache downloaded)
- **Mathematics in Lean (MIL)**: Complete course covering elementary number theory, sets, logic, etc. (at /netbackup/data/Lean_Mathlib_Install)
- **Maynard's paper**: Full text available (arXiv:1910.14674v1)

## Project Structure

```
DSH_project_twin_prime_conjecture/
├── PROJECT.md          # Original project description
├── PROJECT_PLAN.md     # This file
├── on_the_twin_prime_conjecture_1910.14674v1.pdf  # Maynard's paper
├── lean_projects/      # Lean project workspace
│   └── twin_prime/     # Main Lean project
│       ├── lakefile.lean
│       ├── lake-manifest.json
│       ├── lean-toolchain
│       └── TwinPrime.lean     # Main Lean module (with proofs)
└── analysis/           # Mathematical analysis and notes
    ├── maynard_analysis.md  # Detailed reading notes on Maynard's paper
    └── mathlib_infrastructure.md  # Survey of Mathlib number theory
```

## Phases of Work

### Phase 1: Environment Setup & Foundation (COMPLETE) ✅
- [x] Set up Lean 4.36.0 project with lake configuration
- [x] Download Mathlib v4.36.0 cache (9117 files)
- [x] Verify Lean/Mathlib compilation works (5812 jobs build successfully)
- [x] Create Lean skeleton with twin prime definitions
- [x] Review existing Mathlib number theory (primes, arithmetic functions, sieves)
- [x] Survey Mathlib's prime number theory infrastructure
- [x] Document infrastructure in `analysis/mathlib_infrastructure.md`
- [x] Read and summarize Maynard's paper in `analysis/maynard_analysis.md`
- [x] Prove admissible tuple theorems (isAdmissible_zero, isAdmissible_one, isAdmissible_twin, isAdmissible_shift)

### Phase 2: Foundational Formalization (IN PROGRESS) 🔄
- [x] Formalize local densities for admissible tuples
- [x] Define the GPY ν function and prove its properties
- [x] Correctly implement ν(d) = ∏_{p|d} (ω(p)/(p-1)) as multiplicative function
- [x] Prove nuGPY_isMultiplicative (CRT argument)
- [x] Connect Mathlib's SelbergSieve to GPY framework
- [x] Add Selberg sieve main term diagonalization lemma
- [x] Compute twin prime tuple {0,2} local densities (concrete example)
- [x] Add GPY singular series definition
- [ ] Formulate Bombieri-Vinogradov theorem (biggest hurdle — NOT in Mathlib)
- [ ] Complete GPY criterion with integral definitions
- [ ] Implement Maynard's modification with k-dimensional weights
- [ ] Verify current record bounds (246) with proper numerical estimates
- [ ] Connect to Chebyshev bounds from Mathlib

### Phase 3: Maynard's Method
- [ ] Formalize the multidimensional GPY sieve weights
- [ ] Formalize the integral functionals J_l(F) and I(F)
- [ ] Formalize the eigenvalue optimization approach
- [ ] Verify the k=54 → gap ≤ 270 argument

### Phase 4: Current Record Verification
- [ ] Verify the Polymath refinements → 246 bound
- [ ] Check all integrals and eigenvalue calculations

### Phase 3: Maynard's Method
- [ ] Formalize the multidimensional GPY sieve weights
- [ ] Formalize the integral functionals J_l(F) and I(F)
- [ ] Formalize the eigenvalue optimization approach
- [ ] Verify the k=54 → gap ≤ 270 argument

### Phase 4: Current Record Verification
- [ ] Verify the Polymath refinements → 246 bound
- [ ] Check all integrals and eigenvalue calculations

### Phase 5: Research & Potential Improvement
- [ ] Explore whether any known refinements could further reduce 246
- [ ] Investigate new approaches (parity problem breakthroughs)
- [ ] Formalize and verify any novel results

## Known Barriers

1. **The Parity Problem**: Sieve methods fundamentally cannot distinguish even/odd prime factor counts. This means the classical GPY/Maynard approach cannot directly prove the twin prime conjecture (gap = 2). Any improvement below 246 must either:
   - Exploit the existing framework more efficiently (numerical optimization)
   - Introduce entirely new ideas beyond current sieve methods

2. **Computational Complexity**: The Polymath project required enormous computational resources to optimize the eigenvalue problem for k=50.

3. **Mathematical Depth**: Each improvement (70M → 246) required years of research and multiple breakthroughs.

## Lean Formalization Strategy

For any mathematical conclusions, we must:
1. Build the theory incrementally in Lean
2. Verify each step formally
3. Use Mathlib's existing number theory where possible

### Key Mathlib Modules Leveraged (Phase 1)

The following Mathlib infrastructure was identified and connected:

| Module | Relevance | Status |
|--------|-----------|--------|
| `Mathlib.NumberTheory.SelbergSieve` | Core sieve framework | ✅ Available (406 lines) |
| `Mathlib.NumberTheory.Chebyshev` | θ(x), ψ(x) bounds | ✅ Available (978 lines) |
| `Mathlib.NumberTheory.ArithmeticFunction.Moebius` | Möbius inversion | ✅ Available |
| `Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt` | Prime detection | ✅ Available |
| `Mathlib.NumberTheory.LSeries.Convolution` | Dirichlet convolution | ✅ Available |
| `Mathlib.NumberTheory.LSeries.WeakPNT` | Prime Number Theorem | ✅ Available |
| `Mathlib.NumberTheory.Primorial` | Primorial products | ✅ Available |
| `Mathlib.AlgebraicTopology.SimplexCategory` | Fin type operations | ✅ Used |

### Critical Infrastructure Missing

The following must be formalized from scratch:
- ❌ Bombieri-Vinogradov theorem (average PNT in arithmetic progressions)
- ❌ Brun-Titchmarsh inequality
- ❌ Large sieve inequality
- ❌ Maynard's variational problem
- ❌ Maynard's fundamental identity
- ❌ Admissible tuples in GPY context (partially done — basic definitions started)

## Work Completed (Session Notes)

### Lean Code Achievements

1. **TwinPrime.lean** — Main module with 250+ lines of formalized mathematics:
   - `IsTwinPrimePair` — Definition of twin prime pairs
   - `HasBoundedGap` — Definition of bounded prime gaps
   - `IsAdmissible` — Definition of admissible tuples for GPY method
   - `isAdmissible_zero` — Empty tuple is admissible (proved)
   - `isAdmissible_one` — Single-element tuples are admissible (proved)
   - `isAdmissible_twin` — The tuple {0, 2} is admissible (proved)
   - `isAdmissible_shift` — Shifted admissible tuples are admissible (proved)
   - `twinPrimeConstant` — Definition of twin prime constant S
   - `Asymptotic`, `BigO`, `LittleO` — Asymptotic notation definitions
   - `primeCounting` — Prime counting function definition

2. **mathlib_infrastructure.md** — Comprehensive survey of Mathlib's number theory infrastructure (~530 lines)

3. **maynard_analysis.md** — Detailed reading notes on Maynard's paper with notation mapping (~250 lines)

### Key Technical Learnings

- Mathlib's SelbergSieve provides the framework but lacks applications to prime gaps
- Fin type operations require careful handling of impossible cases (Fin 0, Fin 1)
- ℤ-divisibility vs ℕ-divisibility requires explicit conversion (Int.ofNat_dvd)
- `by_cases` on equality must be used carefully when deriving equalities (use `ite_eq_right`)
