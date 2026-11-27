# Maynard's Paper: Reading Notes (arXiv:1910.14674v1)

## Section 1: Introduction

### The Twin Prime Conjecture (Conjecture 1)
There are infinitely many pairs of primes which differ by 2.

### Quantitative Twin Prime Conjecture (Conjecture 2)
The number of twin primes up to x is asymptotically:
$$\pi_2(x) = S \int_2^x \frac{dt}{2 \log^2 t} + O(x^{1/2+\epsilon})$$

where
$$S = 2 \prod_{p \geq 3} \left(1 - \frac{1}{(p-1)^2}\right) \approx 1.32$$

This constant S is the "twin prime constant."

### Key Numerical Evidence
The table in Section 1.1 shows that for x up to 10^15, the approximation is exceptionally close, with the error being O(x^{1/2}).

### Cramér's Model (Section 1.2)
A heuristic argument based on random models of primes:
- Probability n is prime ≈ 1/log x
- Probability both n and n+2 are prime ≈ 1/(log x)^2
- Correction factor accounts for the fact that twin primes cannot both be multiples of any small prime p

### Circle Method Heuristic (Section 1.3)
Expresses twin prime count as an integral:
$$\pi_2(x) = \int_0^1 \left(\sum_{p \leq x+2} e^{2\pi i p \theta}\right)^2 e^{-4\pi i \theta} d\theta$$

The difficulty is showing cancellation for θ not close to rationals with small denominators.

## Section 2: Sieve Methods

### 2.1 Early Results from Sieve Methods

**Theorem 1 (Sieve bound on Twin Primes):**
There exists C > 0 such that for x ≥ 3:
$$\pi_2(x) \leq C \cdot S \int_2^x \frac{dt}{2 \log^2 t}$$

Current record: C slightly below 3.4

**Brun's Constant (Corollary 2):**
The sum of reciprocals of twin primes converges:
$$B = \left(\frac{1}{3} + \frac{1}{5}\right) + \left(\frac{1}{5} + \frac{1}{7}\right) + \left(\frac{1}{11} + \frac{1}{13}\right) + \cdots \approx 1.902...$$

**Theorem 3 (Chen's Theorem):**
There are infinitely many primes p such that p+2 has at most 2 prime factors.

**Key Limitation:** Sieve methods cannot distinguish between integers with even or odd number of prime factors. This is the "parity problem" that prevents proving the twin prime conjecture directly.

### 2.2 Bounded Gaps Between Primes

**Theorem 4 (GPY Method, 2005):**
For any ε > 0, there are infinitely many pairs (p1, p2) of distinct primes such that:
$$|p_1 - p_2| \leq \varepsilon \log p_1$$

**Theorem 5 (Zhang's Theorem, 2013):**
There are infinitely many pairs of distinct primes such that:
$$|p_1 - p_2| \leq 70,000,000$$

This was the first bounded gap result!

**Theorem 6 (Maynard-Polymath, current record):**
There are infinitely many pairs of distinct primes such that:
$$|p_1 - p_2| \leq 246$$

### Admissibility

A set of linear functions L = {L1, ..., Lk} is **admissible** if the product ∏ Li(n) has no fixed prime divisor. That is, for every prime p, there exists an integer np such that ∏ Li(np) is coprime to p.

### 2.3 Chowla's Conjecture

**Conjecture 4 (Weak form of Chowla's Conjecture):**
$$\sum_{n \leq x} \lambda(n)\lambda(n+2) = o(x)$$

where λ(n) is the Liouville function (λ(n) = (-1)^ω(n)).

**Theorem 8 (Tao, 2016):** Logarithmically averaged Chowla conjecture holds.

**Theorem 9 (Matomäki-Radziwill, 2016):** For almost all short intervals [x, x+h] ⊆ [Y, 2Y]:
$$\sum_{n \in [x, x+h]} \lambda(n) = O\left(h (\log h)^{1/10}\right)$$

## Section 3: The GPY Method

### Key Steps (for a set {L1, ..., Lk} of linear functions):
1. Choose a probability measure w on integers in [X, 2X]
2. Calculate the expected number of Li(n) which are prime
3. If expectation ≥ m, then some n has at least m Li(n) prime
4. If this holds for all large X, then infinitely many such n

### Sieve Weights

**Standard Selberg Sieve (Equation 3.1):**
$$w(n) \propto \left(\sum_{\substack{d_1,\ldots,d_k \\ d_i | L_i(n) \\ \prod d_i < R}} \mu(d_1 \cdots d_k) \log\left(\frac{R}{\prod d_i}\right)^k\right)^2$$

**GPY Weight (Equation 3.3):**
$$w(n) \propto \left(\sum_{\substack{d_1,\ldots,d_k \\ d_i | L_i(n) \\ \prod d_i < R}} \mu(d_1 \cdots d_k) \log\left(\frac{R}{\prod d_i}\right)^{k+\ell}\right)^2$$

With ℓ parameter to be optimized. This improves by a factor of ~2 when k is large and ℓ ≈ √k.

### Maynard's Multidimensional Generalization (Equation 3.4)

$$w(n) \propto \left(\sum_{\substack{d_1,\ldots,d_k \\ d_i | L_i(n) \\ \sum d_i < R}} \mu(d_1 \cdots d_k) F\left(\frac{\log d_1}{\log R}, \ldots, \frac{\log d_k}{\log R}\right)\right)^2$$

where F: R^k → R is a smooth function supported on [0, ∞)^k.

The key advantage: F depends on each divisor separately, allowing w(n) to be more concentrated when many Li(n) are prime.

### Result (Equation 3.2 → Equation in Section 3):
$$\mathbb{E}[\#\{1 \leq i \leq k : L_i(n) \text{ prime}\}] = 2 \frac{\log R}{\log X} + o(1)$$

Standard choice gives expectation < 1. With GPY weight and ℓ ≈ √k, this improves by ~2.

### Key Insight
Zhang's extended Bombieri-Vinogradov theorem allowed R > X^{1/4-ε}, enabling bounded gaps when k > 3,500,000.

## Section 4: Modified GPY Sieve Method

### 4.1 First Sieve Calculations

Key notation: ν(n) is the sieve weight, and w(n) = ν(n) / (sum of ν(m) over n ∈ [x, 2X]).

The expected number of prime values reduces to computing:
$$\frac{\sum_{n \in [x, 2X]} \nu(n) \mathbf{1}_{\text{prime}}(L_k(n))}{\sum_{n \in [x, 2X]} \nu(n)}$$

**Lemma 10 (Estimate of smoothed sum of multiplicative functions):**
The sum evaluates to:
$$I(\tilde{F}) = \int_{\substack{t_1,\ldots,t_k \geq 0 \\ t_1+\cdots+t_k \leq 1}} \frac{\partial^k \tilde{F}}{\partial t_1 \cdots \partial t_k} dt_1 \cdots dt_k$$

### 4.2 Sieve Calculations with Primes

Using Bombieri-Vinogradov Theorem (which is a substitute for GRH):

**Theorem 11 (Bombieri-Vinogradov):**
For primes in arithmetic progressions with modulus up to x^{1/2-ε}, the error term is bounded uniformly.

The result for primes is:
$$\tilde{J}_k(F) = \int_{\substack{t_1,\ldots,t_{k-1} \geq 0 \\ t_1+\cdots+t_{k-1} \leq 1}} \frac{\partial^{k-1} \tilde{F}}{\partial t_1 \cdots \partial t_{k-1}}(t_1, \ldots, t_{k-1}, 0) dt_1 \cdots dt_{k-1}$$

### 4.3 Choice of F

Let F̃ = ∂^k F / (∂t1 ··· ∂tk). Then:
$$\mathbb{E}[\#\{i : L_i(n) \text{ prime}\}] = \frac{\log R}{\log X} \frac{\sum_{i=1}^k J_i(\tilde{F})}{I(\tilde{F})} + o(1)$$

where:
- $$J_\ell(\tilde{F}) = \int_{\substack{t_1,\ldots,t_k \geq 0 \\ \sum_{i \neq \ell} t_i \leq 1}} \tilde{F}(t_1,\ldots,t_k) dt_\ell$$
- $$I(\tilde{F}) = \int_{\substack{t_1,\ldots,t_k \geq 0 \\ \sum t_i \leq 1}} \tilde{F}(t_1,\ldots,t_k)^2 dt_1 \cdots dt_k$$

Key result: If we can find F̃ such that sup(Σ Ji(F̃) / I(F̃)) > 4, then two linear functions are simultaneously prime infinitely often.

Using the factorization F̃(t1,...,tk) = Q G(ti)^2, this becomes a probabilistic problem involving independent random variables.

### 4.4 Consequences for Small Gaps

For linear functions Li(n) = n + hi, choosing appropriate shifts gives bounded gaps.

For k = 54 primes in an interval: length ≈ 270.

### 4.5 Numerical Optimization

The problem reduces to: find k (smallest) and F̃ such that:
$$\frac{\sum_{i=1}^k J_i(\tilde{F})}{I(\tilde{F})} > 4$$

Using basis functions gi and reducing to an eigenvalue problem:
$$\frac{f^T M_1 f}{f^T M_2 f}$$

where M1 and M2 are explicit matrices. The maximum is the largest eigenvalue of M2^{-1} M1.

For k = 54, this gives gap ≤ 270.
The Polymath refinements achieved k = 50 → gap ≤ 246.

### Optimal Shifts for k = 54:
{0, 2, 6, 12, 20, 26, 30, 32, 42, 56, 60, 62, 72, 74, 84, 86, 90, 96, 104, 110, 114, 116, 120, 126, 132, 134, 140, 144, 152, 156, 162, 170, 174, 176, 182, 186, 194, 200, 204, 210, 216, 222, 224, 230, 236, 240, 242, 246, 252, 254, 260, 264, 266, 270}

## Section 5: Logarithmic Chowla Conjecture

### Tao's Theorem (Theorem 12)
Logarithmically averaged 2-point Chowla conjecture for n+1.

Key steps:
1. Reduce to a ternary problem (n and n+1 → m, m+p)
2. Correlation between sign patterns and residue classes
3. Entropy decrement argument (novel technique)
4. Circle method for ternary problem

### Key Technique: Entropy Decrement (Section 5.3)
If at some scale (J1, P1) the sign patterns are concentrated on few residue classes, then at a larger scale (J2, P2) the concentration is even worse, leading to a contradiction since α must decrease at each stage.

## Section 6: Liouville in Short Intervals

### Matomäki-Radziwill Theorem (Theorem 15)
For almost all intervals [y, y(1+δ)] ⊆ [X, 2X]:
$$\frac{1}{\delta y} \sum_{y \leq n \leq y(1+\delta)} \lambda(n) = o(\delta)$$

### Key Idea: Factorization of Typical Integers (Section 6.2)
Most integers have many small prime factors. This allows factoring the Liouville function Dirichlet polynomial into pieces of controlled length.

### Iterative Factorization (Section 6.3)
Repeat the factorization multiple times, progressively handling larger prime factors, until the remaining part is small enough for the zeta function zero-free region to apply.
