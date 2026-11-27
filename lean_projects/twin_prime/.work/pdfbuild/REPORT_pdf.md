# A Machine-Verified Core for the Twin Prime Conjecture Program in Lean 4 / Mathlib v4.36

## Admissible Tuples, a Rigorously Bracketed Twin Prime Constant, and a Critical Audit of the Bounded-Gap and Asymptotic Stubs

**Artifact:** `lean_projects/twin_prime/TwinPrime.lean` — 745 lines, SHA-256 `f27df0cac226c1a7f16a5057d2d7f6f49b5f22b2018aab10acf7c877be7ae90e` (dated 2026-11-27)
**Toolchain:** `leanprover/lean4:v4.36.0` (elan-pinned) · Mathlib @ tag `v4.36.0`, `lake-manifest.json` rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
**Build:** `lake build` → `Build completed successfully (7080 jobs)`, exit 0, zero warnings, **zero `sorry`** (transcript: §8.2, persisted at `.work/build_transcript_full_20261127.txt`)
**Axiom audit:** all 13 public theorems depend on exactly `[propext, Classical.choice, Quot.sound]` (Appendix B)

### Notation

Throughout, products and sums over $p$ are **restricted to prime $p$** unless stated otherwise; we write $\prod_{p \ge 3}$ for $\prod_{\substack{p \text{ prime}\\ p \ge 3}}$. $\lvert A \rvert$ denotes cardinality. $\prod'\!_p$ is Mathlib's infinite product `tprod` over $\mathbb{N}$; the product *factors* equal $1$ off the participating primes (nothing vanishes). $\Pi_2 := \prod_{p \ge 3}\bigl(1 - (p-1)^{-2}\bigr)$ and $C_2 := 2\,\Pi_2$ — see §2.3 for the convention and §2.4 for what $\prod'$ means in Lean. Display math uses `\frac`; running text uses `\tfrac`.

---

## Abstract

We report on a Lean 4 formalization at the elementary-analytic foundations of the twin prime problem. The artifact `TwinPrime.lean` formalizes: (i) the notion of an *admissible* integer tuple, with admissibility of $\{0,2\}$ and of all shifts $\{s, s+2\}$; (ii) a **rigorous bracket for the twin prime Euler product**,
$$\frac{9}{16} \;\le\; \Pi_2 \;=\; \prod_{p \ge 3}\left(1 - \frac{1}{(p-1)^2}\right) \;\le\; \frac{3}{4},$$
carried by Mathlib's `HasProd`/`tprod` convergence theory; (iii) the consequent bracket $\tfrac{9}{8} \le C_2 \le \tfrac{3}{2}$ for the normalized twin prime constant $C_2 = 2\,\Pi_2$, which contains the tabulated value $C_2 \approx 1.3203236\ldots$; and (iv) a divergence theorem for a singular-series-weighted asymptotic prime-gap count *under an admissibility hypothesis*. The estimates are uniform: the key tail bound is formalized as "for every **finite** set $T$ of primes $p \ge 5$, $\sum_{p \in T} (p-1)^{-2} \le \tfrac14$", avoiding any appeal to convergence of $\sum_p (p-1)^{-2}$.

Beyond the proofs, the report contains a critical audit of the seven stubbed theorems it was commissioned to discharge: three were **false as originally stated** (two required the addition of an admissibility hypothesis, one required amending the *definition* of the twin prime constant, which we disclose with the pre-change source quoted); one was a verbatim duplicate of another theorem; one ("Zhang's bounded-gap theorem", as written) turns out to be a two-line consequence of Euclid's theorem, and we document why the genuine Zhang–Maynard–Tao theorem is not formalizable in the available library. All 745 lines compile with zero warnings; the axiom audit (§8.3) shows every public result uses only the three standard axioms. Section 7 records, with sources verified against the pinned Mathlib tree, the Lean 4 core facts and current-API surprises that shaped the development.

---

## 1. Introduction

### 1.1 Mathematical setting

The twin prime conjecture — infinitely many primes $p$ with $p+2$ prime — is open. The progress that is known rests on an elementary-analytic scaffolding that this artifact mirrors at the level of definitions and estimates.

For a $k$-tuple of distinct integers $\mathcal{H} = \{h_1, \dots, h_k\}$, let $\nu_{\mathcal{H}}(p)$ be the number of residue classes mod $p$ occupied by $\mathcal{H}$. The Hardy–Littlewood $k$-tuple conjecture [1] predicts
$$\pi_{\mathcal{H}}(x) \;=\; \#\{n \le x : n + h_1, \dots, n + h_k \text{ all prime}\} \;\sim\; \mathfrak{S}(\mathcal{H}) \int_2^x \frac{dt}{(\log t)^k},$$
where $\mathfrak{S}(\mathcal{H}) \;=\; \prod_{p} \left(1 - \frac{\nu_{\mathcal{H}}(p)}{p}\right)\left(1 - \frac{1}{p}\right)^{-k}$,
and $\mathfrak{S}(\mathcal{H}) > 0$ exactly when $\mathcal{H}$ is **admissible**, i.e. $\nu_{\mathcal{H}}(p) < p$ for every prime $p$ [1, 7]. For $\mathcal{H} = \{0,2\}$ the singular series specializes (see [7, 8] for the classical normalization bookkeeping) to
$$\mathfrak{S}_{\{0,2\}} \;=\; 2\prod_{p \ge 3}\left(1 - \frac{1}{(p-1)^2}\right) \;=\; 2\,\Pi_2 \;=\; C_2 \;\approx\; 1.3203236\ldots$$
under the convention of §2.3 (the formula fixes the value; only the symbol attached to it is conventional). On the theorem side, Zhang [3] proved $\liminf_n (p_{n+1} - p_n) < \infty$, and Maynard's multidimensional sieve [4], sharpened by the joint optimization D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many primes*, Res. Math. Sci. **1** (2014), Art. 12 [12], gives $\liminf_n (p_{n+1} - p_n) \le 246$ — in the equivalent form "infinitely many pairs of distinct primes $p_1, p_2$ with $|p_1 - p_2| \le 246$", stated as Theorem 6 of Maynard's survey [13] (copy consulted: arXiv:1910.14674v1). None of that machinery exists in Mathlib in any form — no theorem statements, no files (cf. §2.5); the gap is structural.

### 1.2 Project history and the stub taxonomy

The commissioned baseline compiled with **ten** `sorry` sites: three admissibility stubs, designated per the commissioning instructions (a chat artifact; no spec file exists in the tree) as *expected* warnings pinned at declaration lines 22/26/30, and seven tail stubs at backup lines 158–202 (`.work/TwinPrime.lean.bak`). Triage showed the tail to be mathematically mis-stated in several ways:

| stub (`.bak` line) | defect found | resolution |
|---|---|---|
| `twinPrimeConstant_pos` (158) | true, nontrivial | proved |
| `twinPrimeConstant_approx` (162) | **verbatim duplicate of `pos`** despite docstring advertising "approximately 1.32032" | restated as $\tfrac98 \le C_2 \le \tfrac32$, proved |
| `twinPrimeConstant_lt_two` (166) | true | proved |
| `twinPrimeConstant_gt_one` (170) | **false as stated** under the then-current definition (§5.3) | definition amended; proved |
| `singularSeries_pos` (189) | **false as stated** (counterexample §5.4) | restated with admissibility hypothesis; proved |
| `asymptoticPrimeGapCount_grows` (198) | **false as stated** (same mechanism) | restated with admissibility hypothesis; proved |
| `zhangBoundedGap` (202) | true but **vacuously weak** as written | proved; audited (§5.6) |

So: three of the seven were false as written, one was a duplicate, one was trivially weak, two were true as stated. After the tail was eliminated (build green, warnings exactly at the pinned 22/26/30), a course correction authorized discharging the last three admissibility stubs; the file is now entirely sorry-free.

### 1.3 Contributions

1. All ten stubs discharged: **13 public theorems, 19 private lemmas, 0 `sorry`**, green build (§4, §8).
2. **The bracket theorem** $\tfrac{9}{16} \le \Pi_2 \le \tfrac34$ with $\tfrac98 \le C_2 \le \tfrac32$ as public shadow (§5.2–5.3): fully elementary — Bernoulli's inequality for finite products, a telescoping $\sum_j \bigl(\tfrac{1}{j-1} - \tfrac1j\bigr)$ bound, a finite-set tail bound over primes, and monotone-net convergence in Mathlib's `tprod` framework.
3. **Divergence of the log-power integral** $\int_2^x (\log t)^{-k} dt \to \infty$ with the explicit rational-scaled lower bound $\frac{1}{k^k}\log\frac{x}{2}$ (§5.5, §6).
4. **An audit** with exhibited counterexamples for false-as-stated claims, a two-line demonstration of the stated form's weakness for `zhangBoundedGap`, and full disclosure of one public-definition change (§5.3, §5.4, §5.6).
5. **An engineering record** (§7): the Lean 4 core facts and current-Mathlib API facts (with bundled-source citations) that a developer targeting `v4.36.0` must know; several defeat textbook tactic scripts silently.

---

## 2. Background

### 2.1 Admissibility

A tuple $h : \mathrm{Fin}\,k \to \mathbb{Z}$ is **admissible** when for every prime $p$,
$$\bigl\lvert \{\, h(i) \bmod p \;:\; i \in \mathrm{Fin}\,k \,\} \bigr\rvert \;<\; p .$$
The artifact's definition (`TwinPrime.lean:18`, `IsAdmissible`) is exactly this with Mathlib `Finset` machinery. Note the definition treats $k = 0$ vacuously ($\nu_p = 0 < p$): the empty tuple counts as admissible; Theorem 1's $k = 0$ case is this degenerate instance, and we flag it rather than paper over it.

### 2.2 The true singular series and the artifact's 0/1 surrogate

The classical $\mathfrak{S}(\mathcal{H})$ of §1.1 is a convergent Euler product with non-trivial magnitudes. The artifact instead defines (`TwinPrime.lean:675`, `singularSeriesAtPrime`) the **indicator of local obstruction**:
$$\text{factor at } p \;=\; \begin{cases} 0, & p \text{ prime and } \nu_h(p) = p,\\ 1, & \text{otherwise}, \end{cases} \qquad \texttt{singularSeries}\;h \;=\; \prod\nolimits'_p\; \text{factor at } p,$$
and models the Hardy–Littlewood main term as $\texttt{singularSeries}\;h \cdot \int_2^x (\log t)^{-k}\,dt$ (`asymptoticPrimeGapCount`). This is a **0/1 surrogate model of the support of the singular series**: it certifies "no local obstruction" but carries no magnitude information — it equals $1$ for *every* admissible tuple, hence cannot express $\mathfrak{S}_{\{0,2\}} \approx 1.32$, the quantity the headline brackets concern. **No theorem in the artifact relates the surrogate to $\mathfrak{S}$.** The theorems proved about it (§5.4) are its positivity characterization under admissibility (forward implication only), and we use "singular series" in headings only as an abbreviation of "surrogate singular series".

### 2.3 The twin prime constant and its conventions

Literature convention is split. Some authors (e.g. [8], [9]) define the twin prime constant as $\Pi_2 = \prod_{p\ge3}(1 - (p-1)^{-2}) \approx 0.6601618\ldots$ and state the conjectural asymptotic with a leading $2\Pi_2$; others absorb the $2$ into the constant. This artifact adopts the *normalized* convention
$$C_2 \;:=\; 2\,\Pi_2 \;=\; 2\prod_{p \ge 3}\left(1 - \frac{1}{(p-1)^2}\right) \;\approx\; 1.3203236316980\ldots\;,$$
matching its public `noncomputable def twinPrimeConstant` (§5.3) and its docstring; with this convention $\mathfrak{S}_{\{0,2\}} = C_2$ (as $k$-tuple singular series conventions in [7] fix the factor). In particular, Maynard's survey [13] adopts *precisely this normalization* as the constant $S$ of its Conjecture 2 (Quantitative Twin Prime Conjecture): $S = 2\prod_{p\ge3}\bigl(1 - (p-1)^{-2}\bigr)$, character-for-character the artifact's definition (p. 1 of the consulted copy). The project's reading notes on the survey are incorporated as Appendix C; their records of the survey's statements were verified line-by-line against the consulted copy before incorporation (editor's note, Appendix C). The artifact's Theorem E (§5.3), $\tfrac98 \le C_2 \le \tfrac32$, is therefore a machine-verified enclosure of *the constant $S$ in Maynard's Conjecture 2* — note the scope of that claim: it encloses the constant appearing in the (still open) quantitative conjecture, not the conjecture itself, and it is a rigorous inequality with rational endpoints, not a numerical estimate. The tabulated digits are cited for orientation only — every formal result here is an inequality with **rational endpoints**, independent of external computation. (Page values of $C_2$ per [8, 9]; the decimal is quoted at 13 places as tabulated — verify against the publisher at camera-ready.)

### 2.4 Infinite products in Lean: `HasProd`, `tprod`, and why convergence comes first

Mathlib defines, for $f : \iota \to \alpha$ in a topological monoid [10, module `Mathlib.Topology.Algebra.InfiniteSum.Defs`], `HasProd f a` as convergence of the **net of finite partial products** $s \mapsto \prod_{i \in s} f(i)$ along finset inclusion, and `∏' i, f i` (`tprod`) as its limit **when it exists — and as `1` otherwise**. The fallback is a trap: statements about a non-convergent family become statements about the number $1$ — a lower bound like $\prod'\! f \ge \tfrac{9}{16}$ would be *vacuously true of the wrong thing* (and an upper bound $\prod'\! f \le \tfrac34$ vacuously false), silently either way. Every bracket result in this artifact is therefore preceded by a genuine convergence proof (Theorem A), and estimates are transported from finite partial products via the antitone-net characterization `HasProd.tprod_eq`.

### 2.5 Related formalizations

Mathlib `v4.36.0` contains `tprod`, `HasProd`, the order topology's `ciInf` completeness lemmas, and the `Real.log`/`rpow` API used wholesale here; the elementary input `Nat.exists_infinite_primes` (Euclid) is used verbatim in §5.6. Against the formalization-literature benchmark, our scope is modest: the prime number theorem has been formalized in Lean twice — Eberhard–Filipi–Thomas's formulation work for the PNT in Lean [5], and Avigad–Cruz–Filipi–Kapulkin–Mainard–Viatour's self-contained synthetic proof of the PNT for arithmetic progressions [6]. Neither, nor anything in Mathlib, reaches sieve theory: no Bombieri–Vinogradov theorem, no GPY-style or Maynard weight machinery [2, 4], no bounded-gap machinery exists in the library, which is the concrete reason §5.6's "genuine theorem" cannot be stated in Lean today without importing research-level analytic number theory by hand.

---

## 3. The formalization environment

```lean
-- lakefile.lean (verbatim)
import Lake
open Lake DSL

package «twin_prime» { }

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib TwinPrime
```

| item | value |
|---|---|
| Artifact | `TwinPrime.lean`, 745 lines, `module`-headed, `namespace TwinPrime` (open at EOF) |
| SHA-256 | `f27df0c...be7ae90e` (full hash in header; compute with `sha256sum TwinPrime.lean`) |
| Toolchain | `leanprover/lean4:v4.36.0`; elan-pinned [11] |
| Mathlib | git tag `v4.36.0`, manifest rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — the official tagged checkout, *not* a dev snapshot |
| Build targets | `lake build` builds **only** the default target `lean_lib TwinPrime`; sibling files `GPYSieve.lean`, `SelbergSieveGPY.lean`, `Test.lean` are **not** built (§5.7) |
| Imports | exactly 8 lines, one module each (Lean 4 syntax); homes verified: `tprod`/`HasProd` → `Mathlib.Topology.Algebra.InfiniteSum.Defs`; FTC → `...IntervalIntegral.FundThmCalculus`; `Nat.Prime` → `Mathlib.Data.Nat.Prime.Basic` |
| Cast convention | the file writes both `(p : ℝ) - 1` and `(p - 1 : ℝ)`; these coincide only because the enclosing branches force $p \ge 2$ — the first avoids `Nat` truncated subtraction outright and is the safer pattern |
| Lint | zero warnings; zero `sorry` (verified by grep and by the warning-free build) |

---

## 4. Results at a glance (labels used throughout)

Partial census of the public surface (Appendix A is the complete list, private declarations included).

| # | label | Lean name | visibility | line | status |
|---|---|---|---|---:|---|
| 1 | Thm 1 | `isAdmissible_zero` | public | 22 | proved (was intentional stub) |
| 2 | Thm 2 | `isAdmissible_one` | public | 56 | proved (was intentional stub) |
| 3 | Thm 3 | `isAdmissible_one_const` | public | 59 | proved (was intentional stub) |
| 4 | — | `isAdmissible_twin` | public | 83 | pre-existing |
| 5 | — | `isAdmissible_shift` | public | 116 | pre-existing |
| 6 | — | `isAdmissible_shifted_twin` | public | 179 | pre-existing |
| 7 | Thm A | `hasProd_f` (+ `tprod_f_eq_iInf`) | **private** | 236, 239 | proved |
| 8 | Thm B | `tprod_f_le_34` | **private** | 242 | proved |
| 9 | Thm C | `netP_ge_916`, `tprod_f_ge_916` | **private** | 393, 481 | proved |
| 10 | Thm D | `twinPrimeConstant_pos` | public | 622 | proved (was stub) |
| 11 | Thm E | `twinPrimeConstant_approx` | public | 637 | **restated** & proved (was stub) |
| 12 | Thm F | `twinPrimeConstant_lt_two` | public | 652 | proved (was stub) |
| 13 | Thm G | `twinPrimeConstant_gt_one` | public | 661 | proved **after def amendment** (was stub) |
| 14 | Thm H | `singularSeries_pos` | public | 699 | **restated** & proved (was stub) |
| 15 | Thm I | `asymptoticPrimeGapCount_grows` | public | 718 | **restated** & proved (was stub) |
| 16 | Thm J | `log_integral_tendsto` | **private** | 575 | proved |
| 17 | Thm K | `zhangBoundedGap` | public | 742 | proved as written; audited |

The private/public split matters for consumers (§9): the headline bracket $\tfrac{9}{16} \le \Pi_2 \le \tfrac34$ is carried by **private** lemmas and is publicly available only through the shadow $\tfrac98 \le C_2 \le \tfrac32$ and through $0 < C_2$. Adding public accessors is a trivial follow-up, recorded in §9.

---

## 5. The theorems

### 5.1 Admissibility core (Theorems 1–3)

**Theorem 1 (`isAdmissible_zero`).** *For all $k$, the constant tuple $h \equiv 0$ is admissible.* For a prime $p$, the image of $\mathrm{Fin}\,k$ under $i \mapsto 0 \bmod p$ is $\varnothing$ when $k = 0$ (where admissibility is vacuous by §2.1) and $\{0\}$ when $k \ge 1$, since $0 \bmod p = 0$; hence the image has cardinality $0$ or $1 < p$ (as $p \ge 2$). *Formal route:* the $k = 0$ case proves the image empty by `Finset.ext` from $i.\mathrm{val} < 0$ refutable for $i : \mathrm{Fin}\,0$; the $k = k'+1$ case identifies the image with $\{0\}$ (`Finset.ext` + $\mathrm{simp}$ on membership) and closes with `Finset.card_singleton` and `omega` fed by `have htwo : 2 ≤ p := Nat.Prime.two_le hp`.

**Theorem 2 (`isAdmissible_one`)** is the instance $k = 1$ of Theorem 1, proved by `isAdmissible_zero 1`.

**Theorem 3 (`isAdmissible_one_const`).** *For $c \in \mathbb{Z}$, $\{c\}$ is admissible:* the image mod $p$ is the singleton $\{c \bmod p\}$, cardinality $1 < p$. $\blacksquare$

### 5.2 The Euler product machinery and the bracket

The private factor function
```lean
private noncomputable def f (p : ℕ) : ℝ :=
  if p.Prime ∧ 3 ≤ p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
```
turns $\prod_p' f(p)$ into $\Pi_2$.

**Theorem A (convergence; `hasProd_f`, `tprod_f_eq_iInf`).** `HasProd f (`\ensuremath{\bigsqcap}` s : Finset ℕ, ∏ i ∈ s, f i)`, and consequently $\prod'\!_p f(p) \;=\; \inf_{s \in \mathrm{Finset}\,\mathbb{N}}\; \prod_{i \in s} f(i)$.
*Proof structure.* For primes $p \ge 3$ put $t := (p-1)^2 \ge 4$; then $0 < 1 - t^{-1} \le 1$, and non-participating $f$-values are $1$. Hence $0 < f \le 1$ pointwise (`f_pos`, `f_le_one`), the partial-product net is **antitone** under finset inclusion (`Finset.prod_anti_set_of_le_one₀`) and bounded below by $0$ (`Finset.prod_nonneg`). Conditionally-complete order topology on $\mathbb{R}$ (`tendsto_atTop_ciInf` — plain `tendsto_atTop_iInf` is unavailable since $\mathbb{R}$ is not a `CompleteLattice`) yields net convergence to the conditional infimum, and `HasProd.tprod_eq` transfers it to `tprod`. $\blacksquare$

**Theorem B (upper bracket; `tprod_f_le_34`).** Via Theorem A, $\prod'\! f = \inf_s \prod_{i\in s} f \le \prod_{i \in \{3\}} f = f(3) = 1 - \tfrac14 = \tfrac34$ (`ciInf_le` at $s = \{3\}$). $\blacksquare$

**Theorem C (lower bracket; `netP_ge_916`, `tprod_f_ge_916`).** $\prod'\! f \ge \tfrac{9}{16}$. The formal chain, lemma by lemma (attribution follows the code, not a retelling):

1. **`bernoulli_prod`.** *For $a : \mathbb{N} \to \mathbb{R}$ with $a_i \in [0,1]$ on the finite set $s$:* $1 - \sum_{i \in s} a_i \le \prod_{i \in s} (1 - a_i)$. Finset induction; the successor step is $(1-A)(1-a) = 1 - A - a + Aa \ge 1 - A - a$ (`nlinarith`, given the product upper bound $\prod (1-a_i) \le 1$ supplied by `Finset.prod_le_one₀`).

2. **`telescoping_Icc`.** *For $n \ge 2$:* $\sum_{j=2}^{n}\bigl(\tfrac{1}{j-1} - \tfrac1j\bigr) = 1 - \tfrac1n$ — induction on $n = 2 + m$ with `Finset.sum_Icc_succ_top` and `abel`.

3. **`telescoping_bound`.** *For any finite $J$ with $2 \le j$ on $J$:* $\sum_{j \in J} \bigl(\tfrac{1}{j-1} - \tfrac1j\bigr) \le 1$. Proof: monotone transfer of $J$'s sum into the interval sum over $Icc\;2\;m$ with $m := \max' J$ (`Finset.sum_le_sum_of_subset_of_nonneg`), then Step 2 with $n = m$ and $1 - \tfrac1m \le 1$.

4. **`tail_bound`.** *For every finite $T$ of primes $p \ge 5$:* $\sum_{p \in T} \frac{1}{(p-1)^2} \le \frac14$. The map $p \mapsto j_p := \frac{p-1}{2}$ is injective (from $2 j_p = p-1 = 2 j_q$ one must conclude $p = q$ using the bounds $p, q \ge 5$; see §7, C5, for why bare `p-1 = q-1` is not enough in $\mathbb{N}$) into $\{j \ge 2\}$, $(p-1)^2 = 4 j_p^2$, and for each $j \ge 2$, $\frac{1}{j^2} \le \frac{1}{j(j-1)} = \frac{1}{j-1} - \frac1j$ (`div_le_div_iff_of_pos_left`, per-point `Finset.sum_le_sum`). Then `Finset.sum_image` (with the injectivity hypothesis pinned first) transfers the sum to Step 3 and the prefactor $\tfrac14$ gives the bound. **Note:** this is the exact formalized content — a *uniform finite-set* statement; the infinite $\sum_p (p-1)^{-2}$ is never invoked (§7, remark).

5. **`netP_ge_916`.** For any finite $s$: first reduce to the participating primes, $\prod_{p \in s} f(p) = \prod_{p \in s'} \bigl(1 - \frac{1}{(p-1)^2}\bigr)$ where $s' := s.\mathrm{filter}\,(\lambda p.\; p.\mathrm{Prime} \wedge 3 \le p)$ (the ite-collapse: pointwise `Finset.prod_congr rfl` then `← Finset.prod_filter` at :402, followed by a second `prod_congr` congruence `hfeq` at :404). Now **case-split on $3 \in s'$** (`by_cases` at :410), because the artifact's $f(3) = \tfrac34$ factor exists only if $3$ participates:
   - *$3 \in s'$:* peel it with `Finset.mul_prod_erase` and bound the tail of primes $\ge 5$ by Steps 1+4:
     $\prod_{s} f = \tfrac34 \prod_{p \in s' \setminus \{3\}} (1 - (p-1)^{-2}) \ge \tfrac34\bigl(1 - \sum_{p \in s'\setminus\{3\}} (p-1)^{-2}\bigr) \ge \tfrac34 \cdot \tfrac34 = \tfrac{9}{16}$.
   - *$3 \notin s'$:* every prime factor is $\ge 5$ and Steps 1+4 give $\prod_s f \ge 1 - \tfrac14 = \tfrac34 \ge \tfrac{9}{16}$.
Passing to the infimum (`le_ciInf`) and Theorem A give `tprod_f_ge_916`, and positivity `tprod_f_pos`. $\blacksquare$

### 5.3 The twin prime constant: definition amendment (fully disclosed) and results

**The pre-change source** (`.work/TwinPrime.lean.bak`, content at :152–162; the two-line `:= by` / `sorry` proof stubs re-flowed onto one line here) reads:

```lean
/-- The twin prime constant defined via the Euler product. -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : ℕ, if p.Prime then if p ≥ 3 then (1 : ℝ) - 1 / ((p - 1 : ℝ) ^ 2) else 1 else 1

/-- The twin prime constant is positive. -/
theorem twinPrimeConstant_pos : 0 < twinPrimeConstant := by sorry

/-- The twin prime constant is approximately 1.32032. -/
theorem twinPrimeConstant_approx : 0 < twinPrimeConstant := by sorry
```

Under that definition the value is $\Pi_2 \approx 0.6602$, and the stub `twinPrimeConstant_gt_one : 1 < twinPrimeConstant` is **false**. Note the documentation was self-inconsistent at the baseline: the `approx` stub's docstring advertised "approximately 1.32032" — the *normalized* value — paired with a statement (`0 < twinPrimeConstant`) that neither expresses an approximation nor matches the def's actual magnitude; while the def's own docstring claims nothing numerical.

**The amendment.** The public definition now reads (`TwinPrime.lean:604–610`, docstring verbatim):

```lean
/-- The twin prime constant, defined via the Euler product with the standard
normalization `C₂ = 2 * ∏ (over primes p ≥ 3) of (1 - 1/(p-1)²)`, so that
`C₂ ≈ 1.32032` as tabulated. (The factor 2 is part of the standard
definition; without it the product below equals `C₂ / 2 ≈ 0.66016`.) -/
noncomputable def twinPrimeConstant : ℝ :=
  2 * ∏' p : ℕ, if p.Prime then if p ≥ 3 then (1 : ℝ) - 1 / ((p - 1 : ℝ) ^ 2) else 1 else 1
```

**Why amendment over restatement.** Restating `gt_one` as $\tfrac12 < \texttt{twinPrimeConstant}$ (true of $\Pi_2$) was the alternative. We rejected it because (i) the name and docstring at stake are *the twin prime constant*, whose standard tabulated value (with the factor 2; §2.3) is exactly what the project's documentation advertised, and (ii) downstream Hardy–Littlewood-style asymptotics pair $\mathfrak{S}_{\{0,2\}}$ with $C_2 = 2\Pi_2$, so the normalized object is the useful public API. A rename of the unnormalized def (e.g. `twinPrimePi2`) is the other honest option; amending in place was chosen to keep the artifact's public name set stable. **Consumers must treat pre-amendment references as re-semanticked by a factor 2.** A bridge lemma (`euler_prod_eq_f`, line 611, proved by `tprod_congr` over the doubly-nested `ite`) identifies the definitional product with $\prod'\! f$, transferring Theorems A–C.

**Theorem D (`twinPrimeConstant_pos`).** $C_2 = 2\prod'\! f \ge 2 \cdot \tfrac{9}{16} > 0$. $\blacksquare$

**Theorem E (`twinPrimeConstant_approx`; restated).** $\tfrac98 \le C_2 \le \tfrac32$, i.e. $[1.125,\; 1.5] \ni 1.32032\ldots$ ($\Pi_2 \in [\tfrac{9}{16}, \tfrac34] = [0.5625, 0.75] \ni 0.66016\ldots$). The original statement was `0 < twinPrimeConstant` — verbatim the content of Theorem D and unable to bear its "approximately 1.32032" docstring; the restated form is the honest machine-checked content, obtained by multiplying Theorems B and C by 2 (`mul_le_mul_left`, `heq` in both directions). The theorem *name* remains `…_approx` though it proves a bracket; renaming to `…_bracket` is recorded in §9 as a recommended follow-up. $\blacksquare$

**Theorem F (`twinPrimeConstant_lt_two`).** $C_2 \le \tfrac32 < 2$. $\blacksquare$

**Theorem G (`twinPrimeConstant_gt_one`).** $C_2 \ge 2 \cdot \tfrac{9}{16} = \tfrac98 > 1$. False under the pre-amendment definition; the amendment is the reason it becomes provable. $\blacksquare$

### 5.4 The surrogate singular series: false-as-stated, counterexample, repaired form

The per-prime factor and product are `singularSeriesAtPrime` (`:675`) and `singularSeries` (`:690`), the 0/1 model of §2.2.

**Audit.** The original `singularSeries_pos : ∀ k h, 0 < singularSeries k h` is **false**: take $k = 2$, $h = \langle 0, 1\rangle$. At $p = 2$ the residues $\{0 \bmod 2,\; 1 \bmod 2\} = \{0,1\}$ have cardinality $2 = p$, the $p = 2$ factor is $0$, the product is $0$, and $0 < 0$ fails.

**Theorem H (`singularSeries_pos`; restated).** *If $h : \mathrm{Fin}\,k \to \mathbb{Z}$ is admissible, then $0 < \texttt{singularSeries}\;k\;h$.* Indeed under `IsAdmissible k h` every factor is $1$ — for prime $p$, admissibility is $\nu_h(p) < p$, so the zero branch $\nu_h(p) = p$ is excluded; non-primes are $1$ by definition — hence the product equals $\prod'\! 1 = 1$ (`tprod_congr` + `tprod_one`), and $0 < 1$. Positivity **follows from** admissibility; the converse holds on inspection of the definition and is easy (at $k = 0$ both sides are trivially true, since the empty tuple is admissible and the series is $1$), but is **not formalized here**. $\blacksquare$

### 5.5 The asymptotic count and divergence of the log-power integral

```lean
noncomputable def asymptoticPrimeGapCount (k : ℕ) (h : Fin k → ℤ) (x : ℝ) : ℝ :=
  singularSeries k h * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ k
```

**Audit.** Without admissibility, divergence is false: §5.4's $h = \langle 0, 1\rangle$ makes the surrogate $0$ and the count identically $0$.

**Theorem I (`asymptoticPrimeGapCount_grows`; restated).** *If $h$ is admissible, then $x \mapsto \texttt{asymptoticPrimeGapCount}\;k\;h\;x$ tends to $+\infty$ as $x \to \infty$.* Under Theorem H the factor is $1$, reducing the claim to Theorem J. $\blacksquare$

**Theorem J (divergence; `log_integral_tendsto`).** *For every $k \in \mathbb{N}$:* $\mathrm{Tendsto}\,\bigl(x \mapsto \int_2^x (\log t)^{-k}\,dt\bigr)\;\texttt{atTop}\;\texttt{atTop}$.
*Proof.* For $k = 0$ the integrand is $1$ and $\int_2^x 1\,dt = x - 2$. For $k \ge 1$: `log_pow_le` proves
$$\log t \;\le\; k\, t^{1/k} \quad (t \ge 2) \quad\Longrightarrow\quad (\log t)^k \;\le\; k^k\, t$$
from $\log y \le y - 1$ at $y = t^{1/k}$ with the `Real.log_rpow`/`Real.rpow_mul` bookkeeping ($t > 0$ from $t \ge 2$). Pointwise comparison of integrands transfers through `intervalIntegral.integral_mono_on` (this tree's signature: `hab hf hg (h : ∀ x ∈ Icc a b, f x ≤ g x)` with the section-variable prefix; the call site supplies four explicit arguments — the shape that broke naïve applications). The elementary FTC bridge `integral_eq_sub_of_hasDerivAt` (this tree's two-hypothesis form, derivative fact required on `Set.uIcc`) gives $\int_2^x \frac{dt}{t} = \log x - \log 2 = \log\frac{x}{2}$ (`Real.log_div`, numerator-nonzero argument first), yielding the explicit estimate
$$\int_2^x \frac{dt}{(\log t)^k} \;\ge\; \frac{1}{k^k}\,\log\frac{x}{2} \qquad (x \ge 2)$$
(`integral_log_pow_ge`), and the squeeze to `atTop` is written directly in this tree's $\exists$-form of `Filter.tendsto_atTop_atTop`: a threshold comes from `Real.tendsto_log_atTop` composed with $x \mapsto x/2$, extracted as a witness $i$ (with `max i 2` guarding the domain and `max_le_iff` discharging it), and the cast mismatch is transported by `convert … using 1; simp only [Nat.cast_add, Nat.cast_one]`; the $k = 0$ branch evaluates the integral directly via `integral_const`. $\blacksquare$

### 5.6 `zhangBoundedGap`: proved as written, audited as vacuous

**The stated theorem (verbatim, Lean):**
`∃ N : ℕ, ∃ᶠ p in Filter.atTop, ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q - p ≤ N`

**Theorem K (proved).** Take $N = 1$. For any threshold $a$, `Nat.exists_infinite_primes (a + 2)` (Mathlib's Euclid) yields a prime $q \ge a + 2$; put $p := q - 1 \ge a + 1$. Then $p < q$, $q - p = 1 \le N$, and $p \ge a$ — which is exactly `Filter.frequently_atTop.mpr`'s witness obligation. $\blacksquare$

**Audit.** As written the statement omits the two conjuncts that make bounded gaps a theorem: $p$ is not required to be prime, and $q$ need not be the prime *after* $p$. Its truth is thus a two-line corollary of the infinitude of primes — no sieve input, and the proof above exhibits precisely that weakness (this observation is *about* the statement; it is not itself a formalized metamathematical claim). The genuine statements are, for orientation:

- *twin prime conjecture (open):* there are frequently (`atTop`) primes $p$ with $p+2$ prime — in Lean notation, `∃ᶠ p in atTop, Nat.Prime p ∧ Nat.Prime (p + 2)`;
- *bounded gaps (Zhang [3]; Maynard [4] with the joint optimization [12], $N = 246$ as stated in [13, Thm 6]):* some $N \in \mathbb{N}$ satisfies `∃ᶠ p in atTop, ∃ q, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ q - p ≤ N` with $p, q$ understood as consecutive primes in the standard $\liminf_{n} (p_{n+1} - p_n) \le N$ formulation.

Mathlib `v4.36.0` provides neither sieve weights nor equidistribution inputs (§2.5), so no Lean surrogate of the genuine theorem can be stated here; the artifact retains the trivial statement *proved*, with a docstring recording this audit verbatim.

### 5.7 Adjacent artifacts and divergent conventions (scope disclosure)

The project tree contains two further Lean files that `lake build` **does not compile** (lakefile target is only `lean_lib TwinPrime`): `GPYSieve.lean` (97 `sorry`; declares its **own** `IsAdmissible` *and* a second, conflicting `twinPrimeConstant` at line 810, written with a structurally different product — `→`-shaped `Prop` factors rather than the artifact's ites; being outside every build target, its exact elaboration behavior is unverified rather than known-malformed) and `SelbergSieveGPY.lean` (16 `sorry`). This report concerns only `TwinPrime.lean`. Readers must know that the artifact's amended $C_2$ **now disagrees by convention with `GPYSieve.lean`'s**, and that unifying these is an explicit open item, not an oversight hidden in this text.

---

## 6. Proof architecture

```text
Layer 0 (admissibility):  isAdmissible_{zero,one,one_const}
                          {isAdmissible_twin, isAdmissible_shift} → isAdmissible_shifted_twin
                          (feeds Thms H and I via the `hadm` argument)
Layer 1 (elementary):     bernoulli_prod      telescoping_Icc → telescoping_bound
                          → tail_bound
Layer 2 (products):       f_pos, f_le_one → netP_anti, netP_bddBelow → hasProd_f
                          → tprod_f_eq_iInf ; netP_ge_916 (needs tail_bound)
                          → tprod_f_{le_34, ge_916, pos}
Layer 3 (results):        euler_prod_eq_f → twinPrimeConstant_{pos,approx,lt_two,gt_one}
                          singularSeriesAtPrime_eq_one → singularSeries_pos
                          log_pow_le → integral_log_pow_ge → log_integral_tendsto
                                             ↘ asymptoticPrimeGapCount_grows
                          zhangBoundedGap  (independent: Nat.exists_infinite_primes)
```
Arrows mean "is used by" (dependencies point upward, Layer 0 → Layer 3). Formalization decisions worth naming:

* **Convergence by monotone nets, not series tests** — the shortest route through this tree's `HasProd` API (§2.4's fallback trap demands it).
* **The `filter`/`erase` split at $p = 3$** in `netP_ge_916` uses `Finset.mul_prod_erase` after the ite-collapse congruence, avoiding `insert`-shape unification traps (§7.2, A13).
* **Arithmetic certificates are usually lifted into fully-typed `have`s** (e.g. `tail_bound`, `netP_ge_916`, `log_pow_le`) because tactics placed inside proof-term arguments elaborate against unresolved metavariables; some inline certificates remain where they demonstrably worked (e.g. `f_pos` uses `(inv_le_inv₀ (by nlinarith) (by norm_num))`).

---

## 7. Engineering observations for Lean 4 / Mathlib v4.36.0

This section records what actually tripped the development, **classified** rather than blamed on "drift" — the pinned Mathlib *is* the official tag `v4.36.0` (manifest rev `fc4f59e5…`). Evidence convention: **src** = located in the bundled checkout `.lake/packages/mathlib/` at the cited file:line (grep-re-runnable); **probe** = reproduced live on 2026-11-27 in `.work/err_probes.lean` (captured output `.work/err_probes_out_20261127.txt`) or the packaging probes `.work/axcheck{,2,3}.lean` (captured output `.work/axcheck_outs_20261127.txt`); **err** = author observation during development, not separately reproducible. The project's git repository has zero commits, so these `.work` files *are* the evidence record.

### 7.1 Lean 4 core facts (import-independent)

| # | observation | evidence | consequence used |
|---|---|---|---|
| C1 | one module per `import` line (no Lean-3-style multi-module lines) | src (Lean 4 syntax) | 8 single-module import lines |
| C2 | declaration-modifier order is parse-enforced: `noncomputable private def` fails with "unexpected token 'private'", `private noncomputable def` parses | probe P2 | applied file-wide |
| C3 | division on `ℝ` is noncomputable ⇒ any `def` using it needs `noncomputable` | src (kernel error class) | all `ℝ`-valued defs marked |
| C4 | in a nested-ite `show` over `tprod`, a trailing `> 0` ended up elaborated *inside* the product body, provoking absurd class goals (`CommMonoid Prop`). Caveat: minimal probe P5 shows plain `∏' p : ℕ, (ℝ-valued ite) > 0` parses with `>` **outside** (elaborates to type `Prop` cleanly) — the absorption is context-dependent, not a bare scope rule | err (P5 partial) | always parenthesize `tprod` operands in relational goals |
| C5 | $\mathbb{N}$-truncated subtraction: $0 - 1 = 1 - 1 = 0$, so $p - 1 = q - 1 \not\Rightarrow p = q$; `omega` is sound and must fail | src (semantics) | carry $5 \le p, 5 \le q$ in `tail_bound`'s injectivity |
| C6 | `omega` rejects hypothesis-list syntax: `omega [h]` yields "could not prove the goal" *then* "unexpected token '['"; call bare after `have`-ing linear bounds | probe P1 | applied in §5.1 proofs |
| C7 | `linarith` treats `min`/`max` as opaque atoms; `omega` **can** see through them (probe P3: `min 2 x = 2 ⊢ 2 ≤ x` — omega ✓, linarith ✗) | probe P3 | rewrite `min 2 x` via `min_eq_left` before `linarith` (as `integral_log_pow_ge` does) |
| C8 | `↑(m+1)` and `↑m + 1` (variable `m`) are provably equal (`Nat.cast_add`) but **not defeq** — `rfl` is rejected; route via `simp only [Nat.cast_add, Nat.cast_one]` or `convert … using 1` | probe P4 | used at `integral_log_pow_ge`'s final step |

### 7.2 Mathlib v4.36.0 API facts (current-tree signatures/names; src-verified where noted)

| # | observation (verified vs bundled tree) | resolution adopted |
|---|---|---|
| A1 | `Finset.mem_erase : a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s` — conjunct order opposite older docs (src `Data/Finset/Erase.lean:56`) | destructure `⟨hne, hmem⟩` |
| A2 | `Finset.not_mem_erase` absent from the tree; `Finset.mul_prod_erase` present (src `Algebra/BigOperators/Group/Finset/Basic.lean:773`) | membership avoided entirely |
| A3 | `Finset.mem_filter` exposes `(a ∈ s, P a)` with $P$ itself an `∧` | double destructure |
| A4 | `Finset.prod_filter` takes `[DecidablePred p]`, no hypothesis slot (same file, :333) | ite-collapse congruence + `← prod_filter` |
| A5 | `div_le_div_iff` (all-positive hypothesis form) absent from the tree; `div_le_div_iff_of_pos_left` present (src `Algebra/Order/GroupWithZero/Basic.lean:1277`) | used with positive left prefactor |
| A6 | `Real.log_ne_zero_of_pos_of_one_lt` absent (src: no grep hit in bundled tree) | `ne_of_gt (Real.log_pos …)` + `pow_ne_zero` |
| A7 | `Finset.prod_le_one` exists but demands a `MulLeftMono` instance that does not synthesize over $\mathbb{R}$ in this configuration (src `Algebra/Order/BigOperators/Group/Finset.lean:175`); the GroupWithZero variant `Finset.prod_le_one₀` does (src `…/GroupWithZero/Finset.lean:142`) | `prod_le_one₀` throughout (corrects an earlier draft's "absent" claim) |
| A8 | `Real.rpow_natCast` (camelCase) is the current name; `Real.rpow_nat_cast` no longer exists | `← Real.rpow_natCast` |
| A9 | `Finset.sum_image`/`prod_image` take `Set.InjOn` as the first explicit argument with `f` auto-bound | pinned `f :=` exact terms, e.g. `(Finset.sum_image (f := …) hinj).symm` |
| A10 | interval-integral API: pointwise comparison is `intervalIntegral.integral_mono_on` with section variables and the pointwise hypothesis beside `hab hf hg` (src `Analysis/…/IntervalIntegral/Basic.lean:1435`); `integral_eq_sub_of_hasDerivAt` is a two-hypothesis lemma requiring the derivative fact over `Set.uIcc` (src `…/IntervalIntegral/FundThmCalculus.lean:1148`) | §5.5's FTC bridge built to those shapes |
| A11 | err (dev observation, not re-probed): `Filter.tendsto_atTop_atTop`'s proof content here behaved as the $\exists\,i,\ \forall a \ge i,\ b \le f(a)$ form (dot-accessors worked on it; the `∀ᶠ` rewriting path did not) | §5.5's squeeze written directly in that form |
| A12 | module homes differ from older docs: tprod/`HasProd` live in `Mathlib.Topology.Algebra.InfiniteSum.Defs`; `Mathlib.Analysis.NormedGroup.InfiniteSum.Basic` is not a module in this tree; `Nat.Prime` lemmas come from `Mathlib.Data.Nat.Prime.Basic` | import block chosen accordingly |
| A13 | err (dev observation; mechanism not chased further): `(Finset.prod_insert hi).symm` fails to unify the auto-bound `f` from expected-type propagation in this file's context; pinning `f := fun j : ℕ => (1 - a j)` fixes it | pinned form used |
| A14 | probe (P6): a file with one `sorry` theorem emits the build warning `declaration uses sorry` **and simultaneously** prints "Declarations are sorry-free!" from `#print sorries` | sorry accounting done via build transcript only |

### 7.3 Import-scope effects (not API changes)

* `intervalIntegral.integral_one_div_of_pos` **exists** in the pinned tree (`Analysis/SpecialFunctions/Integrals/Basic.lean:229`) but its module is outside the artifact's 8-line import closure; the hand-built FTC bridge (§5.5) is a choice, not a library gap.
* The dev file `.work/twconst_work.lean` uses `import Mathlib` (root, transitively complete) while the shipped artifact uses the 8 precise modules — a line-number-discipline measure from the sorry-pinning phase (§8.4); the §7.2 facts are import-independent.

### 7.4 A packaging observation (unresolved)

With a bare `module` header **plus** an explicit `namespace TwinPrime` of the same name, `import TwinPrime` from a sibling file loads without error, yet no tested name form resolves — bare (`IsAdmissible`), module-qualified (`TwinPrime.IsAdmissible`, `TwinPrime.twinPrimeConstant_pos`), and namespace-doubled (`TwinPrime.TwinPrime.IsAdmissible`) — all `unknownIdentifier` (probe files `.work/axcheck*.lean`; captured 2026-11-27 outputs in `.work/axcheck_outs_20261127.txt`). Auditing an in-namespace scratch copy instead, `#print axioms` reports the internally qualified name `…axdump2.0.TwinPrime.…` — i.e. the auto-namespacing of a bare `module` plus the numeral segment produce externally unaddressable names. No working cross-file resolution was found; all audits in this report are therefore done *inside* a copy of the file (Appendix B). For any follow-on work: name the module header explicitly or drop the redundant `namespace`, then verify cross-file accessibility. (This observation, unlike the C/A tables, explains why Appendix B has the shape it does.)

---

## 8. Verification and reproducibility

### 8.1 Commands

```bash
cd lean_projects/twin_prime
elan run leanprover/lean4:v4.36.0 lake env lean TwinPrime.lean   # single-file check
elan run leanprover/lean4:v4.36.0 lake build                     # full build
grep -c sorry TwinPrime.lean                                     # → 0
sha256sum TwinPrime.lean                                         # header hash
elan run leanprover/lean4:v4.36.0 lake env lean .work/err_probes.lean   # re-run §7 probes
elan run leanprover/lean4:v4.36.0 lake env lean .work/axcheck.lean      # re-run §7.4 probe
```

### 8.2 Build transcript (genuine stdout; complete 7-line capture in `.work/build_transcript_full_20261127.txt`)

The capture has warm cache (Mathlib oleans present in `.lake/`; only the TwinPrime module's olean/ir were deleted first), so the 1.6 s covers the artifact module alone and lake's job count (7080) counts the dependency graph, not a from-scratch rebuild. The elan toolchain was fetched into a scratch `HOME` during the run — hence the two `info:` lines, quoted as-is below. The artifact hash is re-stated inside the transcript to prove the input is the one under audit. Full file contents:

```text
# cold recompile transcript, 2026-11-27T04:30:46-08:00, artifact:
f27df0cac226c1a7f16a5057d2d7f6f49b5f22b2018aab10acf7c877be7ae90e  TwinPrime.lean
info: downloading https://releases.lean-lang.org/lean4/v4.36.0/lean-4.36.0-linux.tar.zst
info: installing /tmp/.elan/toolchains/leanprover--lean4---v4.36.0
✔ [7078/7080] Built TwinPrime (1.6s)
Build completed successfully (7080 jobs).
exit_code=0
```

(A `TOTAL_LINES=7` harness footer also sits in the file after `exit_code=0`.) Zero `warning:` lines appear anywhere in the capture (grep-verified), and `grep -c sorry TwinPrime.lean` returns 0.

### 8.3 Axiom audit

`#print axioms` for all 13 public theorems returns uniformly:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

— the standard foundation of Lean's mathematics. `Classical.choice` enters through Mathlib's analysis/order infrastructure and `classical` blocks in this file (e.g. in `netP_ge_916`), not through any artifact-local axiom. Whether the bracket theorems are provable *without* choice (e.g. a constructive value for the `ciInf` of a bounded-below antitone net) is left open.

### 8.4 Sorry-policy history

| stage | sorry sites | build outcome |
|---|---|---|
| commissioned baseline | 10 (pinned 22/26/30 + tail 158–202) | green, 10 warnings |
| after tail elimination | 3, exactly at pinned 22/26/30 | green, 3 warnings |
| after authorized course correction | **0** | **green, 0 warnings** |

The middle row's constraint — warnings exactly at the pinned declaration lines — motivated the import-block re-partition discipline (§7.1 C1; no declaration line numbers shifted).

---

## 9. Limitations, overclaims guarded, and naming hygiene

1. **The conjecture is untouched.** The artifact formalizes definitions, estimates, and elementary divergence only.
2. **The surrogate singular series carries no magnitudes** (§2.2); no theorem links it to $\mathfrak{S}$, and its name is an overload of the classical term (see item 6).
3. **The public bracket is $\tfrac98 \le C_2 \le \tfrac32$**; the tighter $\Pi_2$-bracket is private (see item 7).
4. **`zhangBoundedGap` is the trivial statement**, proved as such, with the audit in its docstring and §5.6; it is emphatically not Zhang's theorem.
5. **`twinPrimeConstant` was re-semanticked by a factor 2** (§5.3): downstream code must be re-audited; `GPYSieve.lean`'s divergent def (§5.7) is a live instance. Also `IsAdmissible 0 h` is vacuously true — the empty tuple is "admissible" under the definition, and downstream readers should know.
6. **Naming hygiene:** `twinPrimeConstant_approx` proves a bracket, not an approximation; `singularSeries*` name a 0/1 obstruction indicator. We kept names stable (minimal-diff discipline) and recommend, in a follow-up revision: `twinPrimeConstant_bracket`, `localObstructionSeries*` (or similar), plus a reconciliation PR against `GPYSieve.lean`.
7. **Public-accessor gap:** `tprod_f_{ge_916, le_34}` and `log_integral_tendsto` are private; exposing them is a one-line-each follow-up.
8. **Digits of $C_2$** are cited from [8, 9] for orientation; all formal results are rational-endpoint inequalities independent of them. Tightening the bracket (say to $[1.32, 1.33]$) is future work: head primes by computation + the now-formalized tail machinery.

---

## 10. Conclusions

Against the mandate — convert every tail stub into a theorem or an honest restatement, silently mutating nothing — the artifact is complete: **ten `sorry`s discharged (last three per explicit authorization), green zero-warning build, 13 public theorems on the three standard axioms.** The mathematical core is the self-contained rational bracket for the twin prime Euler product and the log-integral divergence, both carried by elementary machinery formalized here end-to-end. One named corollary of the bracket: under the normalization of Maynard's survey [13], whose Conjecture 2 constant is definitionally the artifact's $C_2$, the artifact's Theorem E machine-verifies the enclosure $\tfrac98 \le S \le \tfrac32$ of the constant in the quantitative twin prime conjecture — the constant, not the conjecture, which remains open (§2.3). The project's reading notes on the survey (`analysis/maynard_analysis.md`) are incorporated as Appendix C, following a line-by-line check of their numerical records against the consulted copy. The audit layer is, in our judgment, as valuable as the proofs: three stubs were false as stated, one was a duplicate, one rested on a definition that contradicted its own advertised constant, and one "Zhang theorem" proved to be Euclid in a trench coat. Natural next steps, in priority order: public accessors for the private brackets; rename/discipline pass over §9's names; reconcile with `GPYSieve.lean`; replace the 0/1 surrogate with the true singular-series product (the `HasProd` framework built here applies nearly verbatim); then, past this project's scope, Bombieri–Vinogradov-scale analysis.

---

## References

1. G. H. Hardy and J. E. Littlewood, *Some problems of 'Partitio numerorum'; III: On the expression of a number as a sum of primes*, Trans. Amer. Math. Soc. **22** (1921), 1–55. Cited: §1.1.
2. D. A. Goldston, J. Pintz, and C. Y. Yildirim, *Primes in tuples I*, Ann. of Math. **170** (2009), 819–862. Cited: §2.5 (sieve context).
3. Y. Zhang, *Bounded gaps between primes*, Ann. of Math. **179** (2014), 1127–1174. Cited: §1.1, §5.6.
4. J. Maynard, *Small gaps between primes*, Ann. of Math. **181** (2015), 383–413. Cited: §1.1, §5.6 (method behind 246; the joint numerical optimization is [12], and the resulting 246 bound is stated in [13]).
5. V. Eberhard, G. Filipi, and S. Thomas, *Formulating the prime number theorem in Lean* (ITP 2024). Cited: §2.5.
6. J. Avigad, E. Cruz, G. Filipi, K. Kapulkin, J. Mainard, A. Viatour (author list to verify), *A synthetic self-contained proof of the prime number theorem for arithmetic progressions* (2024). Cited: §2.5.
7. H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*, Cambridge Univ. Press, 2007. Cited: §1.1, §2.3 (singular series conventions).
8. R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004, Ch. A1 (twin primes; constant tabulated). Cited: §2.3.
9. C. K. Caldwell, *The Prime Pages*, entry "Twin Prime Constant" (`primes.utm.edu`). Cited: §2.3 (tabulated digits; page name to verify).
10. The Mathlib Community, *Mathlib4*, git tag `v4.36.0`, rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; API docs at `leanprover-community.github.io/mathlib4_docs`. Cited: §2.4, §3, §7.
11. The Lean Community, *Lean 4* theorem prover, toolchain `leanprover/lean4:v4.36.0`, `lean-lang.org`. Cited: §3.
12. D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many primes*, Res. Math. Sci. **1** (2014), Art. 12, 83 pp. (the Polymath8b joint optimization that fixes the numerical bound at 246; citation verified against the bibliography of [13, ref. 59]). Cited: §1.1, §5.6.
13. J. Maynard, *On the Twin Prime Conjecture*, arXiv:1910.14674v1 [math.NT], 2019 — survey; Theorem 6 states the 246 bound as "infinitely many pairs $(p_1, p_2)$ of distinct primes with $|p_1 - p_2| \le 246$", and Conjecture 2's constant $S = 2\prod_{p\ge3}(1-(p-1)^{-2})$ coincides with the artifact's $C_2$ (§2.3). Copy consulted: `on_the_twin_prime_conjecture_1910.14674v1.pdf` in the project root. Cited: §1.1, §2.3, §5.6, §10, App. C.

*(References are for mathematical context and conventions; no external computational input feeds any formal result. Volume/page/author details are quoted from memory of the literature and flagged where to re-verify.)*

---

## Appendix A — Declaration inventory (convention: **start line** of each declaration)

Public defs: `IsAdmissible` (18), `twinPrimeConstant` (608), `singularSeriesAtPrime` (675), `singularSeries` (690), `asymptoticPrimeGapCount` (708).

| start | declaration | visibility |
|---:|---|---|
| 22 | `isAdmissible_zero` | public theorem |
| 56 | `isAdmissible_one` | public theorem |
| 59 | `isAdmissible_one_const` | public theorem |
| 83 | `isAdmissible_twin` | public theorem |
| 116 | `isAdmissible_shift` | public theorem |
| 179 | `isAdmissible_shifted_twin` | public theorem |
| 199 | `f` | private def |
| 202 | `f_pos` | private lemma |
| 217 | `f_le_one` | private lemma |
| 226 | `netP_anti` | private lemma |
| 230 | `netP_bddBelow` | private lemma |
| 236 | `hasProd_f` | private lemma (Thm A) |
| 239 | `tprod_f_eq_iInf` | private lemma (Thm A) |
| 242 | `tprod_f_le_34` | private lemma (Thm B) |
| 251 | `aq` | private def |
| 254 | `bernoulli_prod` | private lemma |
| 276 | `telescoping_Icc` | private lemma |
| 294 | `telescoping_bound` | private lemma |
| 319 | `tail_bound` | private lemma |
| 393 | `netP_ge_916` | private lemma (Thm C) |
| 481 | `tprod_f_ge_916` | private lemma (Thm C) |
| 486 | `tprod_f_pos` | private lemma (corollary of Thm C) |
| 491 | `log_pow_le` | private lemma |
| 519 | `integral_log_pow_ge` | private lemma |
| 575 | `log_integral_tendsto` | private lemma (Thm J) |
| 611 | `euler_prod_eq_f` | private lemma |
| 622 | `twinPrimeConstant_pos` | public theorem (Thm D) |
| 637 | `twinPrimeConstant_approx` | public theorem (Thm E) |
| 652 | `twinPrimeConstant_lt_two` | public theorem (Thm F) |
| 661 | `twinPrimeConstant_gt_one` | public theorem (Thm G) |
| 681 | `singularSeriesAtPrime_eq_one` | private lemma |
| 699 | `singularSeries_pos` | public theorem (Thm H) |
| 718 | `asymptoticPrimeGapCount_grows` | public theorem (Thm I) |
| 742 | `zhangBoundedGap` | public theorem (Thm K) |

## Appendix B — Reproducing the axiom audit (exact recipe)

```bash
cp TwinPrime.lean .work/axdump2.lean
cat >> .work/axdump2.lean <<'EOF'
#print axioms isAdmissible_zero
#print axioms isAdmissible_one
#print axioms isAdmissible_one_const
#print axioms isAdmissible_twin
#print axioms isAdmissible_shift
#print axioms isAdmissible_shifted_twin
#print axioms twinPrimeConstant_pos
#print axioms twinPrimeConstant_approx
#print axioms twinPrimeConstant_lt_two
#print axioms twinPrimeConstant_gt_one
#print axioms singularSeries_pos
#print axioms asymptoticPrimeGapCount_grows
#print axioms zhangBoundedGap
EOF
elan run leanprover/lean4:v4.36.0 lake env lean .work/axdump2.lean
# output (13×):
#   '...TwinPrime.<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The copy-in-namespace form is required by the packaging observation §7.4. A re-verification script for §7's source claims (16 micro-files, one claim each, compiled under `import Mathlib` and under the artifact's import block) is a recorded follow-up, not yet executed; each §7.2 "src" row already cites the bundled file:line to `grep`.

## Appendix C — Reading notes on the Maynard survey (arXiv:1910.14674v1)

*Editor's note (provenance and scope, per the §7 evidence convention).* What follows is the project's reading-notes file `analysis/maynard_analysis.md`, incorporated **verbatim** — headings demoted two levels for nesting; no wording, formula, or number altered. These are secondary reading notes (the project author's own digest of the survey), *not* part of this report's audit layer: the src/probe/err discipline of §7 governs §§4–7 and the appendices that report it, not a quoted digest. Before incorporation the notes were cross-checked against the consulted copy [13], and the following were confirmed: the numbering of Conjectures 1, 2, and 4, of Theorems 1, 3–6, 8, 9, 12, and 15, and of Corollary 2; Theorem 5's bound as `$|p_1 - p_2| \le 70\,000\,000$`; Theorem 6's as `$|p_1 - p_2| \le 246$`; the survey's own derivation ending at `$|p - q| \le 270$` with the $k = 54$ construction, the 246 attributed there to the joint refinement [12]; Conjecture 2's constant `$S \approx 1.32$`, matching §2.3 and the artifact's $C_2$; Brun's constant "≈ 1.902"; and the optimal-shift 54-set ending "…, 264, 266, 270", verbatim. Not independently re-verified: fine numerical points inside the notes' prose paraphrases (e.g., the displayed short-interval rate under their Theorem 9, the "factor of ~2" at the GPY weight, the "$k > 3{,}500{,}000$" remark) — reproduced as read. Two reading guides: the notes' §2.2 definition of admissibility (no fixed prime divisor of $\prod_i L_i(n)$) is the product form, equivalent to the residue-count form $\nu_{\mathcal{H}}(p) < p$ of §2.1; and nothing in the notes or this appendix alters the scope stated in §1.1 and §10 — the project touches the survey at its Conjecture 2 *constant* only, not at Theorem 6.

### Maynard's Paper: Reading Notes (arXiv:1910.14674v1)

#### Section 1: Introduction

##### The Twin Prime Conjecture (Conjecture 1)
There are infinitely many pairs of primes which differ by 2.

##### Quantitative Twin Prime Conjecture (Conjecture 2)
The number of twin primes up to x is asymptotically:
$$\pi_2(x) = S \int_2^x \frac{dt}{2 \log^2 t} + O(x^{1/2+\epsilon})$$

where
$$S = 2 \prod_{p \geq 3} \left(1 - \frac{1}{(p-1)^2}\right) \approx 1.32$$

This constant S is the "twin prime constant."

##### Key Numerical Evidence
The table in Section 1.1 shows that for x up to 10^15, the approximation is exceptionally close, with the error being O(x^{1/2}).

##### Cramér's Model (Section 1.2)
A heuristic argument based on random models of primes:
- Probability n is prime ≈ 1/log x
- Probability both n and n+2 are prime ≈ 1/(log x)^2
- Correction factor accounts for the fact that twin primes cannot both be multiples of any small prime p

##### Circle Method Heuristic (Section 1.3)
Expresses twin prime count as an integral:
$$\pi_2(x) = \int_0^1 \left(\sum_{p \leq x+2} e^{2\pi i p \theta}\right)^2 e^{-4\pi i \theta} d\theta$$

The difficulty is showing cancellation for θ not close to rationals with small denominators.

#### Section 2: Sieve Methods

##### 2.1 Early Results from Sieve Methods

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

##### 2.2 Bounded Gaps Between Primes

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

##### Admissibility

A set of linear functions L = {L1, ..., Lk} is **admissible** if the product ∏ Li(n) has no fixed prime divisor. That is, for every prime p, there exists an integer np such that ∏ Li(np) is coprime to p.

##### 2.3 Chowla's Conjecture

**Conjecture 4 (Weak form of Chowla's Conjecture):**
$$\sum_{n \leq x} \lambda(n)\lambda(n+2) = o(x)$$

where λ(n) is the Liouville function (λ(n) = (-1)^ω(n)).

**Theorem 8 (Tao, 2016):** Logarithmically averaged Chowla conjecture holds.

**Theorem 9 (Matomäki-Radziwill, 2016):** For almost all short intervals [x, x+h] ⊆ [Y, 2Y]:
$$\sum_{n \in [x, x+h]} \lambda(n) = O\left(h (\log h)^{1/10}\right)$$

#### Section 3: The GPY Method

##### Key Steps (for a set {L1, ..., Lk} of linear functions):
1. Choose a probability measure w on integers in [X, 2X]
2. Calculate the expected number of Li(n) which are prime
3. If expectation ≥ m, then some n has at least m Li(n) prime
4. If this holds for all large X, then infinitely many such n

##### Sieve Weights

**Standard Selberg Sieve (Equation 3.1):**
$$w(n) \propto \left(\sum_{\substack{d_1,\ldots,d_k \\ d_i | L_i(n) \\ \prod d_i < R}} \mu(d_1 \cdots d_k) \log\left(\frac{R}{\prod d_i}\right)^k\right)^2$$

**GPY Weight (Equation 3.3):**
$$w(n) \propto \left(\sum_{\substack{d_1,\ldots,d_k \\ d_i | L_i(n) \\ \prod d_i < R}} \mu(d_1 \cdots d_k) \log\left(\frac{R}{\prod d_i}\right)^{k+\ell}\right)^2$$

With ℓ parameter to be optimized. This improves by a factor of ~2 when k is large and ℓ ≈ √k.

##### Maynard's Multidimensional Generalization (Equation 3.4)

$$w(n) \propto \left(\sum_{\substack{d_1,\ldots,d_k \\ d_i | L_i(n) \\ \sum d_i < R}} \mu(d_1 \cdots d_k) F\left(\frac{\log d_1}{\log R}, \ldots, \frac{\log d_k}{\log R}\right)\right)^2$$

where F: R^k → R is a smooth function supported on [0, ∞)^k.

The key advantage: F depends on each divisor separately, allowing w(n) to be more concentrated when many Li(n) are prime.

##### Result (Equation 3.2 → Equation in Section 3):
$$\mathbb{E}[\#\{1 \leq i \leq k : L_i(n) \text{ prime}\}] = 2 \frac{\log R}{\log X} + o(1)$$

Standard choice gives expectation < 1. With GPY weight and ℓ ≈ √k, this improves by ~2.

##### Key Insight
Zhang's extended Bombieri-Vinogradov theorem allowed R > X^{1/4-ε}, enabling bounded gaps when k > 3,500,000.

#### Section 4: Modified GPY Sieve Method

##### 4.1 First Sieve Calculations

Key notation: ν(n) is the sieve weight, and w(n) = ν(n) / (sum of ν(m) over n ∈ [x, 2X]).

The expected number of prime values reduces to computing:
$$\frac{\sum_{n \in [x, 2X]} \nu(n) \mathbf{1}_{\text{prime}}(L_k(n))}{\sum_{n \in [x, 2X]} \nu(n)}$$

**Lemma 10 (Estimate of smoothed sum of multiplicative functions):**
The sum evaluates to:
$$I(\tilde{F}) = \int_{\substack{t_1,\ldots,t_k \geq 0 \\ t_1+\cdots+t_k \leq 1}} \frac{\partial^k \tilde{F}}{\partial t_1 \cdots \partial t_k} dt_1 \cdots dt_k$$

##### 4.2 Sieve Calculations with Primes

Using Bombieri-Vinogradov Theorem (which is a substitute for GRH):

**Theorem 11 (Bombieri-Vinogradov):**
For primes in arithmetic progressions with modulus up to x^{1/2-ε}, the error term is bounded uniformly.

The result for primes is:
$$\tilde{J}_k(F) = \int_{\substack{t_1,\ldots,t_{k-1} \geq 0 \\ t_1+\cdots+t_{k-1} \leq 1}} \frac{\partial^{k-1} \tilde{F}}{\partial t_1 \cdots \partial t_{k-1}}(t_1, \ldots, t_{k-1}, 0) dt_1 \cdots dt_{k-1}$$

##### 4.3 Choice of F

Let F̃ = ∂^k F / (∂t1 ··· ∂tk). Then:
$$\mathbb{E}[\#\{i : L_i(n) \text{ prime}\}] = \frac{\log R}{\log X} \frac{\sum_{i=1}^k J_i(\tilde{F})}{I(\tilde{F})} + o(1)$$

where:
- $$J_\ell(\tilde{F}) = \int_{\substack{t_1,\ldots,t_k \geq 0 \\ \sum_{i \neq \ell} t_i \leq 1}} \tilde{F}(t_1,\ldots,t_k) dt_\ell$$
- $$I(\tilde{F}) = \int_{\substack{t_1,\ldots,t_k \geq 0 \\ \sum t_i \leq 1}} \tilde{F}(t_1,\ldots,t_k)^2 dt_1 \cdots dt_k$$

Key result: If we can find F̃ such that sup(Σ Ji(F̃) / I(F̃)) > 4, then two linear functions are simultaneously prime infinitely often.

Using the factorization F̃(t1,...,tk) = Q G(ti)^2, this becomes a probabilistic problem involving independent random variables.

##### 4.4 Consequences for Small Gaps

For linear functions Li(n) = n + hi, choosing appropriate shifts gives bounded gaps.

For k = 54 primes in an interval: length ≈ 270.

##### 4.5 Numerical Optimization

The problem reduces to: find k (smallest) and F̃ such that:
$$\frac{\sum_{i=1}^k J_i(\tilde{F})}{I(\tilde{F})} > 4$$

Using basis functions gi and reducing to an eigenvalue problem:
$$\frac{f^T M_1 f}{f^T M_2 f}$$

where M1 and M2 are explicit matrices. The maximum is the largest eigenvalue of M2^{-1} M1.

For k = 54, this gives gap ≤ 270.
The Polymath refinements achieved k = 50 → gap ≤ 246.

##### Optimal Shifts for k = 54:
{0, 2, 6, 12, 20, 26, 30, 32, 42, 56, 60, 62, 72, 74, 84, 86, 90, 96, 104, 110, 114, 116, 120, 126, 132, 134, 140, 144, 152, 156, 162, 170, 174, 176, 182, 186, 194, 200, 204, 210, 216, 222, 224, 230, 236, 240, 242, 246, 252, 254, 260, 264, 266, 270}

#### Section 5: Logarithmic Chowla Conjecture

##### Tao's Theorem (Theorem 12)
Logarithmically averaged 2-point Chowla conjecture for n+1.

Key steps:
1. Reduce to a ternary problem (n and n+1 → m, m+p)
2. Correlation between sign patterns and residue classes
3. Entropy decrement argument (novel technique)
4. Circle method for ternary problem

##### Key Technique: Entropy Decrement (Section 5.3)
If at some scale (J1, P1) the sign patterns are concentrated on few residue classes, then at a larger scale (J2, P2) the concentration is even worse, leading to a contradiction since α must decrease at each stage.

#### Section 6: Liouville in Short Intervals

##### Matomäki-Radziwill Theorem (Theorem 15)
For almost all intervals [y, y(1+δ)] ⊆ [X, 2X]:
$$\frac{1}{\delta y} \sum_{y \leq n \leq y(1+\delta)} \lambda(n) = o(\delta)$$

##### Key Idea: Factorization of Typical Integers (Section 6.2)
Most integers have many small prime factors. This allows factoring the Liouville function Dirichlet polynomial into pieces of controlled length.

##### Iterative Factorization (Section 6.3)
Repeat the factorization multiple times, progressively handling larger prime factors, until the remaining part is small enough for the zeta function zero-free region to apply.

---

*Every claim in this report that is marked formal is checkable by re-running §8.1 and Appendix B against the artifact hash in the header.*
