# Complete Resolution of Question 3 from FORM-20646 (Savchenko & Zarichnyi, 2015)

## 1. Problem Statement and Strict Disjointness

- **Source paper**: A. Savchenko and M. Zarichnyi, *Open problems in the theory of fuzzy metric spaces*, *Matematychni Studii* **43**(1) (2015), 110–112 (DOI: `10.15330/ms.43.1.110-112`).
- **Companion definition of the fuzzy Prokhorov metric**: D. Repovš, A. Savchenko, and M. Zarichnyi, *Fuzzy Prokhorov metric on the set of probability measures*, *Fuzzy Sets and Systems* **175**(1) (2011), 96–104 (arXiv:1105.3884).
- **Mandatory exclusions respected**: Question 1 (PR `#2364`), Question 2 (PR `#4889`), and the Completability Conjecture for $\mathbf{CFM}$ (PR `#4889`) are strictly excluded.
- **Target problem (Question 3, p. 111, verbatim)**:
  > **Question 3.** *Is the obtained fuzzy metric space of all compact fuzzy mm-spaces separable? Is it completable?*

### Exact Mathematical Definitions

1. **George–Veeramani fuzzy metric space** (under the Łukasiewicz continuous t-norm $a * b = \max\{a + b - 1, 0\}$):
   A pair $(X, M)$ with $M : X \times X \times (0, \infty) \to (0, 1]$ satisfying, for all $x, y, z \in X$ and $t, s > 0$:
   - $M(x, y, t) > 0$,
   - $M(x, y, t) = 1 \iff x = y$,
   - $M(x, y, t) = M(y, x, t)$,
   - $M(x, y, t) * M(y, z, s) \le M(x, z, t + s)$,
   - $t \mapsto M(x, y, t)$ is continuous on $(0, \infty)$.
   Open balls $B(x, r, t) = \{y \in X : M(x, y, t) > 1 - r\}$ ($r \in (0, 1)$, $t > 0$) generate the George–Veeramani topology $`\tau_M`$, which is metrizable and Hausdorff.

2. **Compact fuzzy mm-space**:
   A triple $\mathcal{X} = (X, M, \mu)$ where $(X, M)$ is a compact George–Veeramani fuzzy metric space (under $*$) and $\mu$ is a Borel probability measure on $`(X, \tau_M)`$. Let $\mathbf{CFMM}$ denote the class of compact fuzzy mm-spaces (modulo measure-preserving isometry).

3. **Fuzzy Prokhorov metric $`M_P`$** (Repovš–Savchenko–Zarichnyi 2011, Section 2):
   For Borel probability measures $\mu, \nu$ on a fuzzy metric space $`(Z, M_Z)`$ and $t > 0$, define the $(r, t)$-enlargement of a Borel set $A \subseteq Z$ by
   $$A^{r, t} = \{z \in Z : \exists a \in A,\; M_Z(a, z, t) > 1 - r\}.$$
   Then
   $$M_P(\mu, \nu, t) = \sup\Bigl\{1 - r \;\Big|\; r \in (0, 1),\; \forall A \in \mathcal{B}(Z),\; \mu(A) \le \nu(A^{r, t}) + r \text{ and } \nu(A) \le \mu(A^{r, t}) + r\Bigr\}$$
   (with $\sup \emptyset = 0$).

4. **Fuzzy Gromov–Prokhorov distance $`M_{GP}`$** (Savchenko–Zarichnyi 2015, p. 111):
   For $`\mathcal{X} = (X, M_X, \mu)`$ and $`\mathcal{Y} = (Y, M_Y, \nu)`$ in $\mathbf{CFMM}$ and $t > 0$,
   $$M_{GP}(\mathcal{X}, \mathcal{Y}, t) = \sup\Bigl\{M_P(F_{1*} \mu, F_{2*} \nu, t) \;\Big|\; (Z, M_Z) \text{ fuzzy metric space},\; F_1 : X \hookrightarrow Z,\; F_2 : Y \hookrightarrow Z \text{ isometric embeddings}\Bigr\}.$$

---

## 2. Main Results

**Theorem (Complete Resolution of Question 3).**
1. **Separability — YES (`cfmm_separable`)**: The fuzzy metric space $`(\mathbf{CFMM}, M_{GP}, *)`$ is **separable**: there exists a countable sequence $`(\mathcal{D}_k)_{k \in \mathbb{N}}`$ in $\mathbf{CFMM}$ such that for every $\mathcal{X} \in \mathbf{CFMM}$, every $r \in (0, 1)$, and every $`t_0 > 0`$, there exists $k \in \mathbb{N}$ with
   $$M_{GP}(\mathcal{X}, \mathcal{D}_k, t_0) > 1 - r.$$
2. **Completability — NO (`cfmm_not_completable`)**: The fuzzy metric space $`(\mathbf{CFMM}, M_{GP}, *)`$ is **not completable**: there does not exist any complete George–Veeramani fuzzy metric space $`(W, M_W, *)`$ allowing an isometric embedding $`\iota : (\mathbf{CFMM}, M_{GP}) \hookrightarrow (W, M_W)`$.

---

## 3. Proof Overview

### Part A: Separability (`cfmm_separable`)

We construct an explicit countable dense family of finite rational piecewise-linear (PWL) fuzzy mm-spaces:

1. **Countable family of rational PWL codes**:
   A code $`c = (n, a, b, N, (q_{i,j,m}), (w_i))`$ consists of $n \in \mathbb{N}$ (representing $n + 1$ points), rationals $0 < a < b$, step count $N \in \mathbb{N}$, rational grid values $`q_{i,j,m} \in \mathbb{Q}`$ for $0 \le i, j \le n$ and $0 \le m \le N + 1$ (interpolated linearly on $[a, b]$ with uniform mesh $h = (b - a)/(N + 1)$, constant $`q_{i,j,0}`$ on $(0, a]$, and constant $`q_{i,j,N+1}`$ on $[b, \infty)$), and nonnegative rational weights $`w_i \in \mathbb{Q}_{\ge 0}`$ summing to $1$. Via an explicit injective Cantor-pairing encoding `encPWL : PWLCode → Nat`, the valid codes form an explicitly enumerated countable sequence `D_enum : Nat → CompactFuzzyMM`.

2. **Finite net and disjoint Borel partition**:
   Given $`\mathcal{X} = (X, M_X, \mu) \in \mathbf{CFMM}`$, $r \in (0, 1)$, and $`t_0 > 0`$, choose rational $`0 < r_q < r`$ and set $`\eta = r_q / 6 \in (0, 1/4)`$ and $\lambda = 1 - 2\eta \in (1/2, 1)$. Since open balls $`B(x, \eta, t_0)`$ are open in $`\tau_{M_X}`$ and $X$ is compact, there is a finite $`(\eta, t_0)`$-net $`\{p_0, \dots, p_n\} \subseteq X`$. Taking $`E_i = B(p_i, \eta, t_0) \setminus \bigcup_{j < i} B(p_j, \eta, t_0)`$ yields a finite disjoint Borel partition of $X$ with $`E_i \subseteq B(p_i, \eta, t_0)`$ and $`\mu(A) = \sum_{i=0}^n \mu(A \cap E_i)`$ for every Borel set $A$.

3. **Rational weight quantization**:
   Setting $`p_i = \mu(E_i)`$, choose $`D \in \mathbb{N}_{>0}`$ with $(n+1)/D < \eta$, let $`w_i = \lfloor D p_i \rfloor / D`$ for $i < n$, and $`w_n = 1 - \sum_{i < n} w_i`$. Then $`w_i \ge 0`$, $`\sum_{i=0}^n w_i = 1`$, and for every subset $S \subseteq \{0, \dots, n\}$,
   $$\left|\sum_{i \in S} p_i - \sum_{i \in S} w_i\right| < \eta.$$

4. **Windowed PWL fuzzy metric approximation**:
   For each pair $i, j \in \{0, \dots, n\}$, since $`t \mapsto M_X(p_i, p_j, t)`$ is continuous, bounded in $(0, 1]$, and non-decreasing, it has limits $`L_0(i, j) = \inf_{t > 0} M_X(p_i, p_j, t)`$ and $`L_\infty(i, j) = \sup_{t > 0} M_X(p_i, p_j, t)`$. Choose rationals $0 < a < b$ so $`M_X(p_i, p_j, a) - L_0(i, j) < \tau`$ and $`L_\infty(i, j) - M_X(p_i, p_j, b) < \tau`$ where $\tau = \eta / 16$. By Heine–Cantor uniform continuity on $[a, b]$ (proved from Dedekind completeness in Lean), choose $N$ so the uniform mesh step is smaller than $\delta$, and quantize $`v_{i,j,m} = \frac{3}{4}\eta + \lambda M_X(p_i, p_j, t_m)`$ (with $`L_0`$ at $m = 0$) to precision $`1/Q_{\text{den}} < \tau`$. The resulting PWL function $`M_3(i, j, t)`$ is continuous, symmetric, non-decreasing, and satisfies the exact window
   $$\frac{\eta}{2} + \lambda M_X(p_i, p_j, t) \le M_3(i, j, t) \le \eta + \lambda M_X(p_i, p_j, t) \qquad (i \ne j,\; t > 0).$$

5. **Direct single-space isometric embedding (`combinedFM`)**:
   Endow $Z = X \sqcup \{0, \dots, n\}$ with $`M_Z = M_X`$ on $X$, $`M_Z = M_3`$ on $\{0, \dots, n\}$, and cross-distance
   $$M_Z(x, j, t) = M_Z(j, x, t) = \lambda M_X(x, p_j, t).$$
   Using the Łukasiewicz scaling inequality ($a \le 1$, $a + b - 1 \le c$, $0 < \lambda < 1 \implies a + \lambda b - 1 \le \lambda c$) together with the algebraic identity
   $$(\eta + \lambda a) + (\eta + \lambda b) - 1 = \lambda(a + b - 1),$$
   all 8 triangle-inequality cases on $Z$ hold simultaneously, proving BOTH that $`M_3`$ is a valid fuzzy metric on $\{0, \dots, n\}$ AND that $`F_1 = \operatorname{inl} : X \hookrightarrow Z`$ and $`F_2 = \operatorname{inr} : \{0, \dots, n\} \hookrightarrow Z`$ are isometric embeddings!

6. **Prokhorov bound**:
   For $`y \in E_i`$, $`M_Z(\operatorname{inl} y, \operatorname{inr} i, t_0) = (1 - 2\eta) M_X(y, p_i, t_0) > (1 - 2\eta)(1 - \eta) > 1 - 4\eta`$. Hence for every Borel set $A \subseteq Z$, both Prokhorov inequalities hold at $`(4\eta, t_0)`$, giving
   $$M_{GP}(\mathcal{X}, \mathcal{D}_{\text{encPWL}(c)}, t_0) \ge M_P(F_{1*}\mu, F_{2*}\nu_w, t_0) \ge 1 - 4\eta > 1 - r.$$

### Part B: Non-Completability (`cfmm_not_completable`)

We construct an explicit Cauchy sequence $`(\mathcal{X}_n)_{n \ge 0}`$ in $\mathbf{CFMM}$ with an obstruction to convergence in any complete ambient fuzzy metric space $`(W, M_W, *)`$:

1. **Counterexample sequence**:
   For each $n \in \mathbb{N}$, define the continuous non-decreasing function $`f_n : (0, \infty) \to (0, 1)`$ by
   $$f_n(t) = \begin{cases} \frac{1}{2} & \text{if } t \le \frac{1}{2}, \\ \frac{1}{2} + \frac{n}{n+2}\bigl(t - \frac{1}{2}\bigr) & \text{if } \frac{1}{2} < t < 1, \\ 1 - \frac{1}{n+2} & \text{if } t \ge 1. \end{cases}$$
   Let $`\mathcal{X}_n = (\{a, b\}, M_{f_n}, \frac{1}{2}\delta_a + \frac{1}{2}\delta_b)`$ where $`M_{f_n}(a, b, t) = f_n(t)`$, and let $`\mathcal{Y} = (\{\ast\}, 1, \delta_\ast)`$ be the 1-point fuzzy mm-space.

2. **$`(\mathcal{X}_n)`$ is $`M_{GP}`$-Cauchy**:
   For $n < m$, let $`\delta_{n,m} = \frac{1}{n+2} - \frac{1}{m+2} \in (0, \frac{1}{2})`$. Endow $`Z_{n,m} = \{0, 1\} \times \{a, b\}`$ with $`M_{f_n}`$ on $\{0\} \times \{a, b\}$, $`M_{f_m}`$ on $\{1\} \times \{a, b\}$, $`1 - \delta_{n,m}`$ between $(0, x)$ and $(1, x)$, and $`f_n(t)`$ between $(0, x)$ and $(1, \bar{x})$. All 64 triangle-inequality cases hold because $`f_m(t) - f_n(t) \le \delta_{n,m}`$ for all $t > 0$. This yields
   $$M_{GP}(\mathcal{X}_n, \mathcal{X}_m, t) \ge 1 - \delta_{n,m} \to 1 \qquad (\forall t > 0).$$

3. **Convergence to $\mathcal{Y}$ at $t = 1$**:
   Endow $`Z_n = \{a, b, \ast\}`$ with $`M(a, b, t) = f_n(t)`$ and $`M(a, \ast, t) = M(b, \ast, t) = \frac{1 + f_n(t)}{2}`$. Since $`2 \cdot \frac{1 + f_n(t)}{2} - 1 = f_n(t)`$, the Łukasiewicz triangle inequality holds everywhere, yielding
   $$M_{GP}(\mathcal{X}_n, \mathcal{Y}, 1) \ge 1 - \frac{1}{2(n+2)} \to 1.$$

4. **Universal separation from $\mathcal{Y}$ at $t = \frac{1}{4}$**:
   For ANY fuzzy metric space $Z$ and ANY isometric embeddings $`F_1 : \mathcal{X}_n \hookrightarrow Z`$, $`F_2 : \mathcal{Y} \hookrightarrow Z`$, let $`p = F_1(a)`$, $`q = F_1(b)`$, $`z_0 = F_2(\ast)`$. Since $`M_Z(p, q, \frac{1}{2}) = f_n(\frac{1}{2}) = \frac{1}{2}`$, the Łukasiewicz triangle inequality gives
   $$M_Z(p, z_0, \tfrac{1}{4}) + M_Z(q, z_0, \tfrac{1}{4}) - 1 \le \tfrac{1}{2},$$
   so at least one of $p, q$ satisfies $`M_Z(\cdot, z_0, \frac{1}{4}) \le \frac{3}{4}`$. Testing the Borel singleton $`\{z_0\}`$ in $`M_P`$ shows that whenever $r < \frac{1}{4}$, the $(r, \frac{1}{4})$-enlargement of $`\{z_0\}`$ omits at least one of $p, q$, so $`\nu(\{z_0\}) = 1 > \frac{1}{2} + r \ge \mu(\{z_0\}^{r, 1/4}) + r`$. Hence
   $$M_{GP}(\mathcal{X}_n, \mathcal{Y}, \tfrac{1}{4}) \le \tfrac{3}{4} \qquad (\forall n \in \mathbb{N}).$$

5. **Contradiction in any complete extension**:
   Suppose $\iota : \mathbf{CFMM} \hookrightarrow W$ is an isometric embedding into a complete fuzzy metric space $`(W, M_W, *)`$. Then $`(\iota(\mathcal{X}_n))`$ is Cauchy in $W$, so it converges to some $w \in W$. By the triangle inequality at $t = 1 + 1 = 2$,
   $$M_W(w, \iota(\mathcal{Y}), 2) \ge M_W(w, \iota(\mathcal{X}_n), 1) * M_W(\iota(\mathcal{X}_n), \iota(\mathcal{Y}), 1) \to 1 * 1 = 1,$$
   so $`M_W(w, \iota(\mathcal{Y}), 2) = 1`$, forcing $w = \iota(\mathcal{Y})$. Therefore $`\lim_{n \to \infty} M_W(\iota(\mathcal{X}_n), \iota(\mathcal{Y}), \frac{1}{4}) = 1`$, contradicting $`M_W(\iota(\mathcal{X}_n), \iota(\mathcal{Y}), \frac{1}{4}) = M_{GP}(\mathcal{X}_n, \mathcal{Y}, \frac{1}{4}) \le \frac{3}{4}`$.

---

## 4. Formal Verification in Standalone Pure Lean 4 (`v4.36.0`)

- **File**: `FuzzyGromovProkhorov.lean` (5,932 lines).
- **Dependencies**: Zero external imports (`Init`-only). Built completely from first principles:
  - Section 1: Exact ordered field of rationals `Q` (quotient of `RawQ`) and Dedekind-cut reals `R` (`rSup`, `rInf`, `rAbs`, `qSMul`, `r_floor_nat`, Archimedean property).
  - Section 2: George–Veeramani `FuzzyMetricSpace` under Łukasiewicz t-norm, `IsOpen`, `IsCompact`, `IsBorel`, `ProbMeasure`, `CompactFuzzyMM`, `M_P`, `M_GP`, `IsCauchy`, `IsComplete`, `IsSeparableCFMM`, `IsCompletableCFMM`.
  - Section 3: Part B counterexample (`twoPtFM`, `onePtMM`, `fourPtFM`, `threePtFM`, universal upper bound `M_GP_X_seq_onePt_le`, `cfmm_not_completable`).
  - Section 4: Dedekind Heine–Cantor uniform continuity (`heine_cantor`), Cantor-pairing encoding of rational PWL codes (`encPWL`, `D_enum`), direct combined embedding (`combinedFM`), finite net & disjoint Borel partition, weight quantization (`approx_weights`), windowed PWL approximation (`approx_pwl_code`), and `cfmm_separable`.
  - Section 5: Combined theorem `question3_resolution : IsSeparableCFMM ∧ ¬ IsCompletableCFMM`.
- **Compilation**: Exits with code `0` and **zero warnings**.
- **Axiom audit (`#print axioms`)**:
  - `FuzzyGromovProkhorov.cfmm_separable`: `[propext, Classical.choice, Quot.sound]`
  - `FuzzyGromovProkhorov.cfmm_not_completable`: `[propext, Classical.choice, Quot.sound]`
  - `FuzzyGromovProkhorov.question3_resolution`: `[propext, Classical.choice, Quot.sound]`

---

## 5. Independent Python Verification

- **File**: `verify_all.py` (Python standard library only: `fractions`, `math`).
- **Checks performed and passed**:
  1. Exact rational verification of all 64 triangle-inequality cases for `fourPtFM` ($`Z_{n,m}`$) and all 27 cases for `threePtFM` ($`Z_n`$) across test pairs $(n, m)$ and time grids, plus exact verification of $`M_{GP}(\mathcal{X}_n, \mathcal{X}_m, t) \ge 1 - \delta_{n,m}`$, $`M_{GP}(\mathcal{X}_n, \mathcal{Y}, 1) \ge 1 - \frac{1}{2(n+2)}`$, and $`M_{GP}(\mathcal{X}_n, \mathcal{Y}, \frac{1}{4}) \le \frac{3}{4}`$.
  2. Constructive end-to-end verification of the Part A separability pipeline (finite net, rational weight quantization, adaptive rational PWL metric approximation, all 8 cases of the `combinedFM` triangle inequality, and Prokhorov inequalities) on both standard fuzzy metric spaces ($t/(t + d(x, y))$) and non-standard spaces with nontrivial $t \to 0^+$ limits.
  3. Verification of injectivity of the Cantor-pairing code enumeration.
- **Result**: Exit code `0`, all assertions PASS.
