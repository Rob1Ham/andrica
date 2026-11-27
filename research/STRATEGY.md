# Clean-Room Proof Recreation Strategy & Two-Stage Research Pipeline

## 1. Mission & Mathematical Premise

Full unconditional `AndricaConjecture` ($\forall n \in \mathbb{N},\; \sqrt{p_{n+1}} - \sqrt{p_n} < 1$, equivalently $g_n < 2\sqrt{p_n} + 1$) **has been solved**. This repository's mission is **independent clean-room recreation and Lean 4 kernel verification** of `AndricaConjecture` under standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with zero external hints.

We also stand on top of the Nov 25, 2026 Lean 4 proof of `RiemannHypothesis` and `DirichletGRH` (`external/grh-lean`, ~76k compact lines), mirrored verbatim in `Andrica/GRHLean.lean` via `[Fact DirichletLNonvanishingRightOfHalf]`.

### Diagnostic Map: Why Naive Methods Stall & What Any Valid Proof Must Do

Because a valid proof of `AndricaConjecture` exists, classical "barriers" are not reasons to stop — they are **exact mathematical diagnostics** telling our pipeline which naive moves throw away too much information and which mechanisms preserve enough structure to close the proof:

1. **Diagnostic 1 — Never Apply the Triangle Inequality Inside Critical-Line Zero Sums**:
   - In `Andrica/PerronContour.lean` (`norm_perronIntegrand_at_opt_shift`), taking norms inside Perron's integral replaces oscillatory phases $x^{i\gamma}$ with $|x^{i\gamma}| = 1$. Since vertical zero density satisfies $N(T) \sim \frac{T}{2\pi}\log T$, triangle-inequality Perron bounds are useful **only for stepping stones** ($p_{n+1}^\alpha - p_n^\alpha \to 0$ for all $\alpha < 1/2$, and $\sqrt{p_{n+1}} - \sqrt{p_n} = O(\log p_n)$ at $\alpha = 1/2$).
   - **Required Mechanism**: Any analytic proof of `AndricaConjecture` must **keep phases or spectral signs intact** prior to bounding — via short-interval differenced kernels $\frac{(x+h)^s - x^s}{s}$, Guinand–Weil / Beurling–Selberg sign-definite band-limited minorants on **real** critical-line zeros $\gamma \in \mathbb{R}$ (unlocked unconditionally by `lsernau/grh-lean`!), or multi-character cancellation across Dirichlet moduli.

2. **Diagnostic 2 — Never Target Global `|θ(x) - x| ≤ C√x` (`T09`, Littlewood 1914 Trap)**:
   - Littlewood (1914) proved unconditionally that $\theta(x) - x = \Omega_{\pm}(\sqrt{x}\log\log\log x)$, so global pointwise bounds $|\theta(x) - x| \le C\sqrt{x}$ are **false for every constant $C$**.
   - **Required Mechanism**: Target **short-interval differences** across $(p_n, p_n + 2\sqrt{p_n} + 1]$ (`T20h`: `andricaConjecture_iff_theta_oscillation_ge_1000k` in `Andrica/ZeroCancellation.lean`), where slow low-frequency Littlewood waves cancel out completely.

3. **Diagnostic 3 — Break Parity or Exploit Short-Interval Divisibility Geometry**:
   - Pure congruence-counting sieves cannot distinguish primes from semiprimes in $(p_n, (\sqrt{p_n}+1)^2)$.
   - **Required Mechanism**: Supplement sieve/combinatorial decompositions with either:
     - **Parity-breaking bilinear Type I / Type II estimates powered by solved `DirichletGRH`** to push the prime-gap exponent below $1/2$ (`T10`: `andrica_of_power_gap_and_ladder` + `evalNatPrimePratt` finite ladder up to threshold $B$),
     - **Dualized Gelfond–Schnirelman / theta-lift arithmetic divisibility** (adapting the product-formula / height-vs-divisibility engine of `external/grh-lean/grh-compact/src/New/Main.lean` from upper bounds to short-interval prime detection), or
     - **Counterexample Smoothness & Unique Large-Prime Divisor Injection** on $(p_n, (\sqrt{p_n}+1)^2)$: in any hypothetical violation `¬ AndricaAt n`, all $\ge \lfloor 2\sqrt{p_n}\rfloor$ consecutive integers in $(p_n, (\sqrt{p_n}+1)^2)$ are composite and $p_n$-smooth, every one has smallest prime factor $\le \sqrt{p_n}$, and every prime $q > 2\sqrt{p_n} + 1$ divides **at most one** integer in the interval.

---

## 2. Parallelized 24-Hour Endgame Roadmap (Post-Wave 8)

With Wave 8 (`T31`–`T34`) proved and promoted, we **no longer serialize Stage II behind Stage I**. We run **Stage II computational endgame discovery (`research/scratch/`) concurrently with proof waves**, optimizing strictly for **mathematical truth and full kernel verification** under `[propext, Classical.choice, Quot.sound]` (with **no** `≤ 512 KiB`, single-file, or Mathlib-only restriction):
- **Unconditional GRH-Free Route (Prong 3)**: A smooth-interval divisibility / Kummer / Buchstab / hyperbola / cofactor contradiction (`→ T31`, `T40`, `T45`, `T46`, `T49`, `T59`–`T61`, `Gateway 3P⁷`) closing `AndricaConjecture` directly.
- **GRH-Backed Route (Prongs 1 & 2 via `external/grh-lean`)**: Closing `AndricaConjecture` under `[Fact DirichletLNonvanishingRightOfHalf]` via a Guinand–Weil / resonant-band explicit-formula minorant (`→ T20h`, `T62`) or parity-breaking bilinear GRH sieve (`→ T10`), and pairing with `external/grh-lean/grh-compact` for complete unconditional kernel closure.

### Stage I — Stepping-Stone Shortlist & Bridge Discharges (Waves 8–9)

1. **Wave 8 — Counterexample Anatomy, Differenced Kernels & Borel–Carathéodory Foundations (`T31`–`T34`)**:
   - **`T31` (`Andrica/Counterexample.lean`, Track A/E)**: Formalize the **Counterexample Smoothness & Unique Prime-Divisor Injection Theorem** for `¬ AndricaAt n` (`p_n`-smoothness of every $m \in (p_n, \lfloor(\sqrt{p_n}+1)^2\rfloor]$, composite cofactor bounds $\le \sqrt{p_n}$, injectivity of large prime divisors $q > 2\sqrt{p_n}+1$ on the interval) + formalize the **Legendre–Andrica–Oppermann Hierarchy** (`LegendreConjecture → ∀ n, andricaDiff n < 2`, and exact half-square interval refinements).
   - **`T32` (`Andrica/SmoothedPerron.lean`, Track F)**: Prove the **Exact `psiOne` Mellin–Perron Representation** connecting `psiOne x - x^2 / 2` to the vertical line integral of `smoothedPerronIntegrand` on `Re s = 2` (eliminating unformalized Perron inversion glue).
   - **`T33` (`Andrica/LogDerivBounds.lean`, Track F)**: Formalize the **Borel–Carathéodory Disc Inequality** (`‖f z - f c‖ ≤ 2r / (R - r) * sup (Re f - Re (f c))`) and apply it to `log (entireL χ)` on zero-free GRH discs right of `Re s = 1/2`, supplying concrete `‖logDeriv (entireL χ)‖` bounds from upper growth alone.
   - **`T34` (`Andrica/ShortIntervalKernel.lean`, Track F)**: Formalize the **Short-Interval Differenced Perron Kernel** $\frac{(x+h)^s - x^s}{s} = \int_x^{x+h} u^{s-1}\,du$ and prove its two-regime critical-line bound $\min\!\left(h x^{\sigma - 1},\; \frac{2(x+h)^\sigma}{|s|}\right)$, rigorously capturing how short-interval differencing kills low-frequency Littlewood oscillation ($|\gamma| \le x/h$).

2. **Wave 9 — Zero-Bridge Sub-`1/2` Generalized Andrica & `grh-lean` Mechanism Extraction (`T35`–`T37`)**:
   - **`T35` (Bridge-Free Sub-`1/2` Smarandache–Andrica Theorem)**: Combine `T28g` + `T32` + `T33` + Gamma/zeta vertical polynomial growth to **completely discharge `PerronPsiLogSqBound A`** from `[Fact DirichletLNonvanishingRightOfHalf]`, proving with **zero analytic bridge assumptions** that:
     - $\forall \alpha \in (0, \tfrac{1}{2}),\; \lim_{n\to\infty}(p_{n+1}^\alpha - p_n^\alpha) = 0$ (hence $p_{n+1}^\alpha - p_n^\alpha < 1$ eventually for every $\alpha < 1/2$!), and
     - $\forall n \in \mathbb{N},\; \sqrt{p_{n+1}} - \sqrt{p_n} \le \max\!\left(1, C(\log p_n)^2\right)$.
   - **`T36` (Discharging `ShortIntervalPsiBridge` & `SelbergSecondMomentBridge`)**: Combine `T34` with vertical zero-density / $L^2$ bounds to discharge Cramér `O(log p_n)` and global `O(log⁴ p_N)` exception sparsity directly from `[Fact DirichletLNonvanishingRightOfHalf]`.
   - **`T37` (`grh-lean` Polar/Divisibility & Toolchain Integration)**: Extract the standalone `IsPolar` / Gelfond–Schnirelman prime-sum lemmas from `external/grh-lean` into v4.36 and evaluate discharging `[Fact DirichletLNonvanishingRightOfHalf]` outright (`F07`).

### Stage II — Clean-Room Endgame Prongs for Unconditional `AndricaConjecture` (`α = 1/2`, Waves 10+)

Every endgame theorem connects into one of our **already kernel-proved Endgame Gateways**:
- **Gateway 1 (`T20h`, Exact `↔`)**: `andricaConjecture_iff_theta_oscillation_ge_1000k` (`shortIntervalThetaOscillation p_n (2√p_n + 1) < 2 + 1/√p_n` for `p_n ≥ 10^6`).
- **Gateway 2 (`T10`, Sub-`1/2` Power Gap + Ladder)**: `andrica_of_power_gap_and_ladder` (`primeGap n ≤ C * p_n^θ` for some `θ < 1/2` + `@[norm_num]` Pratt ladder up to `(C/2)^{1/(1/2 - θ)}`).
- **Gateway 3 (`T31`, Counterexample Contradiction)**: `by_contra` on `¬ AndricaAt n` (`p_n ≥ 10^6`) using smooth-interval prime-divisor injection and valuation bounds.

We attack those three gateways via three falsification-gated prongs:
1. **Prong 1 — Guinand–Weil Sign-Definite Band-Limited Explicit Formulas Under Solved GRH (`→ Gateway 1`)**:
   Use $\rho = \tfrac{1}{2} + i\gamma$ with **real** $\gamma \in \mathbb{R}$ across Dirichlet characters $\chi \pmod q$ so band-limited Fourier test functions with sign-definite $\widehat{F}(\gamma)$ drop unfavorable spectral terms without taking absolute values.
2. **Prong 2 — Parity-Breaking Harman Bilinear Sieve + Solved `DirichletGRH` (`→ Gateway 2`)**:
   Plug pointwise `DirichletLZerosOnLine` character-sum / Dirichlet-polynomial square-root cancellation into Buchstab Type I / Type II decompositions to test and formalize an effective exponent $\theta < 1/2$.
3. **Prong 3 — Arithmetic Divisibility / Smooth-Interval Contradiction (`→ Gateway 3`)**:
   Combine `T31`'s unique large-prime divisor injection on $(p_n, (\sqrt{p_n}+1)^2)$ with primorial/central-binomial/polynomial LCM valuations (Gelfond–Schnirelman / Nair / Alpöge height-vs-index duality) to rule out $2\sqrt{p_n}$ consecutive $p_n$-smooth integers above $p_n \ge 10^6$.

---

## 3. Upgraded Carbon + Neon Pipeline Architecture

| Role | Model Tier | Workspace Scope | Responsibilities |
| :--- | :--- | :--- | :--- |
| **Carbon Coordinator** | Gemini 4 Carbon (`pro` / `inherit`) | Full repository (`Andrica/*.lean`, `research/*`, `scripts/*`) | 1. Formulates stepping-stone & endgame candidate lemmas.<br>2. **Stress-tests candidate inequalities computationally in `research/scratch/`** across primes up to `10^7` before Lean dispatch.<br>3. Pins hashes in `statements.lock`, dispatches parallel **Neon** waves, runs `scripts/check.sh`, and decomposes hard proofs recursively. |
| **Neon Prover** (`neon-prover`) | Gemini 4 Neon (`flash`) | Strictly isolated to assigned `Andrica/Tasks/<TaskID>.lean` in `Workspace: "inherit"` | 1. Reads assigned task spec + `research/mathlib_kb/` catalogs.<br>2. Queries `python3 scripts/kb_search.py` before proving helpers.<br>3. Iterates tactics via `lake env lean Andrica/Tasks/<TaskID>.lean` with zero signature changes and zero `native_decide`.<br>4. Reports `PROVED`, `DECOMPOSED` (exact sublemma split), or `BLOCKED`. |
| **Neon Mathlib Scout** (`neon-mathlib-scout`) | Gemini 4 Neon (`flash`) | Read-only + `scripts/kb_search.py` | Rapidly mines `.lake/packages/mathlib` and `external/grh-lean` for complex-analytic, sieve, and arithmetic-geometry APIs before Carbon commits a wave. |

### 5-Gate Wave Re-evaluation Protocol
1. **Gate 0 (Pre-Dispatch Numerical Stress-Test)**: Every newly conjectured inequality is checked by Python in `research/scratch/` up to `10^7` (and on maximal-gap primes `7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733`) before spending Lean prover budget.
2. **Gate 1 (Kernel & Lock Integrity)**: `lake build Andrica`, `lake lean research/Audit.lean`, `audit_board.py`, and `verify_grh_interface.py` pass with `violations = 0` and `lowtrust = 0`.
3. **Gate 2 (Mathlib Golfing)**: Replace hand-rolled helpers with Mathlib lemmas and log discoveries in `research/mathlib_kb/`.
4. **Gate 3 (Stepping-Stone & Bridge Velocity)**: Measure whether unproved bridge predicates decreased or endgame gateways (`T20h`, `T10`, `T31`) gained sharper verified reductions. If 2 waves pass without closing a milestone, decompose the bottleneck into 2–3 smaller verified lemmas.
5. **Gate 4 (Anti-Churn Memory)**: Immediately log any numerically refuted or structurally insufficient approach in `WHITEBOARD.md` (`Pruned / Blocked Approaches`) so no future wave repeats it.
