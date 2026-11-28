# Research Strategy (Recalibrated 2026-11-27)

> Supersedes the 2026-11-26 "Clean-Room Solvability" strategy. Rationale: `research/PROGRESS_LOG.md` → *Strategic Recalibration (2026-11-27)*; external review in conversation `11f55123`.

## 1. Status & Calibration

`AndricaConjecture` (`∀ n, √p_{n+1} - √p_n < 1`, i.e. `g_n < 2√p_n + 1`) is **open**. It implies Legendre's conjecture. Our job is to (A) formalize the strongest known results on the path, (B) look for a new mechanism under strict adversarial filtering, and (C) keep everything kernel-clean and upstreamable.

### 1.1 Known results vs. repository coverage

| Statement | Literature | Repo |
| :--- | :--- | :--- |
| Andrica for all `p_n < 10^7` | (numerics known to `~4·10^18`) | ✅ kernel-verified ladder (`Verified10M`, zero `native_decide`) |
| `andricaDiff n → ` density-1 `< 1` | elementary | ✅ `Density` (T07) |
| `#{n ≤ N : ¬AndricaAt n} ≪ √p_N` | trivial telescoping | ✅ T06 |
| `∑_{p_n ≤ x, g_n ≥ √p_n} g_n ≪ x^{2/3+ε}` / `x^{3/5+ε}` (⇒ `≪ x^{1/6+ε}` / `x^{1/10+ε}` Andrica failures up to `x`) | Matomäki 2007 / Heath-Brown 2019 — **unconditional** | ❌ → **Tier A1** |
| `P₂` (prime or semiprime) in every `(x, x + √x]`, large `x` | Chen 1975 (later shorter intervals) | ❌ → **Tier A2** |
| Prime in `[x, x + x^{0.525}]` | Baker–Harman–Pintz 2001 | ❌ (Type-I inputs to `θ < 17/30` exist) |
| `g_n ≤ c √p_n log p_n` under RH | Cramér; `c = 22/25` ∀ `p > 3` (CMS 2019) | ✅ `c = 19/10` (T77), all-`n` `10^5` log (T78) → **Tier A3** |
| `g_n = o(√p log p)` under RH + pair correlation | Heath-Brown 1982 | ✅ via `PairCorrelationGapBridge` (T50) |
| `∑_{g_n ≥ √p_n} g_n ≪ √x log² x` under RH | Selberg 1943 | ✅ `O(log³ p_N)` exception counts (T53/T54) |
| `ψ(x) - x ≪ √x log² x` under RH | von Koch 1901 | ✅ standalone `VonKoch/` |

### 1.2 The two walls
1. **Exponent wall** (unconditional): `0.525 → 1/2`. Not reachable by known Type I/II technology; the Harman/KKT LP labs (Pruned #27–#28) re-derive that Type-II information on `[p^{7/16}, p^{1/2}]` is necessary along the sieve axis.
2. **Log wall** (under RH/GRH): `√x log x → 2√x`. Not implied by RH + any zero-*statistics* hypothesis tested here (B6, Pruned #13); GRH for Dirichlet L-functions does **not** give a gap exponent `< 1/2`.

## 2. Gate −1: Adversarial-Model Filter

Before Gate 0, each candidate OSC (open sufficient condition) or endgame inequality must be **falsified on at least one model its proof method cannot tell apart from the primes**:

1. **Liouville parity model** `μ_fake = 1 + λ` — for sieve/Buchstab/Selberg/linear-weight/congruence methods. If the inequality holds with `Λ` replaced by the `μ_fake`-weighted counting function (same local densities, zero primes in the window), the method class is parity-blocked.
2. **B6 GUE-preserving zero perturbation** and **positive-cosine sublists** — for explicit-formula/spectral methods. If the zero-sum hypothesis holds for perturbed zeros that preserve all n-level correlations, the method must couple to the Euler product, not zero statistics.
3. **`J_CRT` pseudo-interval** — for local/divisibility/carry methods. If the property holds on `J_CRT`, the argument does not use the archimedean height `p_n < (s+1)²` and cannot close.

**Outcome rules**: *passes* (false on a relevant model) → Gate 0. *Fails* → log the **class** in WHITEBOARD `Pruned`, add the OSC (if already formalized) to the Ledger as `killed by <model>`, no Lean dispatch.

## 3. Prong Re-Assessment

| Prong | Former target | Verdict | What remains useful |
| :--- | :--- | :--- | :--- |
| **1** Explicit formula / Guinand–Weil under GRH | Gateways 1A–1H | **Frozen** (OSC hypotheses are B6-invariant; at best Cramér-strength) | Machinery for **A3 (CMS 22/25)** and RH-conditional exceptional-set theorems |
| **2** Parity-breaking bilinear sieve + GRH → `θ < 1/2` | Gateway 2 (`andrica_of_power_gap_and_ladder`) | **Re-targeted**: `θ < 1/2` is open *even on GRH* | Type I/II infrastructure feeds **A1** and **A2** |
| **3** Smooth-interval divisibility / sieve contradiction | Gateways 3B–3AA | **Frozen for new OSCs** (every residual is `μ_fake`-conserved; local ones are `J_CRT`-blind) | Sieve stack becomes **A2 (Chen `P₂`)**; Gaussian-annulus line continues only as **B1** |

## 4. Roadmap

Budget guideline per wave: **≥ 70 % Tier A / upstreaming, ≤ 30 % Tier B scratch**. No Tier B Lean dispatch until a paper argument passes Gate −1 and Gate 0.

### Tier A — achievable, durable, on the path

**A1. Unconditional almost-all Andrica with power saving** (headline target).
Goal: `#{n : p_n ≤ x, ¬AndricaAt n} ≪ x^{δ}` for an explicit `δ < 1/2` (stretch: Matomäki's `1/6 + ε`).
Staircase:
1. Montgomery–Vaughan mean value theorem for Dirichlet polynomials (Vendor `HilbertCsc` + large sieve already present).
2. Zero-counting in boxes (`JensenZeroDecomp`) + convexity bounds (`ZetaVerticalBounds`, `LFunctionGrowth`) → an **Ingham-type zero-density estimate** `N(σ, T) ≪ T^{c(1-σ)} log^B T`.
3. Zero density ⇒ primes in almost all short intervals (Selberg-type variance via the explicit formula, *unconditional* version of `SelbergBridgeDischarge`).
4. Exceptional-interval measure ⇒ Andrica failure count (reuse `card_not_andricaAt_shell_le_*` glue).
Payoff: first GRH-free nontrivial bound on Andrica exceptions in any proof assistant; Ingham zero density is itself a major Mathlib contribution.

**A2. Chen-type `P₂` in every Andrica window** (terminal theorem of the sieve prong; consistent with parity).
Staircase: (i) linear (Jurkat–Richert / Rosser–Iwaniec) lower-bound sieve with explicit `f(s) > 0` for `s > 2`; (ii) trivial short-interval level `D = H^{1-ε}` ⇒ roughly a `P₄` in every window; (iii) Richert weighted sieve ⇒ `P₃`; (iv) Chen switching + existing exponential-sum Type-I inputs (`17/30`, `64/113`) ⇒ `P₂`.
Payoff: replaces open Gateways 3x with a true, citable endpoint; reuses `SelbergWeightsAndQuadraticForm`, `OddSelbergWeights…`, `BrunTitchmarsh*`, `VaughanIdentityAndL2`.

**A3. CMS `22/25` under RH.** Upgrade T77 (`19/10`) using the Carneiro–Milinovich–Soundararajan Fourier-optimization extremal functions (`SharpCramerCore`, `GaussianPlancherel`, digamma bounds in Vendor). Payoff: best-known constant, `g_n < (22/25)√p_n log p_n` ∀ `p_n > 3` conditional on `[Fact …]`.

**A4. Mathlib upstreaming.** Candidates: `VonKoch/` (standalone), `PrattTree` + `evalNatPrimePratt` (closes `LucasPrimality` TODOs), Borel–Carathéodory, Kusmin–Landau, large sieve / Brun–Titchmarsh (with Vendor NOTICE), Selberg `Λ²` weights, Vaughan identity, short-interval squarefree `6/π²` count, Mertens first theorem.

**A5. Ladder extension** `10^7 → 10^9+` with batched certificates; pairs with any explicit result.

### Tier B — research bets (Gate −1 mandatory, kill criteria explicit)

**B1. Type-II estimates that use the quadratic window.** Known parity-breaking successes in thin sets (Friedlander–Iwaniec `x² + y⁴`, Heath-Brown `x³ + 2y³`, Maynard restricted digits, Merikoski `n² + 1`) get bilinear structure from algebra. Target: a bilinear estimate for Gaussian integers in annuli of width `O(1)` (area `≍ √x`) whose hypothesis **fails** on `μ_fake`. *Do not* pursue further semiprime **upper** bounds on `S_ann` (Wave 41 `7/15` line) — without a matching lower bound on `|S_ann|`, which is parity/level-blocked (Pruned #32, #38). Kill criterion: 2 waves without an inequality that separates true primes from `μ_fake` on the annulus.

**B2. Conditional landscape map.** Prove `AndricaConjecture` eventually from clean named hypotheses (Montgomery-type pointwise short-interval conjecture; Cramér-type `g_n ≪ log² p`) and formalize an **insufficiency witness** (B6 encoding) showing RH + pair-correlation-type statistics alone do not imply the needed zero-sum bound. Payoff: turns the pruned diagnostics into citable theorems.

**B3. Archimedean coupling.** Search for inequalities whose truth value **differs** between real Andrica windows and `J_CRT` (i.e. that genuinely use `p_n < (s+1)²`). Any candidate holding on `J_CRT` is pruned immediately.

## 5. Wave Protocol (Gates)

| Gate | Check |
| :--- | :--- |
| **−1 Adversarial** | Candidate false on ≥ 1 relevant model (`μ_fake`, B6, `J_CRT`), verdict recorded in scratch header + OSC Ledger. Not required for Tier A targets that are known theorems. |
| **0 Numerical** | `research/scratch/` stress-test to `10^7` and on maximal-gap primes `7, 23, 113, 1327, 31397, 370261, 492113, 1357201, 2010733`. For Tier A: numerically sanity-check constants/thresholds. |
| **1 Kernel** | `scripts/check.sh` (`violations = 0`, `lowtrust = 0`, locks verified, GRH interface PASS); regenerate `last_audit.txt` before quoting counts. |
| **2 Golf / Upstream** | Replace helpers with Mathlib lemmas; tag upstreamable units in `research/mathlib_kb/`. |
| **3 Velocity** | Did a Tier A staircase step close, or did the OSC Ledger change meaningfully (new class killed / new class surviving Gate −1)? Two stalled waves → decompose the step or swap targets. |
| **4 Anti-churn** | Log refutations in WHITEBOARD `Pruned` at the **class** level, with the killing model. |

## 6. Roles

| Role | Model | Scope |
| :--- | :--- | :--- |
| **Carbon Coordinator** | `inherit` / pro | Full repo; owns docs, locks, Gate −1/0 decisions, promotions, commits. |
| **Neon Prover** (`neon-prover`) | `flash` | Only its `Andrica/Tasks/<TaskID>.lean`; reports `PROVED` / `DECOMPOSED` / `BLOCKED` (with counterexample if the statement looks false or vacuous). |
| **Neon Mathlib Scout** (`neon-mathlib-scout`) | `flash` | Read-only API mining in `.lake/packages/mathlib` and `external/`. |
