# Current research state

Updated November 28, 2026 (Carbon Coordinator — Wave 3 promoted: **Unconditional `P₄` and `P₃` in every sufficiently large Andrica window**; Wave 4 `P₂` engines compiling). Read `STRATEGY.md` for the authoritative plan and gates; grep `WHITEBOARD.md` for the OSC Ledger and historical archive.

## What is established

`AndricaConjecture` (`∀ n, √p_{n+1} - √p_n < 1`) remains **open**.
- **Canonical `Andrica` (`199` modules, `1,061` proved, `0` stubs, `0` `native_decide`, `0` violations, `847` locked hashes, GRH interface `PASS`)**:
  - **Wave 3 newly promoted (`+8` modules, `+21` proved theorems, all `[propext, Classical.choice, Quot.sound]`, unconditional — zero RH/GRH, zero exceptional set)**:
    - `Andrica.RosserIwaniecMainTerms` (`A2_01e2`, 2 thms): exact Mertens positivity/Buchstab telescoping/RI sandwich and full Rosser–Iwaniec linear-sieve main-term barrier theorem (`riMain_asymptotic_barrier_bounds`, damped `W(z)` universal fundamental lemma + `ρ = 91/100` finite contraction).
    - **`Andrica.UnconditionalP4AndricaWindow`** (`A2_02`, 2 thms): unconditional **`P₄`** (`m.primeFactorsList.length ≤ 4`) in every sufficiently large square-root interval `(X, X + ⌊2√X⌋₊ + 1]` and every sufficiently large Andrica window `counterexampleInterval n`.
    - **`Andrica.UnconditionalP3RichertSieve`** (`A2_03`, 2 thms): unconditional **`P₃`** (`m.primeFactorsList.length ≤ 3`) in every sufficiently large square-root interval and every sufficiently large Andrica window `counterexampleInterval n` (Richert logarithmic weighted sieve at `α = 499/1000`, `v = 199/50`, `u = 67/50`, `Λ = 6523/5000`).
    - `Andrica.BilinearSawtoothAndDispersedWrapper` (`A2_04b1`, 3 thms): signed bilinear discrepancy (`T92.2`), 25-line separable Fourier log-interval indicator (`sepLogIntervalApprox`), and `T116.5` dyadic `Q = min(2 H₀ R, Q*)` wrapper.
    - `Andrica.IwaniecEpsBoxDiscretization` (`A2_04a`, 3 thms): box-majorized Rosser–Iwaniec sieve + Buchstab recursion, greedy box-tuple bilinear factorization, and non-coprime squarefree decoupling bound.
    - `Andrica.ExponentialBoxPartition` (`A2_04c1`, 3 thms): monotone `(1 + η)`-exponential box grid globally compatible with `A2_04a.2`, disjoint partition into `≤ (J + 2)^(L + 1)` tuples, and dyadic block partition.
    - `Andrica.SmallLargeDivisorSieveSplit` (`A2_04c2`, 3 thms): `[z₀, z)`-rough box sieve + recursion/sandwich, 1-line product sieve split `L_a U_b + U_a L_b - U_a U_b ≤ a b ≤ U_a U_b`, and main-term factorization.
    - `Andrica.LevelPointFiveEightFiveEngine` (`A2_04b2`, 3 thms): unconditional level `D = X^{0.585}` general bilinear (`≤ C X^{0.498}`), smooth high-`b` Type-`I₁`/`I₂` (`≤ C X^{0.498}`), and 4-variable cross-coupled `P < a b ≤ P'` (`≤ C X^{0.4985}`) discrepancy engines.
  - **Wave 2 foundations (`+8` modules, `+28` proved theorems)**: `DirichletPolyMVT` (`A1_01`), `ExternalProofBridges` (`E_01`), `MertensProductAsymptotics` (`A2_01a`), `BuchstabAndBrunPureSieve` (`A2_01b`), `CoprimeSelbergUpperBound` (`A2_01c`), `RosserIwaniecComb` (`A2_01d`), `LinearSieveBarriers` (`A2_01e1`), and `RichertWeightedSieveIdentity` (`A2_03a`).
  - **Pre-Wave-2 foundations**: kernel-verified ladder `< 10,000,733` (`Verified10M.lean`); unconditional density-1, `E(N) ≤ √p_N`, sharp Brun–Titchmarsh (`T94`), `O(p^{23/48})` Jacobi asymptotic (`T168`), `1`-step Weyl `(1/6, 2/3)` sawtooth cancellation up to `θ < 17/30` (`T180`/`T192`), `T116.5` dispersed Type-II, Vaughan + `L²` (`T97`), Liouville certificates (`T188`), and RH `O((log 2p_N)³)` sparsity (`T53`/`T54`) + `200,000 √p log p` (`T78`).
- **Gate −1 / Gate 0 Track B audits complete (`0` new OSC Lean files staged)**:
  - `B2_01` (`Pruned #39`): `T191` (`c_d ≤ 0` twists) refuted by KKT (`0/99` violations) and retired.
  - `B1_01` (`Pruned #40`): `RH + GUE + L²` higher-moment routes refuted by `B6`.
  - `B1_02` (`Pruned #41`): balanced-semiprime `[X^{14/30}, X^{15/30}]` dispersion (`1D Selberg → 2.067×`, `CS_p1 → 2.737×`, `CS_m → ∞`, `T165.2` `0/120` pass) retired.
  - `B2_02` (`Pruned #42`): surgical-gap filter `M_surg(x₀)` certified; all computable 4-level zero-resonance bounds on `M₄(X, √X)` blow up to `Θ(X^{5/2} (log X)^k)` and retired.
- **External Lean proofs (`v4.36.0`, GPL-3.0 — reused via `ExternalProofBridges.lean`)**: `senamakel/cramer-rh` (`22/25 √x log x` on RH) and `senamakel/erdos-233` (`O(N log⁴ N)` on RH). Published (non-Lean): Sorenson–Webster (2025) implies Andrica below `≈ 4.97 × 10²⁷`.

## Active work queue (Wave 4: Unconditional worst-window `P₂`)

| Track | Active / Next Deliverable | Status & Dependencies |
| --- | --- | --- |
| **A2 (`P₄`, `P₃`)** | Unconditional **`P₄`** (`A2_02`) and **`P₃`** (`A2_03`) in every sufficiently large `counterexampleInterval n`. | **PROVED, PROMOTED & LOCKED** (`847` hashes). |
| **A2 (`P₂`)** | `A2_04c3` (`BoxRoughMainTermAsymptotics`) + `A2_04b3` (`VaughanPrimeDiscrepancyAssembly` at `D = X^{0.585}`) → `A2_04c` (`UnconditionalP2AndricaWindow`, Chen-type `P₂` in every large `counterexampleInterval n`). | `A2_04c3` & `A2_04b3` actively compiling now; `A2_04c` staged for immediate dispatch on completion. |
| **B (Direct)** | Strict Gate −1 (`1+λ`, `B6`, `J_CRT`, `M_surg(x₀)`) + Gate 0 filter in `research/scratch/`. Zero OSC Lean churn. | All 4 Track B probes cleanly evaluated; `M_surg(x₀)` added to permanent filter suite. |

## Trust, audit & governance

- **Anti-Churn Rule**: Zero new OSC Lean files without passing Gate −1 + Gate 0 and having a non-circular proof plan.
- **License hygiene**: Never vendor GPL-3.0 (`cramer-rh`, `erdos-233`) or unlicensed (`riemann-hypothesis`) code into canonical `Andrica/`.
- **Task IDs**: Globally unique track-prefixed IDs (`A1_01`, `A2_01a..e2`, `A2_02`, `A2_03`, `A2_04a..c3`, `E_01`, `B1_01..02`, `B2_01..02`). Refresh counts via `scripts/check.sh` before every commit.
