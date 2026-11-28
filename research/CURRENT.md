# Current research state

Updated November 27, 2026 (Carbon Coordinator — Wave 2 promoted, Wave 3 active on worst-window `P₄ → P₃ → P₂`). Read `STRATEGY.md` for the authoritative plan and gates; grep `WHITEBOARD.md` for the OSC Ledger and historical archive.

## What is established

`AndricaConjecture` (`∀ n, √p_{n+1} - √p_n < 1`) remains **open**.
- **Canonical `Andrica` (`191` modules, `1,040` proved, `0` stubs, `0` `native_decide`, `0` violations, `826` locked hashes)**:
  - **Wave 2 newly promoted (`+8` modules, `+28` proved theorems, all `[propext, Classical.choice, Quot.sound]`)**:
    - `Andrica.DirichletPolyMVT` (`A1_01`, 4 thms): weighted, uniform `(T + 20 N)`, and shifted-interval Montgomery–Vaughan Dirichlet-polynomial mean value theorems from `Andrica.Vendor.HilbertReal`.
    - `Andrica.ExternalProofBridges` (`E_01`, 3 thms): license-clean type-level bridges for `senamakel/cramer-rh` (`22/25 √x log x` → `CramerGapBridge (22/25) 2` + all-`n` bound via `Verified`) and `senamakel/erdos-233` (RH-free shell exception count).
    - `Andrica.MertensProductAsymptotics` (`A2_01a`, 3 thms): unconditional Mertens' 1st, effective 2nd difference, and 3rd (`log N * ∏_{p < N} (1 - 1/p) → e^{-γ}`).
    - `Andrica.BuchstabAndBrunPureSieve` (`A2_01b`, 4 thms): Bonferroni Brun pure sieve, exact 1-step Buchstab identity, and roughness-to-`Ω` ceiling.
    - `Andrica.CoprimeSelbergUpperBound` (`A2_01c`, 3 thms): `q`-smooth Selberg `Λ²` weights, sieve upper bound, and 3-regime `J_q(R)` lower bounds (direct, inclusion–exclusion, Rankin).
    - `Andrica.RosserIwaniecComb` (`A2_01d`, 4 thms): Rosser–Iwaniec `β = 2` combinatorial bounds, exact `G±` Buchstab recursion, and Iwaniec greedy well-factorability.
    - `Andrica.LinearSieveBarriers` (`A2_01e1`, 3 thms): `CHAMP-1B` closed-form elementary 3-piece/2-piece barriers (`riPhiUpper`, `riPhiLower`), monotonicity, and exact integral Buchstab differential inequalities.
    - `Andrica.RichertWeightedSieveIdentity` (`A2_03a`, 4 thms): Richert almost-prime criterion (with Gate 0 inclusive `p ≤ ⌊y⌋₊` fix), expansion, `p²`-divisibility bound, and certified `P₃` / `P₂` Option A & B brackets.
  - **Pre-Wave-2 foundations**: kernel-verified ladder `< 10,000,733` (`Verified10M.lean`); unconditional density-1, `E(N) ≤ √p_N`, sharp Brun–Titchmarsh (`T94`), `O(p^{23/48})` Jacobi asymptotic (`T168`), `1`-step Weyl `(1/6, 2/3)` sawtooth cancellation up to `θ < 17/30` (`T180`/`T192`), `T116.5` dispersed Type-II, Vaughan + `L²` (`T97`), Liouville certificates (`T188`), and RH `O((log 2p_N)³)` sparsity (`T53`/`T54`) + `200,000 √p log p` (`T78`).
- **Gate −1 / Gate 0 Track B audits complete (`0` new OSC Lean files staged)**:
  - `B2_01` (`Pruned #39`): `T191` (`c_d ≤ 0` twists) refuted by KKT (`0/99` violations) and retired.
  - `B1_01` (`Pruned #40`): `RH + GUE + L²` higher-moment routes refuted by `B6`.
  - `B1_02` (`Pruned #41`): balanced-semiprime `[X^{14/30}, X^{15/30}]` dispersion (`1D Selberg → 2.067×`, `CS_p1 → 2.737×`, `CS_m → ∞`, `T165.2` `0/120` pass) retired.
  - `B2_02` (`Pruned #42`): surgical-gap filter `M_surg(x₀)` certified; all computable 4-level zero-resonance bounds on `M₄(X, √X)` blow up to `Θ(X^{5/2} (log X)^k)` and retired.
- **External Lean proofs (`v4.36.0`, GPL-3.0 — reused via `ExternalProofBridges.lean`)**: `senamakel/cramer-rh` (`22/25 √x log x` on RH) and `senamakel/erdos-233` (`O(N log⁴ N)` on RH). Published (non-Lean): Sorenson–Webster (2025) implies Andrica below `≈ 4.97 × 10²⁷`.

## Active work queue (Wave 3–4: Unconditional worst-window `P₄ → P₃ → P₂`)

| Track | Active / Next Deliverable | Status & Dependencies |
| --- | --- | --- |
| **A2 (`P₄`, `P₃`)** | `A2_01e2` (`RosserIwaniecMainTerms`: 5-lemma damped-induction + `ρ=91/100` contraction) → `A2_02` (`P₄`) + `A2_03` (`P₃`) in every large `counterexampleInterval n`. | `A2_01e2` dispatched now; `A2_02` & `A2_03` staged and ready immediately after `A2_01e2`. |
| **A2 (`P₂`)** | `A2_04b1` (`T92.2` signed bilinear + 25-line separable Fourier log-interval indicator + `T116.5` `Q=min(2H₀R, Q*)` dyadic wrapper) + `A2_04a` (Iwaniec `ε`-box discretization) → `A2_04b2` + `A2_04c` (`P₂` at `α = 0.585`, Gate 0 verified). | `A2_04b1` compiling now; `A2_04a` staged for immediate parallel dispatch. |
| **B (Direct)** | Strict Gate −1 (`1+λ`, `B6`, `J_CRT`, `M_surg(x₀)`) + Gate 0 filter in `research/scratch/`. Zero OSC Lean churn. | All 4 Track B probes cleanly evaluated; `M_surg(x₀)` added to permanent filter suite. |

## Trust, audit & governance

- **Anti-Churn Rule**: Zero new OSC Lean files without passing Gate −1 + Gate 0 and having a non-circular proof plan.
- **License hygiene**: Never vendor GPL-3.0 (`cramer-rh`, `erdos-233`) or unlicensed (`riemann-hypothesis`) code into canonical `Andrica/`.
- **Task IDs**: Globally unique track-prefixed IDs (`A1_01`, `A2_01a..e2`, `A2_02`, `A2_03`, `A2_04a..c`, `E_01`, `B1_01..02`, `B2_01..02`). Refresh counts via `scripts/check.sh` before every commit.
