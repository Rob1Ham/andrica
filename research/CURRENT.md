# Current research state

Updated November 29, 2026 after the paired Perron theorem and separated semiprime test. See `STRATEGY.md` for the plan and `WHITEBOARD.md` for the proof ledger.

## What is established

`AndricaConjecture` (`∀ n, √p_{n+1} - √p_n < 1`) remains **open**.
- **Canonical `Andrica` (`213` modules, `1,132` proved, `0` stubs, `0` `native_decide`, `0` violations, `918` locked hashes, GRH interface `PASS`)**:
  - **A2_05.** For every fixed $0<c<e^{-\gamma}/4000$, every sufficiently large integer-start or prime-start window contains more than $cH/\log X$ distinct rough primes or semiprimes of positive Richert weight. The proof gives an eventual bound. A prime-free window would have to supply the entire count with semiprimes. [Theorems](../Andrica/UnconditionalP2AndricaWindow.lean)
  - **Wave 4 promoted (`+3` modules, `+5` proved theorems, all `[propext, Classical.choice, Quot.sound]`, unconditional — zero RH/GRH, zero exceptional set)**:
    - `Andrica.BoxRoughMainTermAsymptotics` (`A2_04c3`, 1 thm): `[z₀, z)`-rough box-majorized Rosser–Iwaniec linear-sieve main-term barrier theorem (`riBoxRoughMain_asymptotic_barrier_bounds`, two-step cutoff induction + `0.96^N` contraction).
    - `Andrica.VaughanPrimeDiscrepancyAssembly` (`A2_04b3`, 2 thms): unconditional level `D = X^{0.585}` product-sieve (`eventually_product_sieve_discrepancy_level_point585`) and dyadic-blocked Richert Vaughan prime-twisted (`eventually_richert_prime_twisted_discrepancy_level_point585`) discrepancy bounds `≤ H / (log X)^2`.
    - **`Andrica.UnconditionalP2AndricaWindow`** (`A2_04c`, 2 thms): **unconditional Chen-type `P₂`** (`m.primeFactorsList.length ≤ 2`, a prime or semiprime) in every sufficiently large square-root interval `(X, X + ⌊2√X⌋₊ + 1]` (`eventually_exists_P2_in_sqrt_interval`) and every sufficiently large Andrica window `counterexampleInterval n` (`eventually_exists_P2_in_counterexampleInterval`).
  - **Wave 3 promoted (`+8` modules, `+21` proved theorems, all unconditional)**:
    - **`Andrica.UnconditionalP4AndricaWindow`** (`A2_02`, 2 thms) & **`Andrica.UnconditionalP3RichertSieve`** (`A2_03`, 2 thms): unconditional `P₄` and `P₃` in every sufficiently large square-root interval and Andrica window.
    - `Andrica.RosserIwaniecMainTerms` (`A2_01e2`, 2 thms), `Andrica.BilinearSawtoothAndDispersedWrapper` (`A2_04b1`, 3 thms), `Andrica.IwaniecEpsBoxDiscretization` (`A2_04a`, 3 thms), `Andrica.ExponentialBoxPartition` (`A2_04c1`, 3 thms), `Andrica.SmallLargeDivisorSieveSplit` (`A2_04c2`, 3 thms), `Andrica.LevelPointFiveEightFiveEngine` (`A2_04b2`, 3 thms).
  - **Wave 2 foundations (`+8` modules, `+28` proved theorems)**: `DirichletPolyMVT` (`A1_01`), `ExternalProofBridges` (`E_01`), `MertensProductAsymptotics` (`A2_01a`), `BuchstabAndBrunPureSieve` (`A2_01b`), `CoprimeSelbergUpperBound` (`A2_01c`), `RosserIwaniecComb` (`A2_01d`), `LinearSieveBarriers` (`A2_01e1`), and `RichertWeightedSieveIdentity` (`A2_03a`).
  - **Pre-Wave-2 foundations**: kernel-verified ladder `< 10,000,733` (`Verified10M.lean`); unconditional density-1, `E(N) ≤ √p_N`, sharp Brun–Titchmarsh (`T94`), `O(p^{23/48})` Jacobi asymptotic (`T168`), `1`-step Weyl `(1/6, 2/3)` sawtooth cancellation up to `θ < 17/30` (`T180`/`T192`), `T116.5` dispersed Type-II, Vaughan + `L²` (`T97`), Liouville certificates (`T188`), and RH `O((log 2p_N)³)` sparsity (`T53`/`T54`) + `200,000 √p log p` (`T78`).
- **Gate −1 / Gate 0 Track B audits complete (`0` new OSC Lean files staged)**:
  - `B2_01` (`Pruned #39`): `T191` (`c_d ≤ 0` twists) refuted by KKT (`0/99` violations) and retired.
  - `B1_01` (`Pruned #40`): `RH + GUE + L²` higher-moment routes refuted by `B6`.
  - `B1_02` (`Pruned #41`): balanced-semiprime `[X^{14/30}, X^{15/30}]` dispersion (`1D Selberg → 2.067×`, `CS_p1 → 2.737×`, `CS_m → ∞`, `T165.2` `0/120` pass) retired.
  - `B2_02` (`Pruned #42`): surgical-gap filter `M_surg(x₀)` certified; all computable 4-level zero-resonance bounds on `M₄(X, √X)` blow up to `Θ(X^{5/2} (log X)^k)` and retired.
- **External Lean proofs (`v4.36.0`, GPL-3.0 — reused via `ExternalProofBridges.lean`)**: `senamakel/cramer-rh` (`22/25 √x log x` on RH) and `senamakel/erdos-233` (`O(N log⁴ N)` on RH). Published (non-Lean): Sorenson–Webster (2025) implies Andrica below `≈ 4.97 × 10²⁷`.

## Frontier & open gap

B1_30 raises the unconditional paper lower bound for $(P+W_m)/N$ from $0.24338$ to $0.48621$, where $N=H/\log p$, $P$ counts primes, and $W_m$ weights middle semiprimes. The relaxed signed target $(W_m-3P)/N\le0.48$ remains open on $P/N<0.73948$. Earlier row data permit a reweighting that violates it. [Richert bound and model](scratch/b1_30_factorable_richert.md)

B1_27–28 bound log weight on proper cofactors that are products of two primes above $p^{1/6}$ and at most $\sqrt p$ in product by $(0.981189+o(1))H$. [Pair estimate](scratch/b1_27_semiprime_carriers.md)

Lean gives every prime partner of a fourth-root-rough composite an even neighboring cofactor. At $\kappa=.41$ the tested single-hit transfers remove less than $0.077H$ eventually. Restoring triple bins leaves at most $0.001671H$ in the tested signed family. [Lean theorem](../Andrica/RoughCofactorNeighbor.lean) · [Bounds and construction](scratch/b1_38_singleton_circuits.md)

A1_08 proves the weighted endpoint estimate. A1_11 proves that the inverse-width band retains at least 1/32 of coefficient energy under its length bound. Taking absolute values term by term loses too much for a single gap, even for genuine prime products. Direct counts handle narrow factor ranges. [Paired kernel](../Andrica/PerronSquareBand.lean) · [Prime-product obstruction](scratch/a1_11_single_label_square.md) · [Narrow factor ranges](scratch/a1_13_rough_truncation.md)

B1_39 requires more than $0.05579(H/\log p)^2$ ordered coprime semiprime pairs with separated smaller factors at any sufficiently large failed start. Ordinary starts can also exceed that threshold. Test a signed comparison at the same start. [Separated semiprime pairs](scratch/b1_39_separated_semiprimes.md)

B3_04 requires period exponent $5/16$. B3_05 also requires factor ranges of positive normalized logarithmic width and excludes narrow cubic and tetrahedral constructions on paper. [Factor ranges and gate](scratch/b3_05_cubic_scales.md)

| Track | Status | Remaining Mathematical Barrier |
| --- | --- | --- |
| **A2 (Worst-Window `P₄ → P₃ → P₂`)** | **COMPLETE** (`P₄`, `P₃`, and Chen-type `P₂` proved, promoted, and locked in every sufficiently large `counterexampleInterval n`). | Eliminating the semiprime case `p₁ p₂` (`P₂ → P₁`) hits the classical parity barrier (`1 + λ` model); unconditional short-interval prime existence at length `√X` remains open. |
| **A1 (exception count)** | Weighted endpoints and a lower bound for single-interval absolute integrals proved. | Control the remaining signed contributions across wide factor ranges. An isolated failure remains possible. |
| **B (Direct Worst-Gap Search)** | All 4 scratch probes cleanly evaluated; `M_surg(x₀)` added to permanent Gate −1 suite. Zero OSC churn. | Any future direct proposal must beat `1 + λ`, `B6`, `J_CRT`, and `M_surg(x₀)` simultaneously in `research/scratch/` before any Lean promotion. |

## Trust, audit & governance

- **Anti-Churn Rule**: Zero new OSC Lean files without passing Gate −1 + Gate 0 and having a non-circular proof plan.
- **License hygiene**: Never vendor GPL-3.0 (`cramer-rh`, `erdos-233`) or unlicensed (`riemann-hypothesis`) code into canonical `Andrica/`.
- **Task IDs**: Globally unique track-prefixed IDs (`A1_01..13`, `A2_01a..e2`, `A2_02`, `A2_03`, `A2_04a..c3`, `A2_05`, `E_01`, `B1_01..02`, `B1_23..39`, `B2_01..02`, `B3_01..05`). Refresh counts via `scripts/check.sh` before every commit.
