# Current research state

Updated November 29, 2026 after the signed cofactor-divisor tests. See `STRATEGY.md` for the plan and `WHITEBOARD.md` for the proof ledger.

## What is established

`AndricaConjecture` (`∀ n, √p_{n+1} - √p_n < 1`) remains **open**.
- **Canonical `Andrica` (`218` modules, `1,140` proved, `0` stubs, `0` `native_decide`, `0` violations, `926` locked hashes, GRH interface `PASS`)**:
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

B1_27–28 cap the contribution from products of two primes above $p^{1/6}$ with product at most $\sqrt p$ at $(0.981189+o(1))H$. [Pair estimate](scratch/b1_27_semiprime_carriers.md)

Lean gives every prime partner of a fourth-root-rough composite an even neighboring cofactor. At $\kappa=.41$ the tested single-hit transfers remove less than $0.077H$ eventually. Restoring triple bins leaves at most $0.001671H$ in the tested signed family. [Lean theorem](../Andrica/RoughCofactorNeighbor.lean) · [Bounds and construction](scratch/b1_38_singleton_circuits.md)

A1_08 and A1_11 bound the paired Perron integral. A single-gap estimate still needs signs across wide factor ranges. [Kernel](../Andrica/PerronSquareBand.lean) · [Obstruction](scratch/a1_11_single_label_square.md) · [Narrow ranges](scratch/a1_13_rough_truncation.md)

On paper a sufficiently large empty window requires more than $.5173H/\log p$ distinct semiprimes with both factors above $p^{1/6}$. All 664,579 starts through $10^7$ pass the revised upper trial. The remaining positive terms need two cofactor primes above $p^{.001/\lceil32\log\log p\rceil}$ after signed cancellation. [All-start bounds](scratch/b1_81_prime_partner_sieve.md) · [Forced divisors](scratch/b1_85_small_prime_rows.md)

A fixed-denominator quadratic root search of radius $o(p^{3/4}/\sqrt{\log p})$ misses over $.000496H/\log p$ rough composites with unrestricted certificates in every sufficiently large window. [Small quadratic roots](scratch/b3_12_small_roots.md)

Two direct estimates remain open. B1_21 isolates a signed Vaughan Type II sum and the complementary factor classes at the same prime start. B1_22 establishes the shorter-window sieve and a bound on high disjoint pairs that still permits an isolated bad gap. The Richert bound now gives a necessary semiprime count for any sufficiently large prime-free window. [Work order and targets](STRATEGY.md#track-b--direct-worst-gap-proof-search-toward-andricaconjecture-primary-research-track-scratch-first) · [Audit and finite evidence](ANDRICA_RESEARCH_AUDIT_2026-11-28.md)

| Track | Status | Remaining Mathematical Barrier |
| --- | --- | --- |
| **A2 (Worst-Window `P₄ → P₃ → P₂`)** | **COMPLETE** (`P₄`, `P₃`, and Chen-type `P₂` proved, promoted, and locked in every sufficiently large `counterexampleInterval n`). | Eliminating the semiprime case `p₁ p₂` (`P₂ → P₁`) hits the classical parity barrier (`1 + λ` model); unconditional short-interval prime existence at length `√X` remains open. |
| **A1 (exception count)** | Weighted endpoints and a lower bound for single-interval absolute integrals proved. | Control the remaining signed contributions across wide factor ranges. An isolated failure remains possible. |
| **B1 (direct worst-gap search)** | B1_21 gives an unconditional scratch upper coefficient $1.810526516$ for semiprimes with smaller factor in $[p^{1/4},p^{1/3}]$. Switching from the canonical product sieve and repricing marked pairs gives a direct allowance above $3.0419531$ for $K_{\rm all}$. [Derivation and checks](scratch/b1_21_joint_semiprime.md) | Prove the joint excess over the frozen reference is eventually at most $0.69$ and join the onset to the finite prefix. Its maximum on the 664,414 required starts was $0.468192$ rounded up. The signed Vaughan Type II contribution and its complementary factor classes remain open. |
| **B1 (shorter-window clusters)** | Empty intervals of each fixed square-root width force normalized residual $\ge2.818$. Simultaneous high disjoint flanks occur at most $O_\varepsilon(X^{183/260+\varepsilon})$ times per prescribed shift on paper. [Proof and finite gates](scratch/b1_22_short_window_clusters.md) | A failed gap forces about $\sqrt X/4$ pairs at shift $h$. A uniform bound below that count, or the short-lag aggregate in the note, remains open. |
| **B1 (abstract sieve)** | Two weights change at a genuine tiny-cofactor boundary and improve the integral, but the capped family still has margin at most −0.039578120593. Three specified affine families fail continuous rational certificates. [Boundary weights](scratch/b1_14_boundary_weights.md) · [Affine certificates](scratch/b1_16_affine_weights.md) | The unrestricted guaranteed prime proportion satisfies $0\le C^-<0.300863187723$. Its positivity remains open. [Fragmentation bound](scratch/b1_15_full_fragmentation.md) · [All route verdicts](ANDRICA_STRATEGY_VERDICTS.md) |

## Trust, audit & governance

- **Anti-Churn Rule**: Zero new OSC Lean files without passing Gate −1 + Gate 0 and having a non-circular proof plan.
- **License hygiene**: Never vendor GPL-3.0 (`cramer-rh`, `erdos-233`) or unlicensed (`riemann-hypothesis`) code into canonical `Andrica/`.
- **Task IDs**: Globally unique track-prefixed IDs (`A1_01..13`, `A2_01a..e2`, `A2_02`, `A2_03`, `A2_04a..c3`, `A2_05`, `E_01`, `B1_01..85`, `B2_01..02`, `B3_01..12`). Refresh counts via `scripts/check.sh` before every commit.
