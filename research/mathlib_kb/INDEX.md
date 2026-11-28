# Mathlib v4.36.0 Knowledge Base for Andrica's Conjecture

Pinned Mathlib revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover/lean4:v4.36.0`).
Local source root: `.lake/packages/mathlib/Mathlib` (accessible inside the standard sandbox).

## Purpose & Protocol

Before proving any helper lemma or designing a new research track:
1. **Check the curated catalogs below** so we never re-prove results already established in Mathlib.
2. **Search local Mathlib declarations** via the sandbox-safe indexer:
   ```bash
   python3 scripts/kb_search.py "<regex>" --module NumberTheory
   ```
3. **Feed discoveries back**:
   - **Neon provers** report any helpful Mathlib theorem they used (or wished existed) in their completion summary.
   - **Carbon coordinator** audits completed proofs during each re-evaluation cycle, replaces hand-rolled proofs with direct Mathlib lemmas where possible, and appends newly verified Mathlib patterns to these catalog files.

## Domain Catalogs

| File | Coverage | Strategic Relevance to Andrica |
| :--- | :--- | :--- |
| `01_primes_nth_counting.md` | `Nat.nth`, `Nat.count`, `Nat.primeCounting` (`π`, `π'`), `primesBelow`, `primesLE` | Defines $p_n = \text{nth Prime } n$, Galois connection `gc_count_nth`, and `nth_add_one_le_iff` (foundation of sparse prime ladders). |
| `02_bertrand_chebyshev_pnt.md` | `Bertrand`, `Chebyshev` (`θ`, `ψ`), `WeakPNT` ($\pi(x) \sim x/\log x$, $p_{n+1} \sim p_n$, short intervals) | Gives global $p_{n+1} < 2p_n$, `exists_prime_of_theta_lt`, asymptotic prime gap $o(p_n)$, and density-1 Andrica theorems. |
| `03_sqrt_primality_sieves.md` | `Analysis.Real.Sqrt`, `Nat.sqrt`, `NormNum.Prime`, `LucasPrimality`, `SelbergSieve`, `ZetaZeros` | Bridges real $\sqrt{p_{n+1}} - \sqrt{p_n} < 1$ to pure `ℕ` $(g_n - 1)^2 < 4p_n$, kernel primality certificates, and upper-bound sieves. |
| `04_discovered_patterns.md` | Living log of Mathlib idioms, tactic recipes, and gotchas discovered across Neon waves | Accumulates high-leverage proof patterns and prevents repeated tactic pitfalls. |
| `05_finset_asymptotics_chebyshev.md` | `Finset.sum_range_sub`, `card_nsmul_le_sum`, `isLittleO_log_rpow_atTop`, `Chebyshev.pi_ge_of_four_le` | Powers Track C (`T06`–`T07`) and Track E effective non-asymptotic exception-density & short-interval bounds. |
| `06_oppermann_rpow_primorial.md` | `Nat.sqrt`, discrete Oppermann trick, `Real.rpow_inv_lt_iff_of_pos`, root `primorial` wheel sieve | Powers Track D (`T08`–`T10`) conditional reductions and Track E primorial wheel & Chebyshev `nthPrime` bounds. |
| `07_rh_grh_lfunctions.md` | `lsernau/grh-lean` 5 RH/GRH signatures, `DirichletContinuation`, `Nonvanishing`, Schoenfeld `θ` & `Nat.log` dyadic shells | Powers Track F (`T13`–`T16`) RH/GRH hierarchy, explicit all-`n` Schoenfeld root-gap bounds, and global `O(log⁴ p_N)` exception sparsity. |
| `08_post_grh_ap_pratt.md` | `lsernau/grh-lean` v4.36 `Fact` bridge, `entireL` + `logDeriv`, `WeakPNT` primes in APs, Pierpont `lucas_primality` | Powers Wave 5 (`T17`–`T21`): GRH supplied as a `Fact` hypothesis (conditional), analytic `logDeriv`, AP density-1, critical-line `↔`, and $10^{15}$ Pratt steps. |
| `09_perron_pratt_tree.md` | Cauchy–Goursat Perron contour shift, `LSeries ↔ logDeriv(entireL)`, `ψ - θ ≤ 3(log 4 + 4)√x`, recursive `PrattTree` & `pratt_prime` | Powers Wave 6 (`T22`–`T25`): residue-free GRH Perron line shift, explicit Perron `ψ → θ` Andrica bridges, arbitrary-prime Pratt tactic, and `500k` ladder. |
| `10_normnum_smoothed_cauchy_mvt.md` | `@[norm_num]` `NormNumExt` API, `integrable_inv_one_add_mul_sq`, `Liouville` Cauchy sphere bounds, `Convex.image_sub_le_mul_sub_of_deriv_le` | Powers Waves 7–8 (`T26`–`T30`): `@[norm_num]` Pratt verifier, `1M` & `10^{12}` ladders, Cesàro `ψ₁` unsmoothing, Cauchy `logDeriv` bounds, and GRH `α < 1/2` phase transition. |
| `11_wave8_mellin_bc_counterexample.md` | `Nat.minFac`, `Nat.floor_add_natCast`, `MellinInversion` (`mellinInv_mellin_eq`), `BorelCaratheodory`, `HasPrimitives` (`isExactOn_ball`), `integral_cpow` | Powers Stage I Wave 8 (`T31`–`T34`): counterexample smoothness & divisor injection, exact `ψ₁` Mellin–Perron representation, Borel–Carathéodory `logDeriv` bounds, and differenced short-interval kernels. |
| `12_wave9_euler_maclaurin_shifted_perron_binom.md` | `Int.fract` Euler–Maclaurin `entireL 1`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `integral_Ioi_of_hasDerivAt_of_nonneg'`, `Choose.Factorization`, `Prime.dvd_ascFactorial_iff` | Powers Wave 9 (`T35`–`T38`): zero-Stirling polynomial growth & Borel–Carathéodory `logDeriv` bounds, improper shifted Cesàro–Perron `O(√x log⁴ x)`, zero-bridge `α < 1/2` Smarandache–Andrica, and Prong 3 Kummer binomial gateways. |
| `12_wave9_growth_jensen_bridges.md` | `regularL` Euler–Maclaurin continuation, `LSeries_one_mul_Lseries_moebius`, `AnalyticOnNhd.sum_divisor_le`, `differentiableOn_dslope` rectangle trick | Powers Stage I Wave 9 (`T35`–`T36`): vertical `entireL` bounds, Jensen local zero decomposition, zero-bridge `PerronPsiLogSqBound` discharge, and short-interval `ψ` bridges. |
| `13_wave10_gaussian_plancherel_fejer_hyperbolic.md` | `fourierIntegral_gaussian`, `integral_gaussian`, `Chebyshev.psi_eq_sum_theta'`, `rpow_sub_rpow_le_of_pos`, `Nat.factorial_le_pow` | Powers Stage II Wave 10 (`T39`–`T42`): Gaussian-Plancherel $L^2$ second-difference engine, zero-bridge `O(log⁵ p_N)` global exception sparsity, exact hyperbolic divisor identity, and Prong 1 Fejér tent minorant. |

## Critical Mathlib v4.36.0 Gotchas

- **Deprecated module**: Do **not** `import Mathlib.Data.Real.Sqrt` (deprecated `2026-05-28`). Always `import Mathlib.Analysis.Real.Sqrt`.
- **Infinite prime set**: Use `Nat.infinite_setOfPred_prime : (Set.ofPred Nat.Prime).Infinite` when instantiating `Nat.nth` lemmas (`nth_strictMono`, `nth_lt_nth`, `nth_add_one_le_iff`, `count_nth_of_infinite`). Note `surjective_count_of_infinite_setOf` is deprecated in favor of `surjective_count_of_infinite_setOfPred`.
- **`norm_num` primality limit**: `Mathlib.Tactic.NormNum.Prime` works cleanly in the kernel below $2^{25} \approx 3.35 \times 10^7$, after which deep proof terms can overflow the kernel stack. Above $2^{25}$, use `lucas_primality` (`Mathlib.NumberTheory.LucasPrimality`) for kernel-checked Pratt certificates.
- **0-indexed `Nat.nth`**: In Mathlib, `Nat.nth Nat.Prime 0 = 2`, `Nat.nth Nat.Prime 1 = 3`, etc. Always document indexing clearly (`n : ℕ` 0-indexed corresponds to classical $p_{n+1}$).
- `14_wave11_selberg_dirichlet_poly_hyperbola.md`: Shifted-pole Fourier integral by parts, finite Gaussian-bucket `L²` inequality, two-case `dslope` Cauchy bound, general prime-free `ψ` jump, and symmetric `D = Nat.sqrt U` Dirichlet hyperbola (`Wave 11`).
- `15_wave12_modular_ap_buchstab.md` — Non-principal `DirichletCharacter` partial sums & `Re s ≥ 1/16` continuation, quarter-line zero factorization for `entireL χ`, `sum_char_inv_mul_char_eq` modular bridge discharges, and exact depth-1 Buchstab smooth+cofactor partition (`T47`–`T49`).
- `16_wave13_zero_sum_explicit_smooth.md` — Exact critical-line zero-sum formula (`PairCorrelationGapBridge` discharge), explicit `10^{12}` Cramér `O(log p_n)` bound, and `Ω(m) ≥ 3` / `minFac^3 ≤ U_n` smooth anatomy (`T50`–`T52`).
- `17_wave14_cubic_sparsity_maxsmoothdiv_2m.md` — Fixed-`η = 1 / (4√X)` single-scale $L^2$ method (`O(log² X)` shell / `O(log³ p_N)` global & modular counterexample sparsity), `Mathlib.NumberTheory.Divisors` maximal smooth divisor `maxSmoothDiv`, and `2M` Pratt `run_tac` ladder (`T53`–`T56`).
- `18_wave15_sieve_vandermonde_minkowski_poisson.md` — Vandermonde & superfactorial divisibility, polynomial resultant/Wronskian/root multiplicity, Minkowski `ZSpan`, Selberg sieve & `Ω`/`ω`, non-deprecated Kummer `Nat.factorization_choose`, Poisson summation, Stirling, and quadratic reciprocity (`Wave 15+`).

- `19_wave18_large_sieve_digamma_cramer.md` — Apache-2.0 vendored Montgomery–Vaughan weighted/uniform large sieve, Montgomery's inequality, `SumMuSqPhi`, and `Digamma.re_digamma_le'` (`calr3/ternary-goldbach` `330a61c7`), short-interval Brun–Titchmarsh (`T76`), 1-Lorentzian `√3` sinc majorant & extended-support CMS Fejér reduction (`T77`), and `10^7×` tighter explicit Cramér constant (`10^5 * log p_n`, `T78`).
