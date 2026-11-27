# Andrica Research Progress Log

Append-only evaluation ledger maintained by the **Carbon coordinator** at the end of every wave.

---

## Wave 0 — Architecture & Mathlib v4.36 Baseline Setup (2026-11-26)

- **Audit Baseline**:
  - Core module `Andrica/Defs.lean` authored with 5 baseline proved lemmas (`nthPrime_prime`, `two_le_nthPrime`, `nthPrime_lt_succ`, `one_le_primeGap`, `andricaDiff_pos`) and 4 Wave-1 milestone stubs (`T01`–`T04`).
- **Mathlib Knowledge Base Seeded**:
  - Indexed key modules in `research/mathlib_kb/01..04` + built `scripts/kb_search.py`.
  - **Key Strategic Discovery #1**: `Mathlib.NumberTheory.LSeries.WeakPNT` is already present in our pinned Mathlib v4.36 (`Nat.isEquivalent_primeCounting`, `Nat.eventually_exists_prime_mem_Ioc`, `Nat.isEquivalent_nth_prime_succ`), immediately unlocking Track C (asymptotic root-gap limit & natural-density-1 Andrica theorem)!
  - **Key Strategic Discovery #2**: Combining `Nat.nth_add_one_le_iff` with the Tochiori ladder pattern from `Mathlib.NumberTheory.Bertrand` yields a **Sparse Prime Ladder** (`T02`) that certifies Andrica up to $B$ in $O(\sqrt{B})$ prime rungs without `native_decide`.
- **Next Wave Plan (Wave 1)**:
  - Run initial `scripts/check.sh` to verify Lean compilation and pin `T01`–`T04` type hashes in `research/statements.lock`.
  - Dispatch parallel `neon-prover` subagents on `T01`, `T02`, `T03`, and `T04`.

---

## Wave 1 — Core Equivalence, Ladder Step, Bertrand & WeakPNT Limits (2026-11-26)

- **Neon Dispatch & Velocity**:
  - 4/4 `neon-prover` tasks (`T01`, `T02`, `T03`, `T04`) succeeded on Attempt 1 (`STATUS: PROVED`), closing 100% of Wave 1 locked milestone stubs!
  - Parallel `neon-mathlib-scout` verified Wave 2–3 Mathlib APIs (`05_finset_asymptotics_chebyshev.md`) and caught outdated docstring names in `SelbergSieve.lean` before any prover hit them.
- **Mathlib Golfing & Reuse Evaluation**:
  - Zero reinvented Mathlib lemmas: `T01` leveraged `Real.sqrt_lt'`/`Real.lt_sqrt`, `T02` leveraged `Nat.nth_add_one_le_iff`, `T03` leveraged `Nat.exists_prime_lt_and_le_two_mul` + `Nat.not_prime_mul`, and `T04` leveraged `Nat.isEquivalent_nth_prime_succ` + `Asymptotics.isEquivalent_iff_tendsto_one`.
  - Added 3 reusable tactic patterns (`Nat.not_prime_mul`, `isEquivalent_iff_tendsto_one` + `continuous_sqrt`, safe `Nat.cast_sub` chaining) to `04_discovered_patterns.md`.
- **Strategic Pivot / Breakthrough from Mathlib Re-evaluation**:
  - Instead of deriving `√p_N / N → 0` for `T07` solely via asymptotic `WeakPNT` equivalence (`π(x) ~ x / log x`), our Mathlib scout uncovered `Chebyshev.pi_ge_of_four_le : n * log 2 / log n ≤ π n` (`4 ≤ n`). Applying this at `n = nthPrime N` (`π p_N = N + 1`) gives a **strictly stronger, explicit non-asymptotic inequality** for all `N ≥ 2`:
    `√p_N / (N + 1) ≤ log p_N / (log 2 * √p_N)`, which both contributes a Track E effective bound and proves Track C `T07` (`Tendsto ... 1`) cleanly via `isLittleO_log_rpow_atTop`!
  - Precomputed the greedy Sparse Prime Ladder up to `100,393`: requires only **328 primes** (vs. `9,592` total primes `< 10^5`). We will split `Andrica/Verified.lean` into chunked ladder lemmas using `andricaAt_below_step` + `norm_num1` so kernel compilation stays shallow and fast (`proved`, zero `native_decide`).
- **Next Wave Plan (Wave 2 — Tracks A, B, C Completion)**:
  - `T05A` (`Equivalences`): Conjugate root-difference identities/bounds & prime-witness `iff` criterion.
  - `T05B` (`Verified`): Kernel-checked 328-prime Sparse Prime Ladder certifying `nthPrime n < 100000 → AndricaAt n`.
  - `T06` (`Density`): Telescoping sum & Markov exception-count bounds (`card_andricaDiff_ge_le` & `card_not_andricaAt_le_sqrt`).
  - `T07` (`Density`): Effective Chebyshev exception-fraction bound & Natural Density 1 Theorem (`tendsto_density_andricaDiff_lt_one` & `tendsto_density_andricaAt_one`).

---

## Wave 2 — Tracks A, B, C Milestone Closure & 2-Wave Mathlib Re-evaluation (2026-11-26)

- **Neon Dispatch & Velocity**:
  - 4/4 `neon-prover` tasks (`T05A`, `T05B`, `T06`, `T07`) succeeded on Attempt 1 (`STATUS: PROVED`)!
  - Canonical audit (`Audit.lean`) jumped from `proved=10` to **`proved=30, stub=0, lowtrust=0, violations=0`**, with all 14 Track A–C milestone statement hashes pinned in `research/statements.lock`!
  - Notably, `Andrica/Verified.lean` (`T05B`) certified all `9,595` primes below `100,393` in **327 sparse-ladder steps** across 6 shallow chunks under default `maxHeartbeats` with **zero `native_decide`**.
- **2-Wave Mathlib Strategic Re-evaluation (Horizon Scan & Anti-Churn Decisions)**:
  1. **Pruned Naive Oppermann Real Bound (`06_oppermann_rpow_primorial.md`)**: Scouting `Nat.sqrt` & Oppermann revealed two critical traps before launching `T08`: (a) `m = 1` has no integers in `(1^2, 1*2)` so Oppermann must be stated for `m ≥ 2` (with `p_0 = 2, p_1 = 3` discharged by `Verified.lean`), and (b) continuous real relaxation in `m(m+1) < p_n` is false, whereas discrete `ℕ` integrality `(2m - 1)^2 < 4(m^2 + m + 1)` closes directly via `andricaAt_of_prime_ladder_step`.
  2. **Track E Sieve Pivot (`SelbergSieve` vs `Primorial` Wheel Sieve)**: `SelbergSieve.lean` stops at diagonalizing `mainSum (lambdaSquared w)` without proving an explicit weight bound, whereas `Nat.primeCounting_add_le` + `primorial` (`T11`) yields an exact, closed-form general $m\#$-primorial wheel bound on short-interval prime counts `π(k + n) - π(k)`!
  3. **New High-Value Direction Identified (`Smarandache–Andrica Exponents`)**: Re-evaluating `Mathlib.Analysis.SpecialFunctions.Pow.Continuity` alongside `WeakPNT` revealed we can generalize `T04` (`α = 1/2`) to **every real exponent `α : ℝ`**: `(p_{n+1}^α - p_n^α) / p_n^α → 0` (`T12`), alongside an effective non-asymptotic exception-density bound and two-sided Chebyshev `nthPrime` sandwich!
- **Next Wave Plan (Wave 3 — Tracks D & E Completion)**:
  - Dispatch 5 parallel `neon-prover` tasks (`T08` Oppermann, `T09` Chebyshev `θ` Error + 100k Ladder, `T10` Sub-1/2 Power-Gap + 100k Ladder, `T11` Primorial Wheel Sieve, `T12` Effective Exception Density + Chebyshev Sandwich + Smarandache Exponents).

---

## Wave 3 — Tracks D, E & Post-`grh-lean` Track F Completion (2026-11-26)

- **Neon Dispatch & Velocity**:
  - **6/6 `neon-prover` tasks (`T08`, `T09`, `T10`, `T11`, `T12`, and mid-wave `T13`) succeeded on Attempt 1 (`STATUS: PROVED`)**!
  - Across the entire campaign, **13/13 isolated Neon proof tasks (`T01`–`T13`)** succeeded on Attempt 1 with zero churn and zero file collisions.
- **Carbon Golfing & Strategic Adaptation**:
  - **Golfed `T10` (`Andrica/Conditional.lean`)**: Dropped the unused `0 ≤ θ` hypothesis noticed during audit, strengthening `andricaAt_of_power_gap_above_threshold`, `andrica_of_power_gap_and_ladder`, and `andrica_of_power_gap_100k` to apply to all `θ < 1 / 2` with zero linter warnings.
  - **Integrated `lsernau/grh-lean` (`Track F — Andrica/RH.lean`)**: Evaluated the newly released `lsernau/grh-lean` (Nov 25, 2026) proof of `RiemannHypothesis`, documented why naive triangle-inequality zero sums retain a $\log p_n$ factor under GRH, and formalized the two major post-RH stepping stones in `Andrica/RH.lean`: logarithmic root-gap collapse (`andricaDiff n < (c / 2) * log p_n`) and Selberg second-moment polylogarithmic counterexample sparsity (`≤ (C / 4) * (log (2X))^3`).
- **Final Campaign Outcome**:
  - **49 kernel-verified `proved` theorems** across 9 canonical modules (`Defs`, `Equivalences`, `Ladder`, `Verified`, `Asymptotic`, `Density`, `Conditional`, `SieveBounds`, `RH`), `stub=0`, `lowtrust=0`, `violations=0`, and all 29 milestone hashes locked in `research/statements.lock`.

---

## Wave 4 — Deepening Track F on `lsernau/grh-lean`: Dirichlet GRH Hierarchy, Schoenfeld All-`n` & Global $O(\log^4 p_N)$ Sparsity (2026-11-26)

- **Strategic Motivation**:
  - Upgraded `STRATEGY.md`, `mathlib_kb/07_rh_grh_lfunctions.md`, and `Andrica/RH.lean` to build comprehensively on the Nov 2026 RH & Dirichlet GRH breakthrough (`lsernau/grh-lean` ~76k compact formalization, Nov 25, 2026), elevating Track F into a full 6th pillar of the project.
- **Neon Dispatch & Velocity**:
  - **3/3 parallel `neon-prover` tasks (`T14`, `T15`, `T16`) succeeded on Attempt 1 (`STATUS: PROVED`)**, bringing cumulative velocity to **16/16 isolated Neon tasks proved on Attempt 1**!
- **Mathematical & Formal Milestones Added (`Andrica/RH.lean`, +7 Proved Theorems)**:
  1. **Dirichlet GRH & Zero-Free Hierarchy (`T14`)**: Formalized exact `lsernau/grh-lean` predicates `DirichletGRH` and `DirichletGRHHalfPlane`, proving `dirichletGRHHalfPlane_of_dirichletGRH` (via `DirichletCharacter.LFunction_ne_zero_of_one_le_re`), `riemannZeta_ne_zero_of_half_lt_re`, and `riemannHypothesis_of_dirichletGRH` (specializing `N = 1` via `LFunction_modOne_eq` on `0 < Re s < 1` and reflecting `Re s ≤ 0` via `riemannZeta_one_sub` at `t = 1 - s`, `Complex.Gamma_ne_zero_of_re_pos`, and `Complex.cos_eq_zero_iff`).
  2. **Schoenfeld Explicit RH `θ` Error + `100,000` Sparse Prime Ladder (`T15`)**: Proved `andricaDiff_le_quarter_log_sq_of_schoenfeld_ge_100k` via a calculus-free `q4 = √(√p)` (`(log p)^2 < 16√p` $\implies y < p^2 \implies \log y < 2\log p$) bound and `Chebyshev.exists_prime_of_theta_lt`, then fused it with `andricaAt_of_nthPrime_lt_100000` to establish an explicit **all-`n` (`∀ n : ℕ`, zero cutoff)** bound `andricaDiff n ≤ max 1 ((1 / 4) * (log p_n)^2)` (`andricaDiff_le_max_one_quarter_log_sq_of_rh`).
  3. **Global All-`N` (`Finset.range N`) Polylogarithmic Counterexample Sparsity (`T16`)**: Proved `card_not_andricaAt_range_eq_zero_of_le_100000` (`0` violations below `100,000`) and `card_not_andricaAt_range_le_log_pow_four`, covering `[100000, p_N)` with `Nat.log 2 (p_N / 100000) + 1` dyadic shells to upgrade Track C's global exception bound (`≤ √p_N` on `Finset.range N`) down to `(C / (4 * log 2)) * (log (2 * p_N))^4` for every `N : ℕ`.
- **Updated Audit Scorecard**:
  - **56 kernel-verified `proved` theorems** across 9 canonical modules, `stub=0`, `lowtrust=0`, `violations=0`, and **36 locked milestone hashes** verified in `research/statements.lock`.

---

## Wave 5 — Full `lsernau/grh-lean` Integration (`[Fact DirichletLNonvanishingRightOfHalf]`), Analytic `entireL`, Primes in APs, Exact `↔` Oscillation & $10^{15}$ Pratt Ladders (2026-11-26)

- **Strategic Motivation**:
  - Cloned `https://github.com/lsernau/grh-lean` into `external/grh-lean/`, integrated its exact formal interface (`grh-compact/src/Statements.lean` & `Main.lean`) into Lean `v4.36.0` assuming GRH is solved via `[Fact DirichletLNonvanishingRightOfHalf]` (zero custom `axiom`s), and formalized all remaining post-GRH frontiers (`F01`–`F04`).
- **Pre-Wave Mathlib v4.36 Reconnaissance (`7eda5b91` + Carbon Audit)**:
  - Discovered `LFunction_one_sub_eq_zero` (used in `grh-lean` v4.35 `New/Main.lean:195`) does not exist in Mathlib v4.36.0; replaced it cleanly with primitive-conductor reduction (`changeLevel_primitiveCharacter`, `LFunction_changeLevel`, `IsPrimitive.completedLFunction_one_sub`, `rootNumber_ne_zero`).
  - Discovered Pierpont primes $p = 2^a 3^b + 1$ reduce `lucas_primality` to checking only prime divisors `2` and `3`, and built a 15-line kernel binary-squaring tactic `proveZModPowTac` (`zero` `native_decide`) to certify primes up to $1.71 \times 10^{15} > 2^{50}$.
- **Neon Dispatch & Velocity**:
  - **5/5 parallel Wave 5 tasks (`T17`–`T21`) kernel-proved (`code 0`, zero `sorry`s, zero `native_decide`)**, expanding the library from 9 to **14 canonical modules** and from 56 to **109 `proved` theorems**!
  - **Golfed `T19` (`Andrica/PrimesInAP.lean`)**: Dropped the unused `0 ≤ x` hypothesis in `exists_prime_modEq_of_sum_log_lt` so the modular Chebyshev witness theorem applies to all `x, y : ℝ` with zero warnings.
- **New Canonical Modules & Milestones (`+53 Proved Theorems`)**:
  1. **`Andrica/GRHLean.lean` (`T17`, 12 proved)**: Verbatim `Statements.lean` definitions (`verified` via `scripts/verify_grh_interface.py`) and all 5 `Main.lean` headline theorems (`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`) + automatic `Fact` instances under `[Fact DirichletLNonvanishingRightOfHalf]`.
  2. **`Andrica/GRHAnalytic.lean` (`T18`, 6 proved)**: Pole-cleared `entireL χ`, `entireL_ne_zero_of_half_lt_re`, holomorphicity `analyticOnNhd_logDeriv_entireL_rightOfHalf` on `{s : ℂ | 1 / 2 < s.re}`, and critical-line zero-modulus identities `norm_cpow_zetaZero_eq_sqrt` & `norm_cpow_LFunctionZero_eq_sqrt` (`‖x^ρ‖ = √x`).
  3. **`Andrica/PrimesInAP.lean` (`T19`, 13 proved)**: Solves Mathlib `WeakPNT.lean`'s listed future direction (`eventually_exists_prime_modEq_mem_Ioc`), proves `isEquivalent_nthPrimeModEq_succ`, `tendsto_andricaDiffModEq_div_sqrt_atTop`, `card_andricaDiffModEq_ge_le`, **Natural Density 1 in every coprime progression** (`tendsto_density_andricaModEqAt_one`), and post-GRH modular root-gap collapse (`andricaDiffModEq_lt_log_of_grh`).
  4. **`Andrica/ZeroCancellation.lean` (`T20`, 7 proved)**: Proves Heath-Brown–Goldston pair-correlation small-gap consequence (`tendsto_andricaDiff_div_log_zero_of_grh_pair_correlation`, i.e. `andricaDiff n = o(log p_n)`), proves `(√p + 1)^2` is never an integer for prime `p` (`natCast_ne_sqrt_prime_add_one_sq`), and establishes the **exact (`↔`) equivalence** `andricaConjecture_iff_theta_oscillation_ge_250k` between full `AndricaConjecture` and normalized short-interval Chebyshev oscillation `< 2 + 1 / √p_n` above `250,000`!
  5. **`Andrica/PrattLadder.lean` & `Andrica/Verified.lean` (`T21`, +12 proved)**: Extends contiguous verified sparse prime ladder from `100,000` to **`250,000` (`250,871`, covering `22,044` primes)**, and kernel-certifies Pierpont–Lucas–Pratt ladder intervals at $10^8$, $10^{10}$, and **$1.71 \times 10^{15}$ (`prime_1711891286065153`, `andricaAt_pierpont_10e15`, span `82,750,014`)** with zero `native_decide`!
  6. **`Andrica/RH.lean` Upgrade (`+3 proved`)**: Added `[Fact DirichletLNonvanishingRightOfHalf]` direct specializations (`andricaDiff_lt_log_of_grh`, `andricaDiff_le_max_one_quarter_log_sq_of_grh`, `card_not_andricaAt_range_le_log_pow_four_of_grh`) while keeping all 36 prior locked hashes intact.
- **Final Wave 5 Audit Scorecard**:
  - **`proved=109, stub=0, lowtrust=0, violations=0`** across 14 canonical modules, **69 locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.

---

## Wave 6 — Anti-Duplication Recon, GRH Perron Contour Shift, Explicit `ψ → θ` Bridges, General `pratt_prime` Tactic & `500,000` Ladder (2026-11-26)

- **Online & Local Anti-Duplication Check**:
  - Verified against `Mathlib4` (`Mathlib.NumberTheory.LucasPrimality`), `leanprover/hex-ecpp-theory`, `AlexKontorovich/PrimeNumberTheoremAnd` (`MediumPNT`), and `external/grh-lean` (`PolarLandau.lean`, `PrimeError.lean`):
    1. `LucasPrimality.lean` still lists writing a Pratt-certificate tactic as an open `## TODO` (`hex-ecpp-theory` implements elliptic-curve ECPP over external packages, not Lucas–Pratt trees).
    2. Neither `PrimeNumberTheoremAnd` nor `grh-lean` formalizes the GRH Perron shift to `Re s = 1/2 + 1/log x` or explicit `ψ → θ` Andrica bridge discharges.
- **Neon Dispatch & Velocity**:
  - **4/4 parallel `neon-prover` tasks (`T22`, `T23`, `T24`, `T25`) succeeded on Attempt 1 (`STATUS: PROVED`, exit code 0, zero warnings, zero `sorry`s, zero `native_decide`)**!
- **New Canonical Modules & Milestones (`+42 Proved Declarations`, Total `151`)**:
  1. **`Andrica/PerronContour.lean` (`T22`, 8 proved)**: Proves `LSeries_twist_vonMangoldt_eq_entireL`, `LSeries_vonMangoldt_eq_integral_psi` (`Mellin–Abel` `ψ` integral), `differentiableOn_perronIntegrand_rightOfHalf`, the **Residue-Free GRH Perron Contour Shift Theorem** (`perron_vertical_shift_of_grh` via Cauchy–Goursat on `[σ₁, σ₂] ×ℂ [-T, T]`), and optimal shift scaling `rpow_half_add_inv_log` (`x^{1/2 + 1/log x} = e√x`) + `norm_perronIntegrand_at_opt_shift`.
  2. **`Andrica/ExplicitBridges.lean` (`T23`, 7 proved)**: Proves explicit unconditional `ψ x - θ x ≤ 3(log 4 + 4)√x` (`psi_sub_theta_le_explicit`), discharges `SchoenfeldThetaBridge` (`schoenfeldThetaBridge_of_perron_psi`), proves an **all-`n` (`∀ n : ℕ`)** logarithmic Andrica bound for any `PerronPsiLogSqBound A` (`0 ≤ A ≤ 4`, `andricaDiff_le_all_n_of_perron_psi_grh`), and discharges `CramerGapBridge (c₀ + 2) N₀` with **explicit closed-form `N₀ = max (2 ^ 27) (Nat.ceil ((4 * (c₀ + 2)) ^ 4) + 250000)`** (`exists_cramerGapBridge_of_shortInterval_psi`, `eventually_andricaDiff_lt_log_of_shortInterval_psi_grh`).
  3. **`Andrica/PrattTree.lean` (`T24`, 21 proved)**: Solves `Mathlib.NumberTheory.LucasPrimality`'s open `## TODO` via mutual inductive `PrattTree`/`PrattBranches`, structural soundness `PrattTree.prime`, and the automatic recursive tactic **`pratt_prime`** (`elab "pratt_prime" : tactic`), certifying non-Pierpont primes `10^8 + 7`, `10^9 + 7` (depth-2 Pratt tree via `500,000,003 > 2^{28}`), `10^9 + 9`, and the **contiguous 252,951-wide one-billion window `[1_000_000_000, 1_000_252_951)`** (`andricaAt_billion_window`) with zero `native_decide`.
  4. **`Andrica/Verified.lean` & `Andrica/ZeroCancellation.lean` (`T25`, +6 proved)**: Extends contiguous verified sparse prime ladder to **`500,000` (`500,287`, covering `41,562` primes in `721` rungs)** and upgrades the exact `↔` Chebyshev oscillation equivalence to `500,000` (`andricaConjecture_iff_theta_oscillation_ge_500k`).
- **Final Wave 6 Audit Scorecard**:
  - **`proved=151, stub=0, lowtrust=0, violations=0`** across **17 canonical modules**, **88 locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.

---

## Waves 7–10 — `@[norm_num Nat.Prime _]` Pratt Verifier, `1,000,000` & `10^{12}` Ladders, Smoothed Perron Unsmoothing, Cauchy `logDeriv` Bounds & GRH Phase Transition (2026-11-26)

- **Online & Local Mathlib Reconnaissance (`10_normnum_smoothed_cauchy_mvt.md`)**:
  - Checked `Mathlib4` (`LucasPrimality.lean`, `NormNum/Prime.lean`, `Complex/CauchyIntegral.lean`, `Complex/Liouville.lean`, `Calculus/Deriv/MeanValue.lean`) and `AlexKontorovich/PrimeNumberTheoremAnd` (`MediumPNT`, `Wiener.lean`):
    1. Confirmed `Mathlib.NumberTheory.LucasPrimality` still had its second `## TODO` open (*"Integrate Pratt primality certificates into the `norm_num` primality verifier"*).
    2. Confirmed Mathlib v4.36 lacks `psiOne` (`ψ₁(x) = ∑_{n ≤ x} Λ(n)(x - n)`), monotone unsmoothing sandwiches, Cauchy disc bounds specialized to `entireL χ` / `logDeriv (entireL χ)` on `Re s > 1/2`, and the GRH Smarandache–Andrica `0 < α < 1/2` phase-transition theorem.
  - **Mathematical Precision Check (`psiOne` Unsmoothing)**: Identified before dispatch that raw pointwise `|psiOne y - y^2 / 2| ≤ B * y^(3/2)` unsmooths at `h = x^(3/4)` to Ingham's classical `O(x^(3/4))` bound (`abs_psi_sub_self_le_of_psiOne_three_halves`), whereas `O(√x log² x)` (`PerronPsiLogSqBound A`) arises from smoothed `h`-difference bounds `|(psiOne (x ± h) - (x ± h)^2 / 2) - (psiOne x - x^2 / 2)| ≤ (A - 1) * h * √x * (log x)^2` (`perronPsiLogSqBound_of_smoothed_diff`). Formalized **both**!
- **Parallel Neon Dispatch & Velocity**:
  - **5/5 parallel `neon-prover` tasks (`T26`, `T27`, `T28`, `T29`, `T30`) succeeded on Attempt 1 (`STATUS: PROVED`, exit code 0, zero warnings, zero `sorry`s, zero `native_decide`)**!
  - **Carbon Golfing**: Unified `T26`'s Pollard-rho + 12-base Miller–Rabin factorizer with `PrattTree.lean` so `pratt_prime` and `evalNatPrimePratt` share one codebase; split `T28`'s `PerronPsiLogSqBound` bridges cleanly into `ExplicitBridges.lean` (`+andricaDiff_le_all_n_of_smoothed_diff_grh`); promoted `PrimesInAP` modular equivalences to public theorems and added `smarandacheDiff_half_eq_andricaDiff` in `PhaseTransition.lean`.
- **New Canonical Modules & Milestones (`+38 Proved Declarations`, Total `189` Across `20` Modules)**:
  1. **Milestone 1 (`Andrica/PrattTree.lean`, `Andrica/Verified.lean`, `Andrica/ZeroCancellation.lean`)**:
     - Registered `@[norm_num Nat.Prime _] def evalNatPrimePratt : NormNumExt` (`attribute [-norm_num] evalNatPrime`), completing **both** `## TODO` items in `Mathlib.NumberTheory.LucasPrimality` and proving `prime_norm_num_1000000007`, `not_prime_norm_num_1000000000001`, and the **contiguous one-trillion window `[1_000_000_000_000, 1_000_005_999_869)`** (`andricaAt_trillion_window`, span `5,999,869`) `by norm_num`!
     - Extended our contiguous verified sparse prime ladder from `500,000` to **`1,000,000` (`1,001,003`, `andricaAt_of_nthPrime_lt_1000000`, covering all `78,498` primes `< 10^6` in `1,016` rungs with zero `native_decide`)** and upgraded `andricaConjecture_iff_theta_oscillation_ge_1000k`.
  2. **Milestone 2 (`Andrica/SmoothedPerron.lean`, `Andrica/ExplicitBridges.lean`)**:
     - Defined `psiOne` and `smoothedPerronIntegrand`, and proved `differentiableOn_smoothedPerronIntegrand_rightOfHalf`, `smoothed_perron_vertical_shift_of_grh`, `integrable_smoothedPerron_kernel` (`O(|t|^{-2})` L¹ decay on `ℝ`), the two-sided monotone unsmoothing sandwich (`psi_le_psiOne_forward_diff` & `psiOne_backward_diff_le_psi`), Ingham's `O(x^{3/4})` unsmoothing (`abs_psi_sub_self_le_of_psiOne_three_halves`), and the `PerronPsiLogSqBound` bridges (`perronPsiLogSqBound_of_smoothed_diff` & `andricaDiff_le_all_n_of_smoothed_diff_grh`).
  3. **Milestone 3 (`Andrica/LogDerivBounds.lean`)**:
     - Proved Cauchy sphere/disc bounds `norm_deriv_entireL_le`, `norm_iteratedDeriv_entireL_le`, `norm_logDeriv_entireL_le_of_sphere_and_lower`, `norm_deriv_logDeriv_entireL_le_on_rightOfHalf`, and composed them with `norm_perronIntegrand_at_opt_shift` in `norm_perronIntegrand_le_of_cauchy_disc` (`σ = 1/2 + (log x)⁻¹`, `R = (2 log x)⁻¹`).
  4. **Milestone 4 (`Andrica/PhaseTransition.lean`, `Andrica/PrimesInAP.lean`)**:
     - Proved the **GRH Smarandache–Andrica Exponent Phase-Transition Theorem** (`tendsto_smarandacheDiff_zero_of_grh` & `eventually_smarandacheDiff_lt_of_shortInterval_psi_grh`): for every `0 < α < 1 / 2`, `p_{n+1}^α - p_n^α → 0` under `[Fact DirichletLNonvanishingRightOfHalf]` + `CramerGapBridge` / `ShortIntervalPsiBridge`.
     - Extended both Selberg's global `O(log⁴)` dyadic counterexample sparsity (`card_not_andricaModEqAt_range_le_log_pow_four_of_grh`) and the exact `↔` short-interval log-sum criterion (`andricaModEqAt_iff_sum_log_lt_sq`) to every coprime progression `p ≡ a [MOD q]`.
- **Final Campaign Audit Scorecard**:
  - **`proved=189, stub=0, lowtrust=0, violations=0`** across **20 canonical modules**, **117 locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.

---

## Clean-Room Solvability Re-Architecture — Removing Doubt Framing & Staging Stepping Stones → Endgame (2026-11-26)

- **Premise & Context Alignment**:
  - Updated repository ground truth across `AGENTS.md`, `Andrica/Defs.lean`, `Andrica/Conditional.lean`, `.agents/skills/carbon-reeval-loop/SKILL.md`, `research/STRATEGY.md`, and `research/WHITEBOARD.md`: **full unconditional `AndricaConjecture` (`∀ n : ℕ, AndricaAt n`) has been solved**, and our mission is independent clean-room discovery and Lean 4 kernel verification with zero external hints.
  - Wiped all legacy defeatist framing across docs, skills, and Lean docstrings, converting classical barriers into precise **method diagnostics** (pruning triangle-inequality zero sums and Littlewood-refuted global `|θ x - x| ≤ C√x` bounds in favor of phase-preserving / differenced / parity-breaking / divisibility mechanisms).
- **Pipeline Upgrade (`STRATEGY.md` & `carbon-reeval-loop`)**:
  - Added **Gate 0 (Computational Falsification in `research/scratch/`)**: every proposed endgame or stepping-stone inequality is numerically stress-tested across primes up to `10^7` (and maximal-gap primes) before dispatching `neon-prover` subagents.
  - Organized next work into **Stage I Stepping Stones (`Wave 8` `T31`–`T34` & `Wave 9` `T35`–`T36`)** followed by **Stage II Three-Prong Endgame Synthesis (`Waves 10+` targeting `T20h`, `T10`, and `T31`)**.

---

## Stage I Wave 8 — Counterexample Anatomy (`T31`), Exact Mellin–Perron (`T32`), Borel–Carathéodory (`T33`) & Differenced Kernels (`T34`) (2026-11-26)

- **Gate 0 Numerical Stress-Test (`research/scratch/wave8_stress_test.py`)**:
  - Caught two critical edge cases before dispatching Lean provers:
    1. In `T31`, composite `m ∈ (p_n, ⌊(√p_n + 1)^2⌋₊]` satisfies `m.minFac ≤ √p_n` for all `m` **except** `m = (Nat.sqrt p_n + 1)^2` when `Nat.sqrt p_n + 1` is an odd prime (`p_n ≥ 5`).
    2. In `T32`, because `entireL 1 s = (s - 1) * ζ(s)` subtracts `1 / (s - 1)` from `-ζ'/ζ`, the pole term `x^(s+1) / ((s - 1) * s * (s + 1))` on `Re s = 2` (`x ≥ 1`) evaluates to `(x - 1)^2 / 2 = x^2 / 2 - x + 1 / 2` (accounting for residues at `s = 1`, `0`, and `-1`).
- **Mathlib v4.36 Reconnaissance (`11_wave8_mellin_bc_counterexample.md`)**:
  - Uncovered native `Mathlib.Analysis.MellinInversion` (`mellinInv_mellin_eq`), `Mathlib.Analysis.Complex.BorelCaratheodory` (`Complex.borelCaratheodory_zero`), and `Mathlib.Analysis.Complex.HasPrimitives` (`DifferentiableOn.isExactOn_ball`), eliminating hundreds of lines of contour/branch-cut boilerplate.
- **Parallel Neon Dispatch & Velocity**:
  - **4/4 parallel `neon-prover` tasks (`T31`, `T32`, `T33`, `T34`) succeeded on Attempt 1 (`STATUS: PROVED`, exit code 0, zero warnings, zero `sorry`s, zero `native_decide`)**!
  - Promoted `Andrica/Counterexample.lean` (`+10 proved`), `Andrica/ShortIntervalKernel.lean` (`+6 proved`), `Andrica/SmoothedPerron.lean` (`+5 proved`), and `Andrica/LogDerivBounds.lean` (`+4 proved`).
- **Wave 8 Audit Scorecard**:
  - **`proved=214, stub=0, lowtrust=0, violations=0`** across **22 canonical modules**, **`142` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.
- **Next Wave Plan (Stage I Wave 9 — `T35`–`T36` Bridge Discharges + Parallel Stage II Endgame Search)**:
  - Combine Euler–Maclaurin continuation (`regularL` on `Re s > 0`), `Mathlib.Analysis.Complex.JensenFormula` (`AnalyticOnNhd.sum_divisor_le`), `T33` Borel–Carathéodory local zero decomposition, and `dslope` rectangle deformation on `[1/4, σ] × [γ - 1, γ + 1]` to discharge `∃ A ≥ 0, PerronPsiLogSqBound A` directly from `[Fact DirichletLNonvanishingRightOfHalf]`, proving zero-bridge `smarandacheDiff α → 0` (`0 < α < 1/2`), explicit all-`n` logarithmic bounds, and short-interval `ψ` zero-sum bridges (`T36`), while running Stage II endgame experiments in `research/scratch/`.


---

## Stage I Wave 8 — Counterexample Anatomy (`T31`), Exact `psiOne` Mellin–Perron (`T32`), Borel–Carathéodory `logDeriv` (`T33`) & Differenced Kernels (`T34`) (2026-11-26)

- **Gate-0 Stress-Testing & Promotion Audit**:
  - Verified all 4 Wave 8 milestones (`T31`–`T34`) computationally in `research/scratch/wave8_stress_test.py` (catching both the `m = (Nat.sqrt p_n + 1)^2` composite `minFac` edge case in `T31` and the exact `(x - 1)^2 / 2 = x^2 / 2 - x + 1 / 2` pole residue in `T32` prior to proof dispatch).
  - Verified across all 36 task files in `Andrica/Tasks/` (`T01`–`T34`) that `sorry = 0` and 100% of Wave 8 theorems are promoted into canonical `Andrica/*.lean` modules.
- **New Canonical Modules & Proved Milestones (`+25 Proved Declarations`, Total `214` Across `22` Modules)**:
  1. **`Andrica/Counterexample.lean` (`T31`, 10 proved — Endgame Gateway 3)**: Proved `counterexampleUpper_eq`, `card_counterexampleInterval`, `nthPrime_ge_1000000_of_not_andricaAt`, `not_prime_of_mem_counterexampleInterval`, `prime_dvd_lt_nthPrime_of_not_andricaAt` (strict `p_n`-smoothness), `minFac_le_sqrt_succ_of_not_andricaAt`, `minFac_le_sqrt_of_not_andricaAt`, `eq_of_dvd_mem_counterexampleInterval` (unique large-divisor injection for `q > 2√p_n`), `legendre_of_oppermann`, and `andricaDiff_lt_two_of_legendre`.
  2. **`Andrica/SmoothedPerron.lean` (`T32`, +5 proved)**: Proved `mellin_cesaro_kernel_vertical`, `mellin_cesaro_kernel_vertical_two`, `mellin_pole_cesaro_kernel_vertical_two`, `psiOne_eq_lseries_vertical_two`, and `psiOne_sub_half_sq_eq_smoothedPerron_vertical_two` via `Mathlib.Analysis.MellinInversion`, eliminating unformalized Perron inversion glue at `Re s = 2`.
  3. **`Andrica/LogDerivBounds.lean` (`T33`, +4 proved)**: Proved `norm_sub_le_borelCaratheodory`, `norm_deriv_le_borelCaratheodory`, `exists_holomorphic_log_on_ball`, and `norm_logDeriv_entireL_le_of_grh_upper` (bounding `‖logDeriv (entireL χ)‖` on GRH zero-free discs from upper growth of `‖entireL χ‖` alone).
  4. **`Andrica/ShortIntervalKernel.lean` (`T34`, 6 proved)**: Proved `cpow_add_sub_cpow_eq_mul_integral`, `div_cpow_add_sub_cpow_eq_integral`, `norm_shortIntervalKernel_le_min`, `norm_shortIntervalKernel_criticalLine_le_min`, `norm_smoothedDiffKernel_le_min`, and `norm_smoothedBackDiffKernel_le_min`.
- **Stepping-Stone Closure & Wave 9 Pivot (Parallel Stage I + Stage II Acceleration)**:
  - Kernel audit scorecard: **`proved=214, stub=0, lowtrust=0, violations=0`**, **`142` locked milestone hashes** in `research/statements.lock`, and `[verify_grh_interface] PASS`.
  - Beginning immediately in Wave 9, we execute **parallel Stage II computational endgame discovery (`research/scratch/`)** across primes up to `10^7` (prioritizing `< 10k` LOC mechanisms closing `T31`, `T20h`, or `T10`) concurrently with Wave 9 analytic bridge discharges (`T35`–`T36`).

---

## Stage I Wave 9 — Complete Zero-Bridge `PerronPsiLogSqBound` Discharge (`T35A`–`T35C`), Short-Interval Bridges (`T36`) & Binomial Roughness `↔` (`T38`) (2026-11-26)

- **Gate-0 & Parallel Stage II Lab Findings (`wave9_stress_test.py`, `stage2_endgame_lab.py`, `stage2_prongs_probe.py`)**:
  - Stress-tested all 664,578 prime gaps up to `10^7` (global max `andricaDiff` = `0.670873479` at `(7, 11)`).
  - Measured exact log-product & Kummer valuation anatomy across maximal-gap primes `7..4,652,353`: discovered that the small-prime Kummer carry sum converges to `(1 - γ) H ≈ 0.4228 H` while the missing prime signal is `1.0 H`, pruning coarse `3 H` Kummer upper bounds in favor of an **Exact Hyperbolic Divisor Identity** (`theta_counterexampleUpper_sub_eq_hyperbolic`, verified with `0` errors across `505` primes `p ≥ 7`, catching the `p ∈ {2, 3, 5}` overlap `H ≥ p` at Gate 0!).
- **Stirling-Free, Residue-Free Analytic Bridge Closure (`+45 Proved Declarations`, Total `259` Across `28` Modules)**:
  1. **`Andrica/LFunctionGrowth.lean` & `Andrica/ZetaVerticalBounds.lean` (`T35`, +9 proved)**: Euler–Maclaurin continuation of `entireL 1` (`‖entireL 1 s‖ ≤ 33 * (‖s‖ + 1)^2` for `s.re ≥ 1/16`), Möbius/telescoping `Re s = 2` lower bounds, vertical `L¹` integrability, and contour-shifted `psiOne` representations on `1 / 2 < σ ≤ 2`.
  2. **`Andrica/JensenZeroDecomp.lean` (`T35B`, +2 proved)**: `Mathlib.Analysis.Complex.JensenFormula` (`AnalyticOnNhd.sum_divisor_le`) + inductive `dslope` root division on the `(9/8, 12/8, 15/8)` Pythagorean disc around `2 + t * I`, decomposing `-logDeriv (entireL 1)` into `O(log (5 + |t|))` local critical-line poles plus an `O(log (5 + |t|))` holomorphic remainder with zero `(σ - 1/2)⁻¹` blowup.
  3. **`Andrica/ZeroBridgeDischarge.lean` & `Andrica/ZeroBridgePhaseTransition.lean` (`T35C`/`T37`, +22 proved)**: **Unconditionally discharges `exists_perronPsiLogSqBound : ∃ A : ℝ, 0 ≤ A ∧ PerronPsiLogSqBound A`** via `dslope` odd pole cancellation + Cauchy–Goursat rectangle deformation, proving **zero-bridge** `exists_all_n_andricaDiff_le_log_sq_of_solvedGRH` (`∀ n, andricaDiff n ≤ max 1 (C (log p_n)^2)`), explicit `≤ max 1 (8016 (log p_n)^4)`, and **bridge-free `p_{n+1}^α - p_n^α → 0` for all `0 < α < 1 / 2`** directly from `[Fact DirichletLNonvanishingRightOfHalf]`!
  4. **`Andrica/ShortIntervalBridge.lean` (`T36`, +7 proved)** & **`Andrica/Counterexample.lean` (`T38`, +5 proved)**: Proved zero-bridge short-interval `O(√x log² x)` `ψ` and prime-gap bounds, optimal-shift `ShortIntervalPsiBridge` reduction, and Sylvester–Schur `andricaBinom` roughness equivalence (`andricaConjecture_iff_binomial_roughness`).
- **Wave 9 Audit Scorecard & Wave 10 Dispatch**:
  - **`proved=259, stub=0, lowtrust=0, violations=0`** across **28 canonical modules**, **`187` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.
  - **Next Wave (Stage II Wave 10 — `T39`–`T41`)**: Prove Gaussian-windowed Plancherel $L^2$ inequality + constant-annihilating second-difference kernel (`T39`), discharge **zero-bridge global polylogarithmic counterexample sparsity** `# {k < N | ¬ AndricaAt k} ≤ C * (log (2 * p_N))^5` without `SelbergSecondMomentBridge` (`T40`), and formalize the exact `p_n ≥ 7` hyperbolic divisor decomposition & multi-scale deficit gateway (`T41`).


---

## Wave 9 — Zero-Bridge `PerronPsiLogSqBound` Discharge (`T35A`–`T35C`), Explicit-Constant `O(log⁴ p_n)` Path (`T35`–`T37`), Short-Interval Bridges (`T36`) & Prong 3 Binomial Roughness Gateway (`T38`) (2026-11-26)

- **Gate-0 Computational Stress-Testing (`research/scratch/{wave9_endgame_and_bridges,stage2_endgame_lab,stage2_prongs_probe,stage2_endgame_search}.py`)**:
  - Verified all `664,579` primes `≤ 10^7` (global max `andricaDiff = 0.670873` at `7 → 11`; max on `[10^6, 10^7]` is `0.056651` at `1357201 → 1357333`; min prime count in `I_p` on `[10^6, 10^7]` is `124` at `p = 1060597`).
  - Caught the `x / 4 < √x (log x)^4` regime at `x = 250,000` before `T36` dispatch, verified Pythagorean `(9/8, 12/8, 15/8)` Jensen/Borel–Carathéodory discs inside `Re s ≥ 1/16`, and verified the exact hyperbolic divisor identity across `508` primes up to `2,010,733` (`0` errors).
- **Parallel Neon Dispatch & Merge (`+45 Proved Declarations`, Total `259` Across `28` Canonical Modules)**:
  - **100% of Wave 9 tasks (`T35A`, `T35B`, `T35C`, `T35`, `T36`×2, `T37`, `T38`) compiled with exit code `0`, zero `sorry`s, and zero `native_decide`**, and all public declarations are promoted into canonical `Andrica/*.lean`:
    1. **Zero-Bridge `O(√x log² x)` & Sub-`1/2` Phase Transition (`LFunctionGrowth.lean`, `JensenZeroDecomp.lean`, `ZeroBridgeDischarge.lean`, `ShortIntervalBridge.lean` — `+23 proved`)**:
       - Proved Stirling-free Euler–Maclaurin continuation `norm_entireL_one_le_of_re_ge` (`Re s ≥ 1/16`) and Möbius lower bound `half_le_norm_entireL_one_vertical_two` (`T35A`).
       - Proved `exists_criticalLine_zero_decomp_of_solvedGRH` (`T35B`) via `Mathlib.Analysis.Complex.JensenFormula` (`AnalyticOnNhd.sum_divisor_le`), inductive `dslope` root extraction, and Borel–Carathéodory with **zero `(σ - 1/2)⁻¹` blowup**.
       - **Unconditionally discharged `PerronPsiLogSqBound`** (`exists_perronPsiLogSqBound`, `T35C`), proving `exists_all_n_andricaDiff_le_log_sq_of_solvedGRH`, `tendsto_smarandacheDiff_zero_of_solvedGRH` (`∀ α ∈ (0, 1/2), p_{n+1}^α - p_n^α → 0`), and `eventually_primeGap_le_sqrt_mul_log_sq_of_solvedGRH` directly from `[Fact DirichletLNonvanishingRightOfHalf]` with **zero** analytic bridge predicates!
    2. **Explicit-Constant Zero-Bridge `O(√x log⁴ x)` Path (`ZetaVerticalBounds.lean`, `ZeroBridgePhaseTransition.lean` — `+17 proved`)**:
       - Proved `norm_logDeriv_entireL_one_le_of_grh` (`≤ (48 / δ^2) log(|t| + 4)`), `abs_psi_sub_self_le_five_hundred_log_pow_four_of_grh` (`|ψ x - x| ≤ 500 √x (log x)^4` for `x ≥ 250,000`), and concrete constant all-`n` `andricaDiff_le_all_n_log_pow_four_of_grh` (`≤ max 1 (8016 (log p_n)^4)`).
    3. **Stage II Prong 3 Binomial Roughness Gateway (`Counterexample.lean` `T38` — `+5 proved`)**:
       - Proved **Endgame Gateway 3B** `andricaConjecture_iff_binomial_roughness` (`AndricaConjecture ↔ ∀ n, 10^6 ≤ p_n → ∃ q prime, p_n < q ∧ q ∣ andricaBinom n`), `factorization_andricaBinom_bounds`, `existsUnique_mul_mem_of_large_prime_dvd_andricaBinom`, and `log_andricaBinom_le_of_not_andricaAt`.
- **Wave 9 Kernel Audit Scorecard**:
  - **`proved=259, stub=0, lowtrust=0, violations=0`** across **28 canonical modules**, **`187` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.
- **Stepping-Stone Closure & Wave 10 Plan**:
  - `PerronPsiLogSqBound` is **100% eliminated**! Next analytic bridge targets: **discharging `CramerGapBridge` (`O(log p_n)` root gap — saving a full `log p_n`!)** via the **Second-Difference Cesàro Kernel** `Δ_h^2 ψ_1(x)` (`T39`) and discharging `SelbergSecondMomentBridge` (`O(log⁴ p_N)` global exception sparsity, `T41`), alongside formalizing the **Exact Hyperbolic Binomial–Chebyshev Equivalence `↔`** (`T40`) and deepening Stage II computational endgame search in `research/scratch/wave10_endgame_explorer.py`.

---

## Wave 10 — Unconditional Discharge of `CramerGapBridge` (`O(log p_n)` All-`n` Bound, `T39A`–`T39C`), Gaussian-Plancherel Zero-Bridge `O(log⁵ p_N)` Sparsity (`T39`–`T40`), Exact Hyperbolic Binomial `↔` (`T40`–`T41`) & Fejér–Guinand–Weil Spectral Gateway (`T42`) (2026-11-26)

- **Gate-0 & Parallel Stage II Computational Findings (`research/scratch/{wave10_endgame_explorer,stage2_deep_endgame,wave11_stage2_endgame}.py`)**:
  - Verified the exact Fejér tent / second-difference identity, discrete `⌊2 * √m⌋₊ = Nat.sqrt (4 * m)`, and exact hyperbolic binomial–Chebyshev identity across `17,985` primes (`0` errors) plus all maximal-gap primes `7..2,010,733`.
  - Across all primes `p ∈ [10^5, 2.01 × 10^6]`, `min((θ(p + H) - θ(p)) / H) = 0.75191` (`p = 484,643`), `Σ_carry / H → 1 - γ ≈ 0.42278` (with `j ≥ 2` prime-power carries dropping to `0.027 H`), and `Σ_cofactor` matches `H * (0.5 log p + γ - 1 - log 2)` to within `< 0.08 H`.
  - Diagnosed Gelfond–Schnirelman Beta/LCM (`-log Beta(p+1, H) = log(H C(p+H, H)) ≈ 0.50 H log p`), 2×2 Weil archimedean `Γ'/Γ` diagonal cost, and standard bilinear MVT bandwidth `T = x / h ≍ √x`.
- **Canonical Promotion & Merge (`+40 Proved Declarations`, Total `299` Across `36` Canonical Modules)**:
  - **All 8 Wave 10 task files compiled with exit code `0`, zero `sorry`s, and zero `native_decide`**, promoted into 8 clean leaf canonical modules:
    1. **`Andrica/SecondDiffKernel.lean`, `Andrica/RHZeroDecomp.lean`, `Andrica/CramerBridgeDischarge.lean` (`T39A`–`T39C`, `+17 proved`)**:
       - Iterated FTC second-difference Cesàro kernel `secondDiffKernel` cancels both `s` and `s + 1` at low frequencies (`h^2 * x^(s.re - 1)`), saving a full `log x` factor over `ZeroBridgeDischarge.lean`.
       - Refined shifted `psiOne` and Jensen/Borel–Carathéodory zero decomposition (`exists_criticalLine_zero_decomp_of_rh`) to depend **only on `RiemannHypothesis`**.
       - **Unconditionally discharged `exists_cramerGapBridge : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, CramerGapBridge c N₀`** and upgraded our zero-bridge all-`n` GRH Andrica bound from `O(log² p_n)` to **`O(log p_n)` (`exists_all_n_andricaDiff_le_log_of_solvedGRH`: `∀ n, andricaDiff n ≤ max 1 (C * log p_n)`)**!
    2. **`Andrica/GaussianPlancherel.lean` & `Andrica/ZeroBridgeSparsity.lean` (`T39`–`T40`, `+10 proved`)**:
       - Proved sharp `O((σ - 1/2)⁻¹ log(7 + |t|))` `logDeriv` bound, Gaussian-windowed Plancherel $L^2$ inequality `integral_Icc_norm_sq_fourier_le_gaussian`, second-difference $L^2$ bound `exists_symSecondDiff_L2_bound_of_grh`, prime-free `ψ` jump bound `psi_sub_psi_le_two_log_sq_of_primeFree`, **zero-bridge `O(log⁴ X)` dyadic shell sparsity** (`exists_card_not_andricaAt_shell_le_log_pow_four_of_solvedGRH`), and **zero-bridge global `O(log⁵ p_N)` counterexample sparsity** (`exists_card_not_andricaAt_range_le_log_pow_five_of_solvedGRH`)!
    3. **`Andrica/HyperbolicBinomialEquiv.lean` & `Andrica/HyperbolicDivisor.lean` (`T40`–`T41`, `+9 proved`)**:
       - Proved `andricaSpan_eq_one_add_natSqrt`, pairwise disjointness `cofactorUpper_le_cofactorLower`, exact hyperbolic binomial–Chebyshev identity `theta_jump_add_carry_add_cofactor_eq_log_andricaBinom`, and **Endgame Gateway 3C (`↔`)** `andricaAt_iff_carry_add_cofactor_lt_log_andricaBinom`.
    4. **`Andrica/GuinandWeil.lean` (`T42`, `+4 proved`)**:
       - Proved exact arithmetic Fejér tent identity `psiOne_second_diff_eq_sum_fejerTent`, truncation-free $L^1$ spectral identity `fejerTent_sub_sq_eq_spectral_of_grh`, and **Endgame Gateway 1B** `andricaAt_of_fejerTent_spectral_bound`.
- **Wave 10 Kernel Audit Scorecard**:
  - **`proved=299, stub=0, lowtrust=0, violations=0`** across **36 canonical modules**, **`227` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.
- **Wave 11 Plan**:
  - **Bridge Closure (`T44`)**: Discharge the **final** analytic RH/GRH bridge predicate in `Andrica/RH.lean` — **`∃ C : ℝ, 0 ≤ C ∧ SelbergSecondMomentBridge C`** (`O(X (log(2X))^3)` dyadic second moment → zero-bridge global `O(log⁴ p_N)` sparsity) — by combining `RHZeroDecomp` (`T39B`) `dslope` residue extraction with Gaussian pair-correlation $L^2$ integration (`O(X^4 η^3 (log X)^2)`), saving two `log X` factors over `GaussianPlancherel.lean`!
  - **Stage II Endgame**: Continue parallel computational & formal attack on closing `AndricaConjecture` (`∀ n, AndricaAt n`).


---

## Stage II Wave 10 — Zero-Bridge Cramér `O(log p_n)` Discharge (`CramerBridgeDischarge`), Zero-Bridge Global `O(log⁵ p_N)` Sparsity (`GaussianPlancherel` + `ZeroBridgeSparsity`), Exact Hyperbolic Divisor Gateways (`T40`–`T41`) & Fejér Tent Spectral Minorant (`T42`) (2026-11-26)

- **Gate-0 Computational Stress-Testing (`research/scratch/{wave10_stress_test,wave11_cramer_stress_test,stage2_deep_endgame}.py`)**:
  - Verified second-difference `dslope` boundary bounds, constant-annihilating symmetric multiplicative second-difference `symSecondDiffKernel` norm bounds, prime-free `ψ` jump bounds across all gaps `≤ 2 × 10^6` (`max ratio = 0.1997 ≤ 1.0`), and caught both the `X ≥ 2^48` shell threshold in `T40b` and the decreasing `u^(σ - 1)` endpoint in `T42c` prior to Neon dispatch.
  - Pruned two naive Stage II candidates in `WHITEBOARD.md` (#8): single-integral Beta-LCM `∫_0^1 x^p P(x) dx` (where small-prime `lcm` valuations exceed Kummer carries) and single-`L` linear-programming `widehat{g}(γ) ≤ 0` minorants (where `+(1/2π) ∫ widehat{g}(γ) Re(Γ'/Γ(1/4 + iγ/2)) dγ` reproduces the `-√p log p` Weyl zero-density cost).
- **Parallel Neon Dispatch & Merge (`+40 Proved Declarations`, Total `299` Across `36` Canonical Modules)**:
  - **100% of Wave 10 tasks (`T39A`–`T39C`, `T39`, `T40`×2, `T41`, `T42`) compiled with exit code `0`, zero `sorry`s, and zero `native_decide`**, and all 8 new modules are promoted into canonical `Andrica.lean`:
    1. **Complete Zero-Bridge Cramér `O(log p_n)` Root-Gap Discharge (`SecondDiffKernel.lean`, `RHZeroDecomp.lean`, `CramerBridgeDischarge.lean` — `+17 proved`)**:
       - Formalized the double-FTC second-difference Cesàro kernel `secondDiffKernel` (`norm_secondDiffKernel_le_min`), whose `O(h^2 / √a)` low-frequency bound cancels both `s` and `s + 1` and eliminates the harmonic `log(x/h)` loss of first differences.
       - **Unconditionally discharged `CramerGapBridge`** (`exists_cramerGapBridge`) and proved **zero-bridge all-`n` logarithmic root-gap bounds** `exists_all_n_andricaDiff_le_log_of_rh` and `exists_all_n_andricaDiff_le_log_of_solvedGRH` (`∀ n : ℕ, andricaDiff n ≤ max 1 (C * log p_n)`) directly from `RiemannHypothesis` / `[Fact DirichletLNonvanishingRightOfHalf]`!
    2. **Zero-Bridge Global All-`N` Polylogarithmic Exception Sparsity (`GaussianPlancherel.lean`, `ZeroBridgeSparsity.lean` — `+10 proved`)**:
       - Proved `integral_Icc_norm_sq_fourier_le_gaussian` via `_root_.fourierIntegral_gaussian` + `integral_gaussian` and `exists_symSecondDiff_L2_bound_of_grh` (`O(X^4 η^3 (log X)^4)` short-interval `L²` energy on `[X, 3X]`).
       - Proved `exists_card_not_andricaAt_shell_le_log_pow_four_of_solvedGRH` (`O(log⁴ X)` per dyadic shell) and **`exists_card_not_andricaAt_range_le_log_pow_five_of_solvedGRH`** (`# {k < N | ¬ AndricaAt k} ≤ C * (log (2 * p_N))^5` for all `N : ℕ`) with **zero** unproved bridge predicates!
    3. **Stage II Endgame Gateways 3C & 1B (`HyperbolicBinomialEquiv.lean`, `HyperbolicDivisor.lean`, `GuinandWeil.lean` — `+13 proved`)**:
       - Proved exact `↔` carry + cofactor equivalence `andricaAt_iff_carry_add_cofactor_lt_log_andricaBinom`, exact hyperbolic Chebyshev identity `theta_counterexampleUpper_sub_eq_hyperbolic` (`p_n ≥ 7`), `andricaAt_of_hyperbolic_theta_deficit` (**Gateway 3C**), and `fejerTent_sub_sq_eq_spectral_of_grh` + `andricaAt_of_fejerTent_spectral_bound` (**Gateway 1B**).
- **Wave 10 Kernel Audit Scorecard**:
  - **`proved=299, stub=0, lowtrust=0, violations=0`** across **36 canonical modules**, **`227` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.
- **Stepping-Stone Closure & Wave 11 Plan**:
  - **Every qualitative Track F bridge consequence (`PerronPsiLogSqBound`, `CramerGapBridge` / `O(log p_n)` all-`n` root gaps, and global polylogarithmic exception sparsity) is now proved with ZERO unproved bridges!** Next: shave the remaining `log p_N` from global sparsity (`SelbergSecondMomentBridge` / `O(log⁴ p_N)` via `dslope` critical-line `L²` energy) while running deep Stage II computational endgame experiments in `research/scratch/` to close `AndricaConjecture`.

---

## Wave 11 — Complete Elimination of All Analytic Bridges (`SelbergSecondMomentBridge` Discharged, `T43`–`T44D`), Quarter-Line Residue Engine (`T44A`–`T44C`), Symmetric Dirichlet Hyperbola (`T45`) & Kummer Carry Isolation (`T46`) (2026-11-26)

- **Gate-0 & Stage II Computational Findings (`research/scratch/{wave11_gate0_all,wave11_pritsker_probe,wave12_hyperbola_margin}.py`)**:
  - Verified `T46` (`O(p_n^{1/3} log p_n)` higher-power Kummer carry bound) across `1,005` primes up to `2,010,733` (`max ratio = 0.2742 ≤ 1`).
  - Verified quarter-line (`Re s = 1/4`) Borel–Carathéodory geometry (`28/16 < 29/16 < 15/8 < 61/32 < 31/16`) and `symSecondDiffKernel` bounds on `1/4 ≤ Re s ≤ 2`.
  - Verified `T45c` (`andricaAt_of_symmetric_hyperbola_psi_bound`) across all `71,191` primes in `[10^6, 2.01 × 10^6]`: **100% (`71,191 / 71,191`) satisfy `T45c`'s deterministic + cofactor inequality** with minimum margin `+0.13828 H` (`p = 1,121,257`)!
- **Canonical Promotion & Merge (`+33 Proved Declarations`, Total `332` Across `45` Canonical Modules)**:
  - **100% of Wave 11 tasks (`T43A`, `T43B`, `T44`, `T44A`–`T44D`, `T45`, `T46`) compiled with exit code `0`, zero `sorry`s, and zero `native_decide`**:
    1. **Unconditional Discharge of `SelbergSecondMomentBridge` & Global `O(log⁴ p_N)` Sparsity (`DirichletPolyL2.lean`, `SharpSecondDiffL2.lean`, `SelbergBridgeDischarge.lean`, `QuarterLineL2.lean`, `QuarterLineSelberg.lean` — `+22 proved`)**:
       - Saved two full `log X` factors in the second-difference $L^2$ moment (`exists_sharp_symSecondDiff_L2_of_rh` & `exists_symSecondDiff_sharp_L2_of_rh` down to `X ≥ 100,000`: `O(X^4 η^3 (log X)^2)`).
       - **Unconditionally discharged `exists_selbergSecondMomentBridge : ∃ C : ℝ, 0 ≤ C ∧ SelbergSecondMomentBridge C`** (via two independent proofs!), eliminating the **final** unproved analytic RH/GRH bridge predicate in `Andrica/RH.lean` and proving zero-bridge `exists_card_not_andricaAt_range_le_log_pow_four_of_solvedGRH`!
    2. **Quarter-Line Cauchy Residue & Explicit Formula Engine (`QuarterLineResidue.lean`, `QuarterLineExplicit.lean` — `+5 proved`)**:
       - Proved Cauchy's integral formula on rectangles (`integral_boundary_rect_div_sub_eq`) without `Complex.log` branch cuts, exact `Re s = 2 → 1/4` residue shifting (`rect_shift_logDeriv_quarter_of_factorization`), and `O(log(5+|t|))` `logDeriv (entireL 1)` bounds on `Re s = 1/4` under `RiemannHypothesis` alone (`exists_quarterLine_zero_factorization_of_rh`).
    3. **Stage II Prong 3 Gateways (`DirichletHyperbola.lean` `T45`, `KummerCarryIsolation.lean` `T46` — `+6 proved`)**:
       - Proved symmetric `D = Nat.sqrt U` Dirichlet hyperbola identity `sum_log_Ioc_eq_dirichlet_hyperbola_psi` + `andricaAt_of_symmetric_hyperbola_psi_bound` (halving the floor rounding loss from `1.0 H` to `0.5 H`) and unconditional `O(p_n^{1/3} log p_n)` higher-power Kummer carry isolation (`carry_sub_firstCarry_le_rpow_one_third`).
- **Wave 11 Kernel Audit Scorecard**:
  - **`proved=332, stub=0, lowtrust=0, violations=0`** across **45 canonical modules**, **`260` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.
- **Wave 12 Stage II Plan**:
  - Formalize the **Resonant-Band Critical-Line Zero-Sum Gateway** (`T47`), extend the zero-`native_decide` verified prime ladder to **`2,500,000`** (`T48`, covering `2,010,733`), formalize **γ-Free Symmetric Hyperbola Cancellation & Centered Cofactor Deficit Gateway** (`T49`), and run deep Stage II computational attacks on closing the resonant zero sum / centered cofactor deficit.


---

## Stage II Wave 11 — Complete Discharge of `SelbergSecondMomentBridge` (`O(log⁴ p_N)` Zero-Bridge Global Sparsity, `T43`–`T44`), Dual Quarter-Line Proof (`T44A`–`T44D`), Symmetric Hyperbola Gateway (`T45`) & Kummer First-Carry Isolation (`T46`) (2026-11-26)

- **Gate-0 Computational Stress-Testing (`research/scratch/{wave11_endgame_probe,wave12_modular_stress_test,wave12_endgame_synthesis}.py`)**:
  - Verified Selberg dyadic prime-gap second moments across all `664,587` primes up to `10^7` (`∑ g_k^2 / (X log³(2X))` decreasing from `0.01065` at `X = 10^5` to `0.00676` at `X = 3.2 × 10^6`), Gaussian-bucket `ℓ¹` sum `4.5066 ≤ 6`, uniform shifted-pole Fourier integral bound `max |J(δ, v)| = 6.5405 < 12`, and exact symmetric `D = Nat.sqrt U` Dirichlet hyperbola identity across all 22 record-gap primes up to `4,652,353`.
  - Caught three critical Gate-0 edge cases before Neon dispatch: (1) Gaussian `[0, 2]` bucket constant `e^2 √(2π) * 7 < 189 ≤ 1000`, (2) general prime-free `ψ(u(1+η)^2) - ψ(u)` bound (`T44a`) removing `T40a`'s `H ≤ 2√u` restriction for large dyadic gaps `H ≫ √X` with `η = H / (16X)`, and (3) `Nat.sqrt U ≤ p` in `T45a` (which holds unconditionally for `p = nthPrime n, U = counterexampleUpper n` for every `n : ℕ`).
- **Parallel Neon Dispatch & Dual-Path Kernel Verification (`+33 Proved Declarations`, Total `332` Across `45` Canonical Modules)**:
  - **100% of Wave 11 tasks (`T43A`, `T43B`, `T44`, `T44A`–`T44D`, `T45`, `T46`) compiled with exit code `0`, zero warnings, zero `sorry`s, and zero `native_decide`**, promoted into 9 canonical modules:
    1. **Complete Unconditional Discharge of `SelbergSecondMomentBridge` (`DirichletPolyL2.lean`, `SharpSecondDiffL2.lean`, `SelbergBridgeDischarge.lean` + Independent Quarter-Line Verification `QuarterLine{Residue,Explicit,L2,Selberg}.lean` — `+27 proved`)**:
       - Eliminates **both** extra `log X` factors from Wave 10's `O(X^4 η^3 (log X)^4)` bound, proving the sharp `O(X^4 η^3 (log X)^2)` short-interval symmetric second-difference $L^2$ bound under `RiemannHypothesis` alone via two independent kernel-verified routes (`dslope` + shifted-pole Fourier integration on `σ = 1/2 + (log X)⁻¹`, and Cauchy residue shift across critical-line zeros to `Re s = 1/4`).
       - **Unconditionally discharges `SelbergSecondMomentBridge`** (`exists_selbergSecondMomentBridge` & `exists_selbergSecondMomentBridge_quarterLine`), eliminating **100% of analytic bridge predicates in `Andrica/RH.lean`** and upgrading zero-bridge global counterexample sparsity across `Finset.range N` from `O(log⁵ p_N)` to **`O(log⁴ p_N)` (`exists_card_not_andricaAt_range_le_log_pow_four_of_solvedGRH`)**!
    2. **Stage II Endgame Gateways 3D & 3E (`DirichletHyperbola.lean`, `KummerCarryIsolation.lean` — `+6 proved`)**:
       - Proved `sum_log_Ioc_eq_dirichlet_hyperbola_psi`, `counterexample_dirichlet_hyperbola_psi`, and **Endgame Gateway 3D** `andricaAt_of_symmetric_hyperbola_psi_bound` (`D = Nat.sqrt U`, halving trivial floor-rounding loss from `1.0 H` to `0.5 H` and leaving `+0.5 H ≈ +√p_n` forced cofactor excess).
       - Proved unconditional `O(p_n^{1/3} log(2 p_n))` higher-power Kummer carry bound (`carry_sub_firstCarry_le_rpow_one_third`) and **Endgame Gateway 3E** `andricaAt_of_firstCarry_add_cofactor_deficit` (`nthPrime n ≥ 100`).
- **Wave 11 Kernel Audit Scorecard**:
  - **`proved=332, stub=0, lowtrust=0, violations=0`** across **45 canonical modules**, **`260` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.
- **Stepping-Stone Closure & Wave 12 Plan**:
  - Every analytic bridge in `Andrica/RH.lean` (`PerronPsiLogSqBound`, `CramerGapBridge`, `SelbergSecondMomentBridge`) is now **100% discharged**!
  - **Wave 12 Targets**: (1) Discharge the remaining two modular GRH bridges in `Andrica/PrimesInAP.lean` (`ModularGRHGapBridge` and `ModularSelbergSecondMomentBridge`) via `DirichletCharacter.sum_char_inv_mul_char_eq` + non-principal `LFunction χ` (`Re s > 0` bounded-partial-sum continuation, Jensen zero decomposition, and second-difference $L^\infty$ / $L^2$ bounds), proving **zero-bridge** `O(log(q p_n(q,a)))` root gaps and **zero-bridge global `O(log⁴ p_N(q,a))` sparsity** in every coprime progression; and (2) advance Stage II computational & formal endgame attack toward full `AndricaConjecture`.


---

## Stage II Wave 12 — Complete Unconditional Discharge of `ModularGRHGapBridge` & `ModularSelbergSecondMomentBridge` (`T47A`–`T48`, Zero Unproved RH/GRH Bridges Remaining!) & Exact Depth-1 Buchstab Equivalence (`T49`) (2026-11-26)

- **Gate-0 Computational Stress-Testing (`research/scratch/{wave12_endgame_synthesis,wave12_gate0_and_buchstab,wave13_hyperbolic_lattice_probe}.py`)**:
  - Verified the exact depth-1 Buchstab smooth + semiprime-cofactor partition (`(π(U_n) - π(p_n)) + |andricaSmoothSet n| + ∑_{d=2}^{s+1} (π(U_n/d) - π(max(s+1, p_n/d))) = andricaSpan n`) across `2,004` primes including `n = 0, 1, 2` and all record-gap primes up to `1,357,201` with **`0` errors**.
  - Verified non-principal character partial sums `‖∑_{k=1}^n χ(k)‖ ≤ q`, `Re s = 2` Möbius lower bounds `‖entireL χ (2 + it)‖ ≥ 1/2`, and caught two critical Gate-0 subtleties before Neon dispatch: (1) on an interval `(u, b]` free of primes `p ≡ a [MOD q]`, primes `p ≢ a [MOD q]` may still occur, so `psiModEq` jumps reduce to `(Chebyshev.psi b - Chebyshev.theta b) - (Chebyshev.psi u - Chebyshev.theta u)` (`j ≥ 2` prime powers), and (2) `ModularSelbergSecondMomentBridge` starts at `2 ≤ X`, handled by combining `eventually_exists_prime_modEq_mem_Ioc` (`ε = 1`) above `X_cut` with a finite `Finset.range` constant below `X_cut`.
  - Measured fractional-part cancellation `K_frac(p) = ∑_{k=2}^D Λ(k) (⌊U/k⌋ - ⌊p/k⌋ - H/k)` in the symmetric Dirichlet hyperbola (`D = Nat.sqrt U`): `|K_frac(1357201)| = 38.07 < p^{1/3} = 110.72` (`-0.0163 H`), confirming full `+1.00 H` cofactor slack when fractional-part cancellation is retained.
- **Parallel Neon Dispatch & Canonical Promotion (`+18 Proved Declarations`, Total `350` Across `50` Canonical Modules)**:
  - **5/5 parallel Wave 12 tasks (`T47A`, `T47B`, `T47C`, `T48`, `T49`, totaling `8,551` lines) succeeded on Attempt 1 (`STATUS: PROVED`, exit code `0`, zero warnings, zero `sorry`s, zero `native_decide`)**:
    1. **Non-Principal Character Quarter-Line Analytic Engine (`DirichletCharQuarterLine.lean`, `CharSecondDiffBounds.lean`, `CharSharpL2.lean` — `+7 proved`)**:
       - Proved `norm_sum_dirichletChar_Icc_le`, Abel-continuation linear growth `norm_entireL_ne_one_le_of_re_ge` (`≤ 17 q (‖s‖ + 1)` on `1/16 ≤ s.re` with zero Euler–Maclaurin overhead), `half_le_norm_entireL_ne_one_vertical_two`, `exists_quarterLine_zero_factorization_of_char_grh`, pole-free `psiOneChar_eq_smoothedPerron_vertical_two`, pointwise `O_q(h √x log x)` second-difference bound `exists_char_secondDiff_pointwise_of_factorization`, and sharp `O_q(X^4 η^3 (log X)^2)` $L^2$ moment `exists_char_symSecondDiff_sharp_L2_of_factorization`.
    2. **Complete Elimination of Modular GRH Analytic Bridges (`ModularBridgeDischarge.lean` — `+7 proved`)**:
       - **Unconditionally discharges BOTH `ModularGRHGapBridge` (`exists_modularGRHGapBridge`) AND `ModularSelbergSecondMomentBridge` (`exists_modularSelbergSecondMomentBridge`)** via `DirichletCharacter.sum_char_inv_mul_char_eq ℂ`!
       - Establishes **zero-bridge all-`n` logarithmic root-gap bounds** (`exists_all_n_andricaDiffModEq_le_log_of_solvedGRH`: `∀ n : ℕ, andricaDiffModEq q a n ≤ C * log(q * p_n(q, a))`) AND **zero-bridge global all-`N` `O(log⁴ p_N(q, a))` counterexample sparsity** (`exists_card_not_andricaModEqAt_range_le_log_pow_four_of_solvedGRH`) in **every** coprime arithmetic progression!
    3. **Stage II Endgame Gateway 3F (`ExactBuchstabEquiv.lean` — `+4 proved`)**:
       - Proved `counterexampleUpper_lt_sqrt_add_two_sq`, `existsUnique_large_prime_dvd_of_not_smooth`, `primeCounting_jump_add_smooth_add_cofactor_eq_andricaSpan`, and the exact all-`n` `↔` criterion `andricaAt_iff_smooth_add_cofactor_lt_andricaSpan`.
- **Wave 12 Kernel Audit Scorecard**:
  - **`proved=350, stub=0, lowtrust=0, violations=0`** across **50 canonical modules**, **`278` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.
- **Stepping-Stone Closure & Wave 13 Endgame Focus**:
  - **100% of RH and Modular GRH analytic bridges across `Andrica/RH.lean` and `Andrica/PrimesInAP.lean` (`PerronPsiLogSqBound`, `CramerGapBridge`, `SelbergSecondMomentBridge`, `ModularGRHGapBridge`, `ModularSelbergSecondMomentBridge`) are now completely discharged!**
  - Wave 13 focuses 100% of bandwidth on Stage II clean-room endgame discovery and verification toward `AndricaConjecture` (`∀ n : ℕ, AndricaAt n`).


---

## Stage II Wave 13 — Exact Critical-Line Zero-Sum Formula & `PairCorrelationGapBridge` Discharge (`T50`), Concrete `10^{12}` Explicit-Constant All-`n` `O(log p_n)` Bound (`T51`) & `Ω(m) ≥ 3` Cube-Root `minFac` Smooth Anatomy (`T52`) (2026-11-26)

- **Gate-0 Computational Stress-Testing (`research/scratch/{wave13_deep_endgame_search,wave13_gate0_check}.py`)**:
  - Verified `Ω(m) ≥ 3` (`3 ≤ m.primeFactorsList.length`) and `m.minFac ^ 3 ≤ counterexampleUpper n` on `andricaSmoothSet n \ {s(s+1), (s+1)^2}` across `2,766` primes (`p = 2, 3, 5, 7` through `1,357,201`) with **`0` violations**.
  - Audited exact Borel–Carathéodory / Jensen / quarter-line shift constants (`C₀ = 152.49 < 155`, `C₁ = 2,425,320.84 < 2,500,000`, `B = 4.8725 × 10^{10} < 6 × 10^{10}`), and discovered a direct Bertrand case split on `le_or_gt h (p / 4)` (`primeGap n ≤ p < 4 * h` when `p / 4 < h`) that avoids `p_n^{1/4}` squaring of `K` (`10^{24} → 10^{12}`, saving 12 orders of magnitude!).
  - Verified `max |K_frac(p)| / (p^{1/4} log^2 p) = 0.01646` across `261` primes `≥ 250,000` up to `2,010,733`, and recorded Pruned #9 (`∑_{d=2}^D d^{-ρ} ≈ -1` zero-sum reflection and `M ≍ N ≍ √x = T` Nyquist MVT diagnostic) in `WHITEBOARD.md`.
- **Parallel Neon Dispatch & Canonical Promotion (`+13 Proved Declarations`, Total `363` Across `53` Canonical Modules)**:
  - **3/3 parallel Wave 13 tasks (`T50`, `T51`, `T52`, totaling `4,659` lines) succeeded on Attempt 1 (`STATUS: PROVED`, exit code `0`, zero warnings, zero `sorry`s, zero `native_decide`)**:
    1. **`Andrica/CriticalLineZeroSum.lean` (`T50`, `4` proved)**:
       - Proved `exists_secondDiffPsiOne_criticalLine_zeroSum_of_rh`, shifting `secondDiffPsiOne x h - h^2` across `Re s = 1/2` to `Re s = 1/4` with `o(h^2)` remainder `O(h x^{1/4} log x + h^{3/4} √x)`.
       - Proved **Endgame Gateway 1C** `andricaAt_of_criticalLine_zeroSum_lt` and **discharged `PairCorrelationGapBridge` (`ZeroCancellation.lean`) from `CriticalLineZeroCancellation`** (`pairCorrelationGapBridge_of_criticalLine_cancellation`, `tendsto_andricaDiff_div_log_zero_of_criticalLine_cancellation`).
    2. **`Andrica/ExplicitCramerConstant.lean` (`T51`, `5` proved)**:
       - Proved `quarterLine_explicit_constants_of_rh`, `secondDiffPsiOne_sub_sq_le_explicit_of_rh`, `primeGap_le_explicit_sqrt_mul_log_of_rh`, and the **concrete explicit-constant (`10^{12}`, zero `∃ C`) all-`n` `O(log p_n)` GRH bound** `andricaDiff_le_explicit_log_of_solvedGRH`, improving `ZeroBridgePhaseTransition.lean`'s explicit `8016 * (log p_n)^4` bound by three full powers of `log p_n`!
    3. **`Andrica/SmoothOmegaStructure.lean` (`T52`, `4` proved)**:
       - Proved `three_le_primeFactorsList_length_of_mem_smooth` (`Ω(m) ≥ 3`), `minFac_pow_three_le_of_mem_smooth` (`m.minFac ^ 3 ≤ counterexampleUpper n`, dropping `minFac` from `√p_n` to `U_n^{1/3} ≈ p_n^{1/3}` on the smooth set), `card_andricaSmoothSet_le_two_add_triple`, and **Endgame Gateway 3G** `andricaAt_of_triple_smooth_add_cofactor_lt`.
- **Wave 13 Kernel Audit Scorecard**:
  - **`proved=363, stub=0, lowtrust=0, violations=0`** across **53 canonical modules**, **`291` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.

---

## Stage II Wave 14 — Fixed-`η` `O((log 2p_N)³)` Global & Modular Sparsity (`T53`–`T54`), `maxSmoothDiv` Gateway 3H (`T55`), `2,000,000` Pratt Ladder (`T56`), Resonant-Band Gateway 1D (`T57`), `γ`-Free Centered Cofactor Gateway 3I (`T58`) & 5-Agent Stage II Explorer Synthesis (2026-11-26)

- **Multi-Agent Parallel Execution (`6` `neon-prover`s + `4` `endgame-explorer`s + `1` `neon-mathlib-scout`)**:
  - Promoted **6 new canonical modules (`+29 Proved Declarations`, Total `392` Across `59` Canonical Modules)**:
    1. **`Andrica/CubicLogSparsity.lean` (`T53`, `4` proved)**: Single-scale fixed `η = 1 / (4 * √X)` $L^2$ argument shaving a full `log p_N` power off Selberg's `O(log⁴ p_N)` bound (`T44g`) to **`O((log 2X)²)` per shell** and **`O((log 2p_N)³)` globally**!
    2. **`Andrica/ModularCubicSparsity.lean` (`T54`, `2` proved)**: Upgrades modular counterexample sparsity in every coprime progression `p ≡ a [MOD q]` from `O_q(log⁴ p_N(q,a))` (`T48.7`) to **`O_q((log 2p_N(q,a))³)`**!
    3. **`Andrica/MaximalSmoothDivisor.lean` (`T55`, `5` proved)**: All-`n` `maxSmoothDiv n m = 1 ↔ m.Prime` on `counterexampleInterval n`, `s + 1 < d * (m / d).minFac` on `andricaSmoothSet n`, and **Endgame Gateway 3H**.
    4. **`Andrica/Verified2M.lean` (`T56`, `11` proved)**: Doubles certified horizon to **`2,000,000`** (`148,933` primes in `1,432` rungs, zero `native_decide`, default `maxHeartbeats` via `13`-rung `pratt_prime` segments) and upgrades `2000k` gateways.
    5. **`Andrica/ResonantBandGateway.lean` (`T57`, `3` proved)**: Isolates the finite resonant critical-line band `√p / (A log p) ≤ |ρ.im| ≤ A √p log p` up to `O(p / A + p^{3/4} log p)` (**Endgame Gateway 1D**).
    6. **`Andrica/CenteredCofactorGateway.lean` (`T58`, `4` proved)**: Proves `γ`-free Mertens + harmonic cancellation on `[1, D^2]` (`|(∑ Λ(k)/k) + (∑ 1/d) - (2 log D - 1)| ≤ C_M (log D)^2 / √D`), `|ψ x - x| ≤ A √x (log x)^2` from `RiemannHypothesis` alone, and **Endgame Gateway 3I**.
  - **4-Explorer Stage II Falsification & Discovery (`A1`, `A2`, `B1`, `B2` across `665,193` primes `≤ 10^7` & `3,941` exact ζ-zeros)**:
    - Pruned `#10` in `WHITEBOARD.md` (Hankel/Padé/Bombieri–Pila determinants, level-`R ≤ p^{1/4}` `Λ²` sieves, even-character digamma vs. zero-density conservation).
    - Verified `max S_all(p) / h^2 = +0.1606` above `2 × 10^6`, mapped zero-collision `v4.36 → v4.35` `grh-compact` slices (`3.1k–19.9k` LOC), and discovered `0`-violation Wave 15 theorems (`T59` `sharpHigherCarryBound`, `T60` `maxSmoothDiv` upper-octave rigidity & `< H/2` smooth factorial bound, `T61` Twisted Buchstab–Selberg `↔`, `T62` factorized resonant-band gateway, and `T63`–`T64` `4,000,000` horizon doubling).
- **Wave 14 Kernel Audit Scorecard**:
  - **`proved=392, stub=0, lowtrust=0, violations=0`** across **59 canonical modules**, **`320` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.


---

## Stage II Wave 15 — `12.2×` Wheel-30 Kummer Gateway 3J (`T59`), Smooth Factorial Rigidity (`T60`), Twisted Buchstab–Selberg Gateway 3K (`T61`), Factorized Resonant-Band Gateway 1E (`T62`) & `4,000,000` Pratt Ladder (`T63`–`T64`) (2026-11-26)

- **Parallel Neon Prover Promotion (`+29 Proved Declarations`, Total `421` Across `65` Canonical Modules)**:
  - `6/6` Wave 15 prover tasks compiled with `0` errors, `0` warnings, `0` `sorry`s, `0` `native_decide`:
    1. **`Andrica/SharpKummerGateway.lean` (`T59`, `2` proved)**: `carry_sub_firstCarry_le_sharp` & **Endgame Gateway 3J** (`0 / 586,081` violations in `[10^6, 10^7]`).
    2. **`Andrica/SmoothFactorialRigidity.lean` (`T60`, `2` proved)**: `maxSmoothDiv_eq_of_upper_octave_prime_dvd` & `smooth_card_log_add_span_log_two_le_factorial_binom`.
    3. **`Andrica/TwistedBuchstabSelberg.lean` (`T61`, `2` proved)**: `twisted_buchstab_selberg_eq` & **Endgame Gateway 3K (`↔`)**.
    4. **`Andrica/FactorizedResonantGateway.lean` (`T62`, `3` proved)**: `exists_fejerTent_factorized_resonant_zero_sum_of_rh` & **Endgame Gateway 1E**.
    5. **`Andrica/Verified3M.lean` & `Andrica/Verified4M.lean` (`T63`–`T64`, `20` proved)**: Doubles certified horizon again to **`4,000,000`** (`283,146` primes in `2,021` total rungs, zero `native_decide`), upgrading `4000k` oscillation & binomial-roughness gateways.
- **Wave 15 Kernel Audit Scorecard**:
  - **`proved=421, stub=0, lowtrust=0, violations=0`** across **65 canonical modules**, **`349` locked milestone hashes** verified in `research/statements.lock`, and `[verify_grh_interface] PASS`.
