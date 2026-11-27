# 04 — Discovered Mathlib Patterns & Tactic Idioms

This file is maintained by the **Carbon coordinator** after each wave of **Neon** proof tasks. Record reusable tactic recipes, unexpectedly strong Mathlib lemmas, and Lean v4.36 gotchas here.

## Initial Seed Patterns (Wave 0)

1. **Upper-bounding `nth Nat.Prime (n + 1)` from any prime witness**:
   ```lean
   have hle : Nat.nth Nat.Prime (n + 1) ≤ q :=
     (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr h_pn_lt_q
   ```
   *(Pattern extracted directly from `Mathlib/NumberTheory/LSeries/WeakPNT.lean:221-222`.)*

2. **Positivity of `(Nat.nth Nat.Prime n : ℝ)`**:
   ```lean
   have hpos : (0 : ℝ) < Nat.nth Nat.Prime n :=
     mod_cast by linarith [Nat.add_two_le_nth_prime n]
   ```

3. **Sparse Prime Ladder Principle (Tochiori-style, inspired by `Mathlib/NumberTheory/Bertrand.lean:216-241`)**:
   - Do **not** enumerate all primes or compute `Nat.nth Nat.Prime k` to verify Andrica up to `B`.
   - Instead, exhibit a sequence of primes $2 = q_0 < q_1 < \dots < q_m$ with $(q_{i+1} - q_i - 1)^2 < 4 q_i$.
   - For any `n` with $q_i \le p_n < q_{i+1}$, `nth_add_one_le_iff` gives $p_{n+1} \le q_{i+1}$, so $\sqrt{p_{n+1}} - \sqrt{p_n} \le \sqrt{q_{i+1}} - \sqrt{q_i} < 1$.
   - Covers $[2, B)$ in $\sim \sqrt{B}$ rungs instead of $\pi(B)$ primes!

4. **Lean v4.36 `grind` & `gcongr`**:
   - `grind` is available and integrated with `Real.sq_sqrt'` and linear/order reasoning; `gcongr` handles `Real.sqrt_le_sqrt` and `Real.sqrt_lt_sqrt` automatically when nonnegativity side goals are discharged by `positivity`.

## Wave 1 Discoveries

5. **Strict Bertrand Upper Bound via `Nat.not_prime_mul` (`T03`)**:
   - `Nat.exists_prime_lt_and_le_two_mul` gives `p ≤ 2 * m`; for any `2 ≤ m`, `Nat.not_prime_mul (by decide) (by omega) : ¬ Nat.Prime (2 * m)` upgrades `p ≤ 2 * m` to strict `p < 2 * m` in one line.

6. **WeakPNT Ratio-to-Root Limit (`T04`)**:
   - Bridge `u ~[atTop] v` to a ratio limit via `(Asymptotics.isEquivalent_iff_tendsto_one hne).mp h`, then compose directly with `Real.continuous_sqrt.continuousAt.tendsto.comp` and rewrite `Real.sqrt_div`.

7. **Safe `ℕ`-Subtraction Casting to `ℝ` (`T01`, `T02`)**:
   - For `(r - q - 1 : ℕ)` with `q < r`, deduce `hsub1 : 1 ≤ r - q := Nat.sub_pos_of_lt hqr`, then rewrite `rw [Nat.cast_sub hsub1, Nat.cast_sub hqr.le]` followed by `push_cast`.

## Wave 2 Discoveries

8. **Shallow Chunked `run_tac` Prime Ladders (`T05B`)**:
   - Splitting 327 `andricaAt_below_step` + `norm_num1` rungs into 6 chunks of ≤55 primes compiles cleanly in ~5s under default `maxHeartbeats` with zero `native_decide`.

9. **Mathlib v4.36 Filter Partition & Squeeze Lemmas (`T07`)**:
   - Filter complement cardinality is named `Finset.card_filter_add_card_filter_not` (not `filter_card_add_filter_neg_card_eq_card`).
   - `squeeze_zero` and `squeeze_zero'` cleanly discharge `[0, g n]` convergence to `0`.
   - Syntax rule: `open Classical in` must appear **before** a `/-- ... -/` doc comment (`open Classical in /-- doc -/ theorem ...`), never between the doc comment and `theorem`.

## Wave 3 Discoveries

10. **Conjugate Upper-Bound Shortcut for Power/Cramér Gaps (`T10`, `T13`)**:
    - Once `andricaDiff_lt_primeGap_div_two_sqrt : andricaDiff n < primeGap n / (2 * √p_n)` is proved, any real upper bound on `primeGap n` (`C * p_n^θ` or `c * √p_n * log p_n`) divides directly by `2 * √p_n` without squaring or `ℕ`-subtraction casts—and drops unused `0 ≤ θ` hypotheses cleanly.

11. **Arbitrary Real-Exponent Asymptotics via `continuousAt_rpow_const` (`T12`)**:
    - `(Real.continuousAt_rpow_const (1 : ℝ) α (Or.inl one_ne_zero)).tendsto` composed with `(nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ) → 1` (`WeakPNT`) and `Real.div_rpow` generalizes `α = 1/2` to all `α : ℝ` in 15 lines.

## Wave 4 Discoveries (Post-`grh-lean` RH & Dirichlet GRH Track F)

12. **Riemann Functional Equation Reflection on `s.re ≤ 0` (`T14`)**:
    - To classify zeros of `riemannZeta` in `s.re ≤ 0` without Bernoulli numbers, rule out `s = 0` (`riemannZeta_zero`) and instantiate `riemannZeta_one_sub` at **`t = 1 - s`** (so `1 ≤ t.re`). Then `Complex.Gamma_ne_zero_of_re_pos` and `_root_.riemannZeta_ne_zero_of_one_le_re` eliminate both `Γ(t)` and `ζ(t)`, forcing `Complex.cos (π * t / 2) = 0` (`Complex.cos_eq_zero_iff`) and isolating trivial even negative integers `-2 * (n + 1)`.
    - Note `DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs h1` takes `χ` explicitly.

13. **Calculus-Free `(log p)^2 < 16 * √p` & `y < p^2` Envelope (`T15`)**:
    - Applying `Real.log_le_sub_one_of_pos` to `q4 = Real.sqrt (Real.sqrt p)` (`q4 ^ 4 = p`) gives `Real.log p = 4 * Real.log q4 < 4 * q4`, hence `(Real.log p) ^ 2 < 16 * Real.sqrt p` for all `p > 0` without derivatives or `exp` power series.
    - For `p ≥ 100,000` (`316 < √p`), setting `y = (√p + L)^2` with `L = (1/4)(log p)^2 < 4√p` yields `√y < 5√p < p`, so `y < p^2` and `Real.log y < 2 * Real.log p` in two lines.

14. **Binary Dyadic Shell Covering & `Real.le_log_of_pow_le` (`T16`)**:
    - Partition `[100000, nthPrime N)` into `L + 1` shells (`L = Nat.log 2 (nthPrime N / 100000)`) by assigning each index `k` to `j = Nat.log 2 (nthPrime k / 100000)` via `Nat.pow_log_le_self`, `Nat.log_lt_iff_lt_pow`, and `Nat.le_log_of_pow_le`.
    - Convert `2 ^ (L + 1) ≤ 2 * nthPrime N` directly into `((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * (nthPrime N : ℝ))` via `Real.le_log_of_pow_le` (`Mathlib.Analysis.SpecialFunctions.Pow.Real`).

## Wave 5 Discoveries (`lsernau/grh-lean` v4.36 Bridge, APs, Exact `θ` `↔` & $10^{15}$ Pratt Ladders)

15. **Conductor Reduction Replacing v4.35 `LFunction_one_sub_eq_zero` (`T17`)**:
    - Mathlib v4.36 does not have `LFunction_one_sub_eq_zero` for arbitrary characters, and `primitiveCharacter` primitivity is named `DirichletCharacter.primitiveCharacter_isPrimitive`.
    - Reflect primitive characters via `hχ.completedLFunction_one_sub (1 - s)` + `DirichletCharacter.rootNumber_ne_zero hχ`, then lift to arbitrary modulus `N` via `← χ.changeLevel_primitiveCharacter` + `DirichletCharacter.LFunction_changeLevel` (`1 - χ.primitiveCharacter p * p ^ (-s) ≠ 0` on `0 < s.re` via `Complex.norm_cpow_eq_rpow_re_of_pos`).
    - For `[Fact P]` where `P : Prop` has no type variables (`Fact DirichletLNonvanishingRightOfHalf`), wrap declarations in `set_option linter.concreteInstances false` (matching Mathlib's `Fact RiemannHypothesis` idiom).

16. **Kernel Binary Modular Exponentiation for `lucas_primality` Above $2^{50}$ (`T21`)**:
    - `norm_num1` in Mathlib v4.36 does not directly simplify `(w : ZMod p) ^ k` for 50-bit `k`.
    - Using 4 private reduction lemmas (`zmod_pow_zero`, `zmod_pow_even`, `zmod_pow_odd`, `zmod_pow_ne_one`) driven by a 15-line recursive `proveZModPowTac` + `norm_num1` evaluates 50-bit powers in `ZMod 1711891286065153` in milliseconds with **zero `native_decide`**, certifying Pierpont primes $p = 2^a 3^b + 1 > 1.71 \times 10^{15}$ in the kernel!

17. **Irrationality of `(√p + 1)^2` Yields Exact (`↔`) Chebyshev `θ` Criterion (`T20`)**:
    - Because `4 * p` is never a square for prime `p` (`natCast_ne_sqrt_prime_add_one_sq`), no integer `q` can sit on the right endpoint `(√p + 1)^2` of `Set.Ioc p ((√p + 1)^2)`. Hence `Chebyshev.exists_prime_of_theta_lt` + `Finset.sum_lt_sum_of_subset (i := q)` makes `AndricaAt n ↔ Chebyshev.theta p_n < Chebyshev.theta ((√p_n + 1)^2)` an **exact equivalence (`↔`)**!

## Wave 6 Discoveries (GRH Perron Contour Shift, Explicit `N₀` Bridges & General `pratt_prime`)

18. **Definitional Equality of `Finset.Icc 1 m` and `Chebyshev.psi` Sum (`T22`)**:
    - Unfolding `Chebyshev.psi` and rewriting `Nat.floor_natCast` makes `∑ k ∈ Finset.Icc 1 m, Λ k = Chebyshev.psi (m : ℝ)` close by `rfl`, connecting `LSeries_eq_mul_integral_of_nonneg` directly to `Chebyshev.psi`.
    - Note `LSeries_congr (fun {n} _ ↦ ...) s` takes the congruence lambda first and `s : ℂ` second.

19. **Explicit Closed-Form `N₀` for Short-Interval `ψ → θ` Cramér Bridge (`T23`)**:
    - Using `q4 = Real.sqrt (Real.sqrt p)` (`Real.log p < 4 * q4`) and `Real.log_two_gt_d9`, choosing `N₀ = max (2 ^ 27) (Nat.ceil ((4 * (c₀ + 2)) ^ 4) + 250000)` unconditionally guarantees `18 < Real.log p` and `(c₀ + 2) * √p * log p ≤ p` without non-constructive `Filter.Tendsto` witnesses.

20. **General Recursive `pratt_prime` Tactic (`T24`, Solving `LucasPrimality.lean` TODO)**:
    - Setting the recursive Pratt-tree base cutoff to `p < 1000` (`norm_num1` in `< 0.1 ms`) keeps multi-billion primes (`10^9 + 7`, `10^9` ladder rungs) at 2–3 recursive Pratt nodes total, certifying arbitrary non-Pierpont primes in milliseconds with zero `native_decide`.

## Wave 7–8 Discoveries (`@[norm_num Nat.Prime _]` Pratt Verifier, Smoothed Perron Unsmoothing, Cauchy Discs & Phase Transition)

21. **`@[norm_num Nat.Prime _]` `DiscrTree` Priority & `@[elab_as_elim]` Typing (`T26`, Completing Both `LucasPrimality.lean` TODOs)**:
    - `DiscrTree.insertKeyValue` runs earlier `@[norm_num]` extensions first, and `Mathlib.Meta.NormNum.evalNatPrime` builds deep trial-division proof terms on `n ≥ 2^{25}` without failing in `MetaM` (overflowing the kernel stack later). Erase `attribute [-norm_num] Mathlib.Meta.NormNum.evalNatPrime` and delegate `n' < 100000` to `evalNatPrime.eval e` inside `evalNatPrimePratt`.
    - Because `isNat.natElim` is marked `@[elab_as_elim]` and `Result.isTrue`/`Result.isFalse` take an implicit `Qq` proposition `x`, pass `(p := Nat.Prime)` explicitly on `isNat.natElim` and `(x := q(Nat.Prime $n))` on `.isTrue`/`.isFalse`.
    - Pairing deterministic 12-base Miller–Rabin + Pollard's rho with `deriveNotPrime` and `provePrattPrimeTac` lets `by norm_num` instantaneously certify primes and refute composites past `10^{12}`.

22. **`Continuous.inv₀` vs `continuous_const.div` Heartbeat Trap & `psiOne` Unsmoothing (`T28`)**:
    - On complex rational kernels `1 / (z * (z + 1))`, `continuous_const.div` can trigger expensive `isDefEq` typeclass unification; rewrite `simp_rw [one_div]` and apply `Continuous.inv₀ ?_ hden_ne` instead.
    - Under GRH, raw `|psiOne y - y^2 / 2| ≤ B * y^(3/2)` unsmooths at `h = x^(3/4)` to Ingham's `O(x^(3/4))` bound (`abs_psi_sub_self_le_of_psiOne_three_halves`), whereas `PerronPsiLogSqBound A` (`O(√x log² x)`) arises from smoothed `h`-difference cancellation `|(psiOne (x ± h) - (x ± h)^2 / 2) - (psiOne x - x^2 / 2)| ≤ (A - 1) * h * √x * (log x)^2` (`perronPsiLogSqBound_of_smoothed_diff`).
    - Use `push Not` instead of deprecated `push_neg` in Lean v4.36.0.

23. **Cauchy Sphere/Disc Derivative Bounds on Analytic Subdomains (`T29`)**:
    - For an entire function (`entireL χ`), `(differentiable_entireL χ).diffContOnCl` feeds directly into `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` and `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` (`Mathlib.Analysis.Complex.Liouville`).
    - For a function analytic on an open half-plane (`logDeriv (entireL χ)` on `{z | 1/2 < z.re}`), chain `.differentiableOn.diffContOnCl_ball hsub` where `hsub : Metric.closedBall s R ⊆ {z | 1/2 < z.re}` is discharged via `Complex.abs_re_le_norm`.

24. **Concave `Real.rpow` Mean Value Theorem in Lean v4.36 (`T30`)**:
    - Apply `(convex_Ici a).image_sub_le_mul_sub_of_deriv_le` with `(Real.hasDerivAt_rpow_const ...).differentiableAt.differentiableWithinAt` (note `HasDerivAt` does not have `.differentiableWithinAt` directly without `.differentiableAt`), `Real.deriv_rpow_const`, and `Real.rpow_le_rpow_of_nonpos` on `interior_subset hx` to bound `b^α - a^α ≤ α * a^(α - 1) * (b - a)` in 10 lines.

## Stage I Wave 8 Discoveries (Counterexample Smoothness, Mellin Inversion, Borel–Carathéodory & Differenced Kernels)

25. **Gate-0 Discrete Edge Cases (`T31`, `T32`)**:
    - On `counterexampleInterval n = Finset.Ioc p_n ⌊(√p_n + 1)^2⌋₊`, `Nat.floor_add_natCast` + `Nat.card_Ioc` yields exact cardinality `⌊2 * √p_n⌋₊ + 1`, and `Nat.dvd_sub` applies to `ℕ` subtraction `b - a` without an `a ≤ b` premise.
    - Composite `m.minFac ≤ √p_n` holds for all `m ∈ counterexampleInterval n` **except** possibly `m = (Nat.sqrt p_n + 1)^2` when `Nat.sqrt p_n + 1` is an odd prime (`p_n ≥ 5`).
    - Because `entireL 1 s = (s - 1) * ζ(s)` subtracts `1 / (s - 1)` from `-ζ'/ζ`, the pole term `x^(s+1) / ((s - 1) * s * (s + 1))` on `Re s = 2` (`x ≥ 1`) integrates to `(x - 1)^2 / 2 = x^2 / 2 - x + 1 / 2` (poles at `1, 0, -1`).

26. **Residue-Free Mellin Inversion via `hasMellin_one_Ioc` & `hasMellin_cpow_Ioc` (`T32`)**:
    - Representing `t ↦ max (1 - t) 0` on `Set.Ioi 0` as `Set.indicator (Set.Ioc 0 1) 1 - Set.indicator (Set.Ioc 0 1) (· ^ (1 : ℂ))` gives `HasMellin _ s (1 / (s * (s + 1)))` in 5 lines via `hasMellin_one_Ioc` and `hasMellin_cpow_Ioc`, feeding directly into `mellinInv_mellin_eq σ`.
    - Use `Continuous.div₀` (pointwise division) rather than `Continuous.div` (Pi division) on complex rational kernels to avoid `whnf` timeouts.

27. **Holomorphic Logarithm on Zero-Free Balls via `HasPrimitives` + `BorelCaratheodory` (`T33`)**:
    - Combine `(hf.deriv Metric.isOpen_ball).div hf hne` + `DifferentiableOn.isExactOn_ball.with_val_at c 0` (`Mathlib.Analysis.Complex.HasPrimitives`) with `Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected` on `w ↦ f w * Complex.exp (-g w)` to construct a holomorphic branch `g` (`Complex.exp (g w) = f w / f c`, `deriv g = logDeriv f`) on any zero-free open disc, then apply `Complex.borelCaratheodory_zero` (`Mathlib.Analysis.Complex.BorelCaratheodory`).

28. **Short-Interval Differenced Kernel via `integral_cpow` (`T34`)**:
    - For `0 < x`, `0 ≤ h`, `s ≠ 0`, `integral_cpow` with `Or.inr ⟨s - 1 ≠ -1, (0 : ℝ) ∉ Set.uIcc x (x + h)⟩` proves `((x + h)^s - x^s) / s = ∫ u in x..(x + h), u^(s - 1)` for all `s : ℂ` with zero restriction on `s.re`.

## Stage I Wave 9 Discoveries (Stirling-Free `entireL` Growth, Jensen Zero Decomposition & `dslope` Bridge Discharge)

29. **Stirling-Free `entireL 1` Continuation & `Re s = 2` Lower Bound (`T35A`)**:
    - Representing `entireL 1 z = z * (1 + Φ z * (z - 1))` with `Φ z = ∫ t in Ioi 1, (⌊t⌋₊ - t) * t^(-(z+1))` via `LSeries_eq_mul_integral'` (`Re z > 1`), proving `DifferentiableAt ℂ Φ z` on `Re z > 0` via `mellin_differentiableAt_of_isBigO_rpow`, and extending by `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` gives `‖entireL 1 s‖ ≤ 33 * (‖s‖ + 1)^2` down to `Re s = 1/16` with zero `Complex.Gamma`/Stirling machinery.
    - `LSeries_one_mul_Lseries_moebius` + `hasSum_zeta_two` (`π^2 / 6 ≤ 2`) gives `1 / 2 ≤ ‖entireL 1 (2 + t * I)‖` for all `t : ℝ` in 40 lines.

30. **Jensen + `(9/8, 12/8, 15/8)` Pythagorean Disc Zero Extraction (`T35B`)**:
    - Combining `AnalyticOnNhd.sum_divisor_le` (`Mathlib.Analysis.Complex.JensenFormula`) with inductive `dslope` root division (`sub_smul_dslope_of_zero`, `MeromorphicOn.divisor_fun_mul`) and the exact Pythagorean triple `(3/2)^2 + (9/8)^2 = (15/8)^2` isolates critical-line zeros `ρ = 1/2 + γ * I` in `closedBall (2 + t * I) (15 / 8) ↔ |γ - t| ≤ 9 / 8` and bounds the pole-subtracted `logDeriv` by `C₁ * log (5 + |t|)` uniformly up to `σ → 1/2⁺` with zero `(σ - 1/2)⁻¹` blowup.

31. **Residue-Free `dslope` Pole Cancellation for `PerronPsiLogSqBound` (`T35C`)**:
    - Splitting `K_h s / (s - ρ) = K_h ρ / (s - ρ) + dslope K_h ρ s` on `[γ - 9/8, γ + 9/8]` cancels the singular imaginary part `∫_{-9/8}^{9/8} u / (δ^2 + u^2) du = 0` by oddness (`intervalIntegral.integral_comp_neg`) while deforming the entire `dslope K_h ρ` onto `[1/4, σ] ×ℂ [γ - 9/8, γ + 9/8]` (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`), completely discharging `∃ A ≥ 0, PerronPsiLogSqBound A` without residue-winding theorems!

## Stage II Wave 10 Discoveries (Gaussian-Plancherel $L^2$, Zero-Bridge Polylog Sparsity, Hyperbolic Divisors & Fejér Tent)

32. **Gaussian-Windowed Plancherel $L^2$ Without Schwartz Space (`T39`)**:
    - Dominating `Set.Icc v₀ (v₀ + 2)` by `Real.exp 4 * Real.exp (-(v - v₀)^2)` lets Fubini (`MeasureTheory.integral_integral_swap`), `_root_.fourierIntegral_gaussian`, `two_mul_le_add_sq`, and `integral_gaussian (1 / 4)` prove `∫ v in Icc v₀ (v₀ + 2), ‖Φ v‖^2 ≤ (exp 4 / (2 * π)) * ∫ t, ‖g t‖^2` for any `g ∈ L¹(ℝ) ∩ L²(ℝ)` in ~150 lines.
    - Note: rewrite `show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) = MeasureTheory.volume.prod MeasureTheory.volume from rfl` before `rw [MeasureTheory.integral_prod]`.

33. **Constant-Annihilating Symmetric Second Difference & Prime-Free `ψ` Jump (`T40`, `T42`)**:
    - `Chebyshev.psi_eq_sum_theta'` (`Chebyshev.psi_eq_theta_add_sum_theta'`) with uniform `N := ⌊log b / log 2⌋₊` + `rpow_sub_rpow_le_of_pos` bounds `ψ b - ψ a ≤ 2 * (log b)^2` on any prime-free interval `(a, b]` with `b - a ≤ 2 * √a`.
    - Pairing `symSecondDiffPsiOneErr u η` (`Δ² ((y - 1)^2 / 2) = (1/2) * u^2 * η^2 * (1 + η) * (2 + η)`) with `GaussianPlancherel` at `η = 1 / (4 * √X)` (`X ≥ 2^48`, `q8 = (4 * X)^(1/8)`) cancels `X^(5/2)` and eliminates `SelbergSecondMomentBridge` for global `O(log⁵ p_N)` counterexample sparsity!

34. **Exact Hyperbolic Divisor Bijection on `andricaBinom n` (`T41`)**:
    - Using `Finset.insert_Icc_add_one_left_eq_Icc`, `Nat.div_lt_iff_lt_mul`, `Nat.le_div_iff_mul_le`, and `eq_of_dvd_mem_counterexampleInterval` (`7 ≤ nthPrime n`), large prime divisors `q > andricaSpan n` of `andricaBinom n` biject cleanly onto `a = 1` (`θ(U) - θ(p_n)`) plus multi-scale cofactor differences `2 ≤ a ≤ U / (L + 1)` with zero inequality slack.


## Wave 9 Discoveries (Zero-Stirling Euler–Maclaurin, Improper Shifted Perron, Zero-Bridge Phase Transition & Kummer Binomial Gateways)

29. **Zero-Stirling Quadratic Vertical Bound on `entireL 1` via Euler–Maclaurin (`T35`)**:
    - Combining `LSeries_eq_mul_integral_of_nonneg` (`f = 1`) with `(⌊t⌋₊ : ℝ) = t - Int.fract t`, `integral_Ioi_cpow_of_lt`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (`Real.log t ≤ (2 / σ₀) * t ^ (σ₀ / 2)`), and `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` proves `entireL 1 s = s - s * (s - 1) * ∫_{t > 1} fract(t) * t^{-(s+1)}` across all `0 < s.re` without Gamma or Stirling!
    - Note `continuousAt_cpow_const` and `continuousAt_clog` live in the root namespace (not `Complex.`), and telescoping `1 / 4 + ∑' k, (1 / (k + 2) - 1 / (k + 3)) = 3 / 4` bounds `‖entireL 1 (2 + t * I)‖ ≥ 1 / 4` with zero `π` or Bernoulli dependencies.

30. **Symmetric Improper Integral Bounding & `(integrableOn_Ici_iff_integrableOn_Ioi).mpr` (`T36`)**:
    - Dominate `Real.log (|t| + 4) / (σ ^ 2 + t ^ 2)` globally on `ℝ` via `integrable_one_add_norm` (`Mathlib.Analysis.SpecialFunctions.JapaneseBracket`), and evaluate the outer tail `∫_{t > M} (Real.log t / t ^ 2) = (Real.log M + 1) / M` via `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'` on `-(Real.log t + 1) / t`.
    - Wrap `(integrableOn_Ici_iff_integrableOn_Ioi).mpr` in parentheses so its `:= by finiteness` auto-param elaborates before `.mpr`.

31. **Bertrand Cutoff Elimination for Arbitrary Polylogarithmic `ψ` Bounds (`T37`)**:
    - Above `p_n ≥ 10^6`, splitting at `√p_n ≤ L` (closed immediately by Bertrand `andricaDiff_lt_sqrt_two_sub_one_mul`) vs `L < √p_n` (`y = (√p_n + L)^2 < 4 p_n < p_n^2`, `log y < 2 log p_n`) eliminates manual `p^{1/4}` threshold calculations for arbitrary `C ≥ 0`.

32. **Sylvester–Schur Binomial Smoothness & Kummer Partition without `Nat.sqrt N ≤ L` (`T38`)**:
    - `Nat.ascFactorial_eq_factorial_mul_choose` + `Nat.Prime.dvd_ascFactorial_iff` + `Nat.Prime.dvd_factorial` (`Mathlib.Data.Nat.Prime.Factorial`) gives `AndricaAt n ↔ ∃ q prime, p_n < q ∧ q ∣ andricaBinom n` uniformly for `5 ≤ p_n`.
    - Chaining two `Finset.sum_filter_add_sum_filter_not` splits on `(· ≤ Nat.sqrt N)` and `(· ≤ L)` partitions `(Finset.range p).filter Nat.Prime` cleanly into small, medium, and large primes.


## Wave 11 Discovered Mathlib v4.36 Idioms (`T43A`–`T45`)
- **Finite Double-Sum Gaussian Fourier `L²` Without Fubini**: Convert `List.map` sums to `Fin L.length`, expand `‖S(v)‖^2` via `Complex.mul_conj'` + `← Complex.ofReal_pow`, pull `∫ u : ℝ` inside the finite sums via `MeasureTheory.integrable_finsetSum` + `MeasureTheory.integral_finsetSum` + `Complex.reCLM.integral_comp_comm` (note camelCase `finsetSum`), evaluate each pair via `_root_.fourierIntegral_gaussian (b := 1/2)`, and group into floor buckets via `Finset.sum_fiberwise_of_maps_to`.
- **Parametric Continuity of Truncated Shifted-Pole Integrals**: `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'` proves continuity of `v ↦ ∫ y in (-9/8)..(9/8), exp(I * y * v) / (δ + y * I)` in 3 lines without manual dominated convergence.
- **Strict Sum Inequality & `Finset.biUnion` Sum Bound**: `Finset.sum_lt_sum_of_nonempty` gives strict `ℝ`-sum inequalities on nonempty `Finset`s; `Finset.sum_union_inter` proves `∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a` for nonnegative `f` by 4-line `Finset.induction_on`.

## Wave 12 Discovered Idioms (`DirichletCharacter`, `LSeries`, `PrimeCounting`)
- **Avoid scoped `↗f` outside `open scoped LSeries.notation`**: write `(fun n : ℕ ↦ (f n : ℂ))` directly, and rewrite `ArithmeticFunction.mul_apply` before unfolding `let`-bound `ArithmeticFunction` records.
- **`LSeries.term_def₀` premise**: `LSeries.term_def₀` takes `(hf : f 0 = 0)`, not `(hn : n ≠ 0)`.
- **Character orthogonality over `ℂ`**: `DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime a q).mpr ha) (n : ZMod q)` synthesizes `HasEnoughRootsOfUnity ℂ` automatically when `Mathlib.NumberTheory.LSeries.PrimesInAP` is imported.
- **Opaque constant factoring**: When summing `Classical.choose` constants over a finite `Finset` (such as `Finset.univ.erase (1 : DirichletCharacter ℂ q)`), factor downstream `linarith`/`nlinarith` deductions into a helper lemma parameterized by an abstract `(B_tot : ℝ)` to avoid `isDefEq` unfolding timeouts.
- **Prime counting on `Finset.Ioc a b`**: Combine `Nat.primesLE_mono`, `Finset.card_sdiff_of_subset`, `Nat.primesLE_card_eq_primeCounting`, and `Nat.monotone_primeCounting` to prove `((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a` for all `a, b : ℕ`.

## Wave 13 Discovered Idioms (`primeFactorsList`, `Classical` Filter Decidability, Concrete `log` Bounds)
- **Concrete `Real.log` rational lower bounds without Taylor series**: Use `Real.log_le_sub_one_of_pos` at `y⁻¹` together with `Real.log_inv` to get `1 - y⁻¹ ≤ Real.log y` (e.g., `1 / 31 ≤ Real.log (31 / 30)`).
- **Decidable filter preservation when mixing `open Classical`**: When a `Finset` definition (`andricaSmoothSet`) uses `open Classical` internally, use `classical` inside elementwise proof bodies (`T52.1`, `T52.2`) rather than `open Classical` at module scope so downstream `Finset.filter (fun m ↦ 3 ≤ m.primeFactorsList.length)` retains `Nat.decLe` decidability.
- **Bertrand direct `le_or_gt h (p / 4)` split**: Splitting directly on `h ≤ p / 4` vs `p / 4 < h` (`primeGap n ≤ p < 4 * h` via `Nat.exists_prime_lt_and_le_two_mul`) avoids `p_n^(1/4)` threshold squaring of analytic constants.

## Wave 14 Discovered Idioms (`dite` / `split_ifs`, `13`-Rung `pratt_prime` Chunks, `List.Sublist` & `let` Bindings)
- **`dif_neg` deprecation (`T55`)**: In Mathlib v4.36, `dif_neg` is deprecated in favor of `dite_eq_right` (or `split_ifs with h` when unfolding dependent `if hm : m = 0 then ... else ...`).
- **`13`-Rung `private theorem` `pratt_prime` Ladder Chunks (`T56`)**: Because each `pratt_prime` invocation runs ~25 binary-exponentiation `norm_num1` tactics, `52` rungs inside a single theorem hits Lean's default `200,000` heartbeat limit; splitting into `13`-rung `private theorem` segments compiles cleanly under default `maxHeartbeats` with zero `native_decide`.
- **`List.Sublist` without scoped `<+` (`T57`)**: Prefer explicit `List.Sublist L₁ L₂` and `(List.Sublist.filter _ hsub).length_le` on the exact goal predicate to prevent `isDefEq` unfolding timeouts on nested `List.filter` `let`-chains.
- **`set` vs `rw` & `List.filter_cons` (`T54`, `T58`)**: `set h := expr` creates a `let` value (`dsimp [h]`, not `rw [h]`); inside `List.filter_cons`, use `simpa [hc] using ...` instead of `simp [hc]` so `decide_and` does not split `decide (A ∧ B)` asymmetrically; avoid bare `nlinarith` on monotonic products inside large `let` contexts (use `mul_le_mul_of_nonneg_left` + `ring`).


## Wave 15 Discovered Idioms (`if_pos` Deprecation, `Prime.dvd_finsetProd_iff`, `List.filter_filter` & `wheel30` All-`B` Bootstrap)
- **`if_pos` deprecation (`T60`)**: In Mathlib v4.36, `if_pos` is deprecated in favor of `ite_eq_left` (or `simp` / `split_ifs`).
- **`Prime.dvd_finsetProd_iff` (`T60`)**: `Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hqP) g` characterizes prime divisibility of a `Finset.prod` cleanly.
- **All-`B` `wheel30` bootstrap (`T59`)**: Since `primeCounting_add_le_wheel30` requires `30 ≤ k`, bootstrapping at `k = 30` with `Nat.primeCounting 30 = 10` (`decide`) and `Nat.monotone_primeCounting` for `B < 30` yields `Nat.primeCounting B ≤ 2 + 8 * (B / 30 + 1)` for all `B : ℕ`.
- **Chained `List.filter_filter` without outer unfolding (`T62`)**: When equating a `Prop`-filtered list `L.filter P` with `(L.filter Q₁).filter Q₂` where `L` itself is defined by an outer `filter`, use `have h := List.filter_filter` + `List.filter_congr` so `simp` does not unfold `L` or trigger `Decidable` mismatches.
