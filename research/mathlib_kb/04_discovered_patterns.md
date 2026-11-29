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

## Wave 16 Discovered Idioms (`HasDerivAt.ofReal_comp`, `norm_exp_I_mul_ofReal_sub_one_le`, `Finset.card_union_eq_card_add_card` & `Sigma.snd` Projection)
- **`HasDerivAt.ofReal_comp` (`T66`)**: In `Mathlib.Analysis.Complex.RealDeriv`, `(hasDerivAt_id u).ofReal_comp` differentiates `u ↦ (f u : ℂ)` cleanly without `AddCommGroup` diamond mismatches from `Complex.ofRealCLM.hasDerivAt`.
- **`Real.norm_exp_I_mul_ofReal_sub_one_le` (`T66`)**: Directly bounds `‖Complex.exp (Complex.I * ↑x) - 1‖ ≤ ‖x‖` in one line (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`).
- **`Finset.card_insert_of_notMem` & `Finset.card_union_eq_card_add_card` (`T65`, `T71`)**: Note camelCase `notMem` (not `not_mem`), `Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩`, and `Finset.card_union_eq_card_add_card` (`#(s ∪ t) = #s + #t ↔ Disjoint s t`).
- **Dependent `Sigma.snd` congruence (`T71`)**: Use `congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.2)` with explicit equality types instead of `congr_arg Sigma.snd` to avoid higher-order unification ambiguity in `Set.InjOn` / `Disjoint`.

## Wave 17 Discovered Idioms (`Finset.card_filter` Loop, `Nat.strong_induction_on` `ind` & Pure-`ℕ` Cube Brackets)
- **Avoid `simp [Finset.card_filter]` (`T74`)**: `Finset.card_filter` + `Finset.sum_boole` loops in `simp`; rewrite with `rw [← Finset.card_filter]` directly instead.
- **`Nat.strong_induction_on` branch name (`T73`)**: Use `induction k using Nat.strong_induction_on with | ind k ih =>` (`ind`, not `h`), and open `classical` when unpacking `andricaSmoothSet` filters.
- **Pure-`ℕ` cube brackets without `Real.rpow` (`T76`)**: Wrap `Nat.find` inside an existential lemma `∃ B : ℕ, B ^ 3 ≤ 2 * p ∧ 2 * p < (B + 1) ^ 3` so `Nat.find` stays opaque to `simp`/`omega` while avoiding real cube-root casts completely.

## Wave 18 Idioms (`T77`–`T79` & Zeta(2) Recon)
- **Concrete `Nat.sqrt` Reduction Without `norm_num` or `native_decide` (`T78`)**: `Nat.sqrt` does not reduce under `decide` in Lean v4.36 (gets stuck at `(Nat.sqrt _).beq _`). Prove `private lemma natSqrt_eq {a b : ℕ} (h1 : b ^ 2 ≤ a) (h2 : a < (b + 1) ^ 2) : Nat.sqrt a = b` via `Nat.le_sqrt'` and `Nat.sqrt_lt'` + `omega`.
- **Zeta(2) Real Series (`Wave 19 Recon`)**: `import Mathlib.NumberTheory.ZetaValues` provides `hasSum_zeta_two : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 6)` directly on `ℝ`, avoiding complex `riemannZeta 2` bridge boilerplate.
- **Unification of `s ^ 2` with `Nat.mul_le_mul` (`T77`)**: Rewrite `rw [sq]` before applying `Nat.mul_le_mul` against `s ^ 2` so Lean does not try to unify `s ^ 2` with `s.pow 1 * s`.

## Wave 19 Idioms (`T80`–`T84` Squarefree Zeta(2), Divisor Duality & Collision Bijections)
- **Real-to-Complex `tsum` Without `Summable` (`T84`)**: `Complex.ofReal_tsum` converts `(∑' d : ℕ, (f d : ℝ) : ℂ) = ∑' d : ℕ, (f d : ℂ)` unconditionally, pairing cleanly with `LSeries_one_mul_Lseries_moebius`, `LSeries_one_eq_riemannZeta`, and `riemannZeta_two` to evaluate `∑' d : ℕ, (μ d : ℝ) / d ^ 2 = 6 / π ^ 2`.
- **Squarefree Truncated Möbius Identity (`T84`)**: Combine `Nat.sq_mul_squarefree_of_pos`, `Squarefree.natFactorization_le_one`, `ArithmeticFunction.coe_mul_zeta_apply`, and `ArithmeticFunction.moebius_mul_coe_zeta` to rewrite `if Squarefree m then 1 else 0` as `∑ d ∈ Finset.Icc 1 (s + 1), if d ^ 2 ∣ m then μ d else 0` on `m < (s + 2) ^ 2`.
- **`Sigma.fst` `congr_arg` Unification (`T81`)**: Avoid `congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.1) hhx : x₂.1 = x₁.1` directly when `Sigma.fst` is definitionally reduced on `x₂.1`; bind `have hd_eq := congr_arg (fun z : Σ _ : ℕ, ℕ ↦ z.1) hhx` and run `dsimp at hd_eq`.
- **`tendsto_intervalIntegral_smoothedPerron_of_rh` Cast Matching (`T85`)**: Write `(((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)` rather than `(3 / 4 : ℂ)` in intermediate bounds so `le_of_tendsto` matches the `(σ : ℝ)` parameter syntactically without unfolding `smoothedPerronIntegrand` in `whnf`.

## Wave 20 Scout Discoveries (`EulerMascheroni`, `cosZeta`, & Kusmin–Landau)
- **Euler–Mascheroni Constant (`Mathlib.NumberTheory.Harmonic.EulerMascheroni`)**: Provides `Real.eulerMascheroniConstant`, `Real.eulerMascheroniSeq_lt_eulerMascheroniConstant`, `Real.eulerMascheroniConstant_lt_eulerMascheroniSeq'`, and `harmonic_eq_sum_Icc` (`Mathlib.NumberTheory.Harmonic.Bounds`), giving `|(∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / d) - Real.log N - γ| ≤ 1 / N` in ~10 lines.
- **Absolutely Convergent `k = 1` Bernoulli-2 Sawtooth Smoothing (`Mathlib.NumberTheory.LSeries.HurwitzZetaValues`)**: `HurwitzZeta.cosZeta_two_mul_nat` at `k = 1` (`1 ≠ 0`) evaluates `cosZeta x 2` on `x ∈ Icc 0 1` in terms of `Polynomial.bernoulli 2` (`x^2 - x + 1/6`), whose symmetric finite difference `((B₂(fract(x+ε)) - B₂(fract(x-ε))) / (4ε))` gives an absolutely summable `O(1/(ε r^2))` Fourier expansion of `Int.fract x - 1/2` outside `[-ε, ε]`.
- **Summation by Parts & Jordan Sine Bound**: `Finset.sum_Ico_by_parts` (`Mathlib.Algebra.BigOperators.Module`) + `Real.mul_le_sin` (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`) + `Andrica.Vendor.Prelim.LS.kernel_mul` yield elementary Kusmin–Landau bounds directly.
- **AP Modular Reduction & Farey Bijection (`T88`)**: `Nat.ModEq.dvd'`, `Nat.ModEq.cancel_right_of_coprime`, and `ZMod.coprime_mod_iff_coprime` (`(m % n).Coprime n ↔ m.Coprime n`) give an immediate AP Farey separation argument on `(((b * q) % r : ℕ) : ℝ) / r`.
- **`Complex.ofReal_sin` Simp Direction (`T90`)**: `Complex.ofReal_sin : Complex.sin ↑x = ↑(Real.sin x)` is `@[simp]`, so `simp` rewrites `↑(Real.sin _)` back to `Complex.sin (↑_)`; when taking norms `‖↑(Real.sin r)‖ = |Real.sin r|`, use `rw [Complex.norm_real, Real.norm_eq_abs]` instead of `simp`.
- **`Finset.mem_filter` Under `open Classical` (`T86`)**: When a filter predicate contains `∀ k ∈ Finset.Icc ...`, use `simp only [Finset.mem_filter]` rather than `rw [Finset.mem_filter]` to avoid `Finset.decidableDforallFinset` vs `Classical.propDecidable` instance mismatches.

## Wave 21 Idioms (`T91` & `T95` Unconditional Mertens, `tendsto_finsetSum`, & `B₂` Sawtooth Series)
- **`tendsto_finsetSum` Naming (`T91`)**: In Mathlib v4.36, the finite-sum limit lemma generated via `@[to_additive]` from `tendsto_finsetProd` (`Mathlib.Topology.Algebra.Monoid`) is named `tendsto_finsetSum` (camelCase, NOT `tendsto_finset_sum`).
- **Exact `B₂` Cosine Series Without `AddCircle` (`T95`)**: `hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx` (`Mathlib.NumberTheory.ZetaValues`) + `bernoulliFun_two` + `(hasSum_nat_add_iff' 1).mpr` + `Real.cos_add_int_mul_two_pi` gives `HasSum (fun n : ℕ ↦ Real.cos (2 * Real.pi * (n + 1) * u) / (n + 1) ^ 2) (Real.pi ^ 2 * bernoulliTwoFract u)` directly on `ℝ`; write `((Nat.factorial (2 * 1) : ℕ) : ℝ)` instead of `↑(2 * 1)!`.
- **Asymptotic `Nat` Composition & Auxiliary `def` Extraction (`T94`)**: Specify `tendsto_natCast_atTop_atTop (R := ℝ)` followed by `dsimp [Function.comp_def]` after `.comp` to avoid polymorphic `whnf` unification delays; extract complex `Nat.floor (x ^ (1/2) / log x)` cutoffs as `private noncomputable def`s outside `by` blocks.
- **Integral-Free Antiderivative Tail Bounds via MVT Monotonicity (`T92`)**: Comparing a smooth function `G` (`HasDerivAt G K u`) directly against an explicit tail antiderivative `F t = -2 / (3 * J^3 * t^3)` via `monotone_of_deriv_nonneg` and `monotoneOn_of_hasDerivWithinAt_nonneg` (`convex_Ioc 0 (1/2)`) completely avoids `intervalIntegral` / `IntervalIntegrable` boilerplate; derive `ContinuousOn` directly from `(hF_deriv t ht.1.ne').continuousAt.continuousWithinAt` instead of `continuousOn_const.div` to prevent `whnf` timeouts.
- **Negating `Finset.sum` Derivatives (`T92`)**: Use `(hasDerivAt_neg _).comp u hsum` rather than `HasDerivAt.neg` directly on a `Finset.sum` function to avoid `Real.normedAddCommGroup` vs `Real.instAddCommGroup` unification mismatches.
- **Opaque `Finset` Helpers for Nested `ℝ`-Filter Splits (`T93`)**: When partitioning an `Ico` interval into 3 `Finset.filter` pieces over real inequalities (`< k + δ`, `[k + δ, k + 1 - δ]`, `> k + 1 - δ`), factor both the 3-piece triangle inequality (`norm_sum_three_pieces (A L M R : Finset ι)`) and the middle Kusmin–Landau step (`M : Finset ℕ` with `∀ j, j ∈ M ↔ ...`) into separate helpers so `linarith` never unfolds nested `Classical.propDecidable` `let`-chains in `whnf`.
- **Telescoping `HasSum` for `∑' k, 1 / (k + M + 1)^2 ≤ 1 / M` (`T96`)**: Avoid `Real.summable_one_div_nat_pow` (`^ (2 : ℝ)` vs `^ (2 : ℕ)` triggers slow `isDefEq` inside `Summable.of_nonneg_of_le`); instead compare `1 / (k + M + 1)^2 ≤ 1 / (k + M) - 1 / (k + M + 1)` and prove `HasSum` of the telescoping RHS via `hasSum_iff_tendsto_nat_of_nonneg` + `Finset.sum_range_sub'`.
- **Abstract `M : ℕ` Parameterization for `Nat.floor` Mode Cutoffs (`T96`)**: Parameterize mode-sum / `HasSum` helpers by an abstract `(M : ℕ)` variable before substituting `M := Nat.floor (...)` so `whnf` never unfolds `Nat.floor` inside `Finset.sum`, `linarith`, or `ring`.
- **Shifted Taylor Expansion for `log X` vs. Fractional Powers (`T96`)**: For `X > 2 ^ 64`, set `y := X ^ (1 / 128) ≥ 7 / 5`, bound `Real.log X = 128 * Real.log y ≤ 128 * (y - 1)`, and prove `32 * y - 31 ≤ 4 * y ^ 4` by substituting `y = t + 7 / 5` (`t ≥ 0`) + `ring` + `positivity`.
- **Commutative Ring `ArithmeticFunction ℝ` for Vaughan's Identity (`T97`)**: Work directly in `ArithmeticFunction ℝ` (`ring` expands `((↑moebius - μV) * ↑zeta) * (vonMangoldt - ΛV)`), using `ArithmeticFunction.zeta_mul_vonMangoldt`, `moebius_mul_log_eq_vonMangoldt`, `coe_moebius_mul_coe_zeta`, `coe_mul_zeta_apply`, and `Nat.sum_divisorsAntidiagonal'`; unfold `(f - g) n` via `change (f - g) n = f n - g n`.
- **`harmonic_le_one_add_log` (`ℚ` → `ℝ`) & `Nat.lcm_dvd_iff` Under `ite` (`T97`)**: Import `Mathlib.NumberTheory.Harmonic.Bounds` (`harmonic n : ℚ`, rewrite via `harmonic_eq_sum_Icc` + `push_cast`); inside `if a₁ ∣ m ∧ a₂ ∣ m`, split `by_cases h1 : a₁ ∣ m <;> by_cases h2 : a₂ ∣ m <;> simp [Nat.lcm_dvd_iff, h1, h2]` instead of `rw [Nat.lcm_dvd_iff]` to avoid `Decidable` mismatch.
- **Concrete `Type` (Not `Type*`) in Local `have` Helpers (`T98`)**: In Lean 4.36 parallel elaboration, avoid `Type*` universe parameters inside local `have` helpers (which can trigger `AddConstAsyncResult.commitConst` errors); extract block-level and pair-level dispersion bounds as top-level `private lemma`s with fixed `Type` or explicit universe variables.
- **Centered Integer Euclidean Division (`T100`)**: Lean 4.36 core uses `Int.mul_ediv_add_emod (a b : ℤ) : b * (a / b) + a % b = a` (rather than `Int.ediv_add_emod`), paired with `Int.emod_nonneg` and `Int.emod_lt_of_pos`.
- **Logarithm-Free `Nat.log 2` Absorption into `X ^ ε` (`T102`)**: To bound `(Nat.log 2 B + 1 : ℝ) ≤ 48 * X ^ (1 / 24)` when `B ≤ X ^ 2` without `Real.log`, set `k := Nat.log 2 B`, `r := k / 24`, use `(2 ^ r) ^ 24 ≤ 2 ^ k ≤ X ^ 2` + `Real.rpow_le_rpow` + `Nat.lt_two_pow_self` (`r < 2 ^ r`).
- **`Real.rpow` vs. High-Degree `Nat.pow` (`T99`)**: Prefer `(X : ℝ) ^ (97 / 96 : ℝ)` over setting `t = X ^ (1 / 192)` and writing `t ^ 194` / `t ^ 258`: high-degree `Nat.pow` triggers `npowRec` unfolding `maxRecDepth` errors inside `div_le_div_of_nonneg_left`.
- **Opaque Double-`List` Sum Helper for 2D Block Partitions (`T99`)**: When summing norms over `((blocks.map (fun p ↦ (blocks.map (fun q ↦ ...)).sum)).sum)`, extract a `private noncomputable def` for the summand and a standalone `norm_double_list_sum_le` lemma so `whnf` never unfolds nested `List.map` chains.
- **`tendsto_rpow_atTop` & `tendsto_nat_floor_atTop` Root Namespace (`T103`, `T105`)**: In Mathlib v4.36.0 (`Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics` & `Mathlib.Algebra.Order.Floor.Ring`), both `tendsto_rpow_atTop` (`0 < r → Tendsto (· ^ r) atTop atTop`) and `tendsto_nat_floor_atTop` live in the root namespace (not `Real.` or `Nat.`).
- **Zero-Rounding Floor-Free `Chebyshev.psi` Division Identity (`T107`)**: `Chebyshev.psi ((U : ℝ) / (d : ℝ)) = Chebyshev.psi ((U / d : ℕ) : ℝ)` closes in one line via `rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_div_eq_div, Nat.floor_natCast]`.
- **Small-`ℕ` `Nat.Prime` Elimination Without `Irreducible` Unfolding (`T106`)**: To discharge `d < 11` with `d.Prime` and `d ∉ {2, 3, 5, 7}`, use `interval_cases d <;> norm_num at hd_prime <;> omega` rather than `simp_all [Nat.Prime]`.

## Wave 24 Idioms (`T108`–`T113` Coprime Square Cancellation, Shifted-Product Partial Fractions & Abstract `Q` Floor Extraction)
- **Square-Divisibility Reduction (`T108`)**: `UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by norm_num : 2 ≠ 0)` reduces `g ^ 2 ∣ w ^ 2` directly to `g ∣ w` in `ℕ` without manual `primeFactors` induction.
- **Abstract `Q : ℕ` Helper Before `Nat.floor` Weyl Assembly (`T111`)**: Extract `private lemma norm_sum_e_div_dyadic_weyl_of_Q` taking an abstract `(Q : ℕ)` with `(Q : ℝ) ≤ r_Q` and `r_Q ≤ 2 * (Q : ℝ)` before instantiating `Q := Nat.floor r_Q` via `Nat.floor_pos.mpr` (not `Nat.one_le_floor_iff`) so `whnf` never unfolds `Nat.floor` inside `Finset.Ico 1 Q` sums.
- **Targeted `nlinarith only [...]` Under Heavy `set`/`Finset` Contexts (`T109`, `T113`)**: When `set` bindings (`B`, `dZ`, `u`) and `Finset.mem_Icc` hypotheses coexist, always pass `nlinarith only [h1, h2, ...]` / `linarith only [...]` to prevent simplex-tableau unfolding timeouts.

## Wave 25 Idioms (`T114`–`T117` Pure-`ℕ` Dispersion Buckets, Complex Phase Dualization & `Filter.tendsto_atTop_atTop`)
- **Pure-`ℕ` Bucket Map for `(h, r)` Dispersion (`T116`)**: Mapping `(h, r) ∈ Ico H₀ (2 * H₀) ×ˢ Ico R (2 * R)` to `b(h, r) := (h * R ^ 2) / (r * Q) < (2 * H₀ * R) / Q + 1` enforces `((h₁ : ℤ) * r₂ - h₂ * r₁).natAbs ≤ 4 * Q` purely via `Nat.mul_div_le` and `Nat.lt_mul_div_succ` with zero real floor rounding; for `R < H₀` off-diagonal symmetry, use the determinant-preserving swap `((h₁, r₁), (h₂, r₂)) ↦ ((r₂, h₁), (r₁, h₂))`.
- **Complex Unit-Phase Dualization of `‖Z_h‖` (`T116`, `T117`)**: In Jackson–Fejér / Vaaler bounds where `‖Z h‖` appears outside `∑_m`, define `η h : ℂ := if h ≤ J then if Z h = 0 then 0 else ((H₀ : ℝ) / (h : ℝ) : ℂ) * (starRingEnd ℂ (Z h) / (‖Z h‖ : ℂ)) else 0` (`by_cases` avoids `if_pos` deprecation warnings) so `‖η h‖ ≤ 1` and `∑_h (1 / h) * ‖Z h‖ = (1 / H₀) * (∑_h η h * Z h).re` moves `∑_h` inside `‖∑_m ...‖`.
- **`Filter.tendsto_atTop_atTop` & `set`-Safe `exact` (`T115`)**: For `atTop → atTop` limits on `ℕ → ℝ`, use `Filter.tendsto_atTop_atTop` (not `Filter.tendsto_atTop`); avoid `simpa` across large `Finset.sum` hypotheses when local `set` abbreviations exist (`exact hN₂ n hn₂` matches definitionally without `simp` timeouts).

## Wave 26 Idioms (`T118`–`T121` `Finset.prod_le_prod₀`, `Filter.eventually_all_finset`, Role-Swapped Dispersion & `dsimp` Before `omega`)
- **Nonnegative `Finset.prod` Monotonicity on `ℝ` (`T118`)**: Use `Finset.prod_le_prod₀` (`Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset`, taking `∀ i ∈ s, 0 ≤ f i` and `∀ i ∈ s, f i ≤ g i`), whereas `Finset.prod_le_prod` requires `[MulLeftMono N]`.
- **Uniform `N₀` Over a `Finset` of Parameters (`T119`)**: `Filter.eventually_all_finset` (`Mathlib.Order.Filter.Finite`) combines `∀ g ∈ S, ∀ᶠ n in atTop, P g n` into `∀ᶠ n in atTop, ∀ g ∈ S, P g n` in one line without manual `Finset.induction_on`; pair with `ArithmeticFunction.abs_moebius_le_one` (`|μ g| ≤ 1`).
- **`dsimp only [p]` Before `omega` on `Nat.floor` Atoms (`T120`)**: When `set p := nthPrime n` coexists with `unfold andricaSpan`, run `dsimp only [p]` before `omega` so `⌊2 * √↑p⌋₊` and `⌊2 * √↑(nthPrime n)⌋₊` unify to the same opaque atom.
- **Opaque Predicate `Finset.filter` Partition (`T121`)**: For `ext d` set-partition goals inside `.filter P` where `P : ℕ → Prop` is an arbitrary decidable predicate, prove the `ℕ` interval equivalence via `have hIcc : ... := by omega` followed by `tauto` to avoid unused-hypothesis warnings.

## Wave 27 Idioms (`T122`–`T125` `Int.gcd` Signatures, `Real.div_rpow` Placeholders & `d = 1` Pre-Split Before `interval_cases`)
- **`Int.gcd` Divisibility Signatures (`T125`)**: In Lean 4.36, `Int.dvd_gcd` returns `c ∣ a.gcd b` directly in `ℕ` (`from (c : ℤ) ∣ a` and `(c : ℤ) ∣ b`), whereas `Int.gcd_dvd_left a b : (a.gcd b : ℤ) ∣ a` and `Int.gcd_dvd_right a b : (a.gcd b : ℤ) ∣ b` take explicit `(a b : ℤ)` arguments.
- **`Real.div_rpow` Explicit Exponent Placeholder (`T124`)**: When rewriting `(x / c) ^ r = x ^ r / c ^ r` where `c` is a numeric literal (`e.g. 210`), pass an explicit exponent placeholder `_` (`Real.div_rpow hx_nonneg (by norm_num) _`) so typeclass/metavariable inference matches `Real.div_rpow`'s third argument cleanly.
- **Exclude `d = 1` Before `interval_cases` on Small Coprimes (`T122`)**: Before `interval_cases d` on `1 ≤ d ≤ 10` with `Nat.Coprime d 210` (`to prove False`), split `by_cases hd1 : d = 1` first (`have hd2 : 2 ≤ d := by omega`) so `interval_cases d` only generates composite/prime cases dividing `210`.

## Wave 28 Idioms (`T126`–`T129` Coprime Divisor Bijections, `Finset.sum_product'`, `mul_le_mul` vs Deprecated `mul_le_one₀`, and 4-Fold `Finset.sum` Isolation)
- **Coprime Product Divisor Bijections Without `Pointwise` (`T126`)**: Use `Nat.dvd_mul` + `Nat.Coprime.mul_injOn_divisors` and state injectivity explicitly as `∀ x₁ ∈ S, ∀ x₂ ∈ S, f x₁ = f x₂ → x₁ = x₂` (rather than `Set.InjOn f S`) when calling `Finset.sum_image` to avoid `↑(A ×ˢ B)` vs `↑A ×ˢ ↑B` coercion mismatches; use `← Finset.sum_product'` (not `← Finset.sum_product`) on nested `∑ i ∈ s, ∑ j ∈ t, f i j`.
- **Avoid Deprecated `mul_le_one₀` & Huge `2 ^ N` `norm_num` Literals (`T128`)**: Replace `mul_le_one₀` with `mul_le_mul` + `linarith only [...]`; bound `(2 : ℝ) ^ (480 * q : ℝ)` below a constant `c ≤ 128` by comparing against `(2 : ℝ) ^ (7 : ℝ) = 128` via `Real.rpow_le_rpow_of_exponent_le` instead of evaluating high powers in `norm_num`.
- **Extract Per-Tuple Error Lemmas Before 4-Fold `Finset.sum` `set` Bindings (`T128`, `T129`)**: Factor per-`(a₁, a₂, b₁, b₂)` remainder bounds into a standalone `private lemma` before `set S_main` / `set S_err` so `linarith only [...]` never unfolds 4-fold nested `Finset.sum` bindings; use `Nat.succ_pos (L / K)` for `0 < L / K + 1` when `set`-bound.

## Wave 29 Idioms (`T130`–`T133` Uncurried `Finset.sum_product`, `Nat.Prime.eq_one_or_self_of_dvd` & Uniform Polylog `rpow` Majorants)
- **Uncurried `Finset.sum_product` + `Finset.sum_fiberwise_of_maps_to` (`T133`)**: Prefer `Finset.sum_product` (`∑ x ∈ s ×ˢ t, f x = ∑ a ∈ s, ∑ b ∈ t, f (a, b)`) + `Finset.sum_fiberwise_of_maps_to` over `Finset.sum_sigma'` when factoring convolution sums `(∑ a, w a / a) * (∑ b, Λ b / b)` over `ab ↦ ab.1 * ab.2`, avoiding `Sigma` types and curried projection mismatches.
- **`Nat.Prime.eq_one_or_self_of_dvd` & Bézout Without `linear_combination` (`T131`, `T132`)**: `hq.eq_one_or_self_of_dvd` cleanly replaces `Nat.dvd_prime` in `minFac`/semiprime uniqueness proofs; in lightweight modules without `Mathlib.Tactic.LinearCombination`, `Nat.gcd_eq_gcd_ab` + `calc ... := by ring` discharges 1D coprime Diophantine fiber parameterizations with zero extra imports.
- **Uniform `(Real.log p) ^ K ≤ p ^ (1 / 40)` Without `Filter.Tendsto` (`T130`)**: Applying `Real.log_le_sub_one_of_pos` to `(p : ℝ) ^ (1 / (80 * ((K : ℝ) + 1)))` with threshold `Nat.ceil (((80 * ((K : ℝ) + 1)) ^ (K : ℝ)) ^ (80 : ℝ))` bounds `(Real.log p) ^ K` uniformly for all `K : ℕ`; use `(Nat.cast_le (α := ℝ)).mp` to avoid metavariable-type ambiguity.

## Wave 30 Idioms (`T134`–`T137` `Multiset` Prime Divisibility, Explicit Euler–Mascheroni Bounds, `mul_le_iff_le_one_right` & `ZMod`-Free `210`-Periodic Alignment)
- **`Multiset` Prime-Factor Cancellation (`T134`)**: Combine `Multiset.induction_on M₁ generalizing M₂` with a 10-line `prime_dvd_multiset_prod` (`hq.dvd_mul.mp` on `Multiset.prod_cons`) + `Multiset.exists_cons_of_mem` + `Nat.mul_left_cancel` to prove free multiplicative independence `M₁.prod = M₂.prod ↔ M₁ = M₂` without `Multiset.primeFactors` imports; pass explicit membership proofs (`by rw [hL]; simp`) to `Nat.prime_of_mem_primeFactorsList`.
- **Two-Line `0 < γ < 1` & `mul_le_iff_le_one_right` (`T136`)**: `Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 0` (`+ Real.eulerMascheroniSeq_zero`) and `Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1` give `0 < Real.eulerMascheroniConstant < 1` immediately; `(mul_le_iff_le_one_right hN_pos).mp` cleanly reduces `(N : ℝ) * |S| ≤ (N : ℝ)` to `|S| ≤ 1` without `le_div_iff₀'`.
- **`ZMod`-Free `210`-Periodic Residue Injection (`T137`)**: Map `(j, r) ∈ Finset.range (H / 210) ×ˢ ((Finset.range 210).filter (Nat.Coprime · 210))` (`card = 48` by `decide`) via `(p + 210 * j + 1) + (210 + r - (p + 210 * j + 1) % 210) % 210` + `Finset.card_le_card_of_injOn` to prove `(8 / 35) * H - 48 ≤ I_n^{210}.card` in pure `ℕ` modular arithmetic.
- **Wave 31 Idioms (`T138`–`T141`)**:
  - `(q ^ 2).divisors.card = 3` for prime `q`: `rw [Nat.divisors_prime_pow hq 2, Finset.card_map, Finset.card_range]`.
  - Pairwise-disjoint `Finset.biUnion` filtering (`T139`): prove `V_d.filter P = B₁.biUnion (fun q₁ ↦ (W q₁).filter P)` and apply `Finset.card_biUnion` with `(hdisj hq₁ hq₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)`.
  - Short-interval antidiagonal sum swap (`T140`): rewrite `∑ k ∈ Ioc L U, ∑ ab ∈ k.divisorsAntidiagonal.filter (ab.1 ≤ M), f ab.1 ab.2` via `Finset.sum_sigma'` + `Finset.sum_bij'` to `∑ a ∈ Icc 1 M, ∑ b ∈ Ioc (L / a) (U / a), f a b`.
  - `Nat.sqrt_le U` in v4.36 produces `U.sqrt * U.sqrt ≤ U`: rewrite `sq` first when matching `(Nat.sqrt U) ^ 2 ≤ U`, and annotate `(Nat.cast_nonneg (Nat.sqrt U) : (0 : ℝ) ≤ _)` inside `nlinarith only [...]` to avoid `IsOrderedRing` metavariables (`T141`).


## Wave 32 — `Nat.totient` Divisibility & Cototient Patterns (Mathlib v4.36)
- `Nat.totient_eq_iff_prime {p : ℕ} (hp : 0 < p) : p.totient = p - 1 ↔ p.Prime`
- `Nat.totient_mul_of_dvd {p n : ℕ} (h : p ∣ n) : (p * n).totient = p * n.totient` (note: `totient_mul_of_prime_of_dvd` is deprecated in v4.36)
- `Nat.totient_mul_of_prime_of_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : (p * n).totient = (p - 1) * n.totient`
- Fast polynomial inequality tip: avoid unfiltered `nlinarith` in contexts with 20+ hypotheses or `Real.sqrt`; extract standalone `private lemma`s or pass `nlinarith only [...]` to keep heartbeats `< 1,000`.

## Wave 33 — Sigma-Finset Bessel Inequalities & Smooth-Rough `minFac` Coprimality (`T145`, `T147`, `T148`)
- Dependent-window Cauchy–Schwarz (`T145`): rewrite `∑ u ∈ S, a u * ∑ v ∈ J u, b v` via `Finset.mul_sum` + `Finset.sum_sigma' S J` over `S.sigma J`, apply `Finset.sum_mul_sq_le_sq_mul_sq`, and unfold both RHS sums with `Finset.sum_sigma`, `dsimp only [J]`, `Finset.sum_const`, and `Nat.card_Ioc`.
- Smooth-vs-rough divisor separation (`T148`): `1 ≤ a → a < r.minFac → Nat.Coprime a r` (via `q := (a.gcd r).minFac` and `Nat.minFac_le_of_dvd`) avoids `s.divisors ×ˢ r.divisors` product bijections when proving `genVaughanBeta w (s * r) = 0`.
- `Finset.card_filter_add_card_filter_not` takes `(s := R)` before the predicate `Nat.Prime` (`T147`).
- Elementary per-window Cauchy–Schwarz (`T146`): prove `(∫ y in Set.Icc a b, g y) ^ 2 ≤ (b - a) * ∫ y in Set.Icc a b, (g y) ^ 2` (`a < b`) in ~20 lines by integrating `0 ≤ (g y - c) ^ 2` (`c = (∫ g) / (b - a)`) via `MeasureTheory.setIntegral_nonneg measurableSet_Icc` + `MeasureTheory.setIntegral_const` + `Real.volume_real_Icc_of_le`, avoiding `Lp` coercions.

## Wave 37 — Constructive Sub-Sqrt Power Thresholds & `divisors_prime_pow` (`T173`)
- Constructive asymptotic threshold (`T173.4`): to absorb `C * (nthPrime n : ℝ) ^ (23 / 48 : ℝ) + K < ε * (andricaSpan n : ℝ)`, set `B := max 1 ((C + K) / ε)` and `N₀ := Nat.ceil (B ^ (48 : ℕ))` using `Nat.add_two_le_nth_prime` + `Real.rpow_le_rpow` + `Real.rpow_add`, avoiding `Filter.Tendsto` boilerplate.
- Prime-square divisor cardinality (`T173.4`): `Nat.divisors_prime_pow hA_prime 2` + `Finset.card_map` + `Finset.card_range` proves `(A ^ 2).divisors.card = 3` in one `rw`.
- Almost-dyadic residue-split endpoint absorption (`T171.2`): When splitting `b ∈ Finset.Ico D B` (`B ≤ 2 * D`) mod `4` into `j ∈ Finset.Ico D₀ B₀` (`B₀ ≤ 2 * D₀ + 1`), split at `min B₀ (2 * D₀)` and bound the `≤ 1` extra top term via `1 ≤ (D : ℝ) ^ 2 / y + y ^ (1 / 6 : ℝ) * (D : ℝ) ^ (1 / 3 : ℝ)` (`case split y ≤ D^2 vs D^2 < y`).
- Signed character sawtooth via nonnegative `w₁ - w₃` split (`T172.1`): Since `abs_sum_mul_fract_sub_half_le_trig_sum` (`T92.2`) requires `0 ≤ w k`, split `chiFourReal k * Λ k = w₁ k - w₃ k` (`k % 4 = 1` vs `3`), pull out `Andrica.Vendor.e (h * β)` via `norm_e`, and rewrite `w_r k = (1/2) * ((Λ k - evenΛ k) ± chiFourReal k * Λ k)`.
- Divisor-complement involution on `m.divisors` (`T174.1`): `Finset.sum_nbij' (fun d ↦ m / d) (fun d ↦ m / d)` with `Nat.div_dvd_of_dvd` and `Nat.div_div_self` cleanly proves `jacobiTwoSqDivSum m = -jacobiTwoSqDivSum m` whenever `m % 4 = 3`.
- Defining `χ_{-4} : DirichletCharacter ℂ 4` (`T174a.1`): Use `MulChar.ofUnitHom` on a `MonoidHom (ZMod 4)ˣ ℂˣ` mapping `u ↦ if u.val = 1 then 1 else -1`; prove `map_mul'` via `ZMod.val_mul` + `decide` on `(ZMod 4)ˣ` rather than `fin_cases u` inside `Units`, and prove `chiFourDirichletChar ≠ 1` by evaluating at `(3 : ℕ)` (`isUnit_iff_coprime`).
- Balanced prime-pair `minFac` extraction (`T173a.2`): `Nat.Prime.mul_minFac_eq_left` (`or minFac_le_of_dvd + dvd_mul + eq_one_or_self_of_dvd`) extracts `(q₁ * q₂).minFac = q₁` for primes `q₁ ≤ q₂` in 4 lines.

## Wave 38 — Arbitrary-`ε` Divisor Bounds, `ArithmeticFunction ℝ` Jacobi Log Ring & Branch-Cut-Free `cpow` Scaling (`T180`–`T183`)
- Arbitrary-`ε` divisor bound (`T180.1`): Set `N := Nat.ceil (1 / ε) + 1` and prove `1 + e/(2N) + e(e-1)/(8N^2) ≤ (1 + 1/(2N))^e` by induction on `e`, giving `(e + 1 : ℝ) ≤ (8N^2 + 5) * (1 + 1/(2N))^e` and `m.divisors.card ≤ (8N^2 + 5)^(2^N) * m^ε` across all `1 ≤ m`.
- Logarithmic Jacobi convolution without prime factorization (`T181.4`): In `ArithmeticFunction ℝ`, `(χ * ζ) * Λ + (χ * ζ) * (χ · Λ) = χ * log + ζ * (χ · log)` combines termwise via `log b + log a = log m` on `m.divisorsAntidiagonal`; pass explicit `(f := fun d k ↦ ...)` to `Nat.sum_divisorsAntidiagonal`.
- Branch-cut-free `(x / d)^w` complex power scaling (`T183.2`): Prove `(d : ℂ)^w * ((x / d : ℝ) : ℂ)^w = (x : ℂ)^w` via `← Complex.mul_cpow_ofReal_nonneg` + `mul_div_cancel₀`, then left-multiply by `(d : ℂ)^(-w)` via `← Complex.cpow_add`, completely avoiding `Complex.arg` / `inv_cpow` branch conditions.
- Explicit curried function argument on `Nat.sum_divisorsAntidiagonal` (`T190.2`): When rewriting `ArithmeticFunction.mul_apply` sums, pass `Nat.sum_divisorsAntidiagonal (fun a b ↦ ...)` explicitly so higher-order unification does not stall on `f i.1 i.2`; also note `Nat.sqrt_le p` has type `p.sqrt * p.sqrt ≤ p` (use `rw [sq]` first).
- Global strip bound on finite Dirichlet polynomials (`T191.2`): Rewrite `← Complex.ofReal_natCast d` before `Complex.norm_cpow_eq_rpow_re_of_pos`, combine with `Real.rpow_le_one_of_one_le_of_nonpos` on `s.re ≥ 0` so `‖∑_{d ∈ 𝒟} c_d d^(-s)‖ ≤ ∑ |c_d|` holds up to `d ≤ ⌊p⌋₊`, and use `Differentiable.sum` + `MeasureTheory.integrable_finsetSum` / `MeasureTheory.integral_finsetSum` (camelCase).
- Avoiding `linarith`/`whnf` blowups in large gateway blocks (`T191.3`, `T192.4`): Extract symbolic `(ε', H)` bilinear inequalities and `U / K₁ = D₁ + 1` boundary lemmas into standalone helpers with `nlinarith only [...]` rather than calling bare `linarith` inside huge `set`/`Finset` contexts.

- For a weighted power of a finite sum, `Finset.sum_pow'` indexes the expansion by ordered functions from `Fin m` into the summation set. To restrict to draws avoiding a label, take `Fintype.piFinset (fun _ : Fin m ↦ univ.erase q)`. For a fixed draw, group admissible subsets by the powerset of its missing labels. Then `Finset.sum_powerset_insert` and `Finset.sum_powerset_neg_one_pow_card_of_nonempty` cancel the marked sum except on singleton missing sets. [Finite identity](../../Andrica/MissingFactor.lean) · [Nonnegative upper bound](../../Andrica/MissingFactorBound.lean)
