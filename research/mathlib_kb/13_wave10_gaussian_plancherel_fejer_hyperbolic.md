# 13 — Wave 10: Gaussian-Plancherel $L^2$, Zero-Bridge Polylog Sparsity, Hyperbolic Divisors & Fejér Tent (`T39`–`T42`)

Verified against `.lake/packages/mathlib/Mathlib` (`v4.36.0`) and Gate-0 stress-tested (`research/scratch/wave10_stress_test.py`).

## 1. Gaussian-Windowed Plancherel $L^2$ Inequality (`T39`)

- **Imports**:
  - `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform` (`_root_.fourierIntegral_gaussian`)
  - `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral` (`integral_gaussian`, `integrable_exp_neg_mul_sq`)
  - `Mathlib.MeasureTheory.Integral.Prod` (`MeasureTheory.integral_prod`, `MeasureTheory.Integrable.mul_prod`)
- **Key Exact Signatures**:
  - `_root_.fourierIntegral_gaussian {b : ℂ} (hb : 0 < b.re) (t : ℂ) : ∫ x : ℝ, Complex.exp (Complex.I * t * x) * Complex.exp (-b * x ^ 2) = (Real.pi / b) ^ (1 / 2 : ℂ) * Complex.exp (-t ^ 2 / (4 * b))`.
    * Note: for real `ξ : ℝ` and `b = 1`, `t = (ξ : ℂ)`, `(Real.pi / 1 : ℂ) ^ (1 / 2 : ℂ)` has norm `Real.sqrt Real.pi` (`Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos`), and `Complex.exp (-(ξ : ℂ)^2 / 4)` equals `((Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) : ℝ) : ℂ)` (`Complex.ofReal_exp`).
  - `integral_gaussian (b : ℝ) : ∫ x : ℝ, Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b)`.
    * At `b = 1 / 4`: `∫ ξ : ℝ, Real.exp (-(1 / 4 : ℝ) * ξ ^ 2) = Real.sqrt (Real.pi / (1 / 4)) = 2 * Real.sqrt Real.pi`!
  - `integrable_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) : MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2))`.
- **15-Line Proof Blueprint for `integral_Icc_norm_sq_fourier_le_gaussian`**:
  1. Let `Φ v := (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))`. Since `Integrable g`, `Continuous Φ` holds by dominated convergence (`MeasureTheory.continuous_integral_of_dominated`) or uniform boundedness, and `‖Φ v‖ ≤ (1 / (2 * Real.pi)) * ∫ t, ‖g t‖`.
  2. For `v ∈ Set.Icc v₀ (v₀ + 2)`, `(v - v₀)^2 ≤ 4`, so `Real.exp (-4) * ‖Φ v‖ ^ 2 ≤ Real.exp (-(v - v₀)^2) * ‖Φ v‖ ^ 2`.
  3. Thus `Real.exp (-4) * ∫ v in Set.Icc v₀ (v₀ + 2), ‖Φ v‖ ^ 2 ≤ ∫ v : ℝ, Real.exp (-(v - v₀)^2) * ‖Φ v‖ ^ 2 = ∫ u : ℝ, Real.exp (-u^2) * ‖Φ (v₀ + u)‖ ^ 2` (`MeasureTheory.integral_add_left_eq_self` / `integral_sub_right_eq_self`).
  4. Write `‖Φ (v₀ + u)‖ ^ 2 = (Φ (v₀ + u) * starRingEnd ℂ (Φ (v₀ + u))).re` (`Complex.mul_conj'`), pull `starRingEnd ℂ` (`RCLike.conj_integral` or `integral_conj`) and multiplication inside `∫ t₁, ∫ t₂`, apply Fubini (`MeasureTheory.integral_prod`) to integrate `u` first via `_root_.fourierIntegral_gaussian (b := 1) (by norm_num) ((t₁ - t₂ : ℝ) : ℂ)`, bound `‖g t₁‖ * ‖g t₂‖ ≤ (‖g t₁‖ ^ 2 + ‖g t₂‖ ^ 2) / 2`, and integrate `Real.exp (-(1 / 4) * (t₁ - t₂) ^ 2)` via `integral_sub_right_eq_self` + `integral_gaussian (1 / 4)`!

## 2. Prime-Free `ψ` Jump & Symmetric Second-Difference Sandwich (`T40`)

- **Imports**:
  - `Mathlib.NumberTheory.Chebyshev` (`Chebyshev.psi_eq_sum_theta'`, `Chebyshev.theta_eq_sum_Icc`, `Chebyshev.psi_mono`)
  - `Andrica.PhaseTransition` (`rpow_sub_rpow_le_of_pos`)
  - `Andrica.SmoothedPerron` (`psi_le_psiOne_forward_diff`, `psiOne_backward_diff_le_psi`)
- **20-Line Prime-Power Jump Bound (`psi_sub_psi_le_two_log_sq_of_primeFree`)**:
  - Given `2 ≤ a`, `a ≤ b`, `b - a ≤ 2 * Real.sqrt a`, and `Chebyshev.theta b = Chebyshev.theta a` (no primes in `(⌊a⌋₊, ⌊b⌋₊]`):
  - Set `N := ⌊Real.log b / Real.log 2⌋₊`. By `Chebyshev.psi_eq_sum_theta'`, both `ψ b` and `ψ a` equal `∑ k ∈ Finset.Icc 1 N, θ (· ^ ((1 : ℝ) / k))`!
  - Peel off `k = 1` (`x ^ (1 : ℝ) = x`, where `θ b - θ a = 0`!).
  - For each `k ∈ Finset.Icc 2 N` (`0 < (1 : ℝ) / k ≤ 1 / 2`):
    `rpow_sub_rpow_le_of_pos` gives `b ^ ((1 : ℝ) / k) - a ^ ((1 : ℝ) / k) ≤ (1 / (k : ℝ)) * a ^ ((1 : ℝ) / k - 1) * (b - a) ≤ (1 / 2) * a ^ (-1 / 2 : ℝ) * (2 * Real.sqrt a) = 1`!
  - Hence `⌊b ^ ((1 : ℝ) / k)⌋₊ ≤ ⌊a ^ ((1 : ℝ) / k)⌋₊ + 1`, so `Finset.Ioc ⌊a ^ ((1 : ℝ) / k)⌋₊ ⌊b ^ ((1 : ℝ) / k)⌋₊` has cardinality `≤ 1`, and `θ (b ^ ((1 : ℝ) / k)) - θ (a ^ ((1 : ℝ) / k)) ≤ Real.log b`!
  - Since `(Finset.Icc 2 N).card ≤ N ≤ Real.log b / Real.log 2 ≤ 2 * Real.log b` (`Real.log_two_gt_d9`), summing over `k ∈ Finset.Icc 2 N` gives `ψ b - ψ a ≤ 2 * (Real.log b) ^ 2`!
- **6-Line Second-Difference `psiOne` Sandwich**:
  - Set `h₁ := η * u > 0`, `h₂ := (1 + η) * h₁ > 0`, so `u + h₁ = u * (1 + η)` and `u * (1 + η) + h₂ = u * (1 + η) ^ 2`.
  - Combine `psi_le_psiOne_forward_diff` and `psiOne_backward_diff_le_psi` on `[u, u + h₁]` and `[u + h₁, u + h₁ + h₂]` to get:
    `0 ≤ psiOne (u * (1 + η) ^ 2) - (2 + η) * psiOne (u * (1 + η)) + (1 + η) * psiOne u ≤ h₂ * (Chebyshev.psi (u * (1 + η) ^ 2) - Chebyshev.psi u)`!

## 3. Exact Hyperbolic Divisor Decomposition & Fejér Tent Minorant (`T41`, `T42`)

- **Binomial Lower Bound (`T41`)**:
  - Use `Nat.ascFactorial_eq_factorial_mul_choose` (`(p + 1).ascFactorial L = L.factorial * (p + L).choose L`), induction on `L` for `p ^ L ≤ (p + 1).ascFactorial L`, and `Nat.factorial_le_pow L` (`L.factorial ≤ L ^ L`) to prove `p ^ L ≤ L ^ L * (p + L).choose L` in `ℕ`!
- **Hyperbolic Bijection (`T41`)**:
  - For `7 ≤ nthPrime n`, `andricaSpan n = 1 + ⌊2 * √p_n⌋₊ < nthPrime n` (at `p = 7`, `1 + ⌊2√7⌋₊ = 6 < 7`).
  - Every prime `q ∈ Finset.Ioc (andricaSpan n) (counterexampleUpper n)` with `q ∣ andricaBinom n` divides a **unique** `m ∈ counterexampleInterval n` (`eq_of_dvd_mem_counterexampleInterval`), giving a bijection `q ↦ (m / q, q)` onto pairs `(a, q)` with `1 ≤ a ≤ counterexampleUpper n / (andricaSpan n + 1)` and `q` prime in `Finset.Ioc (max (andricaSpan n) (nthPrime n / a)) (counterexampleUpper n / a)`.
  - Notice `a = 1` corresponds **exactly** to `q ∈ Finset.Ioc (nthPrime n) (counterexampleUpper n)`, which sums to `Chebyshev.theta (counterexampleUpper n) - Chebyshev.theta (nthPrime n)`!
- **Fejér Tent Kernel (`T42`)**:
  - Unfold `psiOne`, rewrite each finite sum over `Finset.Ioc 0 ⌊a + 2 * h⌋₊` via `Finset.sum_subset` (since `n > ⌊y⌋₊` terms vanish or peel cleanly: careful — for `n ∈ Ioc 0 ⌊a + 2*h⌋₊`, `(y - n)` is only summed for `n ≤ ⌊y⌋₊`, which equals `max (y - (n : ℝ)) 0` for ALL `n : ℕ` with `1 ≤ n`!!).
  - **Crucial Trick**: First prove `psiOne_eq_sum_max {x B : ℝ} (hxB : x ≤ B) : psiOne x = ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0`! Then `psiOne (a + 2 * h) - 2 * psiOne (a + h) + psiOne a` combines into ONE sum over `Finset.Ioc 0 ⌊a + 2 * h⌋₊` with pointwise identity `max (a + 2 * h - m) 0 - 2 * max (a + h - m) 0 + max (a - m) 0 = max (h - |m - (a + h)|) 0` (closed in 4 lines by `split_ifs` / `linarith` on `m ≤ a`, `a < m ≤ a + h`, `a + h < m ≤ a + 2 * h`, `a + 2 * h < m`)!
