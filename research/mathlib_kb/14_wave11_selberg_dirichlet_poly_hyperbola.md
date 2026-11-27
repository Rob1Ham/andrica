# Wave 11 Mathlib KB — Shifted Pole Fourier Bound, Finite Gaussian-Bucket $L^2$, `dslope` Cauchy Bounds & Symmetric Dirichlet Hyperbola

## 1. Integration by Parts & Improper Integrals (`T43A`)
- `import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts`
  - `intervalIntegral.integral_mul_deriv_eq_deriv_mul`:
    `(hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x)`
    `(hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)`
    `⊢ ∫ x in a..b, u x * v' x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x`.
  - Apply to `u y = y / (δ ^ 2 + y ^ 2)` (`u' y = (δ ^ 2 - y ^ 2) / (δ ^ 2 + y ^ 2) ^ 2`, `|u' y| ≤ 1 / y ^ 2`)
    and `v_antideriv y = -Real.cos (y * v) / v` (`v' y = Real.sin (y * v)`) on `c..(9/8)` where `c = 1 / v`.
- `import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`
  - `_root_.fourierIntegral_gaussian (hb : 0 < b.re) (t : ℂ) :`
    `∫ x : ℝ, cexp (I * t * x) * cexp (-b * x ^ 2) = (π / b) ^ (1 / 2 : ℂ) * cexp (-t ^ 2 / (4 * b))`.
  - For a **finite** sum `S(v) = (L.map (fun ρ ↦ c ρ * exp(I * ρ.im * v))).sum`, NO Fubini theorem is needed:
    expand `‖S(v₀ + u)‖^2 = (S(v₀ + u) * star (S(v₀ + u))).re` into a finite double sum over `ρ₁, ρ₂ ∈ L`,
    commute `∫ u : ℝ` past the finite `List`/`Finset` sums via induction + `MeasureTheory.integral_add`,
    evaluate each Gaussian Fourier integral explicitly via `_root_.fourierIntegral_gaussian` (`b = 1` or `b = 1/2`),
    and group by integer floor buckets `m = ⌊ρ.im⌋ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)` using `2 * B m₁ * B m₂ ≤ B m₁ ^ 2 + B m₂ ^ 2`.

## 2. Two-Case `dslope` Bound Without Contour Shifts (`T43A`)
- `import Mathlib.Analysis.Complex.CauchyIntegral` + `Mathlib.Analysis.Calculus.Deriv.MeanValue` + `Mathlib.Analysis.Calculus.DSlope`:
  - Case 1 (`1 / 8 ≤ ‖s - ρ‖`): `s ≠ ρ`, so `dslope M ρ s = (M s - M ρ) / (s - ρ)` (`dslope_of_ne` + `slope_def_module`), bounded directly by `8 * (‖M s‖ + ‖M ρ‖)`.
  - Case 2 (`‖s - ρ‖ < 1 / 8`): Both `s` and `ρ` lie in `Metric.closedBall ρ (1 / 8)`.
    For any `z ∈ Metric.closedBall ρ (1 / 8)`, `Metric.sphere z (1 / 8) ⊆ Metric.closedBall ρ (1 / 4)`, where every `w` satisfies `1 / 4 ≤ w.re ≤ 3 / 4`.
    Extend `norm_symSecondDiffKernel_le_min` to `1 / 4 ≤ w.re ≤ 1` (identical proof: `u ^ (w.re - 1) ≤ 1` on `u ∈ [1, 1 + η]` only uses `w.re ≤ 1`!), apply `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` (`R = 1 / 8`), and conclude on `s = ρ` (`dslope_same`) and `s ≠ ρ` (`(convex_closedBall ρ (1 / 8)).norm_image_sub_le_of_norm_deriv_le`).

## 3. Generalized Prime-Free `ψ` Jump & Bertrand Gap Cutoff (`T44`)
- `import Mathlib.NumberTheory.Bertrand`:
  - `Nat.exists_prime_lt_and_le_two_mul` proves `nthPrime (k + 1) ≤ 2 * nthPrime k`, hence `primeGap k ≤ nthPrime k` for every `k : ℕ` without any RH assumption!
- On a prime-free interval `(u, u * (1 + η) ^ 2]` (`1 ≤ u`, `0 < η ≤ 1 / 4`), any prime power `p ^ j` (`j ≥ 2`) in `(u, u * (1 + η) ^ 2]` has `(p : ℝ) ^ j ≤ u * (1 + η) ^ j` (since `(1 + η) ^ 2 ≤ (1 + η) ^ j`), so `u ^ (1 / (j : ℝ)) < p ≤ u ^ (1 / (j : ℝ)) * (1 + η)`. The interval of integers `p` has length `u ^ (1 / j) * η ≤ √u * η`, containing at most `⌊√u * η⌋₊ + 1 ≤ 1 + η * √u` integers `p` for each `2 ≤ j ≤ Nat.log 2 ⌊u * (1 + η)^2⌋₊`.

## 4. Symmetric `D = Nat.sqrt U` Dirichlet Hyperbola for `vonMangoldt` (`T45`)
- `import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt`:
  - `ArithmeticFunction.vonMangoldt_sum : ∑ d ∈ m.divisors, Λ d = Real.log m` (for `m ≠ 0`).
  - Summing over `m ∈ Finset.Ioc p U` (`1 ≤ p ≤ U` with `D = Nat.sqrt U ≤ p`) exchanges into pairs `(d, k)` with `p < d * k ≤ U` (`m = d * k`, counting `Λ k`):
    - `d = 1`: `k ∈ Ioc p U` gives `ψ(U) - ψ(p)`.
    - `2 ≤ d ≤ D` and `k > D`: `k ∈ Ioc (max D (p / d)) (U / d)` gives `ψ(U / d) - ψ(max D (p / d))`.
    - `k ≤ D` (`2 ≤ k ≤ D`, since `Λ 1 = 0`): because `k ≤ D ≤ p`, `d * k > p` automatically forces `d ≥ 2` (`d ∈ Ioc (p / k) (U / k)`), and `d` can be `≤ D` or `> D` with zero overlap against `k > D`, giving `Λ(k) * (U / k - p / k)`!
