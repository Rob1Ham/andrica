# Wave 11 KB — Quarter-Line Explicit Residue Shift, Gaussian Pair $L^2$ & Selberg Discharge

## 1. Rectangle Cauchy Integral Formula Without `Complex.log` (`T44A`)
- To prove `∮_{[a, b] × [c, d]} (z - ρ)⁻¹ dz = 2 * π * I` when `a < ρ.re < b` and `c < ρ.im < d`:
  1. Set `r := min (min (ρ.re - a) (b - ρ.re)) (min (ρ.im - c) (d - ρ.im)) / 2 > 0`.
  2. Split `[a, b] × [c, d]` into the inner square `[ρ.re - r, ρ.re + r] × [ρ.im - r, ρ.im + r]` plus 4 outer rectangles (`[a, b] × [c, ρ.im - r]`, `[a, b] × [ρ.im + r, d]`, `[a, ρ.re - r] × [ρ.im - r, ρ.im + r]`, `[ρ.re + r, b] × [ρ.im - r, ρ.im + r]`).
  3. On each of the 4 outer rectangles, `z - ρ ≠ 0`, so `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` vanishes; summing the 4 outer boundary equations + inner square boundary cancels all interior segments (`intervalIntegral.integral_add_adjacent_intervals` + `linear_combination`).
  4. On each of the 4 edges of the `2r × 2r` square centered at `ρ`, substitute `u = (t - ρ.im) / r` or `(x - ρ.re) / r` (`intervalIntegral.integral_comp_add_right`, `integral_comp_mul_left`):
     - Imaginary/odd component `u / (1 + u^2)` integrates over `(-1)..1` to `0` (`intervalIntegral.integral_comp_neg` or `integral_odd`).
     - Even component `1 / (1 + u^2)` integrates over `(-1)..1` to `Real.arctan 1 - Real.arctan (-1) = π / 2` (`integral_univ_inv_one_add_sq` / `integral_one_div_one_add_sq`, `Real.arctan_one`, `Real.arctan_neg`).
     - All 4 edges contribute `I * (π / 2)`, summing to `2 * π * I`.
- Combine with `dslope f ρ` (`DifferentiableOn ℂ (dslope f ρ)` from `Mathlib.Analysis.Complex.RemovableSingularity`, `eq_NHDS` / `sub_smul_dslope f ρ z : (z - ρ) * dslope f ρ z = f z - f ρ`, so `f z / (z - ρ) = f ρ * (z - ρ)⁻¹ + dslope f ρ z` whenever `z ≠ ρ`) to get `∮_{[a, b] × [c, d]} f z / (z - ρ) dz = 2 * π * I * f ρ`.

## 2. Quarter-Line (`Re s = 1/4`) Borel–Carathéodory Geometry (`T44B`)
- In `Andrica/RHZeroDecomp.lean`, `entireL 1` satisfies `‖entireL 1 w‖ ≤ 33 * (‖w‖ + 1)^2` on `w.re ≥ 1/16` (`norm_entireL_one_le_of_re_ge`) and `1/2 ≤ ‖entireL 1 (2 + t * I)‖` (`half_le_norm_entireL_one_vertical_two`).
- Around `c_t = 2 + t * I`:
  - `Metric.closedBall c_t (61 / 32)` lies inside `{w | 1 / 16 ≤ w.re}` (`2 - 61/32 = 3/32 > 1/16`).
  - Under `RiemannHypothesis`, every zero `ρ` of `entireL 1` in `closedBall c_t (61 / 32)` has `ρ.re = 1 / 2`.
  - Removing `L_near = L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)` leaves `H_t` non-vanishing on `closedBall c_t (15 / 8)` (`(3/2)^2 + (9/8)^2 = (15/8)^2`, and `15/8 = 30/16`).
  - Choosing `R_BC = 29 / 16 < 15 / 8` and **`r_BC = 7 / 4 = 28 / 16 < R_BC`** covers ALL `σ ∈ [1 / 4, 2]`, including `σ = 1 / 4` (`dist (1/4 + t*I) (2 + t*I) = 7/4`)!
  - At `σ = 1 / 4`, every `ρ ∈ L_near` has `|(1/4 + t*I) - ρ| ≥ |(1/4 + t*I - ρ).re| = 1 / 4`, so `‖((1/4 + t*I) - ρ)⁻¹‖ ≤ 4`, giving `‖logDeriv (entireL 1) (1/4 + t*I)‖ ≤ C₁ * Real.log (5 + |t|)` for all `t : ℝ`!
  - Safe cutoff height `T' ∈ [T, T + 1]` by pigeonhole: `L_band = L.filter (fun ρ ↦ T - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ T + 2)` has length `M ≤ 6 * C₀ * Real.log (6 + T)`. Dividing `[T, T + 1]` into `M + 1` equal intervals `[T + j/(M+1), T + (j+1)/(M+1)]` (`0 ≤ j ≤ M`), at least one subinterval contains NO `|ρ.im|` for `ρ ∈ L_band`; its midpoint `T'` satisfies `||ρ.im| - T'| ≥ 1 / (2 * (M + 1))` for ALL `ρ ∈ L`!

## 3. Critical-Line Trigonometric Polynomial Gaussian $L^2$ Bound (`T44C`)
- For `v ∈ Set.Icc v₀ (v₀ + 2)`, `(v - v₀)^2 ≤ 4`, so `1 ≤ exp 4 * exp (-(v - v₀)^2)`.
- Expanding `‖(L.map (fun ρ ↦ c ρ * exp (I * ρ.im * v))).sum‖^2` via `Complex.normSq` / `starRingEnd ℂ` (`‖z‖^2 = (z * star z).re`) and integrating term-by-term against `exp (-(v - v₀)^2)` uses the 1D shifted Gaussian Fourier integral:
  `∫ u : ℝ, exp (-u^2) * cos (ω * u) = √π * exp (-ω^2 / 4)` (from `fourierIntegral_gaussian` in `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`, or see `Andrica/GaussianPlancherel.lean` lines 160–240!).
- Using `2 * ‖c ρ₁‖ * ‖c ρ₂‖ ≤ ‖c ρ₁‖^2 + ‖c ρ₂‖^2` and symmetry of `(ρ₁, ρ₂) ∈ L × L` gives:
  `∫ v in Icc v₀ (v₀ + 2), ‖∑_{ρ ∈ L} c ρ e^{i ρ.im v}‖^2 ≤ exp 4 * √π * ∑_{ρ₁ ∈ L} ‖c ρ₁‖^2 * (∑_{ρ₂ ∈ L} exp (-(ρ₁.im - ρ₂.im)^2 / 4))`.
