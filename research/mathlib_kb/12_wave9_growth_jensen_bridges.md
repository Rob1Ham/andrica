# 12 — Vertical `entireL` Growth, Jensen Local Zero Decomposition & Bridge Discharges (`Wave 9`)

Verified against `.lake/packages/mathlib/Mathlib` (`v4.36.0`) and `external/grh-lean/grh/src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean`.

## 1. Polynomial Upper Bound on `entireL` (`0 < s.re`) & `Re s = 2` Lower Bound (`T35A`)

- **Imports**: `Mathlib.Analysis.MellinTransform`, `Mathlib.NumberTheory.LSeries.SumCoeff`, `Mathlib.NumberTheory.LSeries.Dirichlet`, `Mathlib.NumberTheory.ZetaValues`, `Mathlib.ArithmeticFunction.Moebius`, `Mathlib.Analysis.Real.Pi.Bounds`.
- **Euler–Maclaurin / Mellin Continuation (`0 < s.re`, zero Stirling/`Gamma` needed)**:
  - Define `regularL χ s := entireL χ s / if χ = 1 then s else 1`.
  - On `1 < z.re`, `LSeries_eq_mul_integral'` expresses `LSeries (χ ·) z = z * (Φ z + κ / (z - 1))` where `r t = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n - κ * t` satisfies `‖r t‖ ≤ 2 * N` (`κ = (∑ a : ZMod N, χ a) / N`) and `Φ z = ∫ t in Set.Ioi 1, r t * (t : ℂ) ^ (-(z + 1))`.
  - `Φ` is complex-differentiable on `{z : ℂ | 0 < z.re}` via `mellin_differentiableAt_of_isBigO_rpow` (`Φ z = mellin ((Set.Ioi 1).indicator r) (-z)`), and `(convex_halfSpace_re_gt 0).isPreconnected` continues `regularL χ z = κ + Φ z * (z - δ)` to all `0 < z.re` with `‖Φ s‖ ≤ 2 * N / s.re`.
  - Specializing to `N = 1, χ = 1, 1 / 16 ≤ s.re`: `‖entireL (1 : DirichletCharacter ℂ 1) s‖ ≤ 33 * (‖s‖ + 1) ^ 2`.
- **Lower Bound at `c = 2 + t * I`**:
  - On `s = 2 + t * I` (`1 < s.re`), `LSeries_one_mul_Lseries_moebius` + `LSeries_one_eq_riemannZeta` gives `riemannZeta s * LSeries (↗ArithmeticFunction.moebius) s = 1`.
  - `‖LSeries (↗ArithmeticFunction.moebius) s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 < 2` (`hasSum_zeta_two`, `Real.pi_lt_d2`), so `1 / 2 ≤ ‖riemannZeta s‖` and `1 / 2 ≤ ‖s - 1‖ * ‖riemannZeta s‖ = ‖entireL (1 : DirichletCharacter ℂ 1) s‖`.

## 2. Jensen's Inequality & Concentric Zero-Extraction Radii (`T35B`)

- **Imports**: `Mathlib.Analysis.Complex.JensenFormula`, `Mathlib.Analysis.Complex.AbsMax`, `Mathlib.Analysis.Calculus.LogDeriv`.
- **`AnalyticOnNhd.sum_divisor_le`** (`Mathlib.Analysis.Complex.JensenFormula`):
  - Given `0 < |r|`, `|r| < |R|`, `1 ≤ M`, `h₁f : AnalyticOnNhd ℂ f (Metric.closedBall c |R|)`, `h₂f : f c ≠ 0`, `f_bound : ∀ z ∈ Metric.sphere c |R|, ‖f z‖ ≤ M`:
    `∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c |r|) u ≤ Real.log (M / ‖f c‖) / Real.log (R / r)`.
  - For `AnalyticOnNhd`, `(h₁f.divisor_apply hz)` identifies `divisor f CB u = ((h₁f u hu).analyticOrderAt.toNat : ℤ)`.
- **Dyadic Radii Around `c = 2 + t * I`**:
  - `r_BC = 24 / 16 = 3 / 2` (contains `σ + t * I` for all `σ ∈ [1/2, 2]`),
  - `√((3/2)^2 + 1^2) = √832 / 16 < 29 / 16 = R_BC` (`832 < 841`, so every zero `ρ = 1/2 + i*γ` with `|γ - t| ≤ 1` lies strictly inside `Metric.ball c (29/16)`),
  - `r_J = 30 / 16 = 15 / 8` (zero-extraction ball), `R_max = 61 / 32` (Maximum Modulus boundary where `|w - ρ| ≥ 1 / 32`), `R_J = 31 / 16` (`2 - 31/16 = 1/16 > 0`, so `Metric.closedBall c (31/16) ⊆ {w | 1/16 ≤ w.re}`).

## 3. Residue-Free Single-Pole Evaluation via Odd Symmetry + `dslope` Rectangle (`T35C`)

- For any zero `ρ = 1 / 2 + γ * I` and `σ = 1 / 2 + δ` (`0 < δ ≤ 1 / 4`), write `K_h s / (s - ρ) = K_h ρ / (s - ρ) + dslope K_h ρ s` on `t ∈ [γ - 1, γ + 1]`:
  1. `∫ t in (γ - 1)..(γ + 1), (1 : ℂ) / ((σ + t * I) - ρ) = ∫ u in (-1 : ℝ)..1, (δ - u * I) / (δ ^ 2 + u ^ 2)`: imaginary part vanishes by oddness (`intervalIntegral.integral_odd`), real part `≤ ∫ u in (-1 : ℝ)..1, δ / (δ ^ 2 + u ^ 2) ≤ π` (`integral_univ_inv_one_add_sq`).
  2. `dslope K_h ρ` is `DifferentiableOn ℂ` on `[1 / 4, σ] ×ℂ [γ - 1, γ + 1]` (`differentiableOn_dslope`), so `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` expresses the right vertical segment in terms of the top (`Im = γ + 1`, `|s - ρ| ≥ 1`), bottom (`Im = γ - 1`, `|s - ρ| ≥ 1`), and left (`Re = 1 / 4`, `|s - ρ| ≥ 1 / 4`) segments, where both regimes of `T34e`/`T34f` apply uniformly without losing any `log x` factor!
