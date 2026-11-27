# 11 — Counterexample Smoothness, Mellin Inversion, Borel–Carathéodory & Differenced Kernels (`Wave 8`)

Verified against `.lake/packages/mathlib/Mathlib` (`v4.36.0`) and Gate-0 stress-tested (`research/scratch/wave8_stress_test.py`).

## 1. Counterexample Smoothness, `Nat.minFac` & `Nat.floor` (`T31`)

- **`Mathlib.Data.Nat.Prime.Defs` & `Mathlib.Data.Nat.Sqrt`**:
  - `Nat.minFac_dvd (n : ℕ) : minFac n ∣ n`
  - `Nat.minFac_prime {n : ℕ} (n1 : n ≠ 1) : Prime (minFac n)`
  - `Nat.minFac_sq_le_self {n : ℕ} (w : 0 < n) (h : ¬Prime n) : minFac n ^ 2 ≤ n`
  - `Nat.minFac_le_of_dvd {n : ℕ} {m : ℕ} : 2 ≤ m → m ∣ n → minFac n ≤ m`
  - `Nat.sqrt_le' (n : ℕ) : sqrt n ^ 2 ≤ n`, `Nat.lt_succ_sqrt' (n : ℕ) : n < (sqrt n + 1) ^ 2`
- **`Mathlib.Algebra.Order.Floor.Semiring` / `Defs`**:
  - `Nat.le_floor_iff (ha : 0 ≤ a) : n ≤ ⌊a⌋₊ ↔ (n : ℝ) ≤ a`
  - `Nat.lt_floor_add_one (a : ℝ) : a < ⌊a⌋₊ + 1`
  - `Nat.floor_add_natCast (ha : 0 ≤ a) (n : ℕ) : ⌊a + n⌋₊ = ⌊a⌋₊ + n`
- **Gate-0 Edge Case (`minFac` at `(Nat.sqrt p_n + 1)^2`)**:
  - On `(p_n, ⌊(√p_n + 1)^2⌋₊]`, if `s + 1 = Nat.sqrt p_n + 1` happens to be prime, then `m = (s + 1)^2` lies in `(p_n, ⌊(√p_n + 1)^2⌋₊]` and has `m.minFac = s + 1 > √p_n`.
  - For `p_n ≥ 5` (automatic under `¬ AndricaAt n` since `1000000 ≤ p_n`), `(s + 1)^2` is the **unique** possible exception because `(√p_n + 1)^2 < (s + 1)(s + 3)` and `2 ∣ s + 2` for odd prime `s + 1 ≥ 3`. Thus `m ≠ (Nat.sqrt p_n + 1)^2 → m.minFac ≤ Nat.sqrt p_n` (`(m.minFac : ℝ) ≤ √p_n`).

## 2. Exact `psiOne` Mellin–Perron Representation via `Mathlib.Analysis.MellinInversion` (`T32`)

- **Imports**: `Mathlib.Analysis.MellinTransform`, `Mathlib.Analysis.MellinInversion`, `Mathlib.Analysis.SpecialFunctions.Integrals.Basic`, `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals`, `Mathlib.MeasureTheory.Integral.DominatedConvergence`.
- **Direct Mellin Inversion (`mellinInv_mellin_eq`, zero contour-shift limits needed)**:
  - `mellinInv_mellin_eq (σ : ℝ) (f : ℝ → E) {x : ℝ} (hx : 0 < x) (hf : MellinConvergent f σ) (hFf : VerticalIntegrable (mellin f) σ) (hfx : ContinuousAt f x) : mellinInv σ (mellin f) x = f x`
  - `mellin f s := ∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) • f t`
  - `mellinInv σ F x := (1 / (2 * Real.pi)) • ∫ y : ℝ, (x : ℂ) ^ (-(σ + y * Complex.I)) • F (σ + y * Complex.I)`
- **Two Exact Kernel Evaluations at `σ = 2`**:
  1. For `f₁ t := ((max (1 - t) 0 : ℝ) : ℂ)`: continuous everywhere on `ℝ`; on `Set.Ioc 0 1`, `f₁ t = 1 - t`, so `mellin f₁ s = 1 / (s * (s + 1))` for `0 < s.re` via `integral_cpow`. Evaluating `mellinInv_mellin_eq 2 f₁` at `y⁻¹` (`0 < y`) and multiplying by `(y : ℂ)` yields `(1 / (2 * π)) * ∫ t : ℝ, y^(2 + t*I + 1) / ((2 + t*I)*(2 + t*I + 1)) = max (y - 1) 0`.
  2. **Gate-0 Pole Residue Fact**: Because `entireL 1 s = (s - 1) * ζ(s)` subtracts `1 / (s - 1)` from `-ζ'/ζ`, the pole term `(1 / (s - 1)) * x^(s + 1) / (s * (s + 1))` has poles at `s = 1` (`x^2 / 2`), `s = 0` (`-x`), and `s = -1` (`+1/2`), summing for `1 ≤ x` to `(x - 1)^2 / 2 = x^2 / 2 - x + 1 / 2`!
     Using `f₂ t := if 0 < t ∧ t ≤ 1 then (((1 - t) ^ 2 / (2 * t) : ℝ) : ℂ) else 0` (continuous on `Set.Ioi 0` including `t = 1` since `(1 - 1)^2 / 2 = 0`!), `t^(2 - 1) * f₂ t = (1 - t)^2 / 2` on `(0, 1]`, and `mellin f₂ s = (1 / 2) * (1 / (s - 1) - 2 / s + 1 / (s + 1)) = 1 / ((s - 1) * s * (s + 1))` on `1 < s.re`. Thus `mellinInv_mellin_eq 2 f₂` at `x⁻¹` (`1 ≤ x`) gives `(x - 1)^2 / 2` directly!
- **Series/Integral Interchange**:
  - `MeasureTheory.integral_tsum_of_summable_integral_norm` swaps `∑' n : ℕ` (`LSeries_def₀`) with `∫ t : ℝ` on `Re s = 2` since `∑' n, Λ(n) * x^3 / n^2` is summable (`ArithmeticFunction.LSeriesSummable_vonMangoldt`).

## 3. Borel–Carathéodory & Holomorphic Logarithm on Zero-Free Balls (`T33`)

- **Imports**: `Mathlib.Analysis.Complex.BorelCaratheodory`, `Mathlib.Analysis.Complex.HasPrimitives`, `Mathlib.Analysis.Complex.Schwarz`, `Mathlib.Analysis.Calculus.MeanValue`.
- **`Mathlib.Analysis.Complex.BorelCaratheodory`**:
  - `Complex.borelCaratheodory_zero (hM : 0 < M) (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hf₁ : Set.MapsTo f (Metric.ball 0 R) {z | z.re ≤ M}) (hR : 0 < R) (hz : z ∈ Metric.ball 0 R) (hf₂ : f 0 = 0) : ‖f z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖)`
  - Translate to `Metric.ball c R` via `g w := f (c + w) - f c`; handle `A = 0` via `le_of_forall_pos_lt_add` (or `A + ε` with `ε > 0`).
- **Holomorphic Logarithm on `Metric.ball c R` (`Mathlib.Analysis.Complex.HasPrimitives`)**:
  - `DifferentiableOn.isExactOn_ball` + `Complex.IsExactOn.with_val_at c 0` applied to `logDeriv f` (`DifferentiableOn ℂ (logDeriv f) (Metric.ball c R)` when `f` is analytic/differentiable and non-vanishing on `Metric.ball c R`, note `hf.AnalyticOnNhd` via `DifferentiableOn.analyticOnNhd isOpen_ball` gives `(hf.analyticOnNhd isOpen_ball).deriv.differentiableOn`) yields `g` with `g c = 0` and `∀ w ∈ ball c R, HasDerivAt g (logDeriv f w) w`.
  - Differentiating `w ↦ f w * Complex.exp (-g w)` on `Metric.ball c R` gives `0`; `IsOpen.is_const_of_deriv_eq_zero isOpen_ball (convex_ball c R).isPreconnected` proves `f w * Complex.exp (-g w) = f c`, i.e., `Complex.exp (g w) = f w / f c`, so `(g w).re = Real.log (‖f w‖ / ‖f c‖)`.

## 4. Short-Interval Differenced Perron Kernel (`T34`)

- **Imports**: `Mathlib.Analysis.SpecialFunctions.Integrals.Basic`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`.
- `integral_cpow {r : ℂ} (h : -1 < r.re ∨ r ≠ -1 ∧ (0 : ℝ) ∉ Set.uIcc a b) : (∫ x : ℝ in a..b, (x : ℂ) ^ r) = ((b : ℂ) ^ (r + 1) - (a : ℂ) ^ (r + 1)) / (r + 1)`
- `intervalIntegral.norm_integral_le_of_norm_le_const {a b C : ℝ} {f : ℝ → E} (h : ∀ x ∈ Set.uIoc a b, ‖f x‖ ≤ C) : ‖∫ x in a..b, f x‖ ≤ C * |b - a|`
- Note: On `[x, x + h]` (`0 < x`, `0 ≤ h`), `u ^ (σ - 1) ≤ x ^ (σ - 1)` holds for `σ ≤ 1` (`Real.rpow_le_rpow_of_nonpos`), whereas `u ^ σ ≤ (x + h) ^ σ` holds for `0 ≤ σ` (`Real.rpow_le_rpow`).
