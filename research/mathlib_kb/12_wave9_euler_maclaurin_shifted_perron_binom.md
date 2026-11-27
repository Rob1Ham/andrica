# 12 — Euler–Maclaurin `entireL`, Improper Shifted Perron, Zero-Bridge Phase Transition & Binomial Valuations (`Wave 9`)

Verified against `.lake/packages/mathlib/Mathlib` (`v4.36.0`) and Gate-0 stress-tested (`research/scratch/wave9_endgame_and_bridges.py`).

## 1. Euler–Maclaurin Analytic Continuation & Vertical Bounds on `entireL 1` (`T35`)

- **Imports**:
  - `Mathlib.NumberTheory.LSeries.RiemannZeta`
  - `Mathlib.NumberTheory.Harmonic.ZetaAsymp` (`riemannZeta_eq_inv_sub_mul`)
  - `Mathlib.NumberTheory.LSeries.SumCoeff` (`LSeries_eq_mul_integral_of_nonneg`)
  - `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` (`integral_Ioi_cpow_of_lt`, `integrableOn_Ioi_rpow_of_lt`)
  - `Mathlib.Analysis.Calculus.ParametricIntegral` (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`)
  - `Mathlib.Analysis.Analytic.Uniqueness` (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`)
  - `Mathlib.Algebra.Order.Floor.Ring` (`Int.self_sub_fract`, `Int.fract_nonneg`, `Int.fract_lt_one`)
  - `Mathlib.MeasureTheory.Function.Floor` (`measurable_fract`)
- **Connecting `entireL (1 : DirichletCharacter ℂ 1) s` to `(s - 1) * riemannZeta s` (`s ≠ 1`)**:
  - Unfold `entireL`: for `χ = (1 : DirichletCharacter ℂ 1)`, `entireL 1 = DirichletCharacter.LFunctionTrivChar₁ 1`.
  - For `s ≠ 1`, `DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * DirichletCharacter.LFunctionTrivChar 1 s` (`Function.update_of_ne hs1`), and `DirichletCharacter.LFunctionTrivChar 1 s = DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = riemannZeta s` (`DirichletCharacter.LFunction_modOne_eq`).
- **Euler–Maclaurin Formula on `1 < s.re` → `0 < s.re`**:
  - On `1 < s.re`, `LSeries (fun _ : ℕ ↦ (1 : ℂ)) s = riemannZeta s`:
    `LSeries.term (fun _ ↦ (1 : ℂ)) s n = if n = 0 then 0 else 1 / (n : ℂ) ^ s`, matching `zeta_eq_tsum_one_div_nat_cpow hs` (`0 ^ s = 0` for `s ≠ 0`).
  - Apply `LSeries_eq_mul_integral_of_nonneg (fun _ : ℕ ↦ (1 : ℝ)) zero_le_one hs` (`∑ k ∈ Finset.Icc 1 n, (1 : ℝ) = (n : ℝ)`):
    `riemannZeta s = s * ∫ t : ℝ in Set.Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))`.
  - For `t > 1` (`0 ≤ t`), `(⌊t⌋₊ : ℝ) = (⌊t⌋ : ℝ) = t - Int.fract t` (`Int.natCast_floor_eq_floor`, `Int.self_sub_fract`).
  - Split `(⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) - (Int.fract t : ℂ) * (t : ℂ) ^ (-(s + 1))`:
    - `∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (-s) = 1 / (s - 1)` by `integral_Ioi_cpow_of_lt (a := -s) (c := 1)` (`(-s).re < -1`).
    - Multiply by `(s - 1)` to get `entireL 1 s = s - s * (s - 1) * ∫ t : ℝ in Set.Ioi 1, ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))` for all `1 < s.re`.
  - Holomorphicity of `I(s) := ∫ t : ℝ in Set.Ioi 1, ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))` on `{s : ℂ | 0 < s.re}`:
    - Note: always write `((Int.fract t : ℝ) : ℂ)` (not `(Int.fract t : ℂ)`, since `ℂ` has no `LinearOrder`).
    - At `s₀` with `0 < s₀.re`, let `σ₀ := s₀.re / 2 > 0`, `U := {s : ℂ | σ₀ < s.re} ∈ nhds s₀`.
    - For `t > 1`, `HasDerivAt (fun s : ℂ ↦ (Int.fract t : ℂ) * (t : ℂ) ^ (-(s + 1))) (-(Int.fract t : ℂ) * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ))) s` (via `HasDerivAt.const_cpow`).
    - Bound `Real.log t ≤ (2 / σ₀) * t ^ (σ₀ / 2)` for `t > 1` (apply `Real.log_le_sub_one_of_pos` to `t ^ (σ₀ / 2)`), so for `s ∈ U`, `‖F' s t‖ ≤ (2 / σ₀) * t ^ (-(1 + σ₀ / 2))`, integrable on `Set.Ioi 1` by `integrableOn_Ioi_rpow_of_lt`!
    - Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on `MeasureTheory.volume.restrict (Set.Ioi 1)`, then `DifferentiableOn.analyticOnNhd` (`isOpen_lt continuous_const Complex.continuous_re`) + `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` (`(convex_halfSpace_re_gt 0).isPreconnected`, `z₀ = (2 : ℂ)`).
- **Telescoping Lower Bound on `Re s = 2` (Zero `π` / Bernoulli Needed)**:
  - On `s = 2 + t * I`, `zeta_eq_tsum_one_div_nat_add_one_cpow` gives `riemannZeta s = 1 + ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ s`.
  - Pull out `n = 0` (`‖1 / (2 : ℂ) ^ s‖ = 1 / 4`), and bound `∑' k : ℕ, 1 / ((k + 3 : ℝ) ^ 2) ≤ ∑' k : ℕ, (1 / (k + 2 : ℝ) - 1 / (k + 3 : ℝ)) = 1 / 2`!
  - Thus `‖riemannZeta s - 1‖ ≤ 3 / 4`, hence `1 / 4 ≤ ‖riemannZeta s‖ ≤ ‖(1 + t * I) * riemannZeta s‖ = ‖entireL 1 (2 + t * I)‖`.

## 2. Improper Contour Shift & Explicit `O(√x (log x)^4)` Integral (`T36`)

- **Imports**:
  - `Mathlib.MeasureTheory.Integral.IntegralEqImproper` (`MeasureTheory.intervalIntegral_tendsto_integral`, `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'`)
  - `Mathlib.Analysis.SpecialFunctions.ExpDeriv` / `Log.Deriv` (`Real.hasDerivAt_log`)
- **Elementary Tail Integral `∫_{t > M} (Real.log t / t ^ 2) dt = (Real.log M + 1) / M` (`M ≥ 1`)**:
  - Define `g (t : ℝ) : ℝ := -(Real.log t + 1) / t`.
  - For `t ∈ Set.Ici M` (`0 < M`), `HasDerivAt g (Real.log t / t ^ 2) t` (quotient rule `.div`), `0 ≤ Real.log t / t ^ 2` for `1 ≤ M ≤ t`, and `Tendsto g atTop (nhds 0)` (since `|(Real.log t + 1) / t| ≤ (4 * t ^ (1/4 : ℝ) + 1) / t → 0` via `q4 = t^(1/4)`).
  - Then `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'` gives BOTH `∫ t in Set.Ioi M, Real.log t / t ^ 2 = 0 - g M = (Real.log M + 1) / M` AND integrability (`MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'`)!

## 3. Binomial Smoothness & Kummer Valuation Bounds (`T38`)

- **Imports**:
  - `Mathlib.Data.Nat.Choose.Factorization` (`Nat.pow_factorization_choose_le`, `Nat.factorization_choose_le_one`, `Nat.factorization_choose_eq_zero_of_lt`, `Nat.prod_pow_factorization_choose`)
  - `Mathlib.Data.Nat.Factorial.BigOperators` (`Nat.descFactorial_eq_prod_range`, `Nat.ascFactorial_eq_prod_range`, `Nat.Prime.dvd_ascFactorial_iff`)
  - `Mathlib.Data.Nat.Choose.Basic` (`Nat.descFactorial_eq_factorial_mul_choose`, `Nat.ascFactorial_eq_factorial_mul_choose`)
- **Key Identity**:
  - `(nthPrime n + 1).ascFactorial L = (nthPrime n + L).descFactorial L = L! * (nthPrime n + L).choose L = ∏ m ∈ Finset.Ioc (nthPrime n) (nthPrime n + L), m`.
  - By `Nat.Prime.dvd_ascFactorial_iff`, for prime `q`: `q ∣ (nthPrime n + 1).ascFactorial L ↔ ∃ i < L, q ∣ nthPrime n + 1 + i ↔ ∃ m ∈ Finset.Ioc (nthPrime n) (nthPrime n + L), q ∣ m`.
  - When `p_n ≥ 5` (`2 ≤ n`) and `q > p_n`: `L = 1 + ⌊2 * √p_n⌋₊ ≤ p_n < q`, so `¬ q ∣ L!` (`Nat.Prime.dvd_factorial`), hence `q ∣ (p_n + L).choose L ↔ ∃ m ∈ counterexampleInterval n, q ∣ m`. And `m ≤ p_n + L ≤ 2 * p_n < 2 * q` forces `m = q`!
