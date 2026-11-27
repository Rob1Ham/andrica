import Andrica.PerronContour
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Track F — Differenced Short-Interval Perron Kernel Identity & Two-Regime Bounds (`T34`)

Formalizes the short-interval differenced Perron and Cesàro–Perron kernels:
1. `cpow_add_sub_cpow_eq_mul_integral` & `div_cpow_add_sub_cpow_eq_integral`:
   Exact FTC identity `((x + h)^s - x^s) / s = ∫ u in x..(x + h), u^(s - 1)` for `x > 0`, `h ≥ 0`.
2. `norm_shortIntervalKernel_le_min` & `norm_shortIntervalKernel_criticalLine_le_min`:
   Two-regime vertical/critical-line bound `min (h * x^(σ - 1)) (2 * (x + h)^σ / ‖s‖)`, rigorously
   suppressing low-frequency Littlewood zeros (`|γ| ≤ x / h`).
3. `norm_smoothedDiffKernel_le_min` & `norm_smoothedBackDiffKernel_le_min`:
   Forward and backward differenced Cesàro kernel bounds `O(min(h * x^σ / ‖s‖, x^(σ+1) / ‖s‖^2))`.
-/

namespace Andrica

/-- **T34a (Short-Interval Differenced Perron Kernel FTC Identity)**: For all `x > 0`, `h ≥ 0`,
and `s : ℂ`, `((x + h) : ℂ) ^ s - (x : ℂ) ^ s = s * ∫ u in x..(x + h), (u : ℂ) ^ (s - 1)`. -/
theorem cpow_add_sub_cpow_eq_mul_integral {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) (s : ℂ) :
    ((x + h : ℝ) : ℂ) ^ s - (x : ℂ) ^ s =
      s * ∫ u : ℝ in x..(x + h), (u : ℂ) ^ (s - 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Complex.cpow_zero]
  · have h_ne : s - 1 ≠ -1 := by
      intro h1
      apply hs
      linear_combination h1
    have h0 : (0 : ℝ) ∉ Set.uIcc x (x + h) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro hm
      linarith [hm.1]
    have hint := integral_cpow (a := x) (b := x + h) (r := s - 1) (Or.inr ⟨h_ne, h0⟩)
    rw [sub_add_cancel] at hint
    rw [hint, mul_div_cancel₀ _ hs]

/-- **T34b (Divided Short-Interval Perron Kernel Identity)**: For `x > 0`, `h ≥ 0`, and `s ≠ 0`,
`(((x + h) : ℂ) ^ s - (x : ℂ) ^ s) / s = ∫ u in x..(x + h), (u : ℂ) ^ (s - 1)`. -/
theorem div_cpow_add_sub_cpow_eq_integral {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {s : ℂ} (hs : s ≠ 0) :
    (((x + h : ℝ) : ℂ) ^ s - (x : ℂ) ^ s) / s =
      ∫ u : ℝ in x..(x + h), (u : ℂ) ^ (s - 1) := by
  rw [cpow_add_sub_cpow_eq_mul_integral hx hh s, mul_div_cancel_left₀ _ hs]

/-- **T34c (Two-Regime Vertical-Strip Differenced Kernel Bound)**: For `0 < x`, `0 ≤ h`, and `s : ℂ`
with `0 ≤ s.re ≤ 1`,
`‖(((x + h) : ℂ) ^ s - (x : ℂ) ^ s) / s‖ ≤ min (h * x ^ (s.re - 1)) (2 * (x + h) ^ s.re / ‖s‖)`. -/
theorem norm_shortIntervalKernel_le_min {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {s : ℂ} (hre0 : 0 ≤ s.re) (hre1 : s.re ≤ 1) :
    ‖(((x + h : ℝ) : ℂ) ^ s - (x : ℂ) ^ s) / s‖ ≤
      min (h * x ^ (s.re - 1)) (2 * (x + h) ^ s.re / ‖s‖) := by
  refine le_min ?_ ?_
  · rcases eq_or_ne s 0 with rfl | hs
    · simp only [div_zero, norm_zero]
      positivity
    · rw [div_cpow_add_sub_cpow_eq_integral hx hh hs]
      have hbound : ∀ u ∈ Set.uIoc x (x + h), ‖(u : ℂ) ^ (s - 1)‖ ≤ x ^ (s.re - 1) := by
        intro u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu_pos : 0 < u := lt_trans hx hu.1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        simpa using Real.rpow_le_rpow_of_nonpos hx hu.1.le (by linarith : s.re - 1 ≤ 0)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      have habs : |(x + h) - x| = h := by
        rw [add_sub_cancel_left, abs_of_nonneg hh]
      rw [habs, mul_comm] at hle
      exact hle
  · rw [norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
    calc
      ‖((x + h : ℝ) : ℂ) ^ s - (x : ℂ) ^ s‖
        ≤ ‖((x + h : ℝ) : ℂ) ^ s‖ + ‖(x : ℂ) ^ s‖ := norm_sub_le _ _
      _ = (x + h) ^ s.re + x ^ s.re := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos hx]
      _ ≤ (x + h) ^ s.re + (x + h) ^ s.re :=
          add_le_add_right (Real.rpow_le_rpow hx.le (le_add_of_nonneg_right hh) hre0) _
      _ = 2 * (x + h) ^ s.re := by ring

/-- **T34d (Critical-Line Two-Regime Differenced Kernel Bound)**: On the critical line `s.re = 1 / 2`
(`0 < x`, `0 ≤ h`),
`‖(((x + h) : ℂ) ^ s - (x : ℂ) ^ s) / s‖ ≤ min (h / √x) (2 * √(x + h) / ‖s‖)`. -/
theorem norm_shortIntervalKernel_criticalLine_le_min {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {s : ℂ} (hs : s.re = 1 / 2) :
    ‖(((x + h : ℝ) : ℂ) ^ s - (x : ℂ) ^ s) / s‖ ≤
      min (h / Real.sqrt x) (2 * Real.sqrt (x + h) / ‖s‖) := by
  have hmin := norm_shortIntervalKernel_le_min hx hh (s := s) (by linarith) (by linarith)
  rw [hs] at hmin
  have h1 : x ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  have h2 : (x + h) ^ (1 / 2 : ℝ) = Real.sqrt (x + h) := (Real.sqrt_eq_rpow (x + h)).symm
  rw [h1, h2, ← div_eq_mul_inv] at hmin
  exact hmin

/-- **T34e (Forward-Differenced Cesàro Kernel Two-Regime Bound)**: For `0 < x`, `0 ≤ h`, and `s : ℂ`
with `0 ≤ s.re`,
`‖(((x + h) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s * (s + 1))‖ ≤
  min (h * (x + h) ^ s.re / ‖s‖) (2 * (x + h) ^ (s.re + 1) / (‖s‖ * ‖s + 1‖))`. -/
theorem norm_smoothedDiffKernel_le_min {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {s : ℂ} (hre0 : 0 ≤ s.re) :
    ‖(((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s * (s + 1))‖ ≤
      min (h * (x + h) ^ s.re / ‖s‖) (2 * (x + h) ^ (s.re + 1) / (‖s‖ * ‖s + 1‖)) := by
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  refine le_min ?_ ?_
  · rw [mul_comm s (s + 1), ← div_div, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
    rw [div_cpow_add_sub_cpow_eq_integral hx hh hs1]
    have hbound : ∀ u ∈ Set.uIoc x (x + h), ‖(u : ℂ) ^ (s + 1 - 1)‖ ≤ (x + h) ^ s.re := by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      have hu_pos : 0 < u := lt_trans hx hu.1
      rw [add_sub_cancel_right, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      exact Real.rpow_le_rpow hu_pos.le hu.2 hre0
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have habs : |(x + h) - x| = h := by
      rw [add_sub_cancel_left, abs_of_nonneg hh]
    rw [habs, mul_comm] at hle
    exact hle
  · rw [norm_div, norm_mul]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1)))
    calc
      ‖((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖
        ≤ ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
      _ = (x + h) ^ (s.re + 1) + x ^ (s.re + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.add_re, Complex.one_re]
      _ ≤ (x + h) ^ (s.re + 1) + (x + h) ^ (s.re + 1) :=
          add_le_add_right
            (Real.rpow_le_rpow hx.le (le_add_of_nonneg_right hh) (add_nonneg hre0 zero_le_one)) _
      _ = 2 * (x + h) ^ (s.re + 1) := by ring

/-- **T34f (Backward-Differenced Cesàro Kernel Two-Regime Bound)**: For `0 ≤ h`, `h < x`, and `s : ℂ`
with `0 ≤ s.re`,
`‖((x : ℂ) ^ (s + 1) - ((x - h) : ℂ) ^ (s + 1)) / (s * (s + 1))‖ ≤
  min (h * x ^ s.re / ‖s‖) (2 * x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖))`. -/
theorem norm_smoothedBackDiffKernel_le_min {x h : ℝ} (hh : 0 ≤ h) (hhx : h < x)
    {s : ℂ} (hre0 : 0 ≤ s.re) :
    ‖((x : ℂ) ^ (s + 1) - ((x - h : ℝ) : ℂ) ^ (s + 1)) / (s * (s + 1))‖ ≤
      min (h * x ^ s.re / ‖s‖) (2 * x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖)) := by
  have hxh : 0 < x - h := sub_pos.mpr hhx
  have hx : 0 < x := lt_of_le_of_lt hh hhx
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  refine le_min ?_ ?_
  · rw [mul_comm s (s + 1), ← div_div, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg s)
    have hdiv := div_cpow_add_sub_cpow_eq_integral hxh hh hs1
    rw [sub_add_cancel] at hdiv
    rw [hdiv]
    have hbound : ∀ u ∈ Set.uIoc (x - h) x, ‖(u : ℂ) ^ (s + 1 - 1)‖ ≤ x ^ s.re := by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      have hu_pos : 0 < u := lt_trans hxh hu.1
      rw [add_sub_cancel_right, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
      exact Real.rpow_le_rpow hu_pos.le hu.2 hre0
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have habs : |x - (x - h)| = h := by
      rw [sub_sub_cancel, abs_of_nonneg hh]
    rw [habs, mul_comm] at hle
    exact hle
  · rw [norm_div, norm_mul]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1)))
    calc
      ‖(x : ℂ) ^ (s + 1) - ((x - h : ℝ) : ℂ) ^ (s + 1)‖
        ≤ ‖(x : ℂ) ^ (s + 1)‖ + ‖((x - h : ℝ) : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
      _ = x ^ (s.re + 1) + (x - h) ^ (s.re + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx,
            Complex.norm_cpow_eq_rpow_re_of_pos hxh, Complex.add_re, Complex.one_re]
      _ ≤ x ^ (s.re + 1) + x ^ (s.re + 1) :=
          add_le_add_right
            (Real.rpow_le_rpow hxh.le (sub_le_self x hh) (add_nonneg hre0 zero_le_one)) _
      _ = 2 * x ^ (s.re + 1) := by ring

end Andrica
