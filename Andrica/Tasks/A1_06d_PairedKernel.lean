import Andrica.Tasks.A1_06c_DensityLipschitz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Andrica

/-- Cancellation between short and long multiplicative intervals. The same estimate
holds at zero frequency and for equal widths. -/
theorem perronWidthKernel_paired_le (a b t : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    ‖perronWidthKernel a t - ((a/b : ℝ) : ℂ) * perronWidthKernel b t‖ ≤
      a * (b-a) * Real.sqrt (1+t^2) / 2 := by
  let f (d v : ℝ) := perronWidthDensity t (d*v)
  have hi {d : ℝ} (hd : 0 ≤ d) : IntervalIntegrable (f d) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (perronWidthDensity_continuousOn t).comp (continuous_const.mul continuous_id).continuousOn
      (fun v hv ↦ mul_nonneg hd hv.1)
  have hid : perronWidthKernel a t - ((a/b : ℝ) : ℂ) * perronWidthKernel b t =
      (a : ℂ) * ∫ v in (0:ℝ)..1, (f a v - f b v) := by
    rw [intervalIntegral.integral_sub (hi ha) (hi hb.le)]
    have hc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    change (a : ℂ) * (∫ v in (0:ℝ)..1, f a v) -
      ((a/b : ℝ) : ℂ) * ((b : ℂ) * (∫ v in (0:ℝ)..1, f b v)) =
      (a : ℂ) * ((∫ v in (0:ℝ)..1, f a v) - ∫ v in (0:ℝ)..1, f b v)
    rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hc, mul_sub]
  let L := Real.sqrt (1+t^2)
  have hint : ‖∫ v in (0:ℝ)..1, (f a v - f b v)‖ ≤
      ∫ v in (0:ℝ)..1, (L*(b-a))*v := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · refine Filter.Eventually.of_forall fun v hv ↦ ?_
      exact (perronWidthDensity_sub_le t (a*v) (b*v) (mul_nonneg ha hv.1.le)
        (mul_le_mul_of_nonneg_right hab hv.1.le)).trans_eq (by dsimp only [L]; ring)
    · exact (continuous_const.mul continuous_id).intervalIntegrable ..
  rw [intervalIntegral.integral_const_mul, integral_id] at hint
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hint ha).trans_eq (by dsimp only [L]; ring)

end Andrica
