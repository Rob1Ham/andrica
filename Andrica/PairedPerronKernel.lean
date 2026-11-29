import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Andrica

/-- Density of the multiplicative-interval Perron kernel, in the real width variable. -/
noncomputable def perronWidthDensity (t y : ℝ) : ℂ :=
  Complex.exp (((t * Real.log (1+y) : ℝ) : ℂ) * Complex.I) / ((1+y : ℝ) : ℂ)

/-- Kernel of a multiplicative interval of relative width d. This representation
also defines its value at zero frequency without division by t. -/
noncomputable def perronWidthKernel (d t : ℝ) : ℂ :=
  (d : ℂ) * ∫ v in (0:ℝ)..1, perronWidthDensity t (d*v)

private theorem widthKernel_eq_integral (d t : ℝ) :
    perronWidthKernel d t = ∫ y in (0 : ℝ)..d, perronWidthDensity t y := by
  simpa only [perronWidthKernel, Complex.real_smul, mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (perronWidthDensity t) (a := 0) (b := 1) d

private theorem widthDensity_intervalIntegrable (d t : ℝ) (hd : 0 ≤ d) :
    IntervalIntegrable (perronWidthDensity t) MeasureTheory.volume 0 d := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_of_forall_continuousAt
  intro y hy
  have hy₀ := ((Set.uIcc_of_le hd ▸ hy) : y ∈ Set.Icc 0 d).1
  have hy₁ : 1+y ≠ 0 := by linarith
  have hyc : ((1+y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy₁
  unfold perronWidthDensity
  fun_prop (disch := assumption)

private theorem hasDerivAt_log_one_add_width (y : ℝ) (hy : 0 ≤ y) :
    HasDerivAt (fun z : ℝ ↦ Real.log (1+z)) (1/(1+y)) y := by
  simpa only [id_eq] using ((hasDerivAt_id y).const_add 1).log (by dsimp; linarith)

/-- At zero frequency the kernel gives precisely the logarithmic width. -/
theorem perronWidthKernel_zero_frequency (d : ℝ) (hd : 0 ≤ d) :
    perronWidthKernel d 0 = (Real.log (1+d) : ℂ) := by
  have hderiv (y : ℝ) (hy : y ∈ Set.uIcc 0 d) :
      HasDerivAt (fun z : ℝ ↦ (Real.log (1+z) : ℂ)) (perronWidthDensity 0 y) y := by
    have hy₀ := ((Set.uIcc_of_le hd ▸ hy) : y ∈ Set.Icc 0 d).1
    simpa [perronWidthDensity] using (hasDerivAt_log_one_add_width y hy₀).ofReal_comp
  rw [widthKernel_eq_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (widthDensity_intervalIntegrable d 0 hd)]
  simp

/-- Away from zero frequency the kernel is the exponential difference quotient. -/
theorem perronWidthKernel_of_ne_zero (d t : ℝ) (hd : 0 ≤ d) (ht : t ≠ 0) :
    perronWidthKernel d t =
      (Complex.exp (((t * Real.log (1+d) : ℝ) : ℂ) * Complex.I) - 1) /
        ((t : ℂ)*Complex.I) := by
  let c := (t : ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  let F (y : ℝ) := Complex.exp (((t * Real.log (1+y) : ℝ) : ℂ) * Complex.I) / c
  have hderiv (y : ℝ) (hy : y ∈ Set.uIcc 0 d) : HasDerivAt F (perronWidthDensity t y) y := by
    have hy₀ := ((Set.uIcc_of_le hd ▸ hy) : y ∈ Set.Icc 0 d).1
    have hlog := (hasDerivAt_log_one_add_width y hy₀).const_mul t
    have hphase := (hlog.ofReal_comp.mul_const Complex.I).cexp.div_const c
    convert hphase using 1
    dsimp only [perronWidthDensity]
    push_cast
    apply (eq_div_iff hc).mpr
    dsimp only [c]
    ring
  rw [widthKernel_eq_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (widthDensity_intervalIntegrable d t hd)]
  simp [F, c, sub_div]

private theorem perronWidthDensity_hasDerivAt (t z : ℝ) (hz : 0 ≤ z) :
    HasDerivAt (perronWidthDensity t)
      (Complex.exp (((t * Real.log (1+z) : ℝ) : ℂ) * Complex.I) *
        ((t : ℂ) * Complex.I - 1) / (((1+z : ℝ) : ℂ)^2)) z := by
  have hz' : 1 + z ≠ 0 := by positivity
  have hzC : ((1 + z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz'
  have hd : HasDerivAt (fun w : ℝ => 1 + w) 1 z := by
    simpa using (hasDerivAt_id z).const_add 1
  have hphase := (((hd.log hz').const_mul t).ofReal_comp.mul_const Complex.I).cexp
  have hquot := hphase.div hd.ofReal_comp hzC
  apply hquot.congr_deriv
  apply congrArg (· / (((1 + z : ℝ) : ℂ)^2))
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hzC]

theorem perronWidthDensity_continuousOn (t : ℝ) :
    ContinuousOn (perronWidthDensity t) (Set.Ici 0) := by
  intro z hz
  exact (perronWidthDensity_hasDerivAt t z hz).continuousAt.continuousWithinAt

theorem perronWidthDensity_sub_le (t x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖perronWidthDensity t x - perronWidthDensity t y‖ ≤ Real.sqrt (1+t^2) * (y-x) := by
  have hnorm : ‖(t : ℂ) * Complex.I - 1‖ = Real.sqrt (1+t^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, sq]
  rw [norm_sub_rev]
  apply norm_image_sub_le_of_norm_deriv_le_segment'
    (fun z hz => (perronWidthDensity_hasDerivAt t z (hx.trans hz.1)).hasDerivWithinAt)
    _ y (Set.right_mem_Icc.mpr hxy)
  intro z hz
  have hz' : 0 ≤ z := hx.trans hz.1
  rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hnorm, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact div_le_self (Real.sqrt_nonneg _) (by nlinarith [sq_nonneg z])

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
