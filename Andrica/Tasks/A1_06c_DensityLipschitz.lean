import Andrica.Tasks.A1_06a_KernelDefinitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Andrica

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

end Andrica
