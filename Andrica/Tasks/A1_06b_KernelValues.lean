import Andrica.Tasks.A1_06a_KernelDefinitions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv

namespace Andrica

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

end Andrica
