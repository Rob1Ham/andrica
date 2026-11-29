import Andrica.Tasks.A1_06b_KernelValues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Andrica

/-- Shifting the kernel by a real phase integrates the cosine over the translated log interval. -/
theorem perronWidthKernel_log_interval (u d t : ℝ) (hd : 0 ≤ d) :
    (∫ z in u..u+Real.log (1+d), Real.cos (z*t)) =
      (Complex.exp (((u*t : ℝ) : ℂ)*Complex.I) * perronWidthKernel d t).re := by
  by_cases ht : t = 0
  · subst t
    simp [perronWidthKernel_zero_frequency d hd, intervalIntegral.integral_const]
  · let c := (t : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
    have hphase (x : ℝ) : c * (x : ℂ) = ((x*t : ℝ) : ℂ)*Complex.I := by
      dsimp only [c]
      push_cast
      ring
    have hcont : Continuous (fun z : ℝ ↦ Complex.exp (c*z)) := by fun_prop
    calc
      _ = ∫ z in u..u+Real.log (1+d), Complex.reCLM (Complex.exp (c*z)) := by
        apply intervalIntegral.integral_congr
        intro z _
        change _ = (Complex.exp (c*z)).re
        rw [hphase, Complex.exp_ofReal_mul_I_re]
      _ = (∫ z in u..u+Real.log (1+d), Complex.exp (c*z)).re :=
        Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)
      _ = _ := by
        rw [integral_exp_mul_complex hc, perronWidthKernel_of_ne_zero d t hd ht]
        apply congrArg Complex.re
        rw [Complex.ofReal_add, mul_add, Complex.exp_add]
        simp only [hphase]
        rw [mul_comm t (Real.log (1+d))]
        dsimp only [c]
        ring

end Andrica
