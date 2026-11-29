import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Andrica

/-- Density of the multiplicative-interval Perron kernel, in the real width variable. -/
noncomputable def perronWidthDensity (t y : ℝ) : ℂ :=
  Complex.exp (((t * Real.log (1+y) : ℝ) : ℂ) * Complex.I) / ((1+y : ℝ) : ℂ)

/-- Kernel of a multiplicative interval of relative width d. This representation
also defines its value at zero frequency without division by t. -/
noncomputable def perronWidthKernel (d t : ℝ) : ℂ :=
  (d : ℂ) * ∫ v in (0:ℝ)..1, perronWidthDensity t (d*v)

end Andrica
