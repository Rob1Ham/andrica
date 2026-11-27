import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Additive Character `e(t) = exp(2πit)`

Adapted from `calr3/ternary-goldbach` (`TernaryGoldbach/CircleMethod.lean`, commit `330a61c74684d9da2950697ff068a9965592f3ac`),
Copyright 2026 Charlie Reams, Apache License 2.0.
-/

open Complex

namespace Andrica.Vendor

/-- The additive character `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, ofReal_add, mul_add, Complex.exp_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  simp [Complex.norm_exp]

theorem conj_e (t : ℝ) : starRingEnd ℂ (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ofReal_neg]
  ring

end Andrica.Vendor
