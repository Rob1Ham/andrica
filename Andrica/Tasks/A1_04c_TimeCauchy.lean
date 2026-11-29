import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Andrica

private theorem integral_mul_sq_le_integrals {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in 0..T, f t * g t)^2 ≤
      (∫ t in 0..T, (f t)^2) * ∫ t in 0..T, (g t)^2 := by
  let A := ∫ t in 0..T, (f t)^2
  let B := ∫ t in 0..T, f t * g t
  let C := ∫ t in 0..T, (g t)^2
  have hquad (x : ℝ) : 0 ≤ A * (x*x) + (2*B)*x + C := by
    have hid : (∫ t in 0..T, (x*f t+g t)^2) = A*(x*x) + (2*B)*x + C := by
      have hpoint (t : ℝ) : (x*f t+g t)^2 =
          (x*x)*(f t)^2 + (2*x)*(f t*g t) + (g t)^2 := by ring
      let U := fun t ↦ (x*x)*(f t)^2
      let V := fun t ↦ (2*x)*(f t*g t)
      have hU : Continuous U := continuous_const.mul (hf.pow 2)
      have hV : Continuous V := continuous_const.mul (hf.mul hg)
      have hUV : Continuous (fun t ↦ U t + V t) := hU.add hV
      have hgs : Continuous (fun t ↦ (g t)^2) := hg.pow 2
      simp_rw [hpoint]
      change (∫ t in 0..T, (U t + V t) + (g t)^2) = _
      rw [intervalIntegral.integral_add (hUV.intervalIntegrable ..) (hgs.intervalIntegrable ..),
        intervalIntegral.integral_add (hU.intervalIntegrable ..) (hV.intervalIntegrable ..)]
      dsimp only [U,V]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [A,B,C]
      ring
    rw [← hid]
    exact intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _
  have h := discrim_le_zero hquad
  change B^2 ≤ A*C
  unfold discrim at h
  nlinarith only [h]

/-- Time-domain Cauchy–Schwarz for a product of two continuous polynomials. -/
theorem intervalIntegral_product_energy_sq_le {T : ℝ} (hT : 0 ≤ T)
    {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    (∫ t in 0..T, ‖F t * G t‖^2)^2 ≤
       (∫ t in 0..T, ‖F t‖^2) * ∫ t in 0..T, ‖F t * (G t)^2‖^2 := by
  let f := fun t ↦ ‖F t‖
  let g := fun t ↦ ‖F t * (G t)^2‖
  have hg : Continuous g := (hF.mul (hG.pow 2)).norm
  have hpoint (t : ℝ) : ‖F t * G t‖^2 = f t * g t := by
    simp only [f, g, norm_mul, norm_pow]
    ring
  simp_rw [hpoint]
  exact integral_mul_sq_le_integrals (f := f) (g := g) hT hF.norm hg

end Andrica
