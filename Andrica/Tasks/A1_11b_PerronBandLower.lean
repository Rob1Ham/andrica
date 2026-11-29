import Andrica.PairedPerronKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace Andrica.Tasks.A1_11b

open Andrica

private theorem width_norm (d t : ℝ) (hd : 0 ≤ d) (ht : 0 < t) :
    ‖perronWidthKernel d t‖ = |2 * Real.sin (t * Real.log (1 + d) / 2)| / t := by
  rw [perronWidthKernel_of_ne_zero d t hd ht.ne', norm_div, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    mul_comm ((t * Real.log (1 + d) : ℝ) : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

/-- The damped difference of the short and long interval kernels retains a fixed fraction
of the short width on the band 1 ≤ t*d ≤ 2. -/
theorem damped_paired_perron_band_lower {d b t η : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hb : 16 * d ≤ b)
    (ht1 : 1 ≤ t * d) (ht2 : t * d ≤ 2) (hηt : η * t ≤ 1 / 2) :
    d / 16 ≤ Real.exp (-η * t) *
      ‖perronWidthKernel d t - ((d / b : ℝ) : ℂ) * perronWidthKernel b t‖ := by
  have ht : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans_le ht1) hd.le
  have hb0 : 0 < b := by linarith
  have hloglo : d / 2 ≤ Real.log (1 + d) := by
    have hx : 0 < 1+d := by positivity
    have h := Real.one_sub_inv_le_log_of_pos hx
    have hhalf : d / 2 ≤ d / (1 + d) := by
      apply (le_div_iff₀ hx).mpr
      nlinarith [mul_le_mul_of_nonneg_left hd1 hd.le]
    have heq : d / (1 + d) = 1 - (1+d)⁻¹ := by field_simp; ring
    exact hhalf.trans (heq ▸ h)
  have hloghi : Real.log (1+d) ≤ d := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+d)]
  let v := t * Real.log (1+d) / 2
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg ht.le (Real.log_nonneg (by linarith))) (by norm_num)
  have hv1 : v ≤ 1 := by dsimp [v]; nlinarith [mul_le_mul_of_nonneg_left hloghi ht.le]
  have hπ : (1/2:ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hsin : v / 2 ≤ Real.sin v := by
    have h := Real.mul_le_sin hv0 (by linarith [Real.pi_gt_three])
    linarith [mul_le_mul_of_nonneg_right hπ hv0]
  have hshort : d / 4 ≤ ‖perronWidthKernel d t‖ := by
    rw [width_norm d t hd.le ht, le_div_iff₀ ht]
    change _ ≤ |2 * Real.sin v|
    have hl := mul_le_mul_of_nonneg_left hloglo ht.le
    dsimp only [v] at hsin
    nlinarith [le_abs_self (2 * Real.sin (t * Real.log (1+d) / 2))]
  have hlong : ‖perronWidthKernel b t‖ ≤ 2 / t := by
    rw [width_norm b t hb0.le ht]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [abs_mul]
    nlinarith [Real.abs_sin_le_one (t * Real.log (1+b) / 2), abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hlong' : ‖((d / b : ℝ) : ℂ) * perronWidthKernel b t‖ ≤ d / 8 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd.le hb0.le)]
    have h1 : d / b ≤ 1/16 := (div_le_iff₀ hb0).mpr (by linarith)
    have h2 : 2 / t ≤ 2*d := (div_le_iff₀ ht).mpr (by nlinarith)
    nlinarith [mul_le_mul h1 (hlong.trans h2) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/16)]
  have hdiff : d/8 ≤ ‖perronWidthKernel d t - ((d/b:ℝ):ℂ) * perronWidthKernel b t‖ := by
    linarith [norm_sub_norm_le (perronWidthKernel d t) (((d/b:ℝ):ℂ)*perronWidthKernel b t)]
  have hexp : 1/2 ≤ Real.exp (-η*t) := by linarith [Real.add_one_le_exp (-η*t)]
  nlinarith only [mul_le_mul hexp hdiff (by positivity : 0 ≤ d/8) (by positivity : 0 ≤ Real.exp (-η*t))]

#print axioms damped_paired_perron_band_lower

end Andrica.Tasks.A1_11b
