import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Andrica

/-- The endpoint contribution to a finite exponentially damped cosine integral. -/
theorem perronDampedCosine_error (η T z : ℝ) (hη : 0 < η) (hT : 0 ≤ T) :
    |(∫ t in (0:ℝ)..T, Real.exp (-η*t) * Real.cos (z*t)) - η/(η^2+z^2)| ≤
      Real.exp (-η*T)/η := by
  let c : ℂ := ⟨-η,z⟩
  have hnorm : η ≤ ‖c‖ := by
    simpa [c, abs_of_pos hη] using Complex.abs_re_le_norm c
  have hc : c ≠ 0 := norm_pos_iff.mp (hη.trans_le hnorm)
  have hconst : c⁻¹.re = -(η/(η^2+z^2)) := by
    simp [Complex.inv_re, c, Complex.normSq_mk, sq]
    ring
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (c * t)) := by fun_prop
  have hint : (∫ t in (0:ℝ)..T, Real.exp (-η*t) * Real.cos (z*t)) =
      (Complex.exp (c*T)/c).re - c⁻¹.re := by
    calc
      _ = ∫ t in (0:ℝ)..T, Complex.reCLM (Complex.exp (c*t)) := by
        apply intervalIntegral.integral_congr
        intro t _
        change _ = (Complex.exp (c*t)).re
        rw [Complex.exp_re, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
      _ = (∫ t in (0:ℝ)..T, Complex.exp (c*t)).re :=
        Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 T)
      _ = _ := by rw [integral_exp_mul_complex hc]; simp [sub_div]
  rw [hint, hconst, sub_neg_eq_add, add_sub_cancel_right]
  calc
    _ ≤ ‖Complex.exp (c*T)/c‖ := Complex.abs_re_le_norm _
    _ = Real.exp (-η*T)/‖c‖ := by rw [norm_div, Complex.norm_exp, Complex.re_mul_ofReal]
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le hη hnorm

end Andrica
