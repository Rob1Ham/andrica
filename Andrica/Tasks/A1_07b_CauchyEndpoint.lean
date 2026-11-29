import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Andrica

/-- The step with its endpoint included. -/
noncomputable def perronStep (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

/-- The endpoint error allowed at smoothing scale η. -/
noncomputable def perronEndpointCharge (η z : ℝ) : ℝ :=
  if z = 0 then 1/2 else min (1/2) (η / (Real.pi * |z|))

private theorem cauchy_positive_tail (η z : ℝ) (hη : 0 < η) (hz : 0 < z) :
    |1/2 - Real.arctan (z/η) / Real.pi| ≤ min (1/2) (η / (Real.pi * z)) := by
  have hinv : Real.arctan (η/z) = Real.pi/2 - Real.arctan (z/η) := by
    simpa using Real.arctan_inv_of_pos (div_pos hz hη)
  have hid : 1/2 - Real.arctan (z/η)/Real.pi = Real.arctan (η/z)/Real.pi := by
    rw [hinv]
    field_simp
  rw [hid, abs_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr (div_nonneg hη.le hz.le))
    Real.pi_pos.le)]
  refine le_min ((div_le_iff₀ Real.pi_pos).mpr ?_) ?_
  · linarith [Real.arctan_lt_pi_div_two (η/z)]
  · calc
      _ ≤ (η/z)/Real.pi :=
        div_le_div_of_nonneg_right (Real.arctan_le_self (div_nonneg hη.le hz.le)) Real.pi_pos.le
      _ = η / (Real.pi * z) := by ring

theorem perronStep_sub_cauchy_le (η z : ℝ) (hη : 0 < η) :
    |perronStep z - (1/2 + Real.arctan (z/η)/Real.pi)| ≤ perronEndpointCharge η z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp only [perronStep, ite_eq_right hz.not_ge, zero_sub, abs_neg, perronEndpointCharge,
      ite_eq_right hz.ne, abs_of_neg hz]
    simpa only [neg_div, Real.arctan_neg, sub_neg_eq_add] using
      cauchy_positive_tail η (-z) hη (neg_pos.mpr hz)
  · norm_num [perronStep, perronEndpointCharge]
  · simp only [perronStep, ite_eq_left hz.le, perronEndpointCharge, ite_eq_right hz.ne',
      abs_of_pos hz]
    convert cauchy_positive_tail η z hη hz using 2
    ring

theorem perronCauchy_interval (η u v : ℝ) (hη : 0 < η) :
    (∫ z in u..v, η/(η^2+z^2)) = Real.arctan (v/η) - Real.arctan (u/η) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ => Real.arctan (z/η))
  · intro z _
    have hd := (Real.hasDerivAt_arctan (z/η)).comp z ((hasDerivAt_id z).div_const η)
    apply hd.congr_deriv
    field_simp [hη.ne']
  · have hc : Continuous (fun z : ℝ => η/(η^2+z^2)) :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun z => by
        change η^2 + z^2 ≠ 0
        positivity)
    exact hc.intervalIntegrable _ _

end Andrica
