import Andrica.PairedPerronKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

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

/-- Exponentially damped Fourier approximation of the interval with logarithmic endpoints. -/
noncomputable def dampedPerronInterval (η T u v : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..T, ∫ z in u..v, Real.exp (-η*t) * Real.cos (z*t)) / Real.pi

/-- Finite, half-open interval inversion with an explicit debit at either endpoint. -/
theorem dampedPerronInterval_error (η T u v : ℝ) (hη : 0 < η) (hT : 0 ≤ T) (huv : u ≤ v) :
    |(if u < 0 ∧ 0 ≤ v then (1:ℝ) else 0) - dampedPerronInterval η T u v| ≤
      perronEndpointCharge η u + perronEndpointCharge η v +
        (v-u) * Real.exp (-η*T) / (Real.pi*η) := by
  let f (z t : ℝ) := Real.exp (-η*t) * Real.cos (z*t)
  let g (z : ℝ) := η/(η^2+z^2)
  let cdf (z : ℝ) := 1/2 + Real.arctan (z/η)/Real.pi
  have hfc : Continuous (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
  have hrc : Continuous (Function.uncurry (fun t z ↦ f z t)) := by
    unfold f Function.uncurry; fun_prop
  have hgc : Continuous g := by
    apply continuous_const.div (continuous_const.add (continuous_id.pow 2))
    intro z
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (sq_nonneg z)).ne'
  have hpc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hfc 0 T
  have hswap : (∫ t in (0:ℝ)..T, ∫ z in u..v, f z t) =
      ∫ z in u..v, ∫ t in (0:ℝ)..T, f z t := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    exact (hrc.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hint : |(∫ z in u..v, ∫ t in (0:ℝ)..T, f z t) - ∫ z in u..v, g z| ≤
      (v-u)*(Real.exp (-η*T)/η) := by
    rw [← intervalIntegral.integral_sub (hpc.intervalIntegrable ..) (hgc.intervalIntegrable ..)]
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (a := u) (b := v)
      (f := fun z ↦ (∫ t in (0:ℝ)..T, f z t) - g z)
      (g := fun _ ↦ Real.exp (-η*T)/η) huv
      (Filter.Eventually.of_forall fun z _ ↦ by
        simpa only [Real.norm_eq_abs, f, g] using perronDampedCosine_error η T z hη hT)
      (continuous_const.intervalIntegrable ..)
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] using h
  have hFourier : |cdf v - cdf u - dampedPerronInterval η T u v| ≤
      (v-u)*Real.exp (-η*T)/(Real.pi*η) := by
    have hg : (∫ z in u..v, g z) = _ := perronCauchy_interval η u v hη
    rw [hg, abs_sub_comm] at hint
    have hval : cdf v - cdf u - dampedPerronInterval η T u v =
        ((Real.arctan (v/η) - Real.arctan (u/η)) -
          (∫ z in u..v, ∫ t in (0:ℝ)..T, f z t))/Real.pi := by
      unfold cdf dampedPerronInterval
      change _ - (∫ t in (0:ℝ)..T, ∫ z in u..v, f z t)/_ = _
      rw [hswap]
      ring
    rw [hval, abs_div, abs_of_pos Real.pi_pos]
    exact (div_le_div_of_nonneg_right hint Real.pi_pos.le).trans_eq (by ring)
  have hstep : (if u < 0 ∧ 0 ≤ v then (1:ℝ) else 0) = perronStep v - perronStep u := by
    by_cases hu : 0 ≤ u
    · simp [perronStep,hu,hu.trans huv,not_lt_of_ge hu]
    · by_cases hv : 0 ≤ v <;> simp [perronStep,hu,hv,lt_of_not_ge hu]
  rw [hstep]
  calc
    _ = |((perronStep v - cdf v) - (perronStep u - cdf u)) +
        (cdf v - cdf u - dampedPerronInterval η T u v)| := by congr 1; ring
    _ ≤ |perronStep v - cdf v| + |perronStep u - cdf u| +
        |cdf v - cdf u - dampedPerronInterval η T u v| :=
      (abs_add_le ..).trans (add_le_add_left (abs_sub ..) _)
    _ ≤ _ := by
      have hu : |perronStep u - cdf u| ≤ perronEndpointCharge η u :=
        perronStep_sub_cauchy_le η u hη
      have hv : |perronStep v - cdf v| ≤ perronEndpointCharge η v :=
        perronStep_sub_cauchy_le η v hη
      linarith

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
