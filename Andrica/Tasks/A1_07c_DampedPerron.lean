import Andrica.Tasks.A1_07a_DampedCosine
import Andrica.Tasks.A1_07b_CauchyEndpoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Andrica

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

end Andrica
