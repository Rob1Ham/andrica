import Andrica.LogDerivBounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.Floor

/-!
# Track F — Euler–Maclaurin Analytic Continuation & GRH Vertical `logDeriv` Bounds (`T35`)

Establishes explicit vertical growth and non-vanishing bounds on `entireL (1 : DirichletCharacter ℂ 1)`
without Stirling's formula or Gamma asymptotics, discharging vertical `logDeriv` bounds directly from
`[Fact DirichletLNonvanishingRightOfHalf]`:
1. `entireL_one_eq_euler_maclaurin`: Analytic continuation
   `entireL 1 s = s - s * (s - 1) * ∫ t in Set.Ioi 1, fract(t) * t^{-(s+1)}` across all `0 < s.re`.
2. `norm_entireL_one_le_of_re_pos`: Explicit quadratic growth `‖entireL 1 s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re`.
3. `one_fourth_le_norm_entireL_one_two_add_im`: Elementary telescoping lower bound
   `1 / 4 ≤ ‖entireL 1 (2 + t * I)‖` along `Re s = 2`.
4. `norm_logDeriv_entireL_one_le_of_grh`: Composes with `norm_logDeriv_entireL_le_of_grh_upper`
   (`T33d`) on `Metric.ball (2 + t * I) (3 / 2)` to prove
   `‖logDeriv (entireL 1) (σ + t * I)‖ ≤ (48 / δ ^ 2) * log (|t| + 4)` for `σ ∈ [1 / 2 + δ, 2]`.
-/

namespace Andrica

set_option linter.concreteInstances false

private noncomputable def fractCpowIntegrand (s : ℂ) (t : ℝ) : ℂ :=
  ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

private lemma aestronglyMeasurable_fractCpowIntegrand (s : ℂ) :
    MeasureTheory.AEStronglyMeasurable (fractCpowIntegrand s)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have h1 : Measurable (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_fract
  have h2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    intro t ht
    have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hmem : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht_pos)
    exact ((continuousAt_cpow_const hmem).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)

private lemma integrableOn_fractCpowIntegrand {s : ℂ} (hs : 0 < s.re) :
    MeasureTheory.IntegrableOn (fractCpowIntegrand s) (Set.Ioi (1 : ℝ)) := by
  have hdom : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hdom.mono' (aestronglyMeasurable_fractCpowIntegrand s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have hfract : |Int.fract t| ≤ 1 := by
    rw [abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  calc ‖fractCpowIntegrand s t‖
      = ‖((Int.fract t : ℝ) : ℂ)‖ * ‖(t : ℂ) ^ (-(s + 1))‖ := norm_mul _ _
    _ = |Int.fract t| * t ^ (-(s.re + 1)) := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp
    _ ≤ 1 * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right hfract (Real.rpow_nonneg ht_pos.le _)
    _ = t ^ (-(s.re + 1)) := one_mul _

private lemma analyticOnNhd_fractCpowIntegral :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ∫ t : ℝ in Set.Ioi (1 : ℝ), fractCpowIntegrand s t)
      {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | (0 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s₀ hs₀ ↦ ?_) hopen
  have hs₀_pos : 0 < s₀.re := hs₀
  let σ₀ : ℝ := s₀.re / 2
  have hσ₀ : 0 < σ₀ := half_pos hs₀_pos
  let U : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_nhds : U ∈ nhds s₀ := hU_open.mem_nhds (by change σ₀ < s₀.re; dsimp [σ₀]; linarith)
  let μ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    -((Int.fract t : ℝ) : ℂ) * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ))
  have hF_meas : ∀ᶠ s in nhds s₀, MeasureTheory.AEStronglyMeasurable (fractCpowIntegrand s) μ :=
    Filter.Eventually.of_forall aestronglyMeasurable_fractCpowIntegrand
  have hF_int : MeasureTheory.Integrable (fractCpowIntegrand s₀) μ :=
    integrableOn_fractCpowIntegrand hs₀_pos
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s₀) μ := by
    have hlog : ContinuousOn (fun t : ℝ ↦ Complex.log (t : ℂ)) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht
      have hne : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht_pos)
      exact ((continuousAt_clog hne).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-(s₀ + 1))) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht
      have hne : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht_pos)
      exact ((continuousAt_cpow_const hne).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have h1 : Measurable (fun t : ℝ ↦ -((Int.fract t : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fract).neg
    exact h1.aestronglyMeasurable.mul ((hpow.mul hlog).aestronglyMeasurable measurableSet_Ioi)
  let bound : ℝ → ℝ := fun t ↦ (2 / σ₀) * t ^ (-(1 + σ₀ / 2))
  have hbound_int : MeasureTheory.Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 / σ₀)
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ U, ‖F' s t‖ ≤ bound t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have hfract : |Int.fract t| ≤ 1 := by
      rw [abs_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
    have hlog_eq : Complex.log (t : ℂ) = (Real.log t : ℂ) :=
      (Complex.ofReal_log ht_pos.le).symm
    have hlog_bound : Real.log t ≤ (2 / σ₀) * t ^ (σ₀ / 2) := by
      have hpow_pos : 0 < t ^ (σ₀ / 2) := Real.rpow_pos_of_pos ht_pos _
      have h1 := Real.log_le_sub_one_of_pos hpow_pos
      rw [Real.log_rpow ht_pos] at h1
      have h2 : (σ₀ / 2) * Real.log t ≤ t ^ (σ₀ / 2) := by linarith
      have hσ_half : 0 < σ₀ / 2 := half_pos hσ₀
      calc Real.log t = ((σ₀ / 2) * Real.log t) / (σ₀ / 2) := by
            field_simp [hσ_half.ne']
        _ ≤ t ^ (σ₀ / 2) / (σ₀ / 2) := div_le_div_of_nonneg_right h2 hσ_half.le
        _ = (2 / σ₀) * t ^ (σ₀ / 2) := by ring
    have hs_re : σ₀ < s.re := hs
    have hpow_bound : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hnorm : ‖F' s t‖ = |Int.fract t| * (t ^ (-(s.re + 1)) * Real.log t) := by
      simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hlog_eq,
        Complex.neg_re, Complex.add_re, Complex.one_re]
      rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
    rw [hnorm]
    calc |Int.fract t| * (t ^ (-(s.re + 1)) * Real.log t)
        ≤ 1 * (t ^ (-(σ₀ + 1)) * ((2 / σ₀) * t ^ (σ₀ / 2))) := by
          refine mul_le_mul hfract
            (mul_le_mul hpow_bound hlog_bound (Real.log_nonneg ht1.le)
              (Real.rpow_nonneg ht_pos.le _))
            (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.log_nonneg ht1.le))
            zero_le_one
      _ = (2 / σ₀) * (t ^ (-(σ₀ + 1)) * t ^ (σ₀ / 2)) := by ring
      _ = (2 / σ₀) * t ^ (-(1 + σ₀ / 2)) := by
          rw [← Real.rpow_add ht_pos]
          congr 2
          ring
  have h_diff : ∀ᵐ t ∂μ, ∀ s ∈ U, HasDerivAt (fractCpowIntegrand · t) (F' s t) s := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s _
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have htc_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hexp : HasDerivAt (fun z : ℂ ↦ -(z + 1)) (-1) s :=
      ((hasDerivAt_id s).add_const 1).neg
    have hcpow := (hexp.const_cpow (Or.inl htc_ne)).const_mul ((Int.fract t : ℝ) : ℂ)
    have hF' : F' s t = ((Int.fract t : ℝ) : ℂ) * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) := by
      dsimp [F']
      ring
    rw [hF']
    exact hcpow
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU_nhds hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma entireL_one_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    entireL (1 : DirichletCharacter ℂ 1) s =
      s - s * (s - 1) * ∫ t : ℝ in Set.Ioi (1 : ℝ), fractCpowIntegrand s t := by
  have hs1 : s ≠ 1 := by
    intro h
    subst h
    norm_num at hs
  have hs0 : s ≠ 0 := by
    intro h
    subst h
    norm_num at hs
  have hs_pos : 0 < s.re := lt_trans zero_lt_one hs
  have hL : entireL (1 : DirichletCharacter ℂ 1) s = (s - 1) * riemannZeta s := by
    unfold entireL
    simp only [↓reduceIte, DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne hs1]
    dsimp [DirichletCharacter.LFunctionTrivChar]
    rw [DirichletCharacter.LFunction_modOne_eq]
  have hzeta_eq_LSeries : riemannZeta s = LSeries (fun _ : ℕ ↦ ((1 : ℝ) : ℂ)) s := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    unfold LSeries
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, hs0]
    · simp [LSeries.term, hn]
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with n
    simp [Real.rpow_one, Finset.sum_const, Nat.card_Icc]
  have hAbel := LSeries_eq_mul_integral_of_nonneg (fun _ : ℕ ↦ (1 : ℝ)) zero_le_one hs hO
    (fun _ ↦ zero_le_one)
  have hzeta_int : riemannZeta s =
      s * ∫ t : ℝ in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [hzeta_eq_LSeries, hAbel]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [Finset.sum_const, Nat.card_Icc]
  have hint1 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one
  have hint2 : MeasureTheory.IntegrableOn (fractCpowIntegrand s) (Set.Ioi (1 : ℝ)) :=
    integrableOn_fractCpowIntegrand hs_pos
  have hsplit : (∫ t : ℝ in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (∫ t : ℝ in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s)) -
        ∫ t : ℝ in Set.Ioi (1 : ℝ), fractCpowIntegrand s t := by
    rw [← MeasureTheory.integral_sub hint1 hint2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have htc_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hfloor : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
      have := Int.natCast_floor_eq_floor ht_pos.le
      have hsub := Int.self_sub_fract t
      have hcast : ((⌊t⌋₊ : ℤ) : ℝ) = (⌊t⌋ : ℝ) := by exact_mod_cast this
      linarith [show ((⌊t⌋₊ : ℤ) : ℝ) = (⌊t⌋₊ : ℝ) by rfl]
    have hcpow : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      calc (t : ℂ) * (t : ℂ) ^ (-(s + 1))
          = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
        _ = (t : ℂ) ^ ((1 : ℂ) + -(s + 1)) := (Complex.cpow_add _ _ htc_ne).symm
        _ = (t : ℂ) ^ (-s) := by ring_nf
    calc ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
        = ((t - Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [hfloor]
      _ = ((t : ℂ) - ((Int.fract t : ℝ) : ℂ)) * (t : ℂ) ^ (-(s + 1)) := by push_cast; rfl
      _ = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) - fractCpowIntegrand s t := by
          unfold fractCpowIntegrand; ring
      _ = (t : ℂ) ^ (-s) - fractCpowIntegrand s t := by rw [hcpow]
  have hcpow_int : (∫ t : ℝ in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have h1s : -s + 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [eq_comm, div_eq_div_iff hs1' h1s]
    ring
  rw [hL, hzeta_int, hsplit, hcpow_int]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1']

/-- **T35a (Euler–Maclaurin Analytic Continuation of `entireL 1` to `0 < s.re`)**:
For every complex `s` in the right half-plane `0 < s.re`,
`entireL (1 : DirichletCharacter ℂ 1) s = s - s * (s - 1) * ∫ t : ℝ in Set.Ioi 1, ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))`. -/
theorem entireL_one_eq_euler_maclaurin {s : ℂ} (hs : 0 < s.re) :
    entireL (1 : DirichletCharacter ℂ 1) s =
      s - s * (s - 1) *
        ∫ t : ℝ in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let f : ℂ → ℂ := entireL (1 : DirichletCharacter ℂ 1)
  let g : ℂ → ℂ := fun z ↦
    z - z * (z - 1) * ∫ t : ℝ in Set.Ioi (1 : ℝ), fractCpowIntegrand z t
  have hf : AnalyticOnNhd ℂ f U := analyticOnNhd_entireL 1 U
  have hg : AnalyticOnNhd ℂ g U := by
    refine analyticOnNhd_id.sub
      ((analyticOnNhd_id.mul (analyticOnNhd_id.sub analyticOnNhd_const)).mul
        analyticOnNhd_fractCpowIntegral)
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by change (0 : ℝ) < (2 : ℂ).re; simp
  have hev : f =ᶠ[nhds (2 : ℂ)] g := by
    have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by change (1 : ℝ) < (2 : ℂ).re; simp)] with z hz
    exact entireL_one_eq_of_one_lt_re hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hU_pre h2 hev hs

/-- **T35b (Explicit Vertical Polynomial Growth of `entireL 1` on `0 < s.re` & `1 / 2 ≤ s.re`)**:
For every `s : ℂ` with `0 < s.re`, `‖entireL (1 : DirichletCharacter ℂ 1) s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re`
(hence `≤ ‖s‖ + 2 * ‖s‖ * ‖s - 1‖` on `1 / 2 ≤ s.re`). -/
theorem norm_entireL_one_le_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖entireL (1 : DirichletCharacter ℂ 1) s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [entireL_one_eq_euler_maclaurin hs]
  have hint_bound :
      ‖∫ t : ℝ in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
        1 / s.re := by
    have hint_le :
        ‖∫ t : ℝ in Set.Ioi (1 : ℝ), fractCpowIntegrand s t‖ ≤
          ∫ t : ℝ in Set.Ioi (1 : ℝ), ‖fractCpowIntegrand s t‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have hint_dom :
        ∫ t : ℝ in Set.Ioi (1 : ℝ), ‖fractCpowIntegrand s t‖ ≤
          ∫ t : ℝ in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_fractCpowIntegrand hs).norm
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
        measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have hfract : |Int.fract t| ≤ 1 := by
        rw [abs_of_nonneg (Int.fract_nonneg t)]
        exact (Int.fract_lt_one t).le
      calc ‖fractCpowIntegrand s t‖
          = |Int.fract t| * t ^ (-(s.re + 1)) := by
              simp [fractCpowIntegrand, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        _ ≤ 1 * t ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right hfract (Real.rpow_nonneg ht_pos.le _)
        _ = t ^ (-(s.re + 1)) := one_mul _
    have hrpow_val : (∫ t : ℝ in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1))) = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      simp only [Real.one_rpow]
      have hs_ne : s.re ≠ 0 := hs.ne'
      field_simp [hs_ne]
      ring
    exact hint_le.trans (hint_dom.trans_eq hrpow_val)
  calc ‖s - s * (s - 1) * ∫ t : ℝ in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ + ‖s * (s - 1) * ∫ t : ℝ in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
        norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ *
          ‖∫ t : ℝ in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * (1 / s.re) := by
        gcongr
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by ring

/-- **T35c (Uniform Lower Bound on `entireL 1` Along `Re s = 2`)**:
For every `t : ℝ`, `1 / 4 ≤ ‖entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)‖`
(via telescoping `∑_{n ≥ 2} n^{-2} ≤ 1/4 + ∑_{k ≥ 2} (1/k - 1/(k+1)) = 3/4`). -/
theorem one_fourth_le_norm_entireL_one_two_add_im (t : ℝ) :
    (1 / 4 : ℝ) ≤
      ‖entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 2 := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have := congr_arg Complex.re h
    simp [s] at this
  have hL : entireL (1 : DirichletCharacter ℂ 1) s = (s - 1) * riemannZeta s := by
    unfold entireL
    simp only [↓reduceIte, DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne hs1]
    dsimp [DirichletCharacter.LFunctionTrivChar]
    rw [DirichletCharacter.LFunction_modOne_eq]
  have hs_sub_one_ge : (1 : ℝ) ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = 1 := by simp [s]; norm_num
    have h1 := Complex.abs_re_le_norm (s - 1)
    rw [hre, abs_one] at h1
    exact h1
  let f : ℕ → ℂ := fun n ↦ 1 / (n + 1 : ℂ) ^ s
  have hsumm_norm : Summable (fun n : ℕ ↦ ‖f n‖) := by
    have hcongr : (fun n : ℕ ↦ ‖f n‖) = fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (2 : ℝ) := by
      ext n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [f, one_div, norm_inv]
      rw [show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hs_re, abs_of_pos hn_pos]
    rw [hcongr]
    exact (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  have hsumm : Summable f := hsumm_norm.of_norm
  have hzeta_eq : riemannZeta s = 1 + (f 1 + ∑' k : ℕ, f (k + 2)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith [hs_re])]
    change (∑' n : ℕ, f n) = 1 + (f 1 + ∑' k : ℕ, f (k + 2))
    rw [hsumm.tsum_eq_zero_add]
    have hsumm1 : Summable (fun b : ℕ ↦ f (b + 1)) :=
      hsumm.comp_injective (add_left_injective 1)
    rw [hsumm1.tsum_eq_zero_add]
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0]
  have hsumm_tail_norm : Summable (fun k : ℕ ↦ ‖f (k + 2)‖) :=
    hsumm_norm.comp_injective (add_left_injective 2)
  let g : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)
  have hg_hasSum : HasSum g (1 / 2 : ℝ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum_N : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k = 1 / 2 - 1 / ((N : ℝ) + 2) := by
        intro N
        have ht := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) N
        convert ht using 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [g]
          ring_nf
        · simp
      simp_rw [hsum_N]
      have hlim : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
        exact tendsto_inv_atTop_zero.comp
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa [one_div] using tendsto_const_nhds.sub hlim
    · intro k
      dsimp [g]
      rw [sub_nonneg]
      gcongr
      linarith
  have htail_le : ∑' k : ℕ, ‖f (k + 2)‖ ≤ 1 / 2 := by
    calc ∑' k : ℕ, ‖f (k + 2)‖
        ≤ ∑' k : ℕ, g k := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumm_tail_norm hg_hasSum.summable
          have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
          have hnorm : ‖f (k + 2)‖ = 1 / ((k : ℝ) + 3) ^ 2 := by
            simp only [f, one_div, norm_inv]
            rw [show ((k + 2 : ℕ) + 1 : ℂ) = (((k : ℝ) + 3 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, hs_re]
            norm_cast
          rw [hnorm]
          dsimp [g]
          have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have h2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
          rw [div_sub_div _ _ h1.ne' h2.ne']
          have hnum : 1 * ((k : ℝ) + 3) - ((k : ℝ) + 2) * 1 = 1 := by ring
          rw [hnum, one_div, div_eq_mul_inv, one_mul, inv_le_inv₀ (by positivity) (by positivity)]
          nlinarith
      _ = 1 / 2 := hg_hasSum.tsum_eq
  have hf1_norm : ‖f 1‖ = 1 / 4 := by
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    simp only [f, one_div, norm_inv]
    rw [show ((1 : ℕ) + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos h2_pos, hs_re]
    norm_num
  have htsum_tail : ‖∑' k : ℕ, f (k + 2)‖ ≤ ∑' k : ℕ, ‖f (k + 2)‖ :=
    norm_tsum_le_tsum_norm (f := fun k ↦ f (k + 2)) hsumm_tail_norm
  have hsub_le : ‖riemannZeta s - 1‖ ≤ 3 / 4 := by
    rw [hzeta_eq, add_sub_cancel_left]
    calc ‖f 1 + ∑' k : ℕ, f (k + 2)‖
        ≤ ‖f 1‖ + ‖∑' k : ℕ, f (k + 2)‖ := norm_add_le _ _
      _ ≤ ‖f 1‖ + ∑' k : ℕ, ‖f (k + 2)‖ := add_le_add le_rfl htsum_tail
      _ ≤ 1 / 4 + 1 / 2 := add_le_add hf1_norm.le htail_le
      _ = 3 / 4 := by norm_num
  have hzeta_ge : (1 / 4 : ℝ) ≤ ‖riemannZeta s‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖riemannZeta s‖ ≤ ‖(1 : ℂ) - riemannZeta s‖ :=
      norm_sub_norm_le _ _
    rw [norm_one, norm_sub_rev] at htri
    linarith
  calc (1 / 4 : ℝ) = 1 * (1 / 4) := by norm_num
    _ ≤ ‖s - 1‖ * ‖riemannZeta s‖ :=
        mul_le_mul hs_sub_one_ge hzeta_ge (by norm_num) (norm_nonneg _)
    _ = ‖(s - 1) * riemannZeta s‖ := (norm_mul _ _).symm
    _ = ‖entireL (1 : DirichletCharacter ℂ 1) s‖ := by rw [hL]

/-- **T35d (Bridge-Free GRH Vertical `logDeriv (entireL 1)` Bound)**:
Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`), for every `0 < δ ≤ 3 / 2`,
every `σ ∈ [1 / 2 + δ, 2]`, and every `t : ℝ`, applying `norm_logDeriv_entireL_le_of_grh_upper`
(`T33d`) on `Metric.ball (2 + t * I) (3 / 2)` with inner radius `r = 3 / 2 - δ` yields
`‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ (48 / δ ^ 2) * Real.log (|t| + 4)`. -/
theorem norm_logDeriv_entireL_one_le_of_grh [Fact DirichletLNonvanishingRightOfHalf]
    {δ σ : ℝ} (t : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 3 / 2)
    (hσ1 : 1 / 2 + δ ≤ σ) (hσ2 : σ ≤ 2) :
    ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (48 / δ ^ 2) * Real.log (|t| + 4) := by
  let c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let R : ℝ := 3 / 2
  let r : ℝ := 3 / 2 - δ
  let M : ℝ := 3 * (|t| + 4) ^ 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r, R]; linarith
  have hc : 1 / 2 + R ≤ c.re := by simp [c, R]; norm_num
  have hz : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : z - c = ((σ - 2 : ℝ) : ℂ) := by
      dsimp [z, c]
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp [r]
    constructor <;> linarith
  have hM : ∀ w ∈ Metric.ball c R, ‖entireL (1 : DirichletCharacter ℂ 1) w‖ ≤ M := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_re : 1 / 2 < w.re := by
      have h1 := Complex.abs_re_le_norm (w - c)
      have h2 : (w - c).re = w.re - 2 := by simp [c]
      rw [h2] at h1
      have hlt : |w.re - 2| < 3 / 2 := h1.trans_lt hw
      linarith [(abs_lt.mp hlt).1]
    have hw_pos : 0 < w.re := by linarith
    have hc_norm : ‖c‖ ≤ |t| + 2 := by
      calc ‖(2 : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 2 + |t| := by simp
        _ = |t| + 2 := by ring
    have hw_norm : ‖w‖ ≤ |t| + 4 := by
      calc ‖w‖ = ‖c + (w - c)‖ := by ring_nf
        _ ≤ ‖c‖ + ‖w - c‖ := norm_add_le _ _
        _ ≤ (|t| + 2) + 3 / 2 := add_le_add hc_norm hw.le
        _ ≤ |t| + 4 := by linarith
    have hc1_norm : ‖c - 1‖ ≤ |t| + 1 := by
      have heq : c - 1 = (1 : ℂ) + (t : ℂ) * Complex.I := by dsimp [c]; ring
      rw [heq]
      calc ‖(1 : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 + |t| := by simp
        _ = |t| + 1 := by ring
    have hw1_norm : ‖w - 1‖ ≤ |t| + 4 := by
      calc ‖w - 1‖ = ‖(c - 1) + (w - c)‖ := by ring_nf
        _ ≤ ‖c - 1‖ + ‖w - c‖ := norm_add_le _ _
        _ ≤ (|t| + 1) + 3 / 2 := add_le_add hc1_norm hw.le
        _ ≤ |t| + 4 := by linarith
    have ht4_ge : (4 : ℝ) ≤ |t| + 4 := by linarith [abs_nonneg t]
    have hsq_ge : |t| + 4 ≤ (|t| + 4) ^ 2 := by nlinarith
    have hinv_le : 1 / w.re ≤ 2 := by
      rw [div_le_iff₀ hw_pos]
      linarith
    calc ‖entireL (1 : DirichletCharacter ℂ 1) w‖
        ≤ ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re := norm_entireL_one_le_of_re_pos hw_pos
      _ = ‖w‖ + ‖w‖ * ‖w - 1‖ * (1 / w.re) := by ring
      _ ≤ (|t| + 4) + (|t| + 4) * (|t| + 4) * 2 := by
          gcongr
      _ = (|t| + 4) + 2 * (|t| + 4) ^ 2 := by ring
      _ ≤ (|t| + 4) ^ 2 + 2 * (|t| + 4) ^ 2 := by linarith
      _ = M := by dsimp [M]; ring
  have hmain := norm_logDeriv_entireL_le_of_grh_upper (1 : DirichletCharacter ℂ 1)
    hr hrR hc hM hz
  have hlow : (1 / 4 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) c‖ :=
    one_fourth_le_norm_entireL_one_two_add_im t
  have hc_pos : 0 < ‖entireL (1 : DirichletCharacter ℂ 1) c‖ := by linarith
  have ht4_ge : (4 : ℝ) ≤ |t| + 4 := by linarith [abs_nonneg t]
  have hlog_le : Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) ≤
      4 * Real.log (|t| + 4) := by
    have hratio : M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖ ≤ (|t| + 4) ^ 4 := by
      have hM_nonneg : 0 ≤ M := by positivity
      have h16 : (16 : ℝ) ≤ (|t| + 4) ^ 2 := by nlinarith
      calc M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖
          ≤ M / (1 / 4) := div_le_div_of_nonneg_left hM_nonneg (by norm_num) hlow
        _ = 12 * (|t| + 4) ^ 2 := by dsimp [M]; ring
        _ ≤ (|t| + 4) ^ 2 * (|t| + 4) ^ 2 := by
            have hsq_nonneg : 0 ≤ (|t| + 4) ^ 2 := sq_nonneg _
            nlinarith
        _ = (|t| + 4) ^ 4 := by ring
    have hlog1 : Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) ≤
        Real.log ((|t| + 4) ^ 4) :=
      Real.log_le_log (div_pos (by positivity) hc_pos) hratio
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog1
  have hlog_nonneg : 0 ≤ Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) := by
    refine Real.log_nonneg ((one_le_div hc_pos).mpr ?_)
    exact hM c (Metric.mem_ball_self (by dsimp [R]; norm_num))
  have hfac_le : 4 * (R + r) / (R - r) ^ 2 ≤ 12 / δ ^ 2 := by
    have hRr_eq : R - r = δ := by dsimp [R, r]; ring
    rw [hRr_eq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg δ)
    dsimp [R, r]
    linarith
  calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) z‖
      ≤ 4 * (R + r) / (R - r) ^ 2 * Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) :=
        hmain
    _ ≤ (12 / δ ^ 2) * (4 * Real.log (|t| + 4)) :=
        mul_le_mul hfac_le hlog_le hlog_nonneg (by positivity)
    _ = (48 / δ ^ 2) * Real.log (|t| + 4) := by ring

end Andrica
