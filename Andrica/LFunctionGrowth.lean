import Andrica.SmoothedPerron
import Andrica.LogDerivBounds
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Track F — Polynomial Vertical Growth of `entireL 1`, `Re s = 2` Lower Bound & Shifted `psiOne` (`T35A`)

Establishes Stirling-free vertical growth and shifted Cesàro Perron representations for `entireL 1`:
1. `norm_entireL_one_le_of_re_ge`: Euler–Maclaurin continuation bound
   `‖entireL 1 s‖ ≤ 33 * (‖s‖ + 1) ^ 2` for all `s.re ≥ 1 / 16`.
2. `half_le_norm_entireL_one_vertical_two`: Möbius inversion lower bound
   `1 / 2 ≤ ‖entireL 1 (2 + t * I)‖` across all `t : ℝ`.
3. `integrable_smoothedPerronIntegrand_vertical_of_grh`, `tendsto_intervalIntegral_smoothedPerron_of_grh`,
   and `psiOne_sub_half_sq_eq_smoothedPerron_vertical_strip_of_grh`: Vertical `L¹` integrability and exact
   contour-shifted `psiOne x - x^2 / 2` formula along every `1 / 2 < σ ≤ 2` under solved GRH.
-/

namespace Andrica

set_option linter.concreteInstances false

private lemma norm_floor_sub_le_one {t : ℝ} (ht : 0 ≤ t) :
    ‖(((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have h2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  constructor <;> linarith

private lemma norm_integral_floor_sub_mul_cpow_le {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t : ℝ in Set.Ioi (1 : ℝ),
        (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 1 / s.re := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  have h_dom : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul 1
  have h_bound : ∀ t ∈ Set.Ioi (1 : ℝ),
      ‖(((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ (1 : ℝ) * t ^ (-(s.re + 1)) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (one_pos.trans ht), Complex.neg_re,
      Complex.add_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right (norm_floor_sub_le_one (by linarith)) (by positivity)
  calc
    ‖∫ t : ℝ in Set.Ioi (1 : ℝ), (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t : ℝ in Set.Ioi (1 : ℝ), (1 : ℝ) * t ^ (-(s.re + 1)) :=
          MeasureTheory.norm_integral_le_of_norm_le h_dom
            (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi h_bound)
    _ = 1 / s.re := by
          rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt h_exp one_pos, Real.one_rpow]
          have hne : s.re ≠ 0 := hs.ne'
          have heq : -(s.re + 1) + 1 = -s.re := by ring
          rw [heq]
          field_simp [hne]

private lemma differentiableAt_integral_floor_sub_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ ∫ t : ℝ in Set.Ioi (1 : ℝ),
        (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) s := by
  let r : ℝ → ℂ := fun t ↦ (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ)
  let f : ℝ → ℂ := (Set.Ioi 1).indicator r
  have r_meas : Measurable r :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ)) |>.comp Nat.measurable_floor).sub
        measurable_id)
  have r_le : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ 1 := fun t ht ↦ norm_floor_sub_le_one (by linarith)
  have h_mellin (z : ℂ) :
      ∫ t in Set.Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1)) = mellin f (-z) := by
    rw [mellin, ← Set.inter_eq_right.2 (Set.Ioi_subset_Ioi zero_le_one),
      ← MeasureTheory.setIntegral_indicator measurableSet_Ioi]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [f, Set.indicator, mul_comm, sub_eq_add_neg, add_comm]
  have f_bound (t : ℝ) : ‖f t‖ ≤ 1 := by
    by_cases ht : 1 < t
    · simpa [f, ht] using r_le t ht
    · simp [f, ht]
  have f_loc : MeasureTheory.LocallyIntegrable f :=
    (MeasureTheory.locallyIntegrable_const (1 : ℝ)).mono
      (r_meas.indicator measurableSet_Ioi).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by simpa using f_bound t)
  have f_top : f =O[Filter.atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t ↦ by simpa using f_bound t)
  have f_bot : f =O[nhdsWithin 0 (Set.Ioi 0)] fun t : ℝ ↦ t ^ (-(-s.re - 1)) := by
    refine (Asymptotics.isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t (ht : t < 1)
    simp [f, ht.le]
  have hm_eq :
      (fun z : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1))) =
        fun z : ℂ ↦ mellin f (-z) := funext h_mellin
  rw [hm_eq]
  exact (mellin_differentiableAt_of_isBigO_rpow (f_loc.locallyIntegrableOn _) f_top
    (by simpa : (-s).re < 0) f_bot (by simp)).comp s differentiableAt_id.neg

/-- **T35A.1 (Euler–Maclaurin Vertical Upper Bound on `entireL 1` Down to `Re s = 1 / 16`)**:
For every `s : ℂ` with `1 / 16 ≤ s.re`,
`‖entireL (1 : DirichletCharacter ℂ 1) s‖ ≤ 33 * (‖s‖ + 1) ^ 2`. -/
theorem norm_entireL_one_le_of_re_ge {s : ℂ} (hs : 1 / 16 ≤ s.re) :
    ‖entireL (1 : DirichletCharacter ℂ 1) s‖ ≤ 33 * (‖s‖ + 1) ^ 2 := by
  let r : ℝ → ℂ := fun t ↦ (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ)
  let Φ : ℂ → ℂ := fun z ↦ ∫ t : ℝ in Set.Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1))
  have r_meas : Measurable r :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ)) |>.comp Nat.measurable_floor).sub
        measurable_id)
  have r_le : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ 1 := fun t ht ↦ norm_floor_sub_le_one (by linarith)
  have h_far : ∀ z : ℂ, 1 < z.re →
      entireL (1 : DirichletCharacter ℂ 1) z = z * (1 + Φ z * (z - 1)) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, Complex.one_re] at hz
      exact lt_irrefl 1 hz
    have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hL : entireL (1 : DirichletCharacter ℂ 1) z = (z - 1) * LSeries (1 : ℕ → ℂ) z := by
      simp only [entireL, ↓reduceIte]
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1]
      change (z - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z = _
      rw [DirichletCharacter.LFunction_modOne_eq, LSeries_one_eq_riemannZeta hz]
    have h_sum : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℂ)‖) =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.isBigO_of_le _ fun n ↦ ?_
      simp
    have h_exp : (-z).re < -1 := by simpa using hz
    have h_main : (1 : ℂ) / (z - 1) = ∫ t : ℝ in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-z) := by
      rw [integral_Ioi_cpow_of_lt h_exp one_pos, Complex.ofReal_one, Complex.one_cpow]
      have heq : -z + 1 = -(z - 1) := by ring
      rw [heq]
      field_simp [hz1_ne]
    have h_int_r : MeasureTheory.IntegrableOn (fun t : ℝ ↦ r t * (t : ℂ) ^ (-(z + 1))) (Set.Ioi 1) := by
      have h_exp' : -(z.re + 1) < -1 := by linarith
      refine ((integrableOn_Ioi_rpow_of_lt h_exp' one_pos).const_mul 1).mono' ?_ ?_
      · exact (r_meas.mul (by fun_prop)).aestronglyMeasurable
      · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
        rw [Set.mem_Ioi] at ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (one_pos.trans ht), Complex.neg_re,
          Complex.add_re, Complex.one_re]
        exact mul_le_mul_of_nonneg_right (r_le t ht) (by positivity)
    have h_int_main : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Set.Ioi 1) :=
      integrableOn_Ioi_cpow_of_lt h_exp one_pos
    have hLser : LSeries (1 : ℕ → ℂ) z = z * (Φ z + 1 / (z - 1)) := by
      rw [LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hz h_sum, h_main,
        ← MeasureTheory.integral_add h_int_r h_int_main]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_pos.trans ht).ne'
      have hsum_t : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = (⌊t⌋₊ : ℂ) := by
        simp [Nat.card_Icc]
      rw [hsum_t]
      simp only [r, Complex.ofReal_sub, Complex.ofReal_natCast, neg_add,
        Complex.cpow_add _ _ ht_ne, Complex.cpow_neg_one]
      field_simp [ht_ne]
      ring
    rw [hL, hLser]
    field_simp [hz1_ne]
    ring
  have h_id : Set.EqOn (entireL (1 : DirichletCharacter ℂ 1))
      (fun z ↦ z * (1 + Φ z * (z - 1))) {z : ℂ | 0 < z.re} := by
    have h_left : AnalyticOnNhd ℂ (entireL (1 : DirichletCharacter ℂ 1)) {z : ℂ | 0 < z.re} :=
      analyticOnNhd_entireL 1 _
    have h_right : AnalyticOnNhd ℂ (fun z ↦ z * (1 + Φ z * (z - 1))) {z : ℂ | 0 < z.re} := by
      refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) (Complex.isOpen_re_gt 0)
      have hΦ : DifferentiableAt ℂ Φ z := differentiableAt_integral_floor_sub_mul_cpow hz
      exact (differentiableAt_id.mul ((hΦ.mul (differentiableAt_id.sub_const 1)).const_add 1)).differentiableWithinAt
    have h_near : entireL (1 : DirichletCharacter ℂ 1) =ᶠ[nhds (2 : ℂ)]
        fun z ↦ z * (1 + Φ z * (z - 1)) :=
      Filter.eventually_of_mem ((Complex.isOpen_re_gt 1).mem_nhds (by simp)) h_far
    exact h_left.eqOn_of_preconnected_of_eventuallyEq h_right
      (convex_halfSpace_re_gt 0).isPreconnected (by simp) h_near
  have hs_pos : 0 < s.re := by linarith
  have hΦ_le : ‖Φ s‖ ≤ 16 := by
    have h1 := norm_integral_floor_sub_mul_cpow_le hs_pos
    have h2 : 1 / s.re ≤ 16 := by
      rw [div_le_iff₀ hs_pos]
      linarith
    exact h1.trans h2
  have hs_sub_le : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    simpa using norm_sub_le s (1 : ℂ)
  rw [h_id hs_pos]
  calc
    ‖s * (1 + Φ s * (s - 1))‖
        = ‖s‖ * ‖1 + Φ s * (s - 1)‖ := norm_mul _ _
    _ ≤ ‖s‖ * (1 + ‖Φ s‖ * ‖s - 1‖) := by
          gcongr
          calc ‖1 + Φ s * (s - 1)‖
              ≤ ‖(1 : ℂ)‖ + ‖Φ s * (s - 1)‖ := norm_add_le _ _
            _ = 1 + ‖Φ s‖ * ‖s - 1‖ := by rw [norm_one, norm_mul]
    _ ≤ ‖s‖ * (1 + 16 * (‖s‖ + 1)) := by
          gcongr
    _ ≤ (‖s‖ + 1) * (17 * (‖s‖ + 1)) := by
          have h0 : 0 ≤ ‖s‖ := norm_nonneg s
          nlinarith
    _ = 17 * (‖s‖ + 1) ^ 2 := by ring
    _ ≤ 33 * (‖s‖ + 1) ^ 2 := by nlinarith [sq_nonneg (‖s‖ + 1)]

/-- **T35A.2 (Möbius Inversion Lower Bound on `Re s = 2`)**: For every `t : ℝ`,
`(1 / 2 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)‖`. -/
theorem half_le_norm_entireL_one_vertical_two (t : ℝ) :
    (1 / 2 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : 1 < s.re := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have hre := congr_arg Complex.re h
    simp [s] at hre
  have hent : entireL (1 : DirichletCharacter ℂ 1) s = (s - 1) * riemannZeta s := by
    simp only [entireL, ↓reduceIte]
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    change (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = _
    rw [DirichletCharacter.LFunction_modOne_eq]
  have hs_sub1 : 1 ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = 1 := by simp [s]; norm_num
    calc (1 : ℝ) = |(s - 1).re| := by rw [hre, abs_one]
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm (s - 1)
  let μℂ : ℕ → ℂ := fun n ↦ (ArithmeticFunction.moebius n : ℂ)
  have hmul : riemannZeta s * LSeries μℂ s = 1 := by
    have h := LSeries_one_mul_Lseries_moebius hs_re
    rw [LSeries_one_eq_riemannZeta hs_re] at h
    exact h
  have hsum_zeta : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have hterm_le : ∀ n : ℕ, ‖LSeries.term μℂ s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
      have hre2 : s.re = 2 := by simp [s]
      rw [LSeries.term_def₀ (by simp [μℂ]), norm_mul, hn_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re, hre2,
        Real.rpow_neg hn_pos.le, Real.rpow_two, ← div_eq_mul_inv]
      have hμ : ‖μℂ n‖ ≤ 1 := by
        change ‖((ArithmeticFunction.moebius n : ℝ) : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      exact div_le_div_of_nonneg_right hμ (by positivity)
  have hμ_le : ‖LSeries μℂ s‖ ≤ 2 := by
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖LSeries.term μℂ s n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_zeta
    have h1 : ‖LSeries μℂ s‖ ≤ ∑' n : ℕ, ‖LSeries.term μℂ s n‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    have h2 : ∑' n : ℕ, ‖LSeries.term μℂ s n‖ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
      hnorm_sum.tsum_le_tsum hterm_le hsum_zeta
    have h3 : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi_nn : 0 ≤ Real.pi := Real.pi_nonneg
      nlinarith
    exact (h1.trans h2).trans (h3 ▸ hpi)
  have hzeta_ge : (1 / 2 : ℝ) ≤ ‖riemannZeta s‖ := by
    have hnorm1 : ‖riemannZeta s‖ * ‖LSeries μℂ s‖ = 1 := by
      rw [← norm_mul, hmul, norm_one]
    have hnn : 0 ≤ ‖riemannZeta s‖ := norm_nonneg _
    nlinarith
  change (1 / 2 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) s‖
  rw [hent, norm_mul]
  calc (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
    _ ≤ ‖s - 1‖ * ‖riemannZeta s‖ := mul_le_mul hs_sub1 hzeta_ge (by positivity) (norm_nonneg _)

private lemma integrable_one_add_abs_rpow_neg_three_halves :
    MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
  let g : ℝ → ℝ := fun t ↦ (1 + |t|) ^ (-(3 / 2 : ℝ))
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    Real.rpow_nonneg (add_nonneg zero_le_one (abs_nonneg t)) _
  have hg_cont : Continuous g :=
    (continuous_const.add continuous_abs).rpow_const fun t ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)))
  have hfi : ∀ T : ℝ, MeasureTheory.IntegrableOn g (Set.Ioc (-T) T) :=
    fun T ↦ hg_cont.integrableOn_Ioc
  refine MeasureTheory.integrable_of_intervalIntegral_norm_bounded (I := 4)
    (a := fun T : ℝ ↦ -T) (b := fun T : ℝ ↦ T) (l := Filter.atTop)
    hfi Filter.tendsto_neg_atTop_atBot Filter.tendsto_id ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
  have hnorm : (fun t : ℝ ↦ ‖g t‖) = g := by
    ext t
    exact Real.norm_of_nonneg (hg_nn t)
  rw [hnorm, ← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (-T) 0) (hg_cont.intervalIntegrable 0 T)]
  have hneg : (∫ t : ℝ in (-T)..0, g t) = ∫ t : ℝ in (0 : ℝ)..T, g t := by
    have h1 : (∫ t : ℝ in (-T)..0, g t) = ∫ t : ℝ in (0 : ℝ)..T, g (-t) := by
      rw [intervalIntegral.integral_comp_neg]
      simp
    rw [h1]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [g]
  have hpos : (∫ t : ℝ in (0 : ℝ)..T, g t) ≤ 2 := by
    have hcongr : (∫ t : ℝ in (0 : ℝ)..T, g t) =
        ∫ t : ℝ in (0 : ℝ)..T, (t + 1) ^ (-(3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht
      simp [g, abs_of_nonneg ht.1, add_comm]
    have h0not : (0 : ℝ) ∉ Set.uIcc 1 (T + 1) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro hmem
      linarith [hmem.1]
    rw [hcongr, intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ))) 1,
      zero_add, integral_rpow (Or.inr ⟨by norm_num, h0not⟩)]
    have hpow_nn : 0 ≤ (T + 1) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    have h1 : (T + 1) ^ (-(3 / 2 : ℝ) + 1) = (T + 1) ^ (-(1 / 2 : ℝ)) := by norm_num
    have h2 : (1 : ℝ) ^ (-(3 / 2 : ℝ) + 1) = 1 := by norm_num
    have h3 : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h1, h2, h3]
    linarith
  linarith

private lemma norm_logDeriv_entireL_one_le_of_grh_strip
    [Fact DirichletLNonvanishingRightOfHalf] {σ : ℝ} (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc σ 2, ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * Real.sqrt (5 + |t|) := by
  let r : ℝ := 2 - σ
  let R : ℝ := (r + 3 / 2) / 2
  have hr : 0 ≤ r := sub_nonneg.mpr hσ2
  have hr32 : r < 3 / 2 := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR32 : R < 3 / 2 := by dsimp [R]; linarith
  let C : ℝ := 12 * (4 * (R + r) / (R - r) ^ 2)
  have hC : 0 ≤ C := by
    have hRr_pos : 0 < R - r := sub_pos.mpr hrR
    positivity
  refine ⟨C, hC, fun u hu t ↦ ?_⟩
  let c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  let z : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
  have hc : 1 / 2 + R ≤ c.re := by
    have hcre : c.re = 2 := by simp [c]
    linarith
  have hz : z ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : z - c = ((u - 2 : ℝ) : ℂ) := by
      simp [z, c]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hu.2)]
    dsimp [r]
    linarith [hu.1]
  let M : ℝ := 33 * (5 + |t|) ^ 2
  have hM : ∀ w ∈ Metric.ball c R, ‖entireL (1 : DirichletCharacter ℂ 1) w‖ ≤ M := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_re : 1 / 16 ≤ w.re := by
      have h1 : |w.re - 2| ≤ ‖w - c‖ := by
        have h := Complex.abs_re_le_norm (w - c)
        simpa [c] using h
      have h2 : |w.re - 2| < 3 / 2 := (h1.trans_lt hw).trans hR32
      linarith [(abs_lt.mp h2).1]
    have hc_norm : ‖c‖ ≤ 2 + |t| := by
      calc ‖(2 : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 2 + |t| := by
            rw [Complex.norm_ofNat, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
    have hw_norm : ‖w‖ + 1 ≤ 5 + |t| := by
      have htri : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - c) c
      linarith
    have h_ent := norm_entireL_one_le_of_re_ge hw_re
    have h0 : 0 ≤ ‖w‖ + 1 := by positivity
    calc ‖entireL (1 : DirichletCharacter ℂ 1) w‖
        ≤ 33 * (‖w‖ + 1) ^ 2 := h_ent
      _ ≤ 33 * (5 + |t|) ^ 2 := by gcongr
  have hbc := norm_logDeriv_entireL_le_of_grh_upper (1 : DirichletCharacter ℂ 1) hr hrR hc hM hz
  have hlow : (1 / 2 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) c‖ :=
    half_le_norm_entireL_one_vertical_two t
  have harg_pos : 0 < M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖ := by
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hc_pos : 0 < ‖entireL (1 : DirichletCharacter ℂ 1) c‖ := by linarith
    exact div_pos hM_pos hc_pos
  have harg_le : M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖ ≤ (9 * (5 + |t|)) ^ 2 := by
    calc M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖
        ≤ M / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (by dsimp [M]; positivity) (by positivity) hlow
      _ = 66 * (5 + |t|) ^ 2 := by dsimp [M]; ring
      _ ≤ 81 * (5 + |t|) ^ 2 := by nlinarith [sq_nonneg (5 + |t|)]
      _ = (9 * (5 + |t|)) ^ 2 := by ring
  have hlog_le : Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) ≤ 12 * Real.sqrt (5 + |t|) := by
    have ha : 0 < 9 * (5 + |t|) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (9 * (5 + |t|)) := Real.sqrt_pos.mpr ha
    have h1 : Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) ≤
        Real.log ((9 * (5 + |t|)) ^ 2) := Real.log_le_log harg_pos harg_le
    have h2 : Real.log ((9 * (5 + |t|)) ^ 2) = 2 * Real.log (9 * (5 + |t|)) := by
      rw [Real.log_pow]
      norm_num
    have h3 : Real.log (9 * (5 + |t|)) = 2 * Real.log (Real.sqrt (9 * (5 + |t|))) := by
      conv_lhs => rw [← Real.sq_sqrt ha.le]
      rw [Real.log_pow]
      norm_num
    have h4 : Real.log (Real.sqrt (9 * (5 + |t|))) ≤ Real.sqrt (9 * (5 + |t|)) := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have h5 : Real.sqrt (9 * (5 + |t|)) = 3 * Real.sqrt (5 + |t|) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hfac_nn : 0 ≤ 4 * (R + r) / (R - r) ^ 2 := by positivity
  calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) z‖
      ≤ 4 * (R + r) / (R - r) ^ 2 * Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) := hbc
    _ ≤ 4 * (R + r) / (R - r) ^ 2 * (12 * Real.sqrt (5 + |t|)) :=
        mul_le_mul_of_nonneg_left hlog_le hfac_nn
    _ = C * Real.sqrt (5 + |t|) := by dsimp [C]; ring

private lemma norm_smoothedPerronIntegrand_le_of_grh_strip
    [Fact DirichletLNonvanishingRightOfHalf] {x σ : ℝ} (hx : 0 < x)
    (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Set.Icc σ 2, ∀ t : ℝ,
      ‖smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hlog⟩ := norm_logDeriv_entireL_one_le_of_grh_strip hσ1 hσ2
  let M_x : ℝ := (max x 1) ^ 3
  let K : ℝ := C * M_x * 8 * Real.sqrt 5
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, fun u hu t ↦ ?_⟩
  let s : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
  have hu_pos : 0 < u := by linarith [hu.1]
  have hx_pow : ‖(x : ℂ) ^ (s + 1)‖ ≤ M_x := by
    have hs1_re : (s + 1).re = u + 1 := by simp [s]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hs1_re]
    calc x ^ (u + 1)
        ≤ (max x 1) ^ (u + 1) :=
          Real.rpow_le_rpow hx.le (le_max_left x 1) (by linarith)
      _ ≤ (max x 1) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_right x 1) (by linarith [hu.2])
      _ = M_x := by dsimp [M_x]; norm_cast
  have hs_sq : σ ^ 2 + t ^ 2 ≤ ‖s‖ ^ 2 := by
    have hnorm_sq : ‖s‖ ^ 2 = u ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [s, pow_two]
    rw [hnorm_sq]
    nlinarith [hu.1]
  have hs1_ge : ‖s‖ ≤ ‖s + 1‖ := by
    have hsq : ‖s‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      have h1 : ‖s‖ ^ 2 = u ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [s, pow_two]
      have h2 : ‖s + 1‖ ^ 2 = (u + 1) ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [s, pow_two]
      rw [h1, h2]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1))).mp hsq
  have hden_ge : σ ^ 2 + t ^ 2 ≤ ‖s * (s + 1)‖ := by
    rw [norm_mul]
    calc σ ^ 2 + t ^ 2
        ≤ ‖s‖ ^ 2 := hs_sq
      _ = ‖s‖ * ‖s‖ := sq ‖s‖
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hs1_ge (norm_nonneg s)
  have hden_pos : 0 < σ ^ 2 + t ^ 2 := by positivity
  have hquad : (1 + |t|) ^ 2 ≤ 8 * (σ ^ 2 + t ^ 2) := by
    have h1 : 1 ≤ 4 * σ ^ 2 := by nlinarith
    have h2 : 2 * |t| ≤ 1 + t ^ 2 := by
      have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|t| - 1)]
    have h3 : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
    rw [sq_abs] at h3
    nlinarith
  have hinv_den : (‖s * (s + 1)‖)⁻¹ ≤ 8 * (1 + |t|) ^ (-2 : ℝ) := by
    have h1 : (‖s * (s + 1)‖)⁻¹ ≤ (σ ^ 2 + t ^ 2)⁻¹ := inv_anti₀ hden_pos hden_ge
    have h2 : (σ ^ 2 + t ^ 2)⁻¹ ≤ 8 * ((1 + |t|) ^ 2)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hden_pos]
      calc (1 : ℝ) = (1 + |t|) ^ 2 * ((1 + |t|) ^ 2)⁻¹ := by field_simp
        _ ≤ (8 * (σ ^ 2 + t ^ 2)) * ((1 + |t|) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hquad (by positivity)
        _ = 8 * ((1 + |t|) ^ 2)⁻¹ * (σ ^ 2 + t ^ 2) := by ring
    have h3 : ((1 + |t|) ^ 2)⁻¹ = (1 + |t|) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    exact h1.trans (h3 ▸ h2)
  have hsqrt_le : Real.sqrt (5 + |t|) ≤ Real.sqrt 5 * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have hle : 5 + |t| ≤ 5 * (1 + |t|) := by linarith [abs_nonneg t]
    calc Real.sqrt (5 + |t|)
        ≤ Real.sqrt (5 * (1 + |t|)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 5 * Real.sqrt (1 + |t|) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 5 * (1 + |t|) ^ (1 / 2 : ℝ) := by nth_rw 2 [Real.sqrt_eq_rpow]
  have hker_le : ‖(x : ℂ) ^ (s + 1) / (s * (s + 1))‖ ≤ M_x * (8 * (1 + |t|) ^ (-2 : ℝ)) := by
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul hx_pow hinv_den (by positivity) (by positivity)
  have hlog_u := hlog u hu t
  change ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s) * ((x : ℂ) ^ (s + 1) / (s * (s + 1)))‖ ≤ _
  rw [norm_mul, norm_neg]
  calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖ * ‖(x : ℂ) ^ (s + 1) / (s * (s + 1))‖
      ≤ (C * Real.sqrt (5 + |t|)) * (M_x * (8 * (1 + |t|) ^ (-2 : ℝ))) :=
        mul_le_mul hlog_u hker_le (norm_nonneg _) (by positivity)
    _ ≤ (C * (Real.sqrt 5 * (1 + |t|) ^ (1 / 2 : ℝ))) * (M_x * (8 * (1 + |t|) ^ (-2 : ℝ))) := by
        gcongr
    _ = K * ((1 + |t|) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by
        dsimp [K]
        ring
    _ = K * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add (by positivity : 0 < 1 + |t|)]
        norm_num

/-- **T35A.3 (Vertical Integrability of `smoothedPerronIntegrand` on `1 / 2 < σ ≤ 2` Under GRH)**:
Combining `norm_logDeriv_entireL_le_of_grh_upper` (`T33d`) with `T35A.1`–`T35A.2` and `O(|t|^{-2})`
kernel decay (`integrable_smoothedPerron_kernel`), `smoothedPerronIntegrand 1 x (σ + t * I)` is
Bochner integrable across all `t ∈ ℝ` for every `1 / 2 < σ ≤ 2` and `x > 0`. -/
theorem integrable_smoothedPerronIntegrand_vertical_of_grh
    [Fact DirichletLNonvanishingRightOfHalf] {x σ : ℝ}
    (hx : 0 < x) (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
          ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨K, _, hbound⟩ := norm_smoothedPerronIntegrand_le_of_grh_strip hx hσ1 hσ2
  have hcont_line : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont_on : ContinuousOn (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x)
      {s : ℂ | 1 / 2 < s.re} :=
    (differentiableOn_smoothedPerronIntegrand_rightOfHalf 1 hx).continuousOn
  have hcont : Continuous
      (fun t : ℝ ↦ smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
        ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    hcont_on.comp_continuous hcont_line fun t ↦ by simpa using hσ1
  have hdom : MeasureTheory.Integrable (fun t : ℝ ↦ K * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_abs_rpow_neg_three_halves.const_mul K
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  exact hbound σ ⟨le_rfl, hσ2⟩ t

/-- **T35A.4 (Truncated Shifted Smoothed Perron Limit Under GRH)**: Under solved GRH, for every
`x ≥ 1` and `1 / 2 < σ ≤ 2`, the truncated vertical line integral of `smoothedPerronIntegrand`
over `[-T, T]` along `Re s = σ` converges as `T → ∞` to `psiOne x - (x - 1) ^ 2 / 2`. -/
theorem tendsto_intervalIntegral_smoothedPerron_of_grh
    [Fact DirichletLNonvanishingRightOfHalf] {x σ : ℝ}
    (hx : 1 ≤ x) (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    Filter.Tendsto
      (fun T : ℝ ↦
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in (-T)..T,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((σ : ℂ) + (t : ℂ) * Complex.I))
      Filter.atTop
      (nhds (((psiOne x - (x - 1) ^ 2 / 2 : ℝ) : ℂ))) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let F : ℝ → ℝ → ℂ := fun σ' t ↦
    smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ' : ℂ) + (t : ℂ) * Complex.I)
  have hF2_int : MeasureTheory.Integrable (F 2) :=
    integrable_smoothedPerronIntegrand_vertical_of_grh hx_pos (by norm_num) le_rfl
  have hF2_tendsto : Filter.Tendsto
      (fun T : ℝ ↦ (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (-T)..T, F 2 t)
      Filter.atTop
      (nhds ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F 2 t)) :=
    tendsto_const_nhds.mul
      (MeasureTheory.intervalIntegral_tendsto_integral hF2_int
        Filter.tendsto_neg_atTop_atBot Filter.tendsto_id)
  have h_lim2 : (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, F 2 t) =
      ((psiOne x - (x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
    have h2 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two hx
    change ((psiOne x - x ^ 2 / 2 : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, F 2 t) - (x : ℂ) + (1 / 2 : ℂ) at h2
    push_cast at h2 ⊢
    linear_combination -h2
  rw [h_lim2] at hF2_tendsto
  obtain ⟨K, hK, hbound⟩ := norm_smoothedPerronIntegrand_le_of_grh_strip hx_pos hσ1 hσ2
  let capTop : ℝ → ℂ := fun T ↦ ∫ u : ℝ in σ..2, F u T
  let capBot : ℝ → ℂ := fun T ↦ ∫ u : ℝ in σ..2, F u (-T)
  have hdecay : Filter.Tendsto (fun T : ℝ ↦ K * (1 + T) ^ (-(3 / 2 : ℝ)) * |2 - σ|)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun T : ℝ ↦ (1 + T) ^ (-(3 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id)
    simpa using (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
  have hcapTop : Filter.Tendsto capTop Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun T ↦ norm_nonneg _) ?_ hdecay
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [Set.uIoc_of_le hσ2] at hu
    simpa [F, abs_of_nonneg hT] using hbound u ⟨hu.1.le, hu.2⟩ T
  have hcapBot : Filter.Tendsto capBot Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun T ↦ norm_nonneg _) ?_ hdecay
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    rw [Set.uIoc_of_le hσ2] at hu
    simpa [F, abs_neg, abs_of_nonneg hT] using hbound u ⟨hu.1.le, hu.2⟩ (-T)
  have herr : Filter.Tendsto
      (fun T : ℝ ↦ (1 / (2 * Real.pi) : ℂ) * ((capTop T - capBot T) / Complex.I))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun T : ℝ ↦ (1 / (2 * Real.pi) : ℂ) * ((capTop T - capBot T) / Complex.I))
        Filter.atTop (nhds ((1 / (2 * Real.pi) : ℂ) * ((0 - 0) / Complex.I))) :=
      tendsto_const_nhds.mul ((hcapTop.sub hcapBot).div_const Complex.I)
    simpa using h0
  have hsub := hF2_tendsto.sub herr
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
  have hshift := smoothed_perron_vertical_shift_of_grh (1 : DirichletCharacter ℂ 1)
    hx_pos hσ1 hσ2 hT
  change Complex.I • (∫ y : ℝ in (-T)..T, F 2 y) =
      Complex.I • (∫ y : ℝ in (-T)..T, F σ y) + capTop T - capBot T at hshift
  simp only [smul_eq_mul] at hshift
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hdiff : (∫ y : ℝ in (-T)..T, F 2 y) - (capTop T - capBot T) / Complex.I =
      ∫ y : ℝ in (-T)..T, F σ y := by
    field_simp [hI]
    linear_combination hshift
  rw [← mul_sub, hdiff]

/-- **T35A.5 (Exact Shifted `psiOne x - x^2 / 2` Formula on `1 / 2 < σ ≤ 2` Under GRH)**: -/
theorem psiOne_sub_half_sq_eq_smoothedPerron_vertical_strip_of_grh
    [Fact DirichletLNonvanishingRightOfHalf] {x σ : ℝ}
    (hx : 1 ≤ x) (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ((psiOne x - x ^ 2 / 2 : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (x : ℂ) + (1 / 2 : ℂ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h_int := integrable_smoothedPerronIntegrand_vertical_of_grh hx_pos hσ1 hσ2
  have h_lim1 : Filter.Tendsto
      (fun T : ℝ ↦
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in (-T)..T,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((σ : ℂ) + (t : ℂ) * Complex.I))
      Filter.atTop
      (nhds
        ((1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    tendsto_const_nhds.mul
      (MeasureTheory.intervalIntegral_tendsto_integral h_int
        Filter.tendsto_neg_atTop_atBot Filter.tendsto_id)
  have h_lim2 := tendsto_intervalIntegral_smoothedPerron_of_grh hx hσ1 hσ2
  have heq := tendsto_nhds_unique h_lim1 h_lim2
  push_cast at heq ⊢
  linear_combination -heq

end Andrica
