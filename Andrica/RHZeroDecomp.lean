import Andrica.LFunctionGrowth
import Andrica.JensenZeroDecomp
import Andrica.RH
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Order

/-!
# Task `T39B` — `RiemannHypothesis`-Only Shifted `psiOne` & Critical-Line Zero Decomposition

Isolated Neon proof task (`Andrica/Tasks/T39B_RHZeroDecomp.lean`).
Refines `LFunctionGrowth.lean` (`T35A`) and `JensenZeroDecomp.lean` (`T35B`) for the principal character
`1 : DirichletCharacter ℂ 1` so they depend ONLY on `RiemannHypothesis` (not full `DirichletLNonvanishingRightOfHalf`),
unlocking unconditional discharge of `CramerGapBridge` (`Andrica/RH.lean`).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T39B.1**: Under `RiemannHypothesis` alone, `entireL (1 : DirichletCharacter ℂ 1) s ≠ 0`
for all `1 / 2 < s.re`. -/
theorem entireL_one_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    entireL (1 : DirichletCharacter ℂ 1) s ≠ 0 := by
  unfold entireL
  simp only [↓reduceIte]
  rcases eq_or_ne s 1 with rfl | hs1
  · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    change (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact mul_ne_zero (sub_ne_zero_of_ne hs1) (riemannZeta_ne_zero_of_half_lt_re hRH hs hs1)

section Helpers

open Filter Topology

private lemma analyticOnNhd_logDeriv_entireL_one_rightOfHalf_of_rh (hRH : RiemannHypothesis) :
    AnalyticOnNhd ℂ (logDeriv (entireL (1 : DirichletCharacter ℂ 1))) {s : ℂ | 1 / 2 < s.re} := by
  have hlog : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
      fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
        entireL (1 : DirichletCharacter ℂ 1) s := by
    ext s
    exact logDeriv_apply (entireL (1 : DirichletCharacter ℂ 1)) s
  rw [hlog]
  exact (analyticOnNhd_entireL 1 _).deriv.div (analyticOnNhd_entireL 1 _)
    fun _ hs ↦ entireL_one_ne_zero_of_rh hRH hs

private lemma differentiableOn_smoothedPerronIntegrand_one_rightOfHalf_of_rh
    (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x)
      {s : ℂ | 1 / 2 < s.re} := by
  have h1 : DifferentiableOn ℂ (fun s ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s)
      {s : ℂ | 1 / 2 < s.re} :=
    (analyticOnNhd_logDeriv_entireL_one_rightOfHalf_of_rh hRH).differentiableOn.neg
  have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ (x : ℂ) ^ (s + 1) / (s * (s + 1)))
      {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hs_re : (1 / 2 : ℝ) < s.re := hs
    have hs_ne : s ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hs_re
      linarith
    have hs1_ne : s + 1 ≠ 0 := by
      intro h0
      have hre : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.add_re, Complex.one_re] at hre
      linarith
    have hden_ne : s * (s + 1) ≠ 0 := mul_ne_zero hs_ne hs1_ne
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hnum : DifferentiableAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ (s + 1)) s :=
      (differentiableAt_id.add_const 1).const_cpow (Or.inl hx_ne)
    have hden : DifferentiableAt ℂ (fun s : ℂ ↦ s * (s + 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.add_const 1)
    exact (hnum.div hden hden_ne).differentiableWithinAt
  exact h1.mul h2

private lemma smoothed_perron_vertical_shift_one_of_rh (hRH : RiemannHypothesis)
    {x σ₁ σ₂ T : ℝ} (hx : 0 < x) (hσ₁ : 1 / 2 < σ₁) (hσ : σ₁ ≤ σ₂) (hT : 0 ≤ T) :
    Complex.I • (∫ y : ℝ in (-T)..T,
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I • (∫ y : ℝ in (-T)..T,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ u : ℝ in σ₁..σ₂,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((u : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ u : ℝ in σ₁..σ₂,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
  have _ : -T ≤ T := neg_le_self hT
  let z : ℂ := (σ₁ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (σ₂ : ℂ) + (T : ℂ) * Complex.I
  have hz_re : z.re = σ₁ := by simp [z]
  have hw_re : w.re = σ₂ := by simp [w]
  have hz_im : z.im = -T := by simp [z]
  have hw_im : w.im = T := by simp [w]
  have hsub : (Set.uIcc z.re w.re) ×ℂ (Set.uIcc z.im w.im) ⊆ {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    rw [Complex.mem_reProdIm, hz_re, hw_re, Set.uIcc_of_le hσ] at hs
    exact lt_of_lt_of_le hσ₁ hs.1.1
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x) z w
    ((differentiableOn_smoothedPerronIntegrand_one_rightOfHalf_of_rh hRH hx).mono hsub)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect
  simp only [smul_eq_mul] at hrect ⊢
  linear_combination hrect

private lemma norm_logDeriv_entireL_one_le_of_rh_upper (hRH : RiemannHypothesis)
    {c z : ℂ} {r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hc : 1 / 2 + R ≤ c.re)
    (hM : ∀ w ∈ Metric.ball c R, ‖entireL (1 : DirichletCharacter ℂ 1) w‖ ≤ M)
    (hz : z ∈ Metric.closedBall c r) :
    ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) z‖ ≤
      4 * (R + r) / (R - r) ^ 2 * Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hc_ball : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hhalf : ∀ w ∈ Metric.ball c R, 1 / 2 < w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre : |w.re - c.re| < R := by
      have h1 := Complex.abs_re_le_norm (w - c)
      rw [Complex.sub_re] at h1
      exact h1.trans_lt hw
    linarith [(abs_lt.mp hre).1]
  have hne : ∀ w ∈ Metric.ball c R, entireL (1 : DirichletCharacter ℂ 1) w ≠ 0 :=
    fun w hw ↦ entireL_one_ne_zero_of_rh hRH (hhalf w hw)
  have hf : DifferentiableOn ℂ (entireL (1 : DirichletCharacter ℂ 1)) (Metric.ball c R) :=
    (differentiable_entireL 1).differentiableOn
  obtain ⟨g, hg_diff, hgc, hg_exp, hg_deriv⟩ := exists_holomorphic_log_on_ball hR hf hne
  have hc_pos : 0 < ‖entireL (1 : DirichletCharacter ℂ 1) c‖ := norm_pos_iff.mpr (hne c hc_ball)
  have hM_ge : ‖entireL (1 : DirichletCharacter ℂ 1) c‖ ≤ M := hM c hc_ball
  have hratio_ge : 1 ≤ M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖ := (one_le_div hc_pos).mpr hM_ge
  have hratio_pos : 0 < M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖ := zero_lt_one.trans_le hratio_ge
  have hA : 0 ≤ Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) := Real.log_nonneg hratio_ge
  have hre : ∀ w ∈ Metric.ball c R,
      (g w - g c).re ≤ Real.log (M / ‖entireL (1 : DirichletCharacter ℂ 1) c‖) := by
    intro w hw
    rw [hgc, sub_zero, Real.le_log_iff_exp_le hratio_pos, ← Complex.norm_exp, hg_exp w hw,
      norm_div]
    exact div_le_div_of_nonneg_right (hM w hw) hc_pos.le
  have hz_ball : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hz
  have hbound := norm_deriv_le_borelCaratheodory hr hrR hA hg_diff hre hz
  rw [hg_deriv z hz_ball] at hbound
  refine hbound.trans_eq ?_
  ring

private lemma integrable_one_add_abs_rpow_neg_three_halves_aux :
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

private lemma norm_logDeriv_entireL_one_le_of_rh_strip (hRH : RiemannHypothesis)
    {σ : ℝ} (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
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
  have hbc := norm_logDeriv_entireL_one_le_of_rh_upper hRH hr hrR hc hM hz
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

private lemma norm_smoothedPerronIntegrand_le_of_rh_strip (hRH : RiemannHypothesis)
    {x σ : ℝ} (hx : 0 < x) (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Set.Icc σ 2, ∀ t : ℝ,
      ‖smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        K * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hlog⟩ := norm_logDeriv_entireL_one_le_of_rh_strip hRH hσ1 hσ2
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
  change ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s) *
      ((x : ℂ) ^ (s + 1) / (s * (s + 1)))‖ ≤ _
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

private lemma integrable_smoothedPerronIntegrand_vertical_of_rh
    (hRH : RiemannHypothesis) {x σ : ℝ}
    (hx : 0 < x) (hσ1 : 1 / 2 < σ) (hσ2 : σ ≤ 2) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
          ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨K, _, hbound⟩ := norm_smoothedPerronIntegrand_le_of_rh_strip hRH hx hσ1 hσ2
  have hcont_line : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont_on : ContinuousOn (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x)
      {s : ℂ | 1 / 2 < s.re} :=
    (differentiableOn_smoothedPerronIntegrand_one_rightOfHalf_of_rh hRH hx).continuousOn
  have hcont : Continuous
      (fun t : ℝ ↦ smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
        ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    hcont_on.comp_continuous hcont_line fun t ↦ by simpa using hσ1
  have hdom : MeasureTheory.Integrable (fun t : ℝ ↦ K * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_abs_rpow_neg_three_halves_aux.const_mul K
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  exact hbound σ ⟨le_rfl, hσ2⟩ t

private lemma analyticOrderAt_ne_top_of_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {z₀ : ℂ} (hz₀ : g z₀ ≠ 0) (z : ℂ) : analyticOrderAt g z ≠ ⊤ := by
  intro htop
  have hev : g =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have han : AnalyticOnNhd ℂ g Set.univ := fun w _ ↦ hg.analyticAt w
  have hzero : Set.EqOn g 0 Set.univ :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) hev
  exact hz₀ (hzero (Set.mem_univ z₀))

private lemma meromorphicOrderAt_ne_top_of_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {z₀ : ℂ} (hz₀ : g z₀ ≠ 0) (z : ℂ) : meromorphicOrderAt g z ≠ ⊤ := by
  rw [(hg.analyticAt z).meromorphicOrderAt_eq]
  simpa using analyticOrderAt_ne_top_of_entire hg hz₀ z

private lemma differentiable_list_prod (L : List ℂ) :
    Differentiable ℂ (fun w ↦ (L.map (fun ρ ↦ w - ρ)).prod) := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (differentiable_id.sub_const ρ).mul ih

private lemma analyticOrderAt_list_prod_ne_top {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {z₀ : ℂ} (hz₀ : G z₀ ≠ 0) (L : List ℂ) (z : ℂ) :
    analyticOrderAt (fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod) z ≠ ⊤ := by
  induction L with
  | nil => simpa using analyticOrderAt_ne_top_of_entire hG hz₀ z
  | cons ρ L ih =>
    have hfun : (fun w ↦ G w * ((ρ :: L).map (fun r ↦ w - r)).prod) =
        (fun w ↦ w - ρ) * (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) := by
      ext w
      simp only [List.map_cons, List.prod_cons, Pi.mul_apply]
      ring
    rw [hfun, analyticOrderAt_mul (by fun_prop)]
    · refine WithTop.add_ne_top.mpr ⟨?_, ih⟩
      exact analyticOrderAt_ne_top_of_entire (g := fun w : ℂ ↦ w - ρ) (by fun_prop)
        (show (fun w : ℂ ↦ w - ρ) (ρ + 1) ≠ 0 by simp) z
    · exact (hG.fun_mul (differentiable_list_prod L)).analyticAt z

private lemma divisor_linear_factor_mem (ρ : ℂ) {CB : Set ℂ} (hρ : ρ ∈ CB) :
    ∑ᶠ u, MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB u = 1 := by
  have han : AnalyticOnNhd ℂ (fun w : ℂ ↦ w - ρ) Set.univ := fun w _ ↦ by fun_prop
  refine (finsum_eq_single _ ρ ?_).trans ?_
  · intro u hu
    by_cases huCB : u ∈ CB
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (han.mono (Set.subset_univ CB)) huCB]
      have hne : (fun w : ℂ ↦ w - ρ) u ≠ 0 := sub_ne_zero.mpr hu
      rw [(han u (Set.mem_univ u)).analyticOrderAt_eq_zero.mpr hne]
      simp
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huCB
  · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (han.mono (Set.subset_univ CB)) hρ]
    have h1 : analyticOrderAt (fun w : ℂ ↦ w - ρ) ρ = 1 :=
      (han ρ (Set.mem_univ ρ)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (by simp) (by simp)
    rw [h1]
    simp

private lemma divisor_linear_factor_notMem (ρ : ℂ) {CB : Set ℂ} (hρ : ρ ∉ CB) :
    ∑ᶠ u, MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB u = 0 := by
  have han : AnalyticOnNhd ℂ (fun w : ℂ ↦ w - ρ) Set.univ := fun w _ ↦ by fun_prop
  have hzero : ∀ u, MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB u = 0 := by
    intro u
    by_cases huCB : u ∈ CB
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (han.mono (Set.subset_univ CB)) huCB]
      have hu : u ≠ ρ := fun h ↦ hρ (h ▸ huCB)
      rw [(han u (Set.mem_univ u)).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hu)]
      simp
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ huCB
  simp [hzero]

private lemma sum_divisor_entireL_le
    (hUpper : ∀ s : ℂ, 1 / 16 ≤ s.re →
      ‖entireL (1 : DirichletCharacter ℂ 1) s‖ ≤ 33 * (‖s‖ + 1) ^ 2)
    (hLower : ∀ t : ℝ,
      (1 / 2 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)‖)
    (t : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor (entireL (1 : DirichletCharacter ℂ 1))
        (Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) (15 / 8)) u : ℤ) : ℝ) ≤
      (5 / Real.log (31 / 30)) * Real.log (5 + |t|) := by
  let f := entireL (1 : DirichletCharacter ℂ 1)
  let c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  let M : ℝ := 33 * (5 + |t|) ^ 2
  have h1f : AnalyticOnNhd ℂ f (Metric.closedBall c |(31 / 16 : ℝ)|) :=
    analyticOnNhd_entireL 1 _
  have hfc_low : (1 / 2 : ℝ) ≤ ‖f c‖ := hLower t
  have h2f : f c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hfc_low)
  have hM1 : 1 ≤ M := by
    have : (5 : ℝ) ≤ 5 + |t| := le_add_of_nonneg_right (abs_nonneg t)
    dsimp [M]
    nlinarith
  have f_bound : ∀ z ∈ Metric.sphere c |(31 / 16 : ℝ)|, ‖f z‖ ≤ M := by
    intro z hz
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 31 / 16), Metric.mem_sphere, dist_eq_norm] at hz
    have hre : 1 / 16 ≤ z.re := by
      have h1 : |z.re - 2| ≤ 31 / 16 := by
        have := Complex.abs_re_le_norm (z - c)
        simpa [c] using this.trans hz.le
      linarith [(abs_le.mp h1).1]
    have hnorm_c : ‖c‖ ≤ 2 + |t| := by
      calc ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 2 + |t| := by simp [Complex.norm_real]
    have hnorm_z : ‖z‖ + 1 ≤ 5 + |t| := by
      calc ‖z‖ + 1 = ‖(z - c) + c‖ + 1 := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ + 1 := by linarith [norm_add_le (z - c) c]
        _ ≤ 31 / 16 + (2 + |t|) + 1 := by linarith [hz.le, hnorm_c]
        _ ≤ 5 + |t| := by linarith
    have hz_nonneg : 0 ≤ ‖z‖ + 1 := by positivity
    calc ‖f z‖ ≤ 33 * (‖z‖ + 1) ^ 2 := hUpper z hre
      _ ≤ 33 * (5 + |t|) ^ 2 := by gcongr
  have hj := AnalyticOnNhd.sum_divisor_le
    (r := (15 / 8 : ℝ)) (R := (31 / 16 : ℝ)) (M := M) (c := c) (f := f)
    (by norm_num) (by norm_num) hM1 h1f h2f f_bound
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)] at hj
  have hlog_div : Real.log ((31 / 16 : ℝ) / (15 / 8)) = Real.log (31 / 30) := by norm_num
  have hlog_pos : 0 < Real.log (31 / 30) := Real.log_pos (by norm_num)
  have h5t_ge : (5 : ℝ) ≤ 5 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have h5t_pos : 0 < 5 + |t| := by linarith
  have hratio_le : M / ‖f c‖ ≤ (5 + |t|) ^ 5 := by
    have h1 : M / ‖f c‖ ≤ M / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hfc_low
    have h2 : M / (1 / 2) = 66 * (5 + |t|) ^ 2 := by dsimp [M]; ring
    have h3 : (66 : ℝ) ≤ (5 + |t|) ^ 3 := by nlinarith
    calc M / ‖f c‖ ≤ 66 * (5 + |t|) ^ 2 := h1.trans_eq h2
      _ ≤ (5 + |t|) ^ 3 * (5 + |t|) ^ 2 := by gcongr
      _ = (5 + |t|) ^ 5 := by ring
  have hlog_num : Real.log (M / ‖f c‖) ≤ 5 * Real.log (5 + |t|) := by
    have hfc_pos : 0 < ‖f c‖ := norm_pos_iff.mpr h2f
    have hratio_pos : 0 < M / ‖f c‖ := div_pos (by positivity) hfc_pos
    calc Real.log (M / ‖f c‖) ≤ Real.log ((5 + |t|) ^ 5) := Real.log_le_log hratio_pos hratio_le
      _ = 5 * Real.log (5 + |t|) := by rw [Real.log_pow]; ring
  rw [hlog_div] at hj
  calc ((∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c (15 / 8)) u : ℤ) : ℝ)
      ≤ Real.log (M / ‖f c‖) / Real.log (31 / 30) := hj
    _ ≤ (5 * Real.log (5 + |t|)) / Real.log (31 / 30) :=
        div_le_div_of_nonneg_right hlog_num hlog_pos.le
    _ = (5 / Real.log (31 / 30)) * Real.log (5 + |t|) := by ring

private lemma extract_zeros_aux :
    ∀ (N : ℕ) (g : ℂ → ℂ), Differentiable ℂ g → g 2 ≠ 0 →
      ∀ (R₀ : ℝ) (S : Set ℂ), S ⊆ Metric.closedBall (0 : ℂ) R₀ →
        (∑ᶠ u, MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) R₀) u) ≤ (N : ℤ) →
        ∃ (L : List ℂ) (G : ℂ → ℂ),
          Differentiable ℂ G ∧
          (∀ ρ ∈ L, ρ ∈ S) ∧
          (∀ w ∈ S, G w ≠ 0) ∧
          (∀ w : ℂ, g w = G w * (L.map (fun ρ ↦ w - ρ)).prod) := by
  intro N
  induction N with
  | zero =>
    intro g hg hg2 R₀ S hS hsum
    refine ⟨[], g, hg, by simp, ?_, by simp⟩
    intro w hw hgw
    have hwB : w ∈ Metric.closedBall (0 : ℂ) R₀ := hS hw
    have han : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) R₀) :=
      fun z _ ↦ hg.analyticAt z
    have hne_top : analyticOrderAt g w ≠ ⊤ := analyticOrderAt_ne_top_of_entire hg hg2 w
    have hne_zero : analyticOrderAt g w ≠ 0 :=
      (hg.analyticAt w).analyticOrderAt_ne_zero.mpr hgw
    have hdiv_ge : 1 ≤ MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) R₀) w := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hwB]
      lift analyticOrderAt g w to ℕ using hne_top with n hn
      have hn0 : n ≠ 0 := by
        intro h0
        exact hne_zero (by simp [h0])
      simpa using Nat.one_le_iff_ne_zero.mpr hn0
    have hfin : Function.HasFiniteSupport (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) R₀)) :=
      (MeromorphicOn.divisor g (Metric.closedBall (0 : ℂ) R₀)).finiteSupport
        (isCompact_closedBall 0 R₀)
    have hle := single_le_finsum w hfin (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han)
    omega
  | succ N ih =>
    intro g hg hg2 R₀ S hS hsum
    by_cases hno : ∀ w ∈ S, g w ≠ 0
    · exact ⟨[], g, hg, by simp, hno, by simp⟩
    · push Not at hno
      obtain ⟨ρ₀, hρ₀S, hρ₀_zero⟩ := hno
      let g₁ : ℂ → ℂ := dslope g ρ₀
      have hg₁ : Differentiable ℂ g₁ := by
        rw [← differentiableOn_univ]
        exact (Complex.differentiableOn_dslope (c := ρ₀) (s := Set.univ) Filter.univ_mem).mpr
          hg.differentiableOn
      have hfac : ∀ w : ℂ, g w = (w - ρ₀) * g₁ w := by
        intro w
        have := sub_smul_dslope_of_zero hρ₀_zero w
        rw [smul_eq_mul] at this
        exact this.symm
      have hg₁2 : g₁ 2 ≠ 0 := by
        intro h0
        apply hg2
        rw [hfac 2, h0, mul_zero]
      let B₀ := Metric.closedBall (0 : ℂ) R₀
      have hdiv_eq : MeromorphicOn.divisor g B₀ =
          MeromorphicOn.divisor (fun w ↦ w - ρ₀) B₀ + MeromorphicOn.divisor g₁ B₀ := by
        have hfun : g = fun w ↦ (w - ρ₀) * g₁ w := funext hfac
        rw [hfun]
        refine MeromorphicOn.divisor_fun_mul
          (fun z _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)
          (fun z _ ↦ (hg₁.analyticAt z).meromorphicAt)
          (fun z _ ↦ meromorphicOrderAt_ne_top_of_entire (g := fun w : ℂ ↦ w - ρ₀)
            (by fun_prop) (show (fun w : ℂ ↦ w - ρ₀) (ρ₀ + 1) ≠ 0 by simp) z)
          (fun z _ ↦ meromorphicOrderAt_ne_top_of_entire hg₁ hg₁2 z)
      have hfin1 : Function.HasFiniteSupport (MeromorphicOn.divisor (fun w ↦ w - ρ₀) B₀) :=
        (MeromorphicOn.divisor (fun w ↦ w - ρ₀) B₀).finiteSupport (isCompact_closedBall 0 R₀)
      have hfin2 : Function.HasFiniteSupport (MeromorphicOn.divisor g₁ B₀) :=
        (MeromorphicOn.divisor g₁ B₀).finiteSupport (isCompact_closedBall 0 R₀)
      have hsum_eq : ∑ᶠ u, MeromorphicOn.divisor g B₀ u =
          1 + ∑ᶠ u, MeromorphicOn.divisor g₁ B₀ u := by
        rw [hdiv_eq]
        change ∑ᶠ u, (MeromorphicOn.divisor (fun w ↦ w - ρ₀) B₀ u + MeromorphicOn.divisor g₁ B₀ u) = _
        rw [finsum_add_distrib hfin1 hfin2, divisor_linear_factor_mem ρ₀ (hS hρ₀S)]
      have hsum₁ : ∑ᶠ u, MeromorphicOn.divisor g₁ B₀ u ≤ (N : ℤ) := by
        have hsum' : ∑ᶠ u, MeromorphicOn.divisor g B₀ u ≤ (N : ℤ) + 1 := by
          simpa [Nat.cast_succ] using hsum
        linarith
      obtain ⟨L₁, G, hG, hL₁S, hG_ne, hprod⟩ := ih g₁ hg₁ hg₁2 R₀ S hS hsum₁
      refine ⟨ρ₀ :: L₁, G, hG, ?_, hG_ne, ?_⟩
      · intro ρ hρ
        rcases List.mem_cons.mp hρ with rfl | hρ'
        · exact hρ₀S
        · exact hL₁S ρ hρ'
      · intro w
        rw [hfac w, hprod w, List.map_cons, List.prod_cons]
        ring

private lemma list_filter_length_le_sum_divisor (L : List ℂ)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) {z₀ : ℂ} (hz₀ : G z₀ ≠ 0)
    (CB : Set ℂ) (hCB : IsCompact CB) [DecidablePred (· ∈ CB)] :
    ((L.filter (fun ρ ↦ decide (ρ ∈ CB))).length : ℤ) ≤
      ∑ᶠ u, MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod) CB u := by
  have hsum_eq :
      ∑ᶠ u, MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod) CB u =
        ((L.filter (fun ρ ↦ decide (ρ ∈ CB))).length : ℤ) + ∑ᶠ u, MeromorphicOn.divisor G CB u := by
    induction L with
    | nil => simp
    | cons ρ L ih =>
      have hfun : (fun w ↦ G w * ((ρ :: L).map (fun r ↦ w - r)).prod) =
          fun w ↦ (w - ρ) * (G w * (L.map (fun r ↦ w - r)).prod) := by
        ext w
        simp only [List.map_cons, List.prod_cons]
        ring
      have hdiv : MeromorphicOn.divisor (fun w ↦ G w * ((ρ :: L).map (fun r ↦ w - r)).prod) CB =
          MeromorphicOn.divisor (fun w ↦ w - ρ) CB +
            MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) CB := by
        rw [hfun]
        refine MeromorphicOn.divisor_fun_mul
          (fun z _ ↦ (analyticAt_id.sub analyticAt_const).meromorphicAt)
          (fun z _ ↦ ((hG.fun_mul (differentiable_list_prod L)).analyticAt z).meromorphicAt)
          (fun z _ ↦ meromorphicOrderAt_ne_top_of_entire (g := fun w : ℂ ↦ w - ρ)
            (by fun_prop) (show (fun w : ℂ ↦ w - ρ) (ρ + 1) ≠ 0 by simp) z)
          (fun z _ ↦ by
            rw [((hG.fun_mul (differentiable_list_prod L)).analyticAt z).meromorphicOrderAt_eq]
            simpa using analyticOrderAt_list_prod_ne_top hG hz₀ L z)
      have hfin1 : Function.HasFiniteSupport (MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB) :=
        (MeromorphicOn.divisor (fun w : ℂ ↦ w - ρ) CB).finiteSupport hCB
      have hfin2 : Function.HasFiniteSupport
          (MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) CB) :=
        (MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) CB).finiteSupport hCB
      rw [hdiv]
      change ∑ᶠ u, (MeromorphicOn.divisor (fun w ↦ w - ρ) CB u +
          MeromorphicOn.divisor (fun w ↦ G w * (L.map (fun r ↦ w - r)).prod) CB u) = _
      rw [finsum_add_distrib hfin1 hfin2, ih]
      by_cases hρ : ρ ∈ CB
      · rw [divisor_linear_factor_mem ρ hρ]
        simp [hρ]
        ring
      · rw [divisor_linear_factor_notMem ρ hρ]
        simp [hρ]
  have hanG : AnalyticOnNhd ℂ G CB := fun z _ ↦ hG.analyticAt z
  have hG_nonneg : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor G CB u :=
    finsum_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hanG)
  linarith

private lemma list_filter_length_mono {α : Type*} (L : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun x hx ↦ hpq x (List.mem_cons_of_mem a hx))
    by_cases hp : p a = true
    · have hq : q a = true := hpq a (List.mem_cons_self) hp
      simp [hp, hq]
      omega
    · have hp_false : p a = false := Bool.eq_false_iff.mpr hp
      cases hq : q a
      · simp [hp_false, hq, ih']
      · simp [hp_false, hq]
        omega

private lemma list_prod_filter_partition (L : List ℂ) (p : ℂ → Bool) (φ : ℂ → ℂ) :
    (L.map φ).prod = ((L.filter p).map φ).prod * ((L.filter (fun x ↦ !p x)).map φ).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hpa : p a
    · simp [hpa, ih]
      ring
    · simp [hpa, ih]
      ring

private lemma list_prod_ne_zero {L : List ℂ} (hL : ∀ x ∈ L, x ≠ 0) : L.prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (hL a List.mem_cons_self)
      (ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)))

private lemma logDeriv_list_prod (L : List ℂ) (s : ℂ) (hs : ∀ ρ ∈ L, s - ρ ≠ 0) :
    logDeriv (fun w ↦ (L.map (fun ρ ↦ w - ρ)).prod) s = (L.map (fun ρ ↦ (s - ρ)⁻¹)).sum := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
    have hρ : s - ρ ≠ 0 := hs ρ (List.mem_cons_self)
    have hsL : ∀ r ∈ L, s - r ≠ 0 := fun r hr ↦ hs r (List.mem_cons_of_mem ρ hr)
    have hprod_ne : (L.map (fun r ↦ s - r)).prod ≠ 0 := by
      refine list_prod_ne_zero ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact hsL r hr
    have hfun : (fun w ↦ ((ρ :: L).map (fun r ↦ w - r)).prod) =
        (fun w ↦ w - ρ) * (fun w ↦ (L.map (fun r ↦ w - r)).prod) := by
      ext w
      simp [List.map_cons, List.prod_cons]
    rw [hfun, logDeriv_mul s hρ hprod_ne (by fun_prop) ((differentiable_list_prod L).differentiableAt)]
    rw [ih hsL, List.map_cons, List.sum_cons]
    congr 1
    rw [logDeriv_apply]
    have hd : deriv (fun w : ℂ ↦ w - ρ) s = 1 := by simp
    rw [hd, one_div]

private lemma norm_list_prod_ge (L : List ℂ) (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ L, r ≤ ‖f x‖) :
    r ^ L.length ≤ ‖(L.map f).prod‖ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    have ha : r ≤ ‖f a‖ := h a (List.mem_cons_self)
    have hL : r ^ L.length ≤ ‖(L.map f).prod‖ := ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    exact mul_le_mul ha hL (pow_nonneg hr L.length) (norm_nonneg _)

private lemma norm_list_prod_le (L : List ℂ) (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ L, ‖f x‖ ≤ r) :
    ‖(L.map f).prod‖ ≤ r ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    have ha : ‖f a‖ ≤ r := h a (List.mem_cons_self)
    have hL : ‖(L.map f).prod‖ ≤ r ^ L.length := ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    exact mul_le_mul ha hL (norm_nonneg _) hr

end Helpers

/-- **T39B.2**: Under `RiemannHypothesis` alone, for every `x ≥ 1` and `1 / 2 < σ ≤ 2`, the truncated
vertical line integral of `smoothedPerronIntegrand 1 x` along `Re s = σ` converges as `T → ∞` to
`psiOne x - (x - 1) ^ 2 / 2`. -/
theorem tendsto_intervalIntegral_smoothedPerron_of_rh (hRH : RiemannHypothesis) {x σ : ℝ}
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
    integrable_smoothedPerronIntegrand_vertical_of_rh hRH hx_pos (by norm_num) le_rfl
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
  obtain ⟨K, hK, hbound⟩ := norm_smoothedPerronIntegrand_le_of_rh_strip hRH hx_pos hσ1 hσ2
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
  have hshift := smoothed_perron_vertical_shift_one_of_rh hRH hx_pos hσ1 hσ2 hT
  change Complex.I • (∫ y : ℝ in (-T)..T, F 2 y) =
      Complex.I • (∫ y : ℝ in (-T)..T, F σ y) + capTop T - capBot T at hshift
  simp only [smul_eq_mul] at hshift
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hdiff : (∫ y : ℝ in (-T)..T, F 2 y) - (capTop T - capBot T) / Complex.I =
      ∫ y : ℝ in (-T)..T, F σ y := by
    field_simp [hI]
    linear_combination hshift
  rw [← mul_sub, hdiff]

/-- **T39B.3**: Under `RiemannHypothesis` alone, `entireL (1 : DirichletCharacter ℂ 1)` admits the
bucketed critical-line zero decomposition with zero `(σ - 1/2)⁻¹` blowup! -/
theorem exists_criticalLine_zero_decomp_of_rh (hRH : RiemannHypothesis) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ T : ℝ, 2 ≤ T →
        ∃ L : List ℂ,
          (∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 2) ∧
          (∀ k : ℤ,
            ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) ∧
          (∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 2 → -T ≤ t → t ≤ T →
            ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I) +
                ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
                  (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)).sum‖ ≤
              C₁ * Real.log (5 + |t|)) := by
  classical
  have hUpper : ∀ s : ℂ, 1 / 16 ≤ s.re →
      ‖entireL (1 : DirichletCharacter ℂ 1) s‖ ≤ 33 * (‖s‖ + 1) ^ 2 :=
    fun _ hs ↦ norm_entireL_one_le_of_re_ge hs
  have hLower : ∀ t : ℝ,
      (1 / 2 : ℝ) ≤ ‖entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
    half_le_norm_entireL_one_vertical_two
  let C₀ : ℝ := 5 / Real.log (31 / 30)
  have hC₀ : 0 < C₀ := div_pos (by norm_num) (Real.log_pos (by norm_num))
  let R_BC : ℝ := 29 / 16
  let r_BC : ℝ := 3 / 2
  let K_BC : ℝ := 4 * (R_BC + r_BC) / (R_BC - r_BC) ^ 2
  let C₁ : ℝ := K_BC * (5 + C₀ * Real.log 64)
  have hK_BC : 0 < K_BC := by dsimp [K_BC, R_BC, r_BC]; positivity
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₀, C₁, hC₀, hC₁, fun T hT ↦ ?_⟩
  let f := entireL (1 : DirichletCharacter ℂ 1)
  have hf_diff : Differentiable ℂ f := differentiable_entireL 1
  have hf2 : f 2 ≠ 0 := by
    have hlow := hLower 0
    have h2 : (2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 2 := by simp
    rw [h2] at hlow
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hlow)
  let K_T : Set ℂ := {w : ℂ | w.re = 1 / 2 ∧ |w.im| ≤ T + 2}
  let B₀ : Set ℂ := Metric.closedBall (0 : ℂ) (T + 3)
  have hKT_sub : K_T ⊆ B₀ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre_im : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [← hre_im]
      _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |w.re| + |w.im| := by simp [Complex.norm_real]
      _ ≤ 1 / 2 + (T + 2) := by
          rw [hw.1]
          have : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
          linarith [hw.2]
      _ ≤ T + 3 := by linarith
  let N : ℕ := (∑ᶠ u, MeromorphicOn.divisor f B₀ u).toNat
  have hN : ∑ᶠ u, MeromorphicOn.divisor f B₀ u ≤ (N : ℤ) := Int.self_le_toNat _
  obtain ⟨L, G, hG_diff, hL_KT, hG_ne_KT, hf_eq⟩ :=
    extract_zeros_aux N f hf_diff hf2 (T + 3) K_T hKT_sub hN
  have hG2 : G 2 ≠ 0 := by
    intro h0
    apply hf2
    rw [hf_eq 2, h0, zero_mul]
  refine ⟨L, hL_KT, ?_, ?_⟩
  · -- Part 1: unit vertical bucket bound
    intro k
    let c_k : ℂ := (2 : ℂ) + (k : ℂ) * Complex.I
    let CB_k : Set ℂ := Metric.closedBall c_k (15 / 8)
    have h_sub_bucket : ∀ ρ ∈ L,
        decide ((k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1) = true →
        decide (ρ ∈ CB_k) = true := by
      intro ρ hρL hρk
      rw [decide_eq_true_eq] at hρk ⊢
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hre : ρ.re = 1 / 2 := (hL_KT ρ hρL).1
      have hsq : ‖ρ - c_k‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_diff : (ρ - c_k).re = -3 / 2 := by simp [c_k, hre]; ring
        have him_diff : (ρ - c_k).im = ρ.im - (k : ℝ) := by simp [c_k]
        rw [hre_diff, him_diff]
        have h0 : 0 ≤ ρ.im - (k : ℝ) := sub_nonneg.mpr hρk.1
        have h1 : ρ.im - (k : ℝ) < 1 := sub_lt_iff_lt_add'.mpr hρk.2
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    have hlen1 : (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length ≤
        (L.filter (fun ρ ↦ decide (ρ ∈ CB_k))).length :=
      list_filter_length_mono L _ _ h_sub_bucket
    have hlen2 : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_k))).length : ℤ) ≤
        ∑ᶠ u, MeromorphicOn.divisor f CB_k u := by
      have hfun : f = fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod := funext hf_eq
      rw [hfun]
      exact list_filter_length_le_sum_divisor L hG_diff hG2 CB_k (isCompact_closedBall c_k (15 / 8))
    have hlen3 := sum_divisor_entireL_le hUpper hLower (k : ℝ)
    have hlen1' : ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        ((L.filter (fun ρ ↦ decide (ρ ∈ CB_k))).length : ℝ) := by exact_mod_cast hlen1
    have hlen2' : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_k))).length : ℝ) ≤
        ((∑ᶠ u, MeromorphicOn.divisor f CB_k u : ℤ) : ℝ) := by exact_mod_cast hlen2
    exact hlen1'.trans (hlen2'.trans (by simpa [c_k, CB_k, C₀] using hlen3))
  · -- Part 2: local pole-subtracted Borel–Carathéodory bound
    intro σ t hσ_gt hσ_le ht_low ht_high
    let c_t : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    let p_near : ℂ → Bool := fun ρ ↦ decide (|ρ.im - t| ≤ 9 / 8)
    let L_near := L.filter p_near
    let L_far := L.filter (fun ρ ↦ !p_near ρ)
    let H_t : ℂ → ℂ := fun w ↦ G w * (L_far.map (fun ρ ↦ w - ρ)).prod
    have hH_diff : Differentiable ℂ H_t := hG_diff.mul (differentiable_list_prod L_far)
    have hf_H : ∀ w : ℂ, f w = H_t w * (L_near.map (fun ρ ↦ w - ρ)).prod := by
      intro w
      rw [hf_eq w, list_prod_filter_partition L p_near (fun ρ ↦ w - ρ)]
      dsimp [H_t, L_near, L_far]
      ring
    -- Every zero of f in closedBall c_t (15/8) has w.re = 1/2
    have h_f_zero_re : ∀ w ∈ Metric.closedBall c_t (15 / 8), f w = 0 → w.re = 1 / 2 := by
      intro w hw hfw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hre_ge : 1 / 8 ≤ w.re := by
        have h1 : |w.re - 2| ≤ 15 / 8 := by
          have := Complex.abs_re_le_norm (w - c_t)
          simpa [c_t] using this.trans hw
        linarith [(abs_le.mp h1).1]
      by_contra hne_half
      rcases lt_or_gt_of_ne hne_half with hlt | hgt
      · have hw1 : w ≠ 1 := by
          intro h1
          rw [h1, Complex.one_re] at hlt
          linarith
        have hL_zero : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) w = 0 := by
          have hdef : f w = (w - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) w := by
            dsimp [f, entireL]
            simp only [↓reduceIte]
            dsimp [DirichletCharacter.LFunctionTrivChar₁]
            rw [Function.update_of_ne hw1]
          rw [hdef, mul_eq_zero] at hfw
          exact hfw.resolve_left (sub_ne_zero.mpr hw1)
        have hz : riemannZeta w = 0 := by
          simpa [DirichletCharacter.LFunction_modOne_eq] using hL_zero
        have htriv : ¬∃ n : ℕ, w = -2 * ((n : ℂ) + 1) := by
          rintro ⟨n, rfl⟩
          have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        exact hne_half (hRH w hz htriv hw1)
      · exact entireL_one_ne_zero_of_rh hRH hgt hfw
    -- H_t is non-vanishing on closedBall c_t (15 / 8)
    have hH_ne : ∀ w ∈ Metric.closedBall c_t (15 / 8), H_t w ≠ 0 := by
      intro w hw hHw
      have hfw : f w = 0 := by rw [hf_H w, hHw, zero_mul]
      have hw_re : w.re = 1 / 2 := h_f_zero_re w hw hfw
      have hw_im : |w.im| ≤ T + 2 := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        have h1 : |w.im - t| ≤ 15 / 8 := by
          have := Complex.abs_im_le_norm (w - c_t)
          simpa [c_t] using this.trans hw
        have ht_abs : |t| ≤ T := abs_le.mpr ⟨ht_low, ht_high⟩
        calc |w.im| = |(w.im - t) + t| := by ring_nf
          _ ≤ |w.im - t| + |t| := abs_add_le _ _
          _ ≤ 15 / 8 + T := add_le_add h1 ht_abs
          _ ≤ T + 2 := by linarith
      have hw_KT : w ∈ K_T := ⟨hw_re, hw_im⟩
      have hGw_ne : G w ≠ 0 := hG_ne_KT w hw_KT
      have hfar_zero : (L_far.map (fun ρ ↦ w - ρ)).prod = 0 := by
        dsimp [H_t] at hHw
        rw [mul_eq_zero] at hHw
        exact hHw.resolve_left hGw_ne
      rw [List.prod_eq_zero_iff, List.mem_map] at hfar_zero
      obtain ⟨ρ, hρ_far, hρ_eq⟩ := hfar_zero
      have hw_eq_ρ : w = ρ := sub_eq_zero.mp hρ_eq
      rw [← hw_eq_ρ] at hρ_far
      have hρ_not_near : ¬(|w.im - t| ≤ 9 / 8) := by
        have := (List.mem_filter.mp hρ_far).2
        simpa [p_near] using this
      have him_gt : 9 / 8 < |w.im - t| := lt_of_not_ge hρ_not_near
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hsq : (15 / 8 : ℝ) ^ 2 < ‖w - c_t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_diff : (w - c_t).re = -3 / 2 := by simp [c_t, hw_re]; ring
        have him_diff : (w - c_t).im = w.im - t := by simp [c_t]
        rw [hre_diff, him_diff]
        have him_sq : (9 / 8 : ℝ) ^ 2 < (w.im - t) ^ 2 := by
          rw [← sq_abs (w.im - t)]
          nlinarith
        linarith
      have hsq_le : ‖w - c_t‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by nlinarith [norm_nonneg (w - c_t)]
      linarith
    -- Every ρ ∈ L_near lies in closedBall c_t (15 / 8)
    have hL_near_ball : ∀ ρ ∈ L_near, ρ ∈ Metric.closedBall c_t (15 / 8) := by
      intro ρ hρ
      have hρL : ρ ∈ L := (List.mem_filter.mp hρ).1
      have hρ_near : |ρ.im - t| ≤ 9 / 8 := by
        simpa [p_near] using (List.mem_filter.mp hρ).2
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hre : ρ.re = 1 / 2 := (hL_KT ρ hρL).1
      have hsq : ‖ρ - c_t‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_diff : (ρ - c_t).re = -3 / 2 := by simp [c_t, hre]; ring
        have him_diff : (ρ - c_t).im = ρ.im - t := by simp [c_t]
        rw [hre_diff, him_diff]
        have him_sq : (ρ.im - t) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs (ρ.im - t)]
          nlinarith [abs_nonneg (ρ.im - t)]
        linarith
      exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    -- Bound on L_near.length via Step 1 + Step 3
    have h_near_len : (L_near.length : ℝ) ≤ C₀ * Real.log (5 + |t|) := by
      let CB_t := Metric.closedBall c_t (15 / 8)
      have h_sub : ∀ ρ ∈ L, p_near ρ = true → decide (ρ ∈ CB_t) = true := by
        intro ρ hρL hpn
        rw [decide_eq_true_eq]
        exact hL_near_ball ρ (List.mem_filter.mpr ⟨hρL, hpn⟩)
      have h1 : L_near.length ≤ (L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length :=
        list_filter_length_mono L p_near _ h_sub
      have h2 : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length : ℤ) ≤
          ∑ᶠ u, MeromorphicOn.divisor f CB_t u := by
        have hfun : f = fun w ↦ G w * (L.map (fun ρ ↦ w - ρ)).prod := funext hf_eq
        rw [hfun]
        exact list_filter_length_le_sum_divisor L hG_diff hG2 CB_t (isCompact_closedBall c_t (15 / 8))
      have h3 := sum_divisor_entireL_le hUpper hLower t
      have h1' : (L_near.length : ℝ) ≤ ((L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length : ℝ) := by
        exact_mod_cast h1
      have h2' : ((L.filter (fun ρ ↦ decide (ρ ∈ CB_t))).length : ℝ) ≤
          ((∑ᶠ u, MeromorphicOn.divisor f CB_t u : ℤ) : ℝ) := by
        exact_mod_cast h2
      exact h1'.trans (h2'.trans (by simpa [c_t, CB_t, C₀] using h3))
    -- Upper bound on ‖H_t w‖ on ball c_t R_BC via Maximum Modulus on sphere c_t (61 / 32)
    let M_H : ℝ := 33 * (5 + |t|) ^ 2 * 32 ^ L_near.length
    have hH_upper : ∀ w ∈ Metric.ball c_t R_BC, ‖H_t w‖ ≤ M_H := by
      have hsphere : ∀ w ∈ Metric.sphere c_t (61 / 32), ‖H_t w‖ ≤ M_H := by
        intro w hw
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        have hre : 1 / 16 ≤ w.re := by
          have h1 : |w.re - 2| ≤ 61 / 32 := by
            have := Complex.abs_re_le_norm (w - c_t)
            simpa [c_t] using this.trans hw.le
          linarith [(abs_le.mp h1).1]
        have hnorm_c : ‖c_t‖ ≤ 2 + |t| := by
          calc ‖c_t‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = 2 + |t| := by simp [Complex.norm_real]
        have hnorm_w : ‖w‖ + 1 ≤ 5 + |t| := by
          calc ‖w‖ + 1 = ‖(w - c_t) + c_t‖ + 1 := by ring_nf
            _ ≤ ‖w - c_t‖ + ‖c_t‖ + 1 := by linarith [norm_add_le (w - c_t) c_t]
            _ ≤ 61 / 32 + (2 + |t|) + 1 := by linarith [hw.le, hnorm_c]
            _ ≤ 5 + |t| := by linarith
        have hf_w : ‖f w‖ ≤ 33 * (5 + |t|) ^ 2 := by
          have hz_nonneg : 0 ≤ ‖w‖ + 1 := by positivity
          calc ‖f w‖ ≤ 33 * (‖w‖ + 1) ^ 2 := hUpper w hre
            _ ≤ 33 * (5 + |t|) ^ 2 := by gcongr
        have hprod_ge : (1 / 32 : ℝ) ^ L_near.length ≤ ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ := by
          refine norm_list_prod_ge L_near (fun ρ ↦ w - ρ) (by norm_num) ?_
          intro ρ hρ
          have hρ_ball := hL_near_ball ρ hρ
          rw [Metric.mem_closedBall, dist_eq_norm] at hρ_ball
          have htri : ‖w - c_t‖ ≤ ‖w - ρ‖ + ‖ρ - c_t‖ := by
            calc ‖w - c_t‖ = ‖(w - ρ) + (ρ - c_t)‖ := by ring_nf
              _ ≤ ‖w - ρ‖ + ‖ρ - c_t‖ := norm_add_le _ _
          linarith
        have hprod_pos : 0 < ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ :=
          lt_of_lt_of_le (by positivity) hprod_ge
        calc ‖H_t w‖ = ‖H_t w‖ * ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ /
                ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ :=
              (mul_div_cancel_right₀ _ hprod_pos.ne').symm
          _ = ‖f w‖ / ‖(L_near.map (fun ρ ↦ w - ρ)).prod‖ := by
              rw [← norm_mul, ← hf_H w]
          _ ≤ (33 * (5 + |t|) ^ 2) / (1 / 32 : ℝ) ^ L_near.length :=
              div_le_div₀ (by positivity) hf_w (by positivity) hprod_ge
          _ = M_H := by
              dsimp [M_H]
              rw [one_div, inv_pow, div_inv_eq_mul]
      intro w hw
      have hw_cl : w ∈ closure (Metric.ball c_t (61 / 32)) := by
        rw [closure_ball c_t (by norm_num : (61 / 32 : ℝ) ≠ 0)]
        rw [Metric.mem_ball] at hw
        rw [Metric.mem_closedBall]
        exact hw.le.trans (by dsimp [R_BC]; norm_num)
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hH_diff.diffContOnCl ?_ hw_cl
      rw [frontier_ball c_t (by norm_num : (61 / 32 : ℝ) ≠ 0)]
      exact hsphere
    -- Lower bound on ‖H_t c_t‖
    let m_H : ℝ := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L_near.length
    have hH_lower : m_H ≤ ‖H_t c_t‖ := by
      have hprod_le : ‖(L_near.map (fun ρ ↦ c_t - ρ)).prod‖ ≤ (2 : ℝ) ^ L_near.length := by
        refine norm_list_prod_le L_near (fun ρ ↦ c_t - ρ) (by norm_num) ?_
        intro ρ hρ
        have hρ_ball := hL_near_ball ρ hρ
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hρ_ball
        exact hρ_ball.trans (by norm_num)
      have hfc : (1 / 2 : ℝ) ≤ ‖f c_t‖ := hLower t
      rw [hf_H c_t, norm_mul] at hfc
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ L_near.length := by positivity
      calc m_H = (1 / 2 : ℝ) / (2 : ℝ) ^ L_near.length := by
            dsimp [m_H]; rw [one_div, inv_pow, div_eq_mul_inv]
        _ ≤ (‖H_t c_t‖ * ‖(L_near.map (fun ρ ↦ c_t - ρ)).prod‖) / (2 : ℝ) ^ L_near.length :=
            div_le_div_of_nonneg_right hfc h2pow_pos.le
        _ ≤ (‖H_t c_t‖ * (2 : ℝ) ^ L_near.length) / (2 : ℝ) ^ L_near.length := by
            gcongr
        _ = ‖H_t c_t‖ := mul_div_cancel_right₀ _ h2pow_pos.ne'
    -- Holomorphic logarithm of H_t on ball c_t R_BC + Borel–Carathéodory
    have hR_BC_pos : 0 < R_BC := by dsimp [R_BC]; norm_num
    have hH_ne_ball : ∀ w ∈ Metric.ball c_t R_BC, H_t w ≠ 0 := by
      intro w hw
      apply hH_ne w
      rw [Metric.mem_ball] at hw
      rw [Metric.mem_closedBall]
      exact hw.le.trans (by dsimp [R_BC]; norm_num)
    obtain ⟨g, hg_diff, hgc, hg_exp, hg_deriv⟩ :=
      exists_holomorphic_log_on_ball hR_BC_pos hH_diff.differentiableOn hH_ne_ball
    let A : ℝ := 5 * Real.log (5 + |t|) + (L_near.length : ℝ) * Real.log 64
    have h5t_ge : (5 : ℝ) ≤ 5 + |t| := le_add_of_nonneg_right (abs_nonneg t)
    have hlog5t_pos : 0 < Real.log (5 + |t|) := Real.log_pos (by linarith)
    have hA_nonneg : 0 ≤ A := by
      dsimp [A]
      positivity
    have hg_re : ∀ w ∈ Metric.ball c_t R_BC, (g w - g c_t).re ≤ A := by
      intro w hw
      rw [hgc, sub_zero]
      have h5t_pos : 0 < 5 + |t| := by linarith
      have hm_pos : 0 < m_H := by dsimp [m_H]; positivity
      have hH_c_pos : 0 < ‖H_t c_t‖ := lt_of_lt_of_le hm_pos hH_lower
      have hratio_le : ‖H_t w‖ / ‖H_t c_t‖ ≤ (5 + |t|) ^ 5 * (64 : ℝ) ^ L_near.length := by
        have h1 : ‖H_t w‖ / ‖H_t c_t‖ ≤ M_H / m_H :=
          div_le_div₀ (by positivity) (hH_upper w hw) hm_pos hH_lower
        have h2 : M_H / m_H = 66 * (5 + |t|) ^ 2 * (64 : ℝ) ^ L_near.length := by
          dsimp [M_H, m_H]
          have hdiv_pow : (32 : ℝ) ^ L_near.length / (1 / 2 : ℝ) ^ L_near.length =
              (64 : ℝ) ^ L_near.length := by
            rw [← div_pow]
            norm_num
          calc (33 * (5 + |t|) ^ 2 * (32 : ℝ) ^ L_near.length) / ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L_near.length)
              = (33 / (1 / 2)) * (5 + |t|) ^ 2 * ((32 : ℝ) ^ L_near.length / (1 / 2 : ℝ) ^ L_near.length) := by ring
            _ = 66 * (5 + |t|) ^ 2 * (64 : ℝ) ^ L_near.length := by rw [hdiv_pow]; ring
        have h3 : (66 : ℝ) ≤ (5 + |t|) ^ 3 := by nlinarith
        calc ‖H_t w‖ / ‖H_t c_t‖ ≤ 66 * (5 + |t|) ^ 2 * (64 : ℝ) ^ L_near.length := h1.trans_eq h2
          _ ≤ (5 + |t|) ^ 3 * (5 + |t|) ^ 2 * (64 : ℝ) ^ L_near.length := by gcongr
          _ = (5 + |t|) ^ 5 * (64 : ℝ) ^ L_near.length := by ring
      have h_exp_eq : Real.exp (g w).re = ‖H_t w‖ / ‖H_t c_t‖ := by
        rw [← Complex.norm_exp, hg_exp w hw, norm_div]
      have h_exp_A : Real.exp A = (5 + |t|) ^ 5 * (64 : ℝ) ^ L_near.length := by
        dsimp [A]
        rw [show (5 : ℝ) * Real.log (5 + |t|) = ((5 : ℕ) : ℝ) * Real.log (5 + |t|) by norm_num,
          Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log h5t_pos, Real.exp_log (by norm_num)]
      rw [← Real.exp_le_exp, h_exp_eq, h_exp_A]
      exact hratio_le
    have hs_in_rBC : s ∈ Metric.closedBall c_t r_BC := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : s - c_t = ((σ - 2 : ℝ) : ℂ) := by
        dsimp [s, c_t]
        push_cast
        ring
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      dsimp [r_BC]
      linarith
    have hs_in_RBC : s ∈ Metric.ball c_t R_BC :=
      Metric.closedBall_subset_ball (by dsimp [r_BC, R_BC]; norm_num) hs_in_rBC
    have hBC := norm_deriv_le_borelCaratheodory
      (by dsimp [r_BC]; norm_num) (by dsimp [r_BC, R_BC]; norm_num)
      hA_nonneg hg_diff hg_re hs_in_rBC
    rw [hg_deriv s hs_in_RBC] at hBC
    have hH_bound : ‖logDeriv H_t s‖ ≤ C₁ * Real.log (5 + |t|) := by
      have hA_bound : A ≤ (5 + C₀ * Real.log 64) * Real.log (5 + |t|) := by
        dsimp [A]
        calc 5 * Real.log (5 + |t|) + (L_near.length : ℝ) * Real.log 64
            ≤ 5 * Real.log (5 + |t|) + (C₀ * Real.log (5 + |t|)) * Real.log 64 := by gcongr
          _ = (5 + C₀ * Real.log 64) * Real.log (5 + |t|) := by ring
      calc ‖logDeriv H_t s‖ ≤ 4 * A * (R_BC + r_BC) / (R_BC - r_BC) ^ 2 := hBC
        _ = K_BC * A := by dsimp [K_BC]; ring
        _ ≤ K_BC * ((5 + C₀ * Real.log 64) * Real.log (5 + |t|)) :=
            mul_le_mul_of_nonneg_left hA_bound hK_BC.le
        _ = C₁ * Real.log (5 + |t|) := by dsimp [C₁]; ring
    -- Relate logDeriv f s to logDeriv H_t s + ∑ (s - ρ)⁻¹
    have hs_ne_ρ : ∀ ρ ∈ L_near, s - ρ ≠ 0 := by
      intro ρ hρ h0
      have hρ_re : ρ.re = 1 / 2 := (hL_KT ρ (List.mem_filter.mp hρ).1).1
      have hs_re : s.re = σ := by simp [s]
      have : s.re - ρ.re = 0 := by
        rw [← Complex.sub_re, h0, Complex.zero_re]
      linarith
    have hprod_ne : (L_near.map (fun ρ ↦ s - ρ)).prod ≠ 0 := by
      refine list_prod_ne_zero ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨ρ, hρ, rfl⟩ := hx
      exact hs_ne_ρ ρ hρ
    have hH_s_ne : H_t s ≠ 0 := hH_ne_ball s hs_in_RBC
    have hlog_eq : logDeriv f s =
        logDeriv H_t s + (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum := by
      have hf_fun : f = H_t * (fun w ↦ (L_near.map (fun ρ ↦ w - ρ)).prod) := funext hf_H
      rw [hf_fun, logDeriv_mul s hH_s_ne hprod_ne hH_diff.differentiableAt
        (differentiable_list_prod L_near).differentiableAt,
        logDeriv_list_prod L_near s hs_ne_ρ]
    have hsum_eq : -logDeriv f s +
        ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)).sum = -logDeriv H_t s := by
      change -logDeriv f s + (L_near.map (fun ρ ↦ (s - ρ)⁻¹)).sum = -logDeriv H_t s
      rw [hlog_eq]
      ring
    rw [hsum_eq, norm_neg]
    exact hH_bound

end Andrica
