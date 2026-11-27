import Andrica.ZetaVerticalBounds
import Andrica.SmoothedPerron
import Andrica.ShortIntervalKernel
import Andrica.ExplicitBridges
import Andrica.Asymptotic
import Andrica.Verified
import Andrica.PhaseTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Track F — Zero-Bridge Sub-`1/2` Smarandache–Andrica & All-`n` Polylogarithmic Theorem (`T36`–`T37`)

Fuses `ZetaVerticalBounds` (`T35`), `SmoothedPerron` (`T28`, `T32`), and `ShortIntervalKernel` (`T34`)
to **completely eliminate analytic bridge hypotheses** for:
1. `psiOne_sub_half_sq_eq_smoothedPerron_vertical_of_grh`: Full improper vertical Perron representation
   along any `σ = 1 / 2 + δ` (`0 < δ ≤ 3 / 2`) under `[Fact DirichletLNonvanishingRightOfHalf]`.
2. `abs_psi_sub_self_le_five_hundred_log_pow_four_of_grh`: Explicit bridge-free GRH Chebyshev error bound
   `|Chebyshev.psi x - x| ≤ 500 * √x * (log x)^4` for all `x ≥ 250,000`.
3. `andricaDiff_le_all_n_log_pow_four_of_grh`: Explicit **zero-bridge, all-`n` (`∀ n : ℕ`, zero cutoff)**
   polylogarithmic bound `andricaDiff n ≤ max 1 (8016 * (log p_n)^4)`.
4. `tendsto_smarandacheDiff_zero_of_solved_grh` & `eventually_smarandacheDiff_lt_one_of_solved_grh`:
   **Zero-Bridge Sub-`1/2` Smarandache–Andrica Phase Transition Theorem** — for **every** strictly
   sub-`1/2` exponent `0 < α < 1 / 2`, `p_{n+1}^α - p_n^α → 0` (and `< 1` eventually) directly from
   `[Fact DirichletLNonvanishingRightOfHalf]` with **zero** unproved analytic bridges!
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Predicate packaging the `T35d` vertical `logDeriv` bound. -/
def ZetaLogDerivVerticalBound : Prop :=
  ∀ {δ σ : ℝ} (t : ℝ), 0 < δ → δ ≤ 3 / 2 → 1 / 2 + δ ≤ σ → σ ≤ 2 →
    ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (48 / δ ^ 2) * Real.log (|t| + 4)

/-- Discharges `ZetaLogDerivVerticalBound` directly from `[Fact DirichletLNonvanishingRightOfHalf]` (`T35d`). -/
theorem zetaLogDerivVerticalBound_of_grh [Fact DirichletLNonvanishingRightOfHalf] :
    ZetaLogDerivVerticalBound :=
  fun t hδ0 hδ hσ1 hσ2 ↦ norm_logDeriv_entireL_one_le_of_grh t hδ0 hδ hσ1 hσ2

private lemma log_le_four_mul_rpow_quarter {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have h1 : Real.log (u ^ ((1 : ℝ) / 4)) = ((1 : ℝ) / 4) * Real.log u :=
    Real.log_rpow hu _
  have h2 : Real.log (u ^ ((1 : ℝ) / 4)) ≤ u ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)
  linarith

/-- **T36a (Elementary Improper Tail Integral of `log t / t^2`)**:
For every `M ≥ 1`, `∫ t : ℝ in Set.Ioi M, Real.log t / t ^ 2 = (Real.log M + 1) / M`
and `t ↦ Real.log t / t ^ 2` is integrable on `Set.Ioi M`. -/
theorem integral_Ioi_log_div_sq {M : ℝ} (hM : 1 ≤ M) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.log t / t ^ 2) (Set.Ioi M) ∧
      (∫ t : ℝ in Set.Ioi M, Real.log t / t ^ 2) = (Real.log M + 1) / M := by
  let g : ℝ → ℝ := fun t ↦ -(Real.log t + 1) / t
  have hderiv : ∀ t ∈ Set.Ici M, HasDerivAt g (Real.log t / t ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [show M ≤ t from ht]
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hnum : HasDerivAt (fun u ↦ -(Real.log u + 1)) (-t⁻¹) t := (hlog.add_const 1).neg
    have hg := hnum.div (hasDerivAt_id t) ht_pos.ne'
    refine hg.congr_deriv ?_
    simp only [id_eq]
    field_simp [ht_pos.ne']
    ring
  have hg'_nonneg : ∀ t ∈ Set.Ioi M, 0 ≤ Real.log t / t ^ 2 := by
    intro t ht
    exact div_nonneg (Real.log_nonneg (by linarith [show M < t from ht])) (sq_nonneg t)
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 5 * t ^ (-(3 / 4 : ℝ))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht_pos : 0 < t := by linarith
      have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hlog_le : Real.log t ≤ 4 * t ^ ((1 : ℝ) / 4) := log_le_four_mul_rpow_quarter ht_pos
      have h1_le : (1 : ℝ) ≤ t ^ ((1 : ℝ) / 4) := Real.one_le_rpow ht1 (by norm_num)
      have hrpow_div : t ^ ((1 : ℝ) / 4) / t = t ^ (-(3 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
        congr 1
        norm_num
      have hnorm : ‖g t‖ = (Real.log t + 1) / t := by
        dsimp [g]
        rw [abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos ht_pos]
      rw [hnorm]
      calc (Real.log t + 1) / t
          ≤ (4 * t ^ ((1 : ℝ) / 4) + t ^ ((1 : ℝ) / 4)) / t := by gcongr
        _ = 5 * (t ^ ((1 : ℝ) / 4) / t) := by ring
        _ = 5 * t ^ (-(3 / 4 : ℝ)) := by rw [hrpow_div]
    · exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 5).trans
        (by rw [mul_zero])
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg hg_tendsto, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg hg_tendsto]
  dsimp [g]
  ring

private lemma continuous_smoothedPerronIntegrand_vertical [Fact DirichletLNonvanishingRightOfHalf]
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 < σ) :
    Continuous (fun t : ℝ ↦
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hcontOn : ContinuousOn (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x)
      {s : ℂ | 1 / 2 < s.re} :=
    (differentiableOn_smoothedPerronIntegrand_rightOfHalf (1 : DirichletCharacter ℂ 1) hx).continuousOn
  have hline : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine hcontOn.comp_continuous hline fun t ↦ ?_
  simpa using hσ

private lemma integrable_smoothedPerronIntegrand_vertical [Fact DirichletLNonvanishingRightOfHalf]
    (hbound : ZetaLogDerivVerticalBound) {x δ : ℝ} (hx : 0 < x)
    (hδ0 : 0 < δ) (hδ : δ ≤ 3 / 2) :
    let σ : ℝ := 1 / 2 + δ
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  intro σ
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_le : σ ≤ 2 := by dsimp [σ]; linarith
  have hcont := continuous_smoothedPerronIntegrand_vertical hx hσ_gt
  have hbase : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + ‖t‖) ^ (-(7 / 4 : ℝ))) :=
    integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 7 / 4)
  let C : ℝ := (48 / δ ^ 2) * (4 * (4 : ℝ) ^ ((1 : ℝ) / 4)) * x ^ (σ + 1) * 8
  refine (hbase.const_mul C).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs1_re : (s + 1).re = σ + 1 := by simp [s]
  have hlog_bound := hbound t hδ0 hδ le_rfl hσ_le
  have hlog_rpow : Real.log (|t| + 4) ≤ 4 * (|t| + 4) ^ ((1 : ℝ) / 4) :=
    log_le_four_mul_rpow_quarter (by positivity)
  have hadd4 : |t| + 4 ≤ 4 * (1 + |t|) := by linarith [abs_nonneg t]
  have hs_sq : ‖s‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s, pow_two]
  have hs1_sq : ‖s + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s, pow_two]
  have hs_le_hs1 : ‖s‖ ≤ ‖s + 1‖ := by
    have hsq : ‖s‖ ^ 2 ≤ ‖s + 1‖ ^ 2 := by rw [hs_sq, hs1_sq]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1))).mp hsq
  have h1_add_sq : (1 + |t|) ^ 2 ≤ 8 * (σ ^ 2 + t ^ 2) := by
    have hsq_pos : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
    have h2t : 2 * |t| ≤ 1 + t ^ 2 := by
      have hsq : (|t| - 1) ^ 2 = |t| ^ 2 - 2 * |t| + 1 := by ring
      rw [sq_abs] at hsq
      linarith
    have hσ_ge : 1 / 2 ≤ σ := hσ_gt.le
    have hσ2 : (1 / 4 : ℝ) ≤ σ ^ 2 := by nlinarith
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have habs_sq : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
    rw [habs_sq, sq_abs]
    linarith [h2t, hσ2, ht2]
  have hden_ge : (1 + |t|) ^ 2 / 8 ≤ ‖s‖ * ‖s + 1‖ := by
    calc (1 + |t|) ^ 2 / 8
        ≤ σ ^ 2 + t ^ 2 := by linarith
      _ = ‖s‖ ^ 2 := hs_sq.symm
      _ = ‖s‖ * ‖s‖ := sq ‖s‖
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hs_le_hs1 (norm_nonneg s)
  have hden_pos : 0 < (1 + |t|) ^ 2 / 8 := by positivity
  have hinv_den : (‖s‖ * ‖s + 1‖)⁻¹ ≤ 8 * (1 + |t|) ^ (-2 : ℝ) := by
    have h1 : (‖s‖ * ‖s + 1‖)⁻¹ ≤ ((1 + |t|) ^ 2 / 8)⁻¹ := inv_anti₀ hden_pos hden_ge
    have h2 : ((1 + |t|) ^ 2 / 8)⁻¹ = 8 * (1 + |t|) ^ (-2 : ℝ) := by
      rw [inv_div, div_eq_mul_inv, mul_comm, Real.rpow_neg (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    exact h1.trans_eq h2
  have hrpow_comb : (1 + |t|) ^ ((1 : ℝ) / 4) * (1 + |t|) ^ (-2 : ℝ) =
      (1 + ‖t‖) ^ (-(7 / 4 : ℝ)) := by
    have h1t_pos : 0 < 1 + |t| := by positivity
    rw [← Real.rpow_add h1t_pos, Real.norm_eq_abs]
    congr 1
    norm_num
  have hker : ‖(x : ℂ) ^ (s + 1) / (s * (s + 1))‖ ≤ x ^ (σ + 1) * (8 * (1 + |t|) ^ (-2 : ℝ)) := by
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hs1_re, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv_den (by positivity)
  have hlog_nonneg : 0 ≤ Real.log (|t| + 4) := Real.log_nonneg (by linarith [abs_nonneg t])
  calc ‖smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x s‖
      = ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖ * ‖(x : ℂ) ^ (s + 1) / (s * (s + 1))‖ := by
          unfold smoothedPerronIntegrand
          rw [norm_mul, norm_neg]
    _ ≤ ((48 / δ ^ 2) * Real.log (|t| + 4)) * (x ^ (σ + 1) * (8 * (1 + |t|) ^ (-2 : ℝ))) :=
          mul_le_mul hlog_bound hker (norm_nonneg _) (mul_nonneg (by positivity) hlog_nonneg)
    _ ≤ ((48 / δ ^ 2) * (4 * (4 : ℝ) ^ ((1 : ℝ) / 4) * (1 + |t|) ^ ((1 : ℝ) / 4))) *
          (x ^ (σ + 1) * (8 * (1 + |t|) ^ (-2 : ℝ))) := by
          gcongr
          calc Real.log (|t| + 4) ≤ 4 * (|t| + 4) ^ ((1 : ℝ) / 4) := hlog_rpow
            _ ≤ 4 * (4 * (1 + |t|)) ^ ((1 : ℝ) / 4) := by gcongr
            _ = 4 * ((4 : ℝ) ^ ((1 : ℝ) / 4) * (1 + |t|) ^ ((1 : ℝ) / 4)) := by
                rw [Real.mul_rpow (by norm_num) (by positivity)]
            _ = 4 * (4 : ℝ) ^ ((1 : ℝ) / 4) * (1 + |t|) ^ ((1 : ℝ) / 4) := by ring
    _ = C * ((1 + |t|) ^ ((1 : ℝ) / 4) * (1 + |t|) ^ (-2 : ℝ)) := by dsimp [C]; ring
    _ = C * (1 + ‖t‖) ^ (-(7 / 4 : ℝ)) := by rw [hrpow_comb]

private lemma tendsto_smoothedPerron_horizontal_cap [Fact DirichletLNonvanishingRightOfHalf]
    (hbound : ZetaLogDerivVerticalBound) {x δ sgn : ℝ} (hx : 1 ≤ x)
    (hδ0 : 0 < δ) (hδ : δ ≤ 3 / 2) (hsgn : |sgn| = 1) :
    let σ : ℝ := 1 / 2 + δ
    Filter.Tendsto
      (fun T : ℝ ↦
        ∫ u : ℝ in σ..2,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhds 0) := by
  intro σ
  have hσ_le : σ ≤ 2 := by dsimp [σ]; linarith
  have hx_pos : 0 < x := by linarith
  let C : ℝ := |2 - σ| * ((48 / δ ^ 2) * x ^ 3 * (4 * (2 : ℝ) ^ ((1 : ℝ) / 4)))
  refine squeeze_zero_norm' (a := fun T : ℝ ↦ C * T ^ (-(7 / 4 : ℝ))) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with T hT4
    have hT_pos : 0 < T := by linarith
    have hconst : ∀ u ∈ Set.uIoc σ 2,
        ‖smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
          (48 / δ ^ 2) * x ^ 3 * (4 * (2 : ℝ) ^ ((1 : ℝ) / 4)) * T ^ (-(7 / 4 : ℝ)) := by
      intro u hu
      rw [Set.uIoc_of_le hσ_le] at hu
      have hu1 : 1 / 2 + δ ≤ u := hu.1.le
      have hu2 : u ≤ 2 := hu.2
      let s : ℂ := (u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I
      have habs_im : |sgn * T| = T := by
        rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
      have hlog_bound : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖ ≤
          (48 / δ ^ 2) * Real.log (T + 4) := by
        simpa [s, habs_im] using hbound (sgn * T) hδ0 hδ hu1 hu2
      have hlog_rpow : Real.log (T + 4) ≤ 4 * (2 : ℝ) ^ ((1 : ℝ) / 4) * T ^ ((1 : ℝ) / 4) := by
        calc Real.log (T + 4) ≤ 4 * (T + 4) ^ ((1 : ℝ) / 4) :=
              log_le_four_mul_rpow_quarter (by linarith)
          _ ≤ 4 * (2 * T) ^ ((1 : ℝ) / 4) := by
              gcongr
              linarith
          _ = 4 * ((2 : ℝ) ^ ((1 : ℝ) / 4) * T ^ ((1 : ℝ) / 4)) := by
              rw [Real.mul_rpow (by norm_num) hT_pos.le]
          _ = 4 * (2 : ℝ) ^ ((1 : ℝ) / 4) * T ^ ((1 : ℝ) / 4) := by ring
      have hs_re : (s + 1).re = u + 1 := by simp [s]
      have hx_pow : ‖(x : ℂ) ^ (s + 1)‖ ≤ x ^ 3 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs_re, ← Real.rpow_natCast x 3]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
      have hs_ge : T ≤ ‖s‖ := by
        have him : s.im = sgn * T := by simp [s]
        calc T = |sgn * T| := habs_im.symm
          _ = |s.im| := by rw [him]
          _ ≤ ‖s‖ := Complex.abs_im_le_norm s
      have hs1_ge : T ≤ ‖s + 1‖ := by
        have him : (s + 1).im = sgn * T := by simp [s]
        calc T = |sgn * T| := habs_im.symm
          _ = |(s + 1).im| := by rw [him]
          _ ≤ ‖s + 1‖ := Complex.abs_im_le_norm (s + 1)
      have hden_ge : T ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
        calc T ^ 2 = T * T := sq T
          _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hs_ge hs1_ge hT_pos.le (norm_nonneg s)
      have hker : ‖(x : ℂ) ^ (s + 1) / (s * (s + 1))‖ ≤ x ^ 3 * T ^ (-2 : ℝ) := by
        rw [norm_div, norm_mul, div_eq_mul_inv]
        have hinv : (‖s‖ * ‖s + 1‖)⁻¹ ≤ T ^ (-2 : ℝ) := by
          have h1 := inv_anti₀ (by positivity : 0 < T ^ 2) hden_ge
          rwa [← Real.rpow_natCast T 2, ← Real.rpow_neg hT_pos.le] at h1
        exact mul_le_mul hx_pow hinv (by positivity) (by positivity)
      have hrpow_comb : T ^ ((1 : ℝ) / 4) * T ^ (-2 : ℝ) = T ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_add hT_pos]
        congr 1
        norm_num
      have hlog_nonneg : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
      calc ‖smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x s‖
          = ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖ *
              ‖(x : ℂ) ^ (s + 1) / (s * (s + 1))‖ := by
              unfold smoothedPerronIntegrand
              rw [norm_mul, norm_neg]
        _ ≤ ((48 / δ ^ 2) * Real.log (T + 4)) * (x ^ 3 * T ^ (-2 : ℝ)) :=
              mul_le_mul hlog_bound hker (norm_nonneg _) (mul_nonneg (by positivity) hlog_nonneg)
        _ ≤ ((48 / δ ^ 2) * (4 * (2 : ℝ) ^ ((1 : ℝ) / 4) * T ^ ((1 : ℝ) / 4))) *
              (x ^ 3 * T ^ (-2 : ℝ)) := by gcongr
        _ = (48 / δ ^ 2) * x ^ 3 * (4 * (2 : ℝ) ^ ((1 : ℝ) / 4)) *
              (T ^ ((1 : ℝ) / 4) * T ^ (-2 : ℝ)) := by ring
        _ = (48 / δ ^ 2) * x ^ 3 * (4 * (2 : ℝ) ^ ((1 : ℝ) / 4)) * T ^ (-(7 / 4 : ℝ)) := by
              rw [hrpow_comb]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hconst
    calc ‖∫ u : ℝ in σ..2,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
        ≤ ((48 / δ ^ 2) * x ^ 3 * (4 * (2 : ℝ) ^ ((1 : ℝ) / 4)) * T ^ (-(7 / 4 : ℝ))) * |2 - σ| :=
          hint_le
      _ = C * T ^ (-(7 / 4 : ℝ)) := by dsimp [C]; ring
  · exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 4)).const_mul C |>.trans
      (by rw [mul_zero])

/-- **T36b (Full Improper Shifted Smoothed-Perron Identity on `1 / 2 < σ ≤ 2`)**:
Under `[Fact DirichletLNonvanishingRightOfHalf]` and `ZetaLogDerivVerticalBound`, sending `T → ∞`
in `smoothed_perron_vertical_shift_of_grh` from `σ₂ = 2` to `σ = 1 / 2 + δ` (`0 < δ ≤ 3 / 2`)
yields the exact improper vertical integral representation of `psiOne x - x^2 / 2`. -/
theorem psiOne_sub_half_sq_eq_smoothedPerron_vertical [Fact DirichletLNonvanishingRightOfHalf]
    (hbound : ZetaLogDerivVerticalBound) {x δ : ℝ} (hx : 1 ≤ x)
    (hδ0 : 0 < δ) (hδ : δ ≤ 3 / 2) :
    let σ : ℝ := 1 / 2 + δ
    MeasureTheory.Integrable
        (fun t : ℝ ↦
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (t : ℂ) * Complex.I)) ∧
      ((psiOne x - x ^ 2 / 2 : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (x : ℂ) + (1 / 2 : ℂ) := by
  intro σ
  have hx_pos : 0 < x := by linarith
  have hint_σ : MeasureTheory.Integrable
      (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_smoothedPerronIntegrand_vertical hbound hx_pos hδ0 hδ
  refine ⟨hint_σ, ?_⟩
  have hint_2 : MeasureTheory.Integrable
      (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have h2' := integrable_smoothedPerronIntegrand_vertical hbound hx_pos
      (by norm_num : (0 : ℝ) < 3 / 2) le_rfl
    have hcast : ((1 / 2 + 3 / 2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    simp_rw [hcast] at h2'
    exact h2'
  have htend_2 : Filter.Tendsto
      (fun T : ℝ ↦
        Complex.I * ∫ y : ℝ in (-T)..T,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop
      (nhds (Complex.I * ∫ y : ℝ,
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (y : ℂ) * Complex.I))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral hint_2 Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).const_mul Complex.I
  have htend_σ : Filter.Tendsto
      (fun T : ℝ ↦
        Complex.I * ∫ y : ℝ in (-T)..T,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop
      (nhds (Complex.I * ∫ y : ℝ,
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (y : ℂ) * Complex.I))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral hint_σ Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).const_mul Complex.I
  have htop : Filter.Tendsto
      (fun T : ℝ ↦
        ∫ u : ℝ in σ..2,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((u : ℂ) + (T : ℂ) * Complex.I))
      Filter.atTop (nhds 0) := by
    have htop' := tendsto_smoothedPerron_horizontal_cap hbound hx hδ0 hδ abs_one
    simp only [one_mul] at htop'
    exact htop'
  have hbot : Filter.Tendsto
      (fun T : ℝ ↦
        ∫ u : ℝ in σ..2,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
            ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhds 0) := by
    have hbot' := tendsto_smoothedPerron_horizontal_cap hbound hx hδ0 hδ
      (show |(-1 : ℝ)| = 1 by norm_num)
    simp only [neg_one_mul] at hbot'
    exact hbot'
  have htend_rhs : Filter.Tendsto
      (fun T : ℝ ↦
        Complex.I * (∫ y : ℝ in (-T)..T,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ u : ℝ in σ..2,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((u : ℂ) + (T : ℂ) * Complex.I)) -
          (∫ u : ℝ in σ..2,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)))
      Filter.atTop
      (nhds (Complex.I * ∫ y : ℝ,
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (y : ℂ) * Complex.I))) := by
    simpa using (htend_σ.add htop).sub hbot
  have heventually_eq :
      (fun T : ℝ ↦
        Complex.I * ∫ y : ℝ in (-T)..T,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (y : ℂ) * Complex.I))
      =ᶠ[Filter.atTop]
      (fun T : ℝ ↦
        Complex.I * (∫ y : ℝ in (-T)..T,
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ u : ℝ in σ..2,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((u : ℂ) + (T : ℂ) * Complex.I)) -
          (∫ u : ℝ in σ..2,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    have hshift := smoothed_perron_vertical_shift_of_grh (1 : DirichletCharacter ℂ 1)
      hx_pos (by dsimp [σ]; linarith : 1 / 2 < σ) (by dsimp [σ]; linarith : σ ≤ 2) hT
    simp only [smul_eq_mul, Complex.ofReal_ofNat] at hshift
    exact hshift
  have hlim_eq :
      Complex.I * (∫ y : ℝ,
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I * (∫ y : ℝ,
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
    tendsto_nhds_unique htend_2 (htend_rhs.congr' heventually_eq.symm)
  have hint_eq :
      (∫ y : ℝ,
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ,
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
    mul_left_cancel₀ Complex.I_ne_zero hlim_eq
  rw [psiOne_sub_half_sq_eq_smoothedPerron_vertical_two hx, hint_eq]

private lemma term1_arith {L : ℝ} (hL : 10 < L) :
    480 * L ^ 2 ≤ 5 * L ^ 4 := by
  have h1 : (100 : ℝ) ≤ L ^ 2 := by nlinarith
  have h2 : 0 ≤ L ^ 2 := sq_nonneg L
  calc 480 * L ^ 2 ≤ 500 * L ^ 2 := by linarith
    _ = 5 * (100 * L ^ 2) := by ring
    _ ≤ 5 * (L ^ 2 * L ^ 2) := by gcongr
    _ = 5 * L ^ 4 := by ring

private lemma term3_arith {L : ℝ} (hL : 10 < L) :
    180 * L ^ 3 ≤ 18 * L ^ 4 := by
  have h1 : (10 : ℝ) ≤ L := hL.le
  have h2 : 0 ≤ L ^ 3 := by positivity
  calc 180 * L ^ 3 = 18 * (10 * L ^ 3) := by ring
    _ ≤ 18 * (L * L ^ 3) := by gcongr
    _ = 18 * L ^ 4 := by ring

private lemma smoothed_diff_error_le [Fact DirichletLNonvanishingRightOfHalf]
    (hbound : ZetaLogDerivVerticalBound)
    {x h y₁ y₂ : ℝ} (hx : 250000 ≤ x)
    (hh_def : h = Real.sqrt x * (Real.log x) ^ 4)
    (hh_le : h ≤ x / 4)
    (hy₁ : 1 ≤ y₁) (hy₂ : 1 ≤ y₂)
    (hker : ∀ t : ℝ,
      ‖((y₁ : ℂ) ^ (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I + 1) -
            (y₂ : ℂ) ^ (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I + 1)) /
          ((((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1))‖ ≤
        min (h * (x + h) ^ (1 / 2 + (Real.log x)⁻¹) /
              ‖((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖)
          (2 * (x + h) ^ (1 / 2 + (Real.log x)⁻¹ + 1) /
              (‖((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ *
                ‖((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I + 1‖))) :
    |(psiOne y₁ - y₁ ^ 2 / 2) - (psiOne y₂ - y₂ ^ 2 / 2) + (y₁ - y₂)| ≤
      100 * h * Real.sqrt x * (Real.log x) ^ 4 := by
  have hx_pos : 0 < x := by linarith
  have h2pow17 : (2 : ℝ) ^ (17 : ℕ) ≤ x := by norm_num at *; linarith
  have hlog17 : ((17 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
    Real.le_log_of_pow_le (by norm_num) h2pow17
  have hlog_gt_10 : 10 < Real.log x := by
    have h2 := Real.log_two_gt_d9
    norm_num at hlog17
    linarith
  have hlog_pos : 0 < Real.log x := by linarith
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  let δ : ℝ := (Real.log x)⁻¹
  have hδ0 : 0 < δ := inv_pos.mpr hlog_pos
  have hδ_lt_tenth : δ < 1 / 10 := by
    dsimp [δ]
    rw [inv_lt_comm₀ hlog_pos (by norm_num)]
    linarith
  have hδ : δ ≤ 3 / 2 := by linarith
  let σ : ℝ := 1 / 2 + δ
  have hσ_nonneg : 0 ≤ σ := by dsimp [σ]; linarith
  have hσ_le_one : σ ≤ 1 := by dsimp [σ]; linarith
  have hσ_le_two : σ ≤ 2 := by linarith
  have hv₁ := psiOne_sub_half_sq_eq_smoothedPerron_vertical hbound hy₁ hδ0 hδ
  have hv₂ := psiOne_sub_half_sq_eq_smoothedPerron_vertical hbound hy₂ hδ0 hδ
  let f₁ : ℝ → ℂ := fun t ↦
    smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y₁ ((σ : ℂ) + (t : ℂ) * Complex.I)
  let f₂ : ℝ → ℂ := fun t ↦
    smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y₂ ((σ : ℂ) + (t : ℂ) * Complex.I)
  let F : ℝ → ℂ := fun t ↦ f₁ t - f₂ t
  have hF_int : MeasureTheory.Integrable F := hv₁.1.sub hv₂.1
  have hdiff_c :
      (((psiOne y₁ - y₁ ^ 2 / 2) - (psiOne y₂ - y₂ ^ 2 / 2) + (y₁ - y₂) : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F t := by
    have hsub : (∫ t : ℝ, F t) = (∫ t : ℝ, f₁ t) - ∫ t : ℝ, f₂ t :=
      MeasureTheory.integral_sub hv₁.1 hv₂.1
    rw [Complex.ofReal_add, Complex.ofReal_sub, hv₁.2, hv₂.2, Complex.ofReal_sub, hsub]
    dsimp [f₁, f₂]
    ring
  have hnorm_eq :
      |(psiOne y₁ - y₁ ^ 2 / 2) - (psiOne y₂ - y₂ ^ 2 / 2) + (y₁ - y₂)| =
        ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, F t‖ := by
    rw [← hdiff_c, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_le :
      |(psiOne y₁ - y₁ ^ 2 / 2) - (psiOne y₂ - y₂ ^ 2 / 2) + (y₁ - y₂)| ≤
        (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖F t‖ := by
    rw [hnorm_eq, norm_mul]
    have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
      rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hc]
    exact mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm F) (by positivity)
  let M : ℝ := x / h
  have hM_ge_four : 4 ≤ M := by
    dsimp [M]
    rw [le_div_iff₀ hh_pos]
    linarith
  have hM_ge_one : 1 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hh_ge_one : 1 ≤ h := by
    have hsqrt_ge : 500 ≤ Real.sqrt x := by
      have h500 : (500 : ℝ) ^ 2 ≤ x := by norm_num at *; linarith
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt h500
    have hlog4_ge : 1 ≤ (Real.log x) ^ 4 := one_le_pow₀ (by linarith)
    rw [hh_def]
    nlinarith
  have hM_le_x : M ≤ x := by
    dsimp [M]
    exact div_le_self hx_pos.le hh_ge_one
  have hlogM_le : Real.log M ≤ Real.log x := Real.log_le_log hM_pos hM_le_x
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_ge_one
  have hexp_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hx_pow_σ : x ^ σ = Real.exp 1 * Real.sqrt x := by
    simpa [σ, δ] using rpow_half_add_inv_log (by linarith : 1 < x)
  have hxh_le : x + h ≤ (5 / 4) * x := by linarith
  have hxh_pow_σ : (x + h) ^ σ ≤ (15 / 4) * Real.sqrt x := by
    have h1 : (x + h) ^ σ ≤ ((5 / 4) * x) ^ σ :=
      Real.rpow_le_rpow (by linarith) hxh_le hσ_nonneg
    have h2 : ((5 / 4) * x) ^ σ = (5 / 4 : ℝ) ^ σ * x ^ σ :=
      Real.mul_rpow (by norm_num) hx_pos.le
    have h3 : (5 / 4 : ℝ) ^ σ ≤ 5 / 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 4) hσ_le_one
    calc (x + h) ^ σ ≤ (5 / 4 : ℝ) ^ σ * x ^ σ := h1.trans_eq h2
      _ ≤ (5 / 4) * (Real.exp 1 * Real.sqrt x) := by
          rw [hx_pow_σ]
          exact mul_le_mul h3 le_rfl (by positivity) (by positivity)
      _ ≤ (5 / 4) * (3 * Real.sqrt x) := by gcongr
      _ = (15 / 4) * Real.sqrt x := by ring
  have hxh_pow_σ1 : (x + h) ^ (σ + 1) ≤ (75 / 16) * x * Real.sqrt x := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
    calc (x + h) ^ σ * (x + h)
        ≤ ((15 / 4) * Real.sqrt x) * ((5 / 4) * x) :=
          mul_le_mul hxh_pow_σ hxh_le (by linarith) (by positivity)
      _ = (75 / 16) * x * Real.sqrt x := by ring
  let A : ℝ := 48 * (Real.log x) ^ 2
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have hA_eq : 48 / δ ^ 2 = A := by
    dsimp [A, δ]
    rw [inv_pow, div_inv_eq_mul]
  let c₁ : ℝ := 30 * A * h * Real.sqrt x
  let c₂ : ℝ := (15 / 4) * A * (Real.log M + 1) * h * Real.sqrt x
  let c₃ : ℝ := (75 / 8) * A * x * Real.sqrt x
  let G : ℝ → ℝ := fun u ↦
    if u ≤ 1 then c₁
    else if u ≤ M then c₂ * u⁻¹
    else c₃ * (Real.log u / u ^ 2 + u ^ (-2 : ℝ))
  have hG_bound : ∀ t : ℝ, ‖F t‖ ≤ G |t| := by
    intro t
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hF_eq : F t = (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s) *
        (((y₁ : ℂ) ^ (s + 1) - (y₂ : ℂ) ^ (s + 1)) / (s * (s + 1))) := by
      change smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y₁ s -
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y₂ s = _
      unfold smoothedPerronIntegrand
      ring
    have hlog_b : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s‖ ≤ A * Real.log (|t| + 4) := by
      have hσ_eq : 1 / 2 + δ ≤ σ := by dsimp [σ]; exact le_rfl
      have hb := hbound t hδ0 hδ hσ_eq hσ_le_two
      simpa [s, hA_eq] using hb
    have hker_t : ‖((y₁ : ℂ) ^ (s + 1) - (y₂ : ℂ) ^ (s + 1)) / (s * (s + 1))‖ ≤
        min (h * (x + h) ^ σ / ‖s‖) (2 * (x + h) ^ (σ + 1) / (‖s‖ * ‖s + 1‖)) := by
      simpa [s, σ, δ] using hker t
    have hxh_pow_nonneg : 0 ≤ (x + h) ^ σ := Real.rpow_nonneg (by linarith) _
    have hxh_pow1_nonneg : 0 ≤ (x + h) ^ (σ + 1) := Real.rpow_nonneg (by linarith) _
    have hmin_nonneg : 0 ≤ min (h * (x + h) ^ σ / ‖s‖) (2 * (x + h) ^ (σ + 1) / (‖s‖ * ‖s + 1‖)) :=
      le_min (div_nonneg (mul_nonneg hh_pos.le hxh_pow_nonneg) (norm_nonneg s))
        (div_nonneg (mul_nonneg (by norm_num) hxh_pow1_nonneg) (mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1))))
    have hF_norm : ‖F t‖ ≤ A * Real.log (|t| + 4) *
        min (h * (x + h) ^ σ / ‖s‖) (2 * (x + h) ^ (σ + 1) / (‖s‖ * ‖s + 1‖)) := by
      rw [hF_eq, norm_mul, norm_neg]
      exact mul_le_mul hlog_b hker_t (norm_nonneg _) (mul_nonneg hA_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])))
    have hs_re_ge : 1 / 2 ≤ ‖s‖ := by
      have hre : s.re = σ := by simp [s]
      have hσ_ge_half : 1 / 2 ≤ σ := by dsimp [σ]; linarith
      calc (1 / 2 : ℝ) ≤ σ := hσ_ge_half
        _ ≤ |σ| := le_abs_self σ
        _ = |s.re| := by rw [hre]
        _ ≤ ‖s‖ := Complex.abs_re_le_norm s
    have hs_im_ge : |t| ≤ ‖s‖ := by
      have him : s.im = t := by simp [s]
      simpa [him] using Complex.abs_im_le_norm s
    have hs1_im_ge : |t| ≤ ‖s + 1‖ := by
      have him : (s + 1).im = t := by simp [s]
      simpa [him] using Complex.abs_im_le_norm (s + 1)
    by_cases hu1 : |t| ≤ 1
    · have hG_eq : G |t| = c₁ := by dsimp [G]; simp only [hu1, ↓reduceIte]
      rw [hG_eq]
      have hlog5 : Real.log (|t| + 4) ≤ 4 := by
        calc Real.log (|t| + 4) ≤ Real.log 5 := Real.log_le_log (by positivity) (by linarith)
          _ ≤ 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          _ = 4 := by norm_num
      have hinv_s : (‖s‖)⁻¹ ≤ 2 := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hs_re_ge
      have hmin1 : min (h * (x + h) ^ σ / ‖s‖) (2 * (x + h) ^ (σ + 1) / (‖s‖ * ‖s + 1‖)) ≤
          h * ((15 / 4) * Real.sqrt x) * 2 := by
        refine (min_le_left _ _).trans ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hxh_pow_σ hh_pos.le) hinv_s
          (by positivity) (by positivity)
      calc ‖F t‖ ≤ (A * Real.log (|t| + 4)) *
            min (h * (x + h) ^ σ / ‖s‖) (2 * (x + h) ^ (σ + 1) / (‖s‖ * ‖s + 1‖)) := hF_norm
        _ ≤ (A * 4) * (h * ((15 / 4) * Real.sqrt x) * 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog5 hA_nonneg) hmin1 hmin_nonneg (by positivity)
        _ = c₁ := by dsimp [c₁]; ring
    · push Not at hu1
      have hu_pos : 0 < |t| := by linarith
      by_cases huM : |t| ≤ M
      · have hG_eq : G |t| = c₂ * |t|⁻¹ := by
          dsimp [G]
          simp only [not_le_of_gt hu1, ↓reduceIte, huM]
        rw [hG_eq]
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlogM : Real.log (|t| + 4) ≤ Real.log M + 1 := by
          calc Real.log (|t| + 4) ≤ Real.log (2 * M) := Real.log_le_log (by positivity) (by linarith)
            _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) hM_pos.ne'
            _ ≤ Real.log M + 1 := by linarith
        have hinv_s : (‖s‖)⁻¹ ≤ |t|⁻¹ := inv_anti₀ hu_pos hs_im_ge
        have hmin1 : min (h * (x + h) ^ σ / ‖s‖) (2 * (x + h) ^ (σ + 1) / (‖s‖ * ‖s + 1‖)) ≤
            h * ((15 / 4) * Real.sqrt x) * |t|⁻¹ := by
          refine (min_le_left _ _).trans ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hxh_pow_σ hh_pos.le) hinv_s
            (by positivity) (by positivity)
        calc ‖F t‖ ≤ (A * Real.log (|t| + 4)) *
              min (h * (x + h) ^ σ / ‖s‖) (2 * (x + h) ^ (σ + 1) / (‖s‖ * ‖s + 1‖)) := hF_norm
          _ ≤ (A * (Real.log M + 1)) * (h * ((15 / 4) * Real.sqrt x) * |t|⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlogM hA_nonneg) hmin1 hmin_nonneg (by positivity)
          _ = c₂ * |t|⁻¹ := by dsimp [c₂]; ring
      · push Not at huM
        have hG_eq : G |t| = c₃ * (Real.log |t| / |t| ^ 2 + |t| ^ (-2 : ℝ)) := by
          dsimp [G]
          simp only [not_le_of_gt hu1, not_le_of_gt huM, ↓reduceIte]
        rw [hG_eq]
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlogu : Real.log (|t| + 4) ≤ Real.log |t| + 1 := by
          calc Real.log (|t| + 4) ≤ Real.log (2 * |t|) :=
                Real.log_le_log (by positivity) (by linarith)
            _ = Real.log 2 + Real.log |t| := Real.log_mul (by norm_num) hu_pos.ne'
            _ ≤ Real.log |t| + 1 := by linarith
        have hden_ge : |t| ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
          calc |t| ^ 2 = |t| * |t| := sq |t|
            _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul hs_im_ge hs1_im_ge hu_pos.le (norm_nonneg s)
        have hinv_den : (‖s‖ * ‖s + 1‖)⁻¹ ≤ |t| ^ (-2 : ℝ) := by
          have h1 := inv_anti₀ (by positivity : 0 < |t| ^ 2) hden_ge
          rwa [← Real.rpow_natCast |t| 2, ← Real.rpow_neg hu_pos.le] at h1
        have hmin2 : min (h * (x + h) ^ σ / ‖s‖) (2 * (x + h) ^ (σ + 1) / (‖s‖ * ‖s + 1‖)) ≤
            2 * ((75 / 16) * x * Real.sqrt x) * |t| ^ (-2 : ℝ) := by
          refine (min_le_right _ _).trans ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hxh_pow_σ1 (by norm_num)) hinv_den
            (by positivity) (by positivity)
        have hrpow_sq : |t| ^ (-2 : ℝ) = (|t| ^ 2)⁻¹ := by
          rw [Real.rpow_neg hu_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hlog_u_nonneg : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
        calc ‖F t‖ ≤ (A * Real.log (|t| + 4)) *
              min (h * (x + h) ^ σ / ‖s‖) (2 * (x + h) ^ (σ + 1) / (‖s‖ * ‖s + 1‖)) := hF_norm
          _ ≤ (A * (Real.log |t| + 1)) * (2 * ((75 / 16) * x * Real.sqrt x) * |t| ^ (-2 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlogu hA_nonneg) hmin2 hmin_nonneg
                (mul_nonneg hA_nonneg (by linarith))
          _ = c₃ * (Real.log |t| * |t| ^ (-2 : ℝ) + |t| ^ (-2 : ℝ)) := by dsimp [c₃]; ring
          _ = c₃ * (Real.log |t| / |t| ^ 2 + |t| ^ (-2 : ℝ)) := by rw [hrpow_sq, div_eq_mul_inv]
  have hIoc01_int : MeasureTheory.IntegrableOn G (Set.Ioc 0 1) := by
    have hcongr : Set.EqOn G (fun _ ↦ c₁) (Set.Ioc 0 1) := fun u hu ↦ by
      dsimp [G]
      simp only [hu.2, ↓reduceIte]
    exact ((MeasureTheory.integrableOn_const (hs := by simp)).congr_fun hcongr.symm measurableSet_Ioc)
  have hIoc01_val : (∫ u in Set.Ioc 0 1, G u) = c₁ := by
    have hcongr : Set.EqOn G (fun _ ↦ c₁) (Set.Ioc 0 1) := fun u hu ↦ by
      dsimp [G]
      simp only [hu.2, ↓reduceIte]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp
  have hIoc1M_int : MeasureTheory.IntegrableOn G (Set.Ioc 1 M) := by
    have hcongr : Set.EqOn G (fun u ↦ c₂ * u⁻¹) (Set.Ioc 1 M) := fun u hu ↦ by
      dsimp [G]
      simp only [not_le_of_gt hu.1, ↓reduceIte, hu.2]
    have hcont : ContinuousOn (fun u : ℝ ↦ c₂ * u⁻¹) (Set.Icc 1 M) :=
      continuousOn_const.mul (continuousOn_id.inv₀ fun u hu ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1))
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun hcongr.symm measurableSet_Ioc
  have hIoc1M_val : (∫ u in Set.Ioc 1 M, G u) = c₂ * Real.log M := by
    have hcongr : Set.EqOn G (fun u ↦ c₂ * u⁻¹) (Set.Ioc 1 M) := fun u hu ↦ by
      dsimp [G]
      simp only [not_le_of_gt hu.1, ↓reduceIte, hu.2]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hM_ge_one, intervalIntegral.integral_const_mul,
      integral_inv (by rw [Set.uIcc_of_le hM_ge_one]; intro h0; linarith [h0.1]), div_one]
  have hIoiM_int : MeasureTheory.IntegrableOn G (Set.Ioi M) := by
    have hcongr : Set.EqOn G (fun u ↦ c₃ * (Real.log u / u ^ 2 + u ^ (-2 : ℝ))) (Set.Ioi M) :=
      fun u hu ↦ by
        dsimp [G]
        have huM : M < u := hu
        simp only [not_le_of_gt (lt_of_le_of_lt hM_ge_one huM), not_le_of_gt huM, ↓reduceIte]
    have h1 := (integral_Ioi_log_div_sq hM_ge_one).1
    have h2 : MeasureTheory.IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioi M) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos
    exact MeasureTheory.IntegrableOn.congr_fun ((h1.add h2).const_mul c₃) hcongr.symm
      measurableSet_Ioi
  have hIoiM_val : (∫ u in Set.Ioi M, G u) = c₃ * ((Real.log M + 2) / M) := by
    have hcongr : Set.EqOn G (fun u ↦ c₃ * (Real.log u / u ^ 2 + u ^ (-2 : ℝ))) (Set.Ioi M) :=
      fun u hu ↦ by
        dsimp [G]
        have huM : M < u := hu
        simp only [not_le_of_gt (lt_of_le_of_lt hM_ge_one huM), not_le_of_gt huM, ↓reduceIte]
    have h1 := integral_Ioi_log_div_sq hM_ge_one
    have h2_int : MeasureTheory.IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioi M) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos
    have h2_val : (∫ u in Set.Ioi M, u ^ (-2 : ℝ)) = 1 / M := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM_pos]
      norm_num
      rw [Real.rpow_neg_one]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_add h1.1 h2_int, h1.2, h2_val]
    ring
  have hIoi0_split : Set.Ioc (0 : ℝ) 1 ∪ (Set.Ioc 1 M ∪ Set.Ioi M) = Set.Ioi 0 := by
    rw [Set.Ioc_union_Ioi_eq_Ioi hM_ge_one, Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
  have hdisj1 : Disjoint (Set.Ioc 1 M) (Set.Ioi M) :=
    Set.disjoint_left.mpr fun u hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2
  have hdisj0 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioc 1 M ∪ Set.Ioi M) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi hM_ge_one]
    exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2
  have hIoi1_int : MeasureTheory.IntegrableOn G (Set.Ioc 1 M ∪ Set.Ioi M) :=
    hIoc1M_int.union hIoiM_int
  have hIoi0_int : MeasureTheory.IntegrableOn G (Set.Ioi 0) := by
    rw [← hIoi0_split]
    exact hIoc01_int.union hIoi1_int
  have hIoi0_val : (∫ u in Set.Ioi 0, G u) =
      c₁ + c₂ * Real.log M + c₃ * ((Real.log M + 2) / M) := by
    rw [← hIoi0_split, MeasureTheory.setIntegral_union hdisj0 (measurableSet_Ioc.union measurableSet_Ioi)
        hIoc01_int hIoi1_int,
      MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioi hIoc1M_int hIoiM_int,
      hIoc01_val, hIoc1M_val, hIoiM_val]
    ring
  have hG_abs_int : MeasureTheory.Integrable (fun t : ℝ ↦ G |t|) := by
    have hIoi_abs : MeasureTheory.IntegrableOn (fun t : ℝ ↦ G |t|) (Set.Ioi 0) :=
      hIoi0_int.congr_fun (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
    have hIic_abs : MeasureTheory.IntegrableOn (fun t : ℝ ↦ G |t|) (Set.Iic 0) := by
      rw [← MeasureTheory.Measure.map_neg_eq_self (MeasureTheory.volume : MeasureTheory.Measure ℝ)]
      let m : MeasurableEmbedding (fun t : ℝ ↦ -t) := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext t; simp
      rw [hpre]
      have hcomp : ((fun t : ℝ ↦ G |t|) ∘ fun t : ℝ ↦ -t) = fun t : ℝ ↦ G |t| := by
        ext t
        simp [abs_neg]
      rw [hcomp]
      exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi_abs
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic_abs.union hIoi_abs
  have hint_norm_le : (∫ t : ℝ, ‖F t‖) ≤ 2 * (c₁ + c₂ * Real.log M + c₃ * ((Real.log M + 2) / M)) := by
    calc (∫ t : ℝ, ‖F t‖)
        ≤ ∫ t : ℝ, G |t| := MeasureTheory.integral_mono hF_int.norm hG_abs_int hG_bound
      _ = 2 * ∫ u in Set.Ioi (0 : ℝ), G u := integral_comp_abs
      _ = 2 * (c₁ + c₂ * Real.log M + c₃ * ((Real.log M + 2) / M)) := by rw [hIoi0_val]
  have hpi_inv : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hterm1 : (1 / 3) * c₁ ≤ 5 * h * Real.sqrt x * (Real.log x) ^ 4 := by
    have hlog4 := term1_arith hlog_gt_10
    have hhs_nonneg : 0 ≤ h * Real.sqrt x := by positivity
    calc (1 / 3) * c₁ = 480 * (Real.log x) ^ 2 * (h * Real.sqrt x) := by dsimp [c₁, A]; ring
      _ ≤ 5 * (Real.log x) ^ 4 * (h * Real.sqrt x) := mul_le_mul_of_nonneg_right hlog4 hhs_nonneg
      _ = 5 * h * Real.sqrt x * (Real.log x) ^ 4 := by ring
  have hterm2 : (1 / 3) * (c₂ * Real.log M) ≤ 66 * h * Real.sqrt x * (Real.log x) ^ 4 := by
    have hlogM_prod : (Real.log M + 1) * Real.log M ≤ 1.1 * (Real.log x) ^ 2 := by
      have h1 : Real.log M + 1 ≤ 1.1 * Real.log x := by linarith
      calc (Real.log M + 1) * Real.log M
          ≤ (1.1 * Real.log x) * Real.log x := mul_le_mul h1 hlogM_le hlogM_nonneg (by positivity)
        _ = 1.1 * (Real.log x) ^ 2 := by ring
    calc (1 / 3) * (c₂ * Real.log M)
        = 60 * (Real.log x) ^ 2 * ((Real.log M + 1) * Real.log M) * h * Real.sqrt x := by
          dsimp [c₂, A]; ring
      _ ≤ 60 * (Real.log x) ^ 2 * (1.1 * (Real.log x) ^ 2) * h * Real.sqrt x := by
          have h1 : 0 ≤ 60 * (Real.log x) ^ 2 := by positivity
          have h2 : 0 ≤ h * Real.sqrt x := by positivity
          gcongr
      _ = 66 * h * Real.sqrt x * (Real.log x) ^ 4 := by ring
  have hterm3 : (1 / 3) * (c₃ * ((Real.log M + 2) / M)) ≤ 18 * h * Real.sqrt x * (Real.log x) ^ 4 := by
    have hxM : x / M = h := by
      dsimp [M]
      field_simp [hh_pos.ne', hx_pos.ne']
    have hlogM2 : Real.log M + 2 ≤ 1.2 * Real.log x := by linarith
    have hlog_sq := term3_arith hlog_gt_10
    have hhs_nonneg : 0 ≤ h * Real.sqrt x := by positivity
    calc (1 / 3) * (c₃ * ((Real.log M + 2) / M))
        = 150 * (Real.log x) ^ 2 * (x / M) * Real.sqrt x * (Real.log M + 2) := by
          dsimp [c₃, A]; ring
      _ = 150 * (Real.log x) ^ 2 * h * Real.sqrt x * (Real.log M + 2) := by rw [hxM]
      _ ≤ 150 * (Real.log x) ^ 2 * h * Real.sqrt x * (1.2 * Real.log x) := by gcongr
      _ = 180 * (Real.log x) ^ 3 * (h * Real.sqrt x) := by ring
      _ ≤ 18 * (Real.log x) ^ 4 * (h * Real.sqrt x) := mul_le_mul_of_nonneg_right hlog_sq hhs_nonneg
      _ = 18 * h * Real.sqrt x * (Real.log x) ^ 4 := by ring
  calc |(psiOne y₁ - y₁ ^ 2 / 2) - (psiOne y₂ - y₂ ^ 2 / 2) + (y₁ - y₂)|
      ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ, ‖F t‖ := hnorm_le
    _ ≤ (1 / 6) * (2 * (c₁ + c₂ * Real.log M + c₃ * ((Real.log M + 2) / M))) := by
        exact mul_le_mul hpi_inv hint_norm_le (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
          (by norm_num)
    _ = (1 / 3) * c₁ + (1 / 3) * (c₂ * Real.log M) + (1 / 3) * (c₃ * ((Real.log M + 2) / M)) := by
        ring
    _ ≤ 5 * h * Real.sqrt x * (Real.log x) ^ 4 + 66 * h * Real.sqrt x * (Real.log x) ^ 4 +
          18 * h * Real.sqrt x * (Real.log x) ^ 4 := by linarith
    _ ≤ 100 * h * Real.sqrt x * (Real.log x) ^ 4 := by
        have : 0 ≤ h * Real.sqrt x * (Real.log x) ^ 4 := by positivity
        linarith

/-- **T36c (Explicit GRH `|ψ x - x| ≤ 500 * √x * (log x)^4` Theorem)**:
Under `[Fact DirichletLNonvanishingRightOfHalf]` and `ZetaLogDerivVerticalBound`, for every
`x ≥ 250,000`, `|Chebyshev.psi x - x| ≤ 500 * Real.sqrt x * (Real.log x) ^ 4`. -/
theorem abs_psi_sub_self_le_log_pow_four [Fact DirichletLNonvanishingRightOfHalf]
    (hbound : ZetaLogDerivVerticalBound) {x : ℝ} (hx : 250000 ≤ x) :
    |Chebyshev.psi x - x| ≤ 500 * Real.sqrt x * (Real.log x) ^ 4 := by
  have hx_pos : 0 < x := by linarith
  have h2pow17 : (2 : ℝ) ^ (17 : ℕ) ≤ x := by norm_num at *; linarith
  have hlog17 : ((17 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
    Real.le_log_of_pow_le (by norm_num) h2pow17
  have hlog_gt_10 : 10 < Real.log x := by
    have h2 := Real.log_two_gt_d9
    norm_num at hlog17
    linarith
  let h : ℝ := Real.sqrt x * (Real.log x) ^ 4
  have hh_pos : 0 < h := by dsimp [h]; positivity
  by_cases hh_big : x / 4 < h
  · have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
      linarith
    have hpsi0 : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have hpsi_le : Chebyshev.psi x ≤ 6 * x := by
      calc Chebyshev.psi x ≤ (Real.log 4 + 4) * x := Chebyshev.psi_le_const_mul_self hx_pos.le
        _ ≤ 6 * x := by nlinarith
    have habs : |Chebyshev.psi x - x| ≤ 6 * x := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |Chebyshev.psi x - x| ≤ 6 * x := habs
      _ ≤ 24 * h := by linarith
      _ ≤ 500 * h := by linarith
      _ = 500 * Real.sqrt x * (Real.log x) ^ 4 := by dsimp [h]; ring
  · push Not at hh_big
    have hx_ge1 : 1 ≤ x := by linarith
    have hxh_ge1 : 1 ≤ x + h := by linarith
    have hxsub_ge1 : 1 ≤ x - h := by linarith
    have hh_lt_x : h < x := by linarith
    have hfwd_err := smoothed_diff_error_le hbound hx rfl hh_big hxh_ge1 hx_ge1
      (fun t ↦ by
        have hre : (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re =
            1 / 2 + (Real.log x)⁻¹ := by simp
        have hs_re : 0 ≤ (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
          have : 0 < Real.log x := by linarith
          rw [hre]
          positivity
        have hmin := norm_smoothedDiffKernel_le_min hx_pos hh_pos.le hs_re
        rwa [hre] at hmin)
    have hbwd_err := smoothed_diff_error_le hbound hx rfl hh_big hx_ge1 hxsub_ge1
      (fun t ↦ by
        have hre : (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re =
            1 / 2 + (Real.log x)⁻¹ := by simp
        have hs_re : 0 ≤ (((1 / 2 + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
          have : 0 < Real.log x := by linarith
          rw [hre]
          positivity
        have hback := norm_smoothedBackDiffKernel_le_min hh_pos.le hh_lt_x hs_re
        rw [hre] at hback
        refine hback.trans (min_le_min ?_ ?_)
        · gcongr
          linarith
        · gcongr
          linarith)
    have hfwd_sub : |(psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)| ≤
        100 * h * Real.sqrt x * (Real.log x) ^ 4 + h := by
      have h1 := (abs_le.mp hfwd_err).1
      have h2 := (abs_le.mp hfwd_err).2
      rw [add_sub_cancel_left] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbwd_sub : |(psiOne x - x ^ 2 / 2) - (psiOne (x - h) - (x - h) ^ 2 / 2)| ≤
        100 * h * Real.sqrt x * (Real.log x) ^ 4 + h := by
      have h1 := (abs_le.mp hbwd_err).1
      have h2 := (abs_le.mp hbwd_err).2
      rw [sub_sub_cancel] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hfwd := psi_le_psiOne_forward_diff x hh_pos
    have hbwd := psiOne_backward_diff_le_psi x hh_pos
    have h1_le_err : (1 : ℝ) ≤ Real.sqrt x * (Real.log x) ^ 4 := by
      have hsqrt_ge : 500 ≤ Real.sqrt x := by
        have h500 : (500 : ℝ) ^ 2 ≤ x := by norm_num at *; linarith
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt h500
      have hlog4_ge : 1 ≤ (Real.log x) ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    have h_upper : Chebyshev.psi x - x ≤ 500 * Real.sqrt x * (Real.log x) ^ 4 := by
      have hid : (psiOne (x + h) - psiOne x) / h - x =
          h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
        field_simp [hh_pos.ne']
        ring
      have hdiv : ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
          100 * Real.sqrt x * (Real.log x) ^ 4 + 1 := by
        rw [div_le_iff₀ hh_pos]
        have h2 := (abs_le.mp hfwd_sub).2
        linarith
      dsimp [h] at hdiv hid
      linarith
    have h_lower : x - Chebyshev.psi x ≤ 500 * Real.sqrt x * (Real.log x) ^ 4 := by
      have hid : x - (psiOne x - psiOne (x - h)) / h =
          h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
        field_simp [hh_pos.ne']
        ring
      have hdiv : ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
          100 * Real.sqrt x * (Real.log x) ^ 4 + 1 := by
        rw [div_le_iff₀ hh_pos]
        have h1 := (abs_le.mp hbwd_sub).1
        linarith
      dsimp [h] at hdiv hid
      linarith
    exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

/-! ### `T37` — Polylogarithmic All-`n` & Sub-`1/2` Smarandache–Andrica Consequences -/

private lemma abs_theta_sub_le_add_one_of_psi_log_pow_four {C x : ℝ} (hx : 250000 ≤ x)
    (hpsi : |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 4) :
    |Chebyshev.theta x - x| ≤ (C + 1) * Real.sqrt x * (Real.log x) ^ 4 := by
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
    linarith
  have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ x := by norm_num at *; linarith
  have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
    Real.le_log_of_pow_le (by norm_num) hpow
  have hlog_gt : 4.8 < Real.log x := by
    have h2 := Real.log_two_gt_d9
    norm_num at hlog7
    linarith
  have hlog_sq : 18 ≤ (Real.log x) ^ 2 := by nlinarith
  have hlog_pow4 : 18 ≤ (Real.log x) ^ 4 := by
    have hpow4 : (Real.log x) ^ 4 = ((Real.log x) ^ 2) ^ 2 := by ring
    nlinarith
  have hmul : 3 * (Real.log 4 + 4) * Real.sqrt x ≤ Real.sqrt x * (Real.log x) ^ 4 := by
    have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith
  have habs := abs_theta_sub_le_of_abs_psi_sub_le hpsi
  linarith

/-- **T37a (All-`n` Polylogarithmic Andrica Root-Gap Bound from `ψ` `O(√x log⁴ x)` Error)**:
For **every** constant `C ≥ 0`, if `|Chebyshev.psi x - x| ≤ C * √x * (log x)^4` holds for all
`x ≥ 250,000`, then for **all `n : ℕ`** (`zero` cutoff!):
`andricaDiff n ≤ max 1 (16 * (C + 1) * (Real.log (nthPrime n : ℝ)) ^ 4)`. -/
theorem andricaDiff_le_all_n_of_psi_log_pow_four {C : ℝ} (hC : 0 ≤ C)
    (hpsi : ∀ x : ℝ, 250000 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 4)
    (n : ℕ) :
    andricaDiff n ≤ max 1 (16 * (C + 1) * (Real.log (nthPrime n : ℝ)) ^ 4) := by
  rcases lt_or_ge (nthPrime n) 1000000 with hlt | hge
  · exact (andricaAt_of_nthPrime_lt_1000000 hlt).le.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    set p : ℝ := (nthPrime n : ℝ)
    have hp_ge : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hge
    have hp_pos : 0 < p := by linarith
    have hlog_p_pos : 0 < Real.log p := Real.log_pos (by linarith)
    set K : ℝ := 16 * (C + 1)
    have hK_pos : 0 < K := by dsimp [K]; linarith
    set L : ℝ := K * (Real.log p) ^ 4
    have hL_pos : 0 < L := mul_pos hK_pos (pow_pos hlog_p_pos 4)
    rcases le_or_gt (Real.sqrt p) L with hsqrt_le_L | hL_lt_sqrt
    · have hbert := andricaDiff_lt_sqrt_two_sub_one_mul n
      have hsqrt2_lt : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hsqrt_p_nonneg : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
      have hmul : (Real.sqrt 2 - 1) * Real.sqrt p ≤ Real.sqrt p := by nlinarith
      exact (hbert.le.trans hmul).trans hsqrt_le_L
    · set y : ℝ := (Real.sqrt p + L) ^ 2
      have hsqrt_y : Real.sqrt y = Real.sqrt p + L :=
        Real.sqrt_sq (by linarith [Real.sqrt_nonneg p, hL_pos])
      have hsqrt_y_lt : Real.sqrt y < 2 * Real.sqrt p := by linarith
      have hy_lt_4p : y < 4 * p := by
        have hsqy : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (by positivity)
        have hsqp : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
        nlinarith [Real.sqrt_nonneg y]
      have hy_lt_psq : y < p ^ 2 := by nlinarith
      have hp_lt_y : p < y := by
        have hsqp : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
        nlinarith [Real.sqrt_pos.mpr hp_pos]
      have hp_ge250k : 250000 ≤ p := by linarith
      have hy_ge250k : 250000 ≤ y := by linarith
      have hlog_y_lt : Real.log y < 2 * Real.log p := by
        calc
          Real.log y < Real.log (p ^ 2) := Real.log_lt_log (by linarith) hy_lt_psq
          _ = 2 * Real.log p := by rw [Real.log_pow]; norm_num
      have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
      have hlog_y_sq_lt : (Real.log y) ^ 2 < 4 * (Real.log p) ^ 2 := by nlinarith
      have hlog_y_pow4_lt : (Real.log y) ^ 4 < 16 * (Real.log p) ^ 4 := by
        have hsq_y_nonneg : 0 ≤ (Real.log y) ^ 2 := sq_nonneg _
        have hsq_p_nonneg : 0 ≤ (Real.log p) ^ 2 := sq_nonneg _
        calc
          (Real.log y) ^ 4 = ((Real.log y) ^ 2) ^ 2 := by ring
          _ < (4 * (Real.log p) ^ 2) ^ 2 := by nlinarith
          _ = 16 * (Real.log p) ^ 4 := by ring
      have herr : ∀ x : ℝ, 250000 ≤ x →
          |Chebyshev.theta x - x| ≤ (C + 1) * Real.sqrt x * (Real.log x) ^ 4 :=
        fun x hx ↦ abs_theta_sub_le_add_one_of_psi_log_pow_four hx (hpsi x hx)
      have herr_p : Chebyshev.theta p - p ≤ (C + 1) * Real.sqrt p * (Real.log p) ^ 4 :=
        (abs_le.mp (herr p hp_ge250k)).2
      have herr_y : -((C + 1) * Real.sqrt y * (Real.log y) ^ 4) ≤ Chebyshev.theta y - y :=
        (abs_le.mp (herr y hy_ge250k)).1
      have hEy : (C + 1) * Real.sqrt y * (Real.log y) ^ 4 <
          16 * (C + 1) * Real.sqrt p * (Real.log p) ^ 4 + 16 * (C + 1) * K * (Real.log p) ^ 8 := by
        have hC1_pos : 0 < C + 1 := by linarith
        have hsqrt_y_pos : 0 < Real.sqrt y := by linarith [Real.sqrt_pos.mpr hp_pos, hL_pos]
        have h1 : (C + 1) * Real.sqrt y * (Real.log y) ^ 4 <
            (C + 1) * Real.sqrt y * (16 * (Real.log p) ^ 4) :=
          mul_lt_mul_of_pos_left hlog_y_pow4_lt (mul_pos hC1_pos hsqrt_y_pos)
        have h2 : (C + 1) * Real.sqrt y * (16 * (Real.log p) ^ 4) =
            16 * (C + 1) * Real.sqrt p * (Real.log p) ^ 4 +
              16 * (C + 1) * K * (Real.log p) ^ 8 := by
          rw [hsqrt_y]
          dsimp [L]
          ring
        linarith
      have hy_sub_p : y - p =
          32 * (C + 1) * Real.sqrt p * (Real.log p) ^ 4 + 16 * (C + 1) * K * (Real.log p) ^ 8 := by
        dsimp [y, L]
        have hsq : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
        have hK1 : 2 * K = 32 * (C + 1) := by dsimp [K]; ring
        have hK2 : K ^ 2 = 16 * (C + 1) * K := by dsimp [K]; ring
        calc
          (Real.sqrt p + K * (Real.log p) ^ 4) ^ 2 - p
            = (Real.sqrt p) ^ 2 - p + (2 * K) * Real.sqrt p * (Real.log p) ^ 4 +
                K ^ 2 * (Real.log p) ^ 8 := by ring
          _ = 32 * (C + 1) * Real.sqrt p * (Real.log p) ^ 4 +
                16 * (C + 1) * K * (Real.log p) ^ 8 := by
              rw [hsq, sub_self, zero_add, hK1, hK2]
      have htheta : Chebyshev.theta p < Chebyshev.theta y := by
        have hC1_pos : 0 < C + 1 := by linarith
        have hpos1 : 0 < (C + 1) * Real.sqrt p * (Real.log p) ^ 4 := by positivity
        linarith
      obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta
      have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
      have hsucc_le : nthPrime (n + 1) ≤ q :=
        (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
      have hsucc_le_y : (nthPrime (n + 1) : ℝ) ≤ y :=
        (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
      have hsqrt_le : Real.sqrt (nthPrime (n + 1) : ℝ) ≤ Real.sqrt p + L := by
        simpa [hsqrt_y] using Real.sqrt_le_sqrt hsucc_le_y
      unfold andricaDiff
      linarith

/-- **T37b (Prime-Gap Bound from `andricaDiff` Bound)**:
Whenever `andricaDiff n ≤ B` (`0 ≤ B`), `primeGap n ≤ 2 * B * √p_n + B ^ 2`. -/
theorem primeGap_le_of_andricaDiff_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (hd : andricaDiff n ≤ B) :
    (primeGap n : ℝ) ≤ 2 * B * Real.sqrt (nthPrime n : ℝ) + B ^ 2 := by
  let _ := hB
  have hsqrt_le : Real.sqrt (nthPrime (n + 1) : ℝ) ≤ Real.sqrt (nthPrime n : ℝ) + B := by
    unfold andricaDiff at hd
    linarith
  have hsq_le : (Real.sqrt (nthPrime (n + 1) : ℝ)) ^ 2 ≤ (Real.sqrt (nthPrime n : ℝ) + B) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (nthPrime (n + 1) : ℝ) := Real.sqrt_nonneg _
    nlinarith
  rw [Real.sq_sqrt (Nat.cast_nonneg _), add_sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq_le
  have hgap_cast : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ) := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  linarith

/-- **T37c (Sub-`1/2` Smarandache–Andrica Limit from `ψ` `O(√x log⁴ x)` Error)**:
If `|Chebyshev.psi x - x| ≤ C * √x * (log x)^4` (`C ≥ 0`) on `x ≥ 250,000`, then for **every**
real exponent `0 < α < 1 / 2`, `p_{n+1}^α - p_n^α → 0` as `n → ∞`. -/
theorem tendsto_smarandacheDiff_zero_of_psi_log_pow_four {C α : ℝ} (hC : 0 ≤ C)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    (hpsi : ∀ x : ℝ, 250000 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 4) :
    Filter.Tendsto (smarandacheDiff α) Filter.atTop (nhds 0) := by
  have h_nonneg : ∀ n : ℕ, 0 ≤ smarandacheDiff α n := fun n ↦
    sub_nonneg.mpr
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (nthPrime_lt_succ n).le) hα0.le)
  set K : ℝ := 16 * (C + 1)
  have hK_pos : 0 < K := by dsimp [K]; linarith
  set δ₁ : ℝ := 1 / 2 - α
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
  set δ₂ : ℝ := 1 - α
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith
  have hp_atTop : Filter.Tendsto (fun n : ℕ ↦ (nthPrime n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hlog_rpow1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (δ₁ / 4)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by linarith)).tendsto_div_nhds_zero
  have hlog_rpow2 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (δ₂ / 8)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by linarith)).tendsto_div_nhds_zero
  have h_term1 :
      Filter.Tendsto
        (fun n : ℕ ↦ 2 * α * K * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₁ / 4)) ^ 4))
        Filter.atTop (nhds 0) := by
    have hpow := (hlog_rpow1.comp hp_atTop).pow 4
    rw [zero_pow (by norm_num)] at hpow
    simpa [mul_zero] using hpow.const_mul (2 * α * K)
  have h_term2 :
      Filter.Tendsto
        (fun n : ℕ ↦ α * K ^ 2 * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₂ / 8)) ^ 8))
        Filter.atTop (nhds 0) := by
    have hpow := (hlog_rpow2.comp hp_atTop).pow 8
    rw [zero_pow (by norm_num)] at hpow
    simpa [mul_zero] using hpow.const_mul (α * K ^ 2)
  have h_upper :
      Filter.Tendsto
        (fun n : ℕ ↦
          2 * α * K * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₁ / 4)) ^ 4) +
            α * K ^ 2 * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₂ / 8)) ^ 8))
        Filter.atTop (nhds 0) := by
    simpa [add_zero] using h_term1.add h_term2
  refine squeeze_zero' (Filter.Eventually.of_forall h_nonneg) ?_ h_upper
  filter_upwards [Filter.eventually_ge_atTop 1000000] with n hn
  have hp_ge : (1000000 : ℝ) ≤ (nthPrime n : ℝ) := by
    have hn_le : 1000000 ≤ nthPrime n :=
      hn.trans (Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n))
    exact_mod_cast hn_le
  have hp_pos : (0 : ℝ) < (nthPrime n : ℝ) := by linarith
  have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ (nthPrime n : ℝ) := by norm_num at *; linarith
  have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (nthPrime n : ℝ) :=
    Real.le_log_of_pow_le (by norm_num) hpow
  have hlog_gt : 4.8 < Real.log (nthPrime n : ℝ) := by
    have h2 := Real.log_two_gt_d9
    norm_num at hlog7
    linarith
  have hlog_sq : 1 ≤ (Real.log (nthPrime n : ℝ)) ^ 2 := by nlinarith
  have hlog_pow4_ge : 1 ≤ (Real.log (nthPrime n : ℝ)) ^ 4 := by
    have hpow4 : (Real.log (nthPrime n : ℝ)) ^ 4 = ((Real.log (nthPrime n : ℝ)) ^ 2) ^ 2 := by ring
    nlinarith
  have hB_ge_one : 1 ≤ K * (Real.log (nthPrime n : ℝ)) ^ 4 := by
    have h16 : 16 ≤ K := by dsimp [K]; linarith
    nlinarith
  have hand : andricaDiff n ≤ K * (Real.log (nthPrime n : ℝ)) ^ 4 :=
    (andricaDiff_le_all_n_of_psi_log_pow_four hC hpsi n).trans_eq (max_eq_right hB_ge_one)
  have hgap : (primeGap n : ℝ) ≤
      2 * (K * (Real.log (nthPrime n : ℝ)) ^ 4) * Real.sqrt (nthPrime n : ℝ) +
        (K * (Real.log (nthPrime n : ℝ)) ^ 4) ^ 2 :=
    primeGap_le_of_andricaDiff_le (by linarith) hand
  have hle : (nthPrime n : ℝ) ≤ (nthPrime (n + 1) : ℝ) :=
    Nat.cast_le.mpr (nthPrime_lt_succ n).le
  have hmvt := rpow_sub_rpow_le_of_pos hp_pos hle hα0 (by linarith)
  have hgap_eq : (nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ) = (primeGap n : ℝ) := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  have hcoef : 0 ≤ α * (nthPrime n : ℝ) ^ (α - 1) := by positivity
  have hmul :
      α * (nthPrime n : ℝ) ^ (α - 1) * (primeGap n : ℝ) ≤
        α * (nthPrime n : ℝ) ^ (α - 1) *
          (2 * (K * (Real.log (nthPrime n : ℝ)) ^ 4) * Real.sqrt (nthPrime n : ℝ) +
            (K * (Real.log (nthPrime n : ℝ)) ^ 4) ^ 2) :=
    mul_le_mul_of_nonneg_left hgap hcoef
  have hrpow_half :
      (nthPrime n : ℝ) ^ (α - 1) * Real.sqrt (nthPrime n : ℝ) =
        (nthPrime n : ℝ) ^ (α - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]
    congr 1
    ring
  have hrpow_1 : (nthPrime n : ℝ) ^ (α - 1 / 2) = ((nthPrime n : ℝ) ^ (δ₁ / 4)) ^ (-4 : ℝ) := by
    rw [← Real.rpow_mul hp_pos.le]
    congr 1
    dsimp [δ₁]
    ring
  have hrpow_2 : (nthPrime n : ℝ) ^ (α - 1) = ((nthPrime n : ℝ) ^ (δ₂ / 8)) ^ (-8 : ℝ) := by
    rw [← Real.rpow_mul hp_pos.le]
    congr 1
    dsimp [δ₂]
    ring
  have hterm1_eq :
      2 * α * K * (nthPrime n : ℝ) ^ (α - 1 / 2) * (Real.log (nthPrime n : ℝ)) ^ 4 =
        2 * α * K * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₁ / 4)) ^ 4) := by
    rw [hrpow_1, Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, div_eq_mul_inv]
    ring
  have hterm2_eq :
      α * K ^ 2 * (nthPrime n : ℝ) ^ (α - 1) * (Real.log (nthPrime n : ℝ)) ^ 8 =
        α * K ^ 2 * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₂ / 8)) ^ 8) := by
    rw [hrpow_2, Real.rpow_neg (by positivity), show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, div_eq_mul_inv]
    ring
  calc
    smarandacheDiff α n
      = (nthPrime (n + 1) : ℝ) ^ α - (nthPrime n : ℝ) ^ α := rfl
    _ ≤ α * (nthPrime n : ℝ) ^ (α - 1) * ((nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ)) := hmvt
    _ = α * (nthPrime n : ℝ) ^ (α - 1) * (primeGap n : ℝ) := by rw [hgap_eq]
    _ ≤ α * (nthPrime n : ℝ) ^ (α - 1) *
          (2 * (K * (Real.log (nthPrime n : ℝ)) ^ 4) * Real.sqrt (nthPrime n : ℝ) +
            (K * (Real.log (nthPrime n : ℝ)) ^ 4) ^ 2) := hmul
    _ = 2 * α * K * ((nthPrime n : ℝ) ^ (α - 1) * Real.sqrt (nthPrime n : ℝ)) *
            (Real.log (nthPrime n : ℝ)) ^ 4 +
          α * K ^ 2 * (nthPrime n : ℝ) ^ (α - 1) * (Real.log (nthPrime n : ℝ)) ^ 8 := by ring
    _ = 2 * α * K * (nthPrime n : ℝ) ^ (α - 1 / 2) * (Real.log (nthPrime n : ℝ)) ^ 4 +
          α * K ^ 2 * (nthPrime n : ℝ) ^ (α - 1) * (Real.log (nthPrime n : ℝ)) ^ 8 := by
        rw [hrpow_half]
    _ = 2 * α * K * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₁ / 4)) ^ 4) +
          α * K ^ 2 * ((Real.log (nthPrime n : ℝ) / (nthPrime n : ℝ) ^ (δ₂ / 8)) ^ 8) := by
        rw [hterm1_eq, hterm2_eq]

/-- **T37d (Generalized Andrica `< ε` Eventually for Every `0 < α < 1 / 2`)**:
Under the hypotheses of `tendsto_smarandacheDiff_zero_of_psi_log_pow_four`, for every `0 < α < 1 / 2`
and every `ε > 0`, `p_{n+1}^α - p_n^α < ε` holds for all sufficiently large `n`. -/
theorem eventually_smarandacheDiff_lt_of_psi_log_pow_four {C α ε : ℝ} (hC : 0 ≤ C)
    (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hε : 0 < ε)
    (hpsi : ∀ x : ℝ, 250000 ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 4) :
    ∀ᶠ n : ℕ in Filter.atTop, smarandacheDiff α n < ε := by
  exact (tendsto_smarandacheDiff_zero_of_psi_log_pow_four hC hα0 hαhalf hpsi).eventually
    (gt_mem_nhds hε)

/-! ### Complete Zero-Bridge Headline Theorems Under Solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`) -/

/-- **Headline Zero-Bridge Theorem 1**: Improper vertical Perron representation of `psiOne x - x^2 / 2`
along any `σ = 1 / 2 + δ` (`0 < δ ≤ 3 / 2`, `1 ≤ x`) directly from `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem psiOne_sub_half_sq_eq_smoothedPerron_vertical_of_grh
    [Fact DirichletLNonvanishingRightOfHalf] {x δ : ℝ} (hx : 1 ≤ x)
    (hδ0 : 0 < δ) (hδ : δ ≤ 3 / 2) :
    let σ : ℝ := 1 / 2 + δ
    MeasureTheory.Integrable
        (fun t : ℝ ↦
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((σ : ℂ) + (t : ℂ) * Complex.I)) ∧
      ((psiOne x - x ^ 2 / 2 : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (x : ℂ) + (1 / 2 : ℂ) :=
  psiOne_sub_half_sq_eq_smoothedPerron_vertical zetaLogDerivVerticalBound_of_grh hx hδ0 hδ

/-- **Headline Zero-Bridge Theorem 2**: Explicit Chebyshev `ψ` error bound
`|Chebyshev.psi x - x| ≤ 500 * √x * (log x)^4` (`x ≥ 250,000`) proved directly from
`[Fact DirichletLNonvanishingRightOfHalf]` with **zero** unproved analytic bridges! -/
theorem abs_psi_sub_self_le_five_hundred_log_pow_four_of_grh
    [Fact DirichletLNonvanishingRightOfHalf] {x : ℝ} (hx : 250000 ≤ x) :
    |Chebyshev.psi x - x| ≤ 500 * Real.sqrt x * (Real.log x) ^ 4 :=
  abs_psi_sub_self_le_log_pow_four zetaLogDerivVerticalBound_of_grh hx

/-- **Headline Zero-Bridge Theorem 3**: Explicit **all-`n` (`∀ n : ℕ`, zero cutoff)** polylogarithmic
Andrica bound `andricaDiff n ≤ max 1 (8016 * (log p_n)^4)` proved directly from
`[Fact DirichletLNonvanishingRightOfHalf]` with **zero** analytic bridges! -/
theorem andricaDiff_le_all_n_log_pow_four_of_grh [Fact DirichletLNonvanishingRightOfHalf] (n : ℕ) :
    andricaDiff n ≤ max 1 (8016 * (Real.log (nthPrime n : ℝ)) ^ 4) := by
  have h := andricaDiff_le_all_n_of_psi_log_pow_four (C := 500) (by norm_num)
    (fun _ hx ↦ abs_psi_sub_self_le_five_hundred_log_pow_four_of_grh hx) n
  norm_num at h ⊢
  exact h

/-- **Headline Zero-Bridge Theorem 4 (Sub-`1/2` Smarandache–Andrica Phase Transition)**:
Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`) with **zero** analytic bridge hypotheses,
for **every** real exponent `0 < α < 1 / 2`, `p_{n+1}^α - p_n^α → 0` as `n → ∞`! -/
theorem tendsto_smarandacheDiff_zero_of_solved_grh [Fact DirichletLNonvanishingRightOfHalf]
    {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    Filter.Tendsto (smarandacheDiff α) Filter.atTop (nhds 0) :=
  tendsto_smarandacheDiff_zero_of_psi_log_pow_four (C := 500) (by norm_num) hα0 hαhalf
    (fun _ hx ↦ abs_psi_sub_self_le_five_hundred_log_pow_four_of_grh hx)

/-- **Headline Zero-Bridge Theorem 5 (Generalized Sub-`1/2` Andrica Inequality)**:
Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`) with **zero** analytic bridge hypotheses,
for **every** real exponent `0 < α < 1 / 2` and every `ε > 0` (in particular `ε = 1`),
`p_{n+1}^α - p_n^α < ε` holds for all sufficiently large `n`! -/
theorem eventually_smarandacheDiff_lt_of_solved_grh [Fact DirichletLNonvanishingRightOfHalf]
    {α ε : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, smarandacheDiff α n < ε :=
  (tendsto_smarandacheDiff_zero_of_solved_grh hα0 hαhalf).eventually (gt_mem_nhds hε)

end Andrica
