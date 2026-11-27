import Andrica.QuarterLineResidue
import Andrica.QuarterLineExplicit
import Andrica.SecondDiffKernel
import Andrica.GuinandWeil
import Andrica.ZeroCancellation
import Andrica.ExplicitBridges

/-!
# Task `T50` — Exact Critical-Line Zero-Sum Formula, Gateway 1C & Zero-Interference `PairCorrelationGapBridge`

Isolated Neon proof task (`Andrica/Tasks/T50_CriticalLineZeroSum.lean`).
Read `research/mathlib_kb/16_wave13_zero_sum_explicit_smooth.md`, `Andrica/CharSecondDiffBounds.lean`,
`Andrica/QuarterLineExplicit.lean`, `Andrica/GuinandWeil.lean`, and `Andrica/ZeroCancellation.lean` first!

Establishes:
1. `exists_secondDiffPsiOne_criticalLine_zeroSum_of_rh` (`T50.1`): Shifts `secondDiffPsiOne x h - h^2`
   all the way across `Re s = 1 / 2` to `Re s = 1 / 4` at height `T' ∈ [x^4, x^4 + 1]`, isolating the
   **exact finite critical-line zero sum** `-((L.filter (|ρ.im| < T')).map (secondDiffKernel x h)).sum.re`
   with remainder `O(h * x^(1/4) * log x + h^(3/4) * √x) = o(h^2)` for all `h ≥ √x`!
2. `andricaAt_of_criticalLine_zeroSum_lt` (`T50.2` — **Endgame Gateway 1C**): Direct critical-line
   zero-sum minorant criterion for `AndricaAt n` (`p_n ≥ 10^6`, `h = √p_n + 1/2`).
3. `CriticalLineZeroCancellation`, `pairCorrelationGapBridge_of_criticalLine_cancellation`, and
   `tendsto_andricaDiff_div_log_zero_of_criticalLine_cancellation` (`T50.3`–`T50.4`): Formalizes
   Goldston–Heath-Brown destructive zero-phase interference at `h = ε * √x * log x` and discharges
   `PairCorrelationGapBridge` (`Andrica/ZeroCancellation.lean`), proving `andricaDiff n / log p_n → 0`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

section Helpers

private lemma real_log_add_five_le_eight_rpow (r : ℝ) (hr : 0 ≤ r) :
    Real.log (5 + r) ≤ 8 * (1 + r) ^ (1 / 4 : ℝ) := by
  have h5r : 0 < 5 + r := by linarith
  have h1 : Real.log (5 + r) = 4 * Real.log ((5 + r) ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow h5r]; ring
  have h2 : Real.log ((5 + r) ^ (1 / 4 : ℝ)) ≤ (5 + r) ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h5r _)
  have h3 : (5 + r) ^ (1 / 4 : ℝ) ≤ (16 * (1 + r)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow h5r.le (by linarith) (by norm_num)
  have h4 : (16 * (1 + r)) ^ (1 / 4 : ℝ) = 2 * (1 + r) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by linarith),
      show (16 : ℝ) ^ (1 / 4 : ℝ) = 2 by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num]
  linarith

private lemma integral_Ioi_one_add_rpow_neg_seven_fourths {T' : ℝ} (hT' : 0 ≤ T') :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-(7 / 4 : ℝ))) (Set.Ioi T') ∧
      (∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ))) = (4 / 3 : ℝ) * (1 + T') ^ (-(3 / 4 : ℝ)) := by
  let F : ℝ → ℝ := fun t ↦ -(4 / 3 : ℝ) * (1 + t) ^ (-(3 / 4 : ℝ))
  have hderiv : ∀ t ∈ Set.Ici T', HasDerivAt F ((1 + t) ^ (-(7 / 4 : ℝ))) t := by
    intro t ht
    have h1t_pos : 0 < 1 + t := by linarith [show T' ≤ t from ht]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
    have hrpow : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (-(3 / 4 : ℝ)))
        (1 * (-(3 / 4 : ℝ)) * (1 + t) ^ (-(3 / 4 : ℝ) - 1)) t :=
      HasDerivAt.rpow_const hlin (Or.inl h1t_pos.ne')
    refine (hrpow.const_mul (-(4 / 3 : ℝ))).congr_deriv ?_
    rw [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num]
    ring
  have hnonneg : ∀ t ∈ Set.Ioi T', 0 ≤ (1 + t) ^ (-(7 / 4 : ℝ)) := fun t ht ↦
    Real.rpow_nonneg (by linarith [show T' < t from ht]) _
  have htendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ (1 + t) ^ (-(3 / 4 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id)
    have h1 : Filter.Tendsto (fun t : ℝ ↦ -(4 / 3 : ℝ) * (1 + t) ^ (-(3 / 4 : ℝ)))
        Filter.atTop (nhds (-(4 / 3 : ℝ) * 0)) :=
      tendsto_const_nhds.mul h0
    simpa [F, mul_zero] using h1
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htendsto, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  dsimp [F]
  ring

private lemma intervalIntegral_rpow_neg_seven_fourths_le {M T' : ℝ} (hM : 0 < M) (hMT : M ≤ T') :
    (∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ))) ≤ (4 / 3 : ℝ) * M ^ (-(3 / 4 : ℝ)) := by
  let F : ℝ → ℝ := fun y ↦ -(4 / 3 : ℝ) * y ^ (-(3 / 4 : ℝ))
  have hderiv : ∀ y ∈ Set.uIcc M T', HasDerivAt F (y ^ (-(7 / 4 : ℝ))) y := by
    intro y hy
    rw [Set.uIcc_of_le hMT] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le hM hy.1
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (-(3 / 4 : ℝ)))
        (1 * (-(3 / 4 : ℝ)) * y ^ (-(3 / 4 : ℝ) - 1)) y :=
      (hasDerivAt_id y).rpow_const (Or.inl hy_pos.ne')
    refine (hrpow.const_mul (-(4 / 3 : ℝ))).congr_deriv ?_
    rw [show -(3 / 4 : ℝ) - 1 = -(7 / 4 : ℝ) by norm_num]
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(7 / 4 : ℝ))) MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl ?_
    rw [Set.uIcc_of_le hMT] at hy
    exact (lt_of_lt_of_le hM hy.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hT_nonneg : 0 ≤ (4 / 3 : ℝ) * T' ^ (-(3 / 4 : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  linarith

private lemma norm_secondDiffKernel_strip_le {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
    {s : ℂ} (hs1 : 1 / 4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖secondDiffKernel x h s‖ ≤ 1024 * x ^ 3 / (1 + |s.im|) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hs_ne : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs1; linarith
  have h2x_ge1 : 1 ≤ 2 * x := by linarith
  have hx2h_le : x + 2 * h ≤ 2 * x := by linarith
  have hnum : ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
      (x : ℂ) ^ (s + 1)‖ ≤ 32 * x ^ 3 := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    have hpow : (x + 2 * h) ^ (s.re + 1) ≤ 8 * x ^ 3 := by
      calc (x + 2 * h) ^ (s.re + 1)
          ≤ (2 * x) ^ (s.re + 1) := Real.rpow_le_rpow (by linarith) hx2h_le (by linarith)
        _ ≤ (2 * x) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2x_ge1 (by linarith)
        _ = (2 * x) ^ 3 := by norm_cast
        _ = 8 * x ^ 3 := by ring
    calc ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖
        ≤ ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1)‖ +
            ‖(x : ℂ) ^ (s + 1)‖ := norm_add_le _ _
      _ ≤ ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1)‖ + ‖2 * ((x + h : ℝ) : ℂ) ^ (s + 1)‖ +
            ‖(x : ℂ) ^ (s + 1)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = (x + 2 * h) ^ (s.re + 1) + 2 * (x + h) ^ (s.re + 1) + x ^ (s.re + 1) := by
          rw [norm_mul, h2, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.add_re, Complex.one_re]
      _ ≤ (x + 2 * h) ^ (s.re + 1) + 2 * (x + 2 * h) ^ (s.re + 1) + (x + 2 * h) ^ (s.re + 1) := by
          have h1 : (x + h) ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          have h3 : x ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
            Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith)
          linarith
      _ = 4 * (x + 2 * h) ^ (s.re + 1) := by ring
      _ ≤ 4 * (8 * x ^ 3) := by linarith
      _ = 32 * x ^ 3 := by ring
  have hden_ge : ‖s‖ ^ 2 ≤ ‖s * (s + 1)‖ := by
    have hs_le_s1 : ‖s‖ ≤ ‖s + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left hs_le_s1 (norm_nonneg s)
  have him_sq : (1 + |s.im|) ^ 2 ≤ 32 * ‖s‖ ^ 2 := by
    have hnorm_sq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : 1 ≤ 16 * s.re ^ 2 := by nlinarith
    have h2 : 2 * |s.im| ≤ 1 + s.im ^ 2 := by
      have hsq : |s.im| ^ 2 = s.im ^ 2 := sq_abs s.im
      nlinarith [sq_nonneg (|s.im| - 1)]
    have h3 : (1 + |s.im|) ^ 2 = 1 + 2 * |s.im| + |s.im| ^ 2 := by ring
    rw [sq_abs] at h3
    rw [hnorm_sq]
    nlinarith
  have hs_norm_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  have h1s_pos : 0 < (1 + |s.im|) ^ 2 := by positivity
  dsimp [secondDiffKernel]
  rw [norm_div]
  calc ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖ /
        ‖s * (s + 1)‖
      ≤ (32 * x ^ 3) / ‖s * (s + 1)‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ (32 * x ^ 3) / ‖s‖ ^ 2 := div_le_div_of_nonneg_left (by positivity) hs_norm_pos hden_ge
    _ ≤ (32 * x ^ 3) * (32 / (1 + |s.im|) ^ 2) := by
        have hinv : 1 / ‖s‖ ^ 2 ≤ 32 / (1 + |s.im|) ^ 2 := by
          rw [div_le_div_iff₀ hs_norm_pos h1s_pos]
          linarith
        calc (32 * x ^ 3) / ‖s‖ ^ 2 = (32 * x ^ 3) * (1 / ‖s‖ ^ 2) := by ring
          _ ≤ (32 * x ^ 3) * (32 / (1 + |s.im|) ^ 2) := by gcongr
    _ = 1024 * x ^ 3 / (1 + |s.im|) ^ 2 := by ring

private lemma norm_secondDiffKernel_quarter_high {x h : ℝ} (hx : 1 ≤ x) (hh : 0 ≤ h) (hhx : h ≤ x / 4)
    {y : ℝ} (hy : y ≠ 0) :
    ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 12 * x ^ (5 / 4 : ℝ) / y ^ 2 := by
  let s : ℂ := (1 / 4 : ℂ) + (y : ℂ) * Complex.I
  have hs_re : s.re = 1 / 4 := by simp [s]
  have hmin := (norm_secondDiffKernel_le_min (x := x) (h := h) (s := s)
    (by linarith) hh (by linarith) (by linarith)).trans (min_le_right _ _)
  rw [hs_re] at hmin
  have h2_rpow : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 3 := by
    have hpow : ((2 : ℝ) ^ (5 / 4 : ℝ)) ^ 4 ≤ 3 ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
  have hx2h : (x + 2 * h) ^ (1 / 4 + 1 : ℝ) ≤ 3 * x ^ (5 / 4 : ℝ) := by
    rw [show (1 / 4 + 1 : ℝ) = 5 / 4 by norm_num]
    calc (x + 2 * h) ^ (5 / 4 : ℝ)
        ≤ (2 * x) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (5 / 4 : ℝ) * x ^ (5 / 4 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 3 * x ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_rpow (by positivity)
  have hden : y ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have hs_le : ‖s‖ ≤ ‖s + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [s]
      norm_num
    have hy_sq : y ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [s]
      nlinarith
    calc y ^ 2 ≤ ‖s‖ ^ 2 := hy_sq
      _ = ‖s‖ * ‖s‖ := sq ‖s‖
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul_of_nonneg_left hs_le (norm_nonneg s)
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  calc ‖secondDiffKernel x h s‖
      ≤ 4 * (x + 2 * h) ^ (1 / 4 + 1 : ℝ) / (‖s‖ * ‖s + 1‖) := hmin
    _ ≤ 4 * (3 * x ^ (5 / 4 : ℝ)) / (‖s‖ * ‖s + 1‖) := by gcongr
    _ ≤ 4 * (3 * x ^ (5 / 4 : ℝ)) / y ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hy2_pos hden
    _ = 12 * x ^ (5 / 4 : ℝ) / y ^ 2 := by ring

private lemma list_prod_sub_ne_zero (L : List ℂ) (w : ℂ) (hw : ∀ ρ ∈ L, w - ρ ≠ 0) :
    (L.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (hw ρ (List.mem_cons_self ..))
        (ih fun r hr ↦ hw r (List.mem_cons_of_mem ρ hr))

private lemma integrable_smoothedPerron_one_re2
    (hVert2 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hC₁ : 0 < C₁) {y : ℝ} (hy : 1 ≤ y) :
    MeasureTheory.Integrable (fun t : ℝ ↦
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
  have hy_pos : 0 < y := by linarith
  have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h0 ↦ by
    have := congr_arg Complex.re h0; simp at this
  have hs1_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := fun t h0 ↦ by
    have := congr_arg Complex.re h0; simp at this; norm_num at this
  have hlog_re2_cont :
      Continuous (fun t : ℝ ↦
        -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hld_eq : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
          entireL (1 : DirichletCharacter ℂ 1) s := by
      ext s; exact logDeriv_apply _ s
    have hnum : Continuous (fun t : ℝ ↦
        deriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (analyticOnNhd_entireL 1 _).deriv.differentiableOn.continuousOn.comp_continuous hs_cont
        fun _ ↦ Set.mem_univ _
    have hden : Continuous (fun t : ℝ ↦
        entireL (1 : DirichletCharacter ℂ 1) ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (differentiable_entireL 1).continuous.comp hs_cont
    rw [hld_eq]
    refine (hnum.div hden fun t ↦ ?_).neg
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : 1 ≤ s.re := by simp [s]
    have hs1 : s ≠ 1 := by
      intro h0; have := congrArg Complex.re h0; simp [s] at this
    unfold entireL
    simp only [↓reduceIte]
    dsimp [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero_of_ne hs1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hs1) hs_re)
  have hpow_cont : Continuous (fun t : ℝ ↦ (y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    Continuous.const_cpow (hs_cont.add continuous_const)
      (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
  have hden_cont : Continuous (fun t : ℝ ↦
      ((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    hs_cont.mul (hs_cont.add continuous_const)
  have hcont : Continuous (fun t : ℝ ↦
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
    hlog_re2_cont.mul (hpow_cont.div₀ hden_cont fun t ↦ mul_ne_zero (hs_ne t) (hs1_ne t))
  have hint_rpow74 : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) := by
    have h := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (r := (7 / 4 : ℝ)) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  refine (hint_rpow74.const_mul (16 * C₁ * y ^ 3)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp [smoothedPerronIntegrand]
  rw [norm_mul, norm_neg, norm_div]
  have hld := hVert2 t
  have hlog_bnd : Real.log (5 + |t|) ≤ 8 * (1 + |t|) ^ (1 / 4 : ℝ) :=
    real_log_add_five_le_eight_rpow |t| (abs_nonneg t)
  have hnum_norm : ‖(y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ = y ^ 3 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
    have hre : (((2 : ℂ) + (t : ℂ) * Complex.I) + 1).re = 3 := by simp; norm_num
    rw [hre]; norm_cast
  have hden_ge : (1 + |t|) ^ 2 ≤ 2 * ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
      (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ := by
    have hs_sq : (1 + |t|) ^ 2 ≤ 2 * ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
      have hnorm_sq : ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = 4 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have h2 : 2 * |t| ≤ 1 + t ^ 2 := by
        have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
        nlinarith [sq_nonneg (|t| - 1)]
      have h3 : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
      rw [sq_abs] at h3
      rw [hnorm_sq]
      linarith
    have hs_le_s1 : ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ≤
        ‖((2 : ℂ) + (t : ℂ) * Complex.I) + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; norm_num
    rw [norm_mul]
    nlinarith [norm_nonneg ((2 : ℂ) + (t : ℂ) * Complex.I)]
  have h1t_pos : 0 < 1 + |t| := by positivity
  have hden_pos : 0 < ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
      (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (hs_ne t) (hs1_ne t))
  have hinv_le : y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
      (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤ 2 * y ^ 3 * (1 + |t|) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg h1t_pos.le, Real.rpow_two]
    have h1 : 1 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
        (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤ 2 * ((1 + |t|) ^ 2)⁻¹ := by
      rw [one_div, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hden_pos]
      have : 1 ≤ 2 * ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ / (1 + |t|) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      calc (1 : ℝ) ≤ _ := this
        _ = _ := by ring
    calc y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖
        = y ^ 3 * (1 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖) := by ring
      _ ≤ y ^ 3 * (2 * ((1 + |t|) ^ 2)⁻¹) := by gcongr
      _ = 2 * y ^ 3 * ((1 + |t|) ^ 2)⁻¹ := by ring
  rw [hnum_norm]
  calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
        (y ^ 3 / ‖((2 : ℂ) + (t : ℂ) * Complex.I) *
          (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖)
      ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) * (2 * y ^ 3 * (1 + |t|) ^ (-2 : ℝ)) :=
        mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_bnd hC₁.le)) hinv_le
          (by positivity) (by positivity)
    _ = (16 * C₁ * y ^ 3) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
    _ = (16 * C₁ * y ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_add h1t_pos]; norm_num

private lemma pieceB_one_quarter_line_bound {C₁ x h T' : ℝ}
    (hC₁ : 0 < C₁) (hx : 100000 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x / 4)
    (hT' : x ^ 4 ≤ T')
    (hVert14 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hlog_cont : ContinuousOn (fun t : ℝ ↦
      -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc (-T') T')) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      90 * C₁ * (h * x ^ (1 / 4 : ℝ) * Real.log x + h ^ (3 / 4 : ℝ) * Real.sqrt x) := by
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := by linarith
  have hlogx_ge2 : 2 < Real.log x := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ x := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log x := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  let M : ℝ := x / h
  have hM_ge4 : 4 ≤ M := by dsimp [M]; rw [le_div_iff₀ hh_pos]; linarith
  have hM_pos : 0 < M := by linarith
  have hM_le_x : M ≤ x := div_le_self hx_pos.le hh1
  have hM_le_T' : M ≤ T' := by
    have hx4 : x ≤ x ^ 4 := by
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith
      nlinarith
    linarith
  let g : ℝ → ℂ := fun y ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
      secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)
  have hg_cont : ContinuousOn g (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun y : ℝ ↦ (1 / 4 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hker_cont : Continuous (fun y : ℝ ↦
        secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) :=
      (differentiableOn_secondDiffKernel hx_pos hh_pos.le).continuousOn.comp_continuous
        hs_cont fun y ↦ by simp
    exact hlog_cont.mul hker_cont.continuousOn
  have hg_int_sub : ∀ a b : ℝ, -T' ≤ a → b ≤ T' → a ≤ b →
      IntervalIntegrable g MeasureTheory.volume a b := by
    intro a b ha hb hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact hg_cont.mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsplit1 : (∫ y : ℝ in (-T')..T', g y) =
      (∫ y : ℝ in (-T')..(-M), g y) + (∫ y : ℝ in (-M)..T', g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int_sub (-T') (-M) le_rfl (by linarith) (by linarith))
      (hg_int_sub (-M) T' (by linarith) le_rfl (by linarith))).symm
  have hsplit2 : (∫ y : ℝ in (-M)..T', g y) =
      (∫ y : ℝ in (-M)..M, g y) + (∫ y : ℝ in M..T', g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int_sub (-M) M (by linarith) (by linarith) (by linarith))
      (hg_int_sub M T' (by linarith) le_rfl hM_le_T')).symm
  have hlow : ‖∫ y : ℝ in (-M)..M, g y‖ ≤ 4 * C₁ * h * x ^ (1 / 4 : ℝ) * Real.log x := by
    have hpt : ∀ y ∈ Set.uIoc (-M) M,
        ‖g y‖ ≤ 2 * C₁ * h ^ 2 * x ^ (-(3 / 4 : ℝ)) * Real.log x := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy_abs : |y| ≤ M := abs_le.mpr ⟨hy.1.le, hy.2⟩
      have h5y : 5 + |y| ≤ 2 * x := by linarith
      have hlog_y : Real.log (5 + |y|) ≤ 2 * Real.log x := by
        have hlog2 : Real.log 2 ≤ Real.log x :=
          Real.log_le_log (by norm_num) (by linarith)
        calc Real.log (5 + |y|)
            ≤ Real.log (2 * x) := Real.log_le_log (by linarith [abs_nonneg y]) h5y
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ 2 * Real.log x := by linarith
      have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          2 * C₁ * Real.log x := by
        rw [norm_neg]
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |y|) := hVert14 y
          _ ≤ C₁ * (2 * Real.log x) := by gcongr
          _ = 2 * C₁ * Real.log x := by ring
      have hker : ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          h ^ 2 * x ^ (-(3 / 4 : ℝ)) := by
        have hmin := (norm_secondDiffKernel_le_min (x := x) (h := h)
          (s := (1 / 4 : ℂ) + (y : ℂ) * Complex.I)
          hx_pos hh_pos.le (by simp) (by simp; norm_num)).trans (min_le_left _ _)
        rw [show ((1 / 4 : ℂ) + (y : ℂ) * Complex.I).re - 1 = -(3 / 4 : ℝ) by simp; norm_num]
          at hmin
        exact hmin
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (2 * C₁ * Real.log x) * (h ^ 2 * x ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul hld hker (norm_nonneg _) (by positivity)
        _ = 2 * C₁ * h ^ 2 * x ^ (-(3 / 4 : ℝ)) * Real.log x := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |M - (-M)| = 2 * (x / h) := by
      dsimp [M]; rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    have hx_14 : x * x ^ (-(3 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) := by
      calc x * x ^ (-(3 / 4 : ℝ))
          = x ^ (1 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = x ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hx_pos 1 (-(3 / 4 : ℝ))).symm
        _ = x ^ (1 / 4 : ℝ) := by norm_num
    calc ‖∫ y : ℝ in (-M)..M, g y‖
        ≤ (2 * C₁ * h ^ 2 * x ^ (-(3 / 4 : ℝ)) * Real.log x) * |M - (-M)| := hle
      _ = 4 * C₁ * h * (x * x ^ (-(3 / 4 : ℝ))) * Real.log x := by
          rw [hlen]; field_simp [hh_pos.ne']; ring
      _ = 4 * C₁ * h * x ^ (1 / 4 : ℝ) * Real.log x := by rw [hx_14]
  have hint_rpow : IntervalIntegrable (fun y : ℝ ↦ 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)))
      MeasureTheory.volume M T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.const_mul (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl ?_) _
    rw [Set.uIcc_of_le hM_le_T'] at hy
    exact (lt_of_lt_of_le hM_pos hy.1).ne'
  have hx_M_eval : x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ)) = h ^ (3 / 4 : ℝ) * Real.sqrt x := by
    have hM_rpow : M ^ (-(3 / 4 : ℝ)) = h ^ (3 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by
      dsimp [M]
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (inv_nonneg.mpr hh_pos.le),
        Real.inv_rpow hh_pos.le, Real.rpow_neg hh_pos.le, inv_inv]
      ring
    have hx_54 : x ^ (5 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)) = Real.sqrt x := by
      rw [← Real.rpow_add hx_pos, show (5 / 4 : ℝ) + -(3 / 4 : ℝ) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
    rw [hM_rpow]
    calc x ^ (5 / 4 : ℝ) * (h ^ (3 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ)))
        = h ^ (3 / 4 : ℝ) * (x ^ (5 / 4 : ℝ) * x ^ (-(3 / 4 : ℝ))) := by ring
      _ = h ^ (3 / 4 : ℝ) * Real.sqrt x := by rw [hx_54]
  have hlog_rpow_y : ∀ {y : ℝ}, 4 ≤ y → Real.log (5 + y) ≤ 16 * y ^ (1 / 4 : ℝ) := by
    intro y hy4
    have hy_pos : 0 < y := by linarith
    have h1 := real_log_add_five_le_eight_rpow y hy_pos.le
    have h2 : (1 + y) ^ (1 / 4 : ℝ) ≤ 2 * y ^ (1 / 4 : ℝ) := by
      have h1y : 1 + y ≤ 2 * y := by linarith
      have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have hpow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 4 ≠ 0)).mp hpow
      calc (1 + y) ^ (1 / 4 : ℝ)
          ≤ (2 * y) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) h1y (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hy_pos.le
        _ ≤ 2 * y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2_14 (by positivity)
    linarith
  have hright : ‖∫ y : ℝ in M..T', g y‖ ≤ 256 * C₁ * h ^ (3 / 4 : ℝ) * Real.sqrt x := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := g) hM_le_T'
    have h2 : (∫ y : ℝ in M..T', ‖g y‖) ≤
        ∫ y : ℝ in M..T', 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hM_le_T'
        (hg_int_sub M T' (by linarith) le_rfl hM_le_T').norm hint_rpow fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy.1
      have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          16 * C₁ * y ^ (1 / 4 : ℝ) := by
        rw [norm_neg]
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |y|) := hVert14 y
          _ = C₁ * Real.log (5 + y) := by rw [abs_of_pos hy_pos]
          _ ≤ C₁ * (16 * y ^ (1 / 4 : ℝ)) := by gcongr; exact hlog_rpow_y (hM_ge4.trans hy.1)
          _ = 16 * C₁ * y ^ (1 / 4 : ℝ) := by ring
      have hker : ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
        have hy2 : (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy_pos.le]
          norm_num
        calc ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ 12 * x ^ (5 / 4 : ℝ) / y ^ 2 :=
              norm_secondDiffKernel_quarter_high (by linarith) hh_pos.le hh2 hy_pos.ne'
          _ = 12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
              rw [div_eq_mul_inv (12 * x ^ (5 / 4 : ℝ)) (y ^ 2), hy2]
      dsimp [g]
      rw [norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (16 * C₁ * y ^ (1 / 4 : ℝ)) * (12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ)) :=
            mul_le_mul hld hker (norm_nonneg _) (by positivity)
        _ = 192 * C₁ * x ^ (5 / 4 : ℝ) * (y ^ (1 / 4 : ℝ) * y ^ (-2 : ℝ)) := by ring
        _ = 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add hy_pos]; norm_num
    have h3 : (∫ y : ℝ in M..T', 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ))) =
        (192 * C₁ * x ^ (5 / 4 : ℝ)) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_rpow_neg_seven_fourths_le hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g y‖
        ≤ ∫ y : ℝ in M..T', ‖g y‖ := h1
      _ ≤ 192 * C₁ * x ^ (5 / 4 : ℝ) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) := h2.trans_eq h3
      _ ≤ 192 * C₁ * x ^ (5 / 4 : ℝ) * ((4 / 3 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by gcongr
      _ = 256 * C₁ * (x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by ring
      _ = 256 * C₁ * h ^ (3 / 4 : ℝ) * Real.sqrt x := by rw [hx_M_eval]; ring
  have hleft : ‖∫ y : ℝ in (-T')..(-M), g y‖ ≤ 256 * C₁ * h ^ (3 / 4 : ℝ) * Real.sqrt x := by
    have hcomp : (∫ y : ℝ in (-T')..(-M), g y) = ∫ y : ℝ in M..T', g (-y) :=
      (intervalIntegral.integral_comp_neg (f := g) (a := M) (b := T')).symm
    rw [hcomp]
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) (f := fun y : ℝ ↦ g (-y)) hM_le_T'
    have hg_neg_int : IntervalIntegrable (fun y : ℝ ↦ ‖g (-y)‖) MeasureTheory.volume M T' := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hM_le_T']
      exact (hg_cont.comp continuous_neg.continuousOn fun y hy ↦
        ⟨by linarith [hy.2], by linarith [hy.1]⟩).norm
    have h2 : (∫ y : ℝ in M..T', ‖g (-y)‖) ≤
        ∫ y : ℝ in M..T', 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hM_le_T' hg_neg_int hint_rpow fun y hy ↦ ?_
      have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy.1
      have h_abs : |-y| = y := by rw [abs_neg, abs_of_pos hy_pos]
      have h_sq : (-y) ^ 2 = y ^ 2 := neg_sq y
      have hld : ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
            ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤ 16 * C₁ * y ^ (1 / 4 : ℝ) := by
        rw [norm_neg]
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖
            ≤ C₁ * Real.log (5 + |-y|) := hVert14 (-y)
          _ = C₁ * Real.log (5 + y) := by rw [h_abs]
          _ ≤ C₁ * (16 * y ^ (1 / 4 : ℝ)) := by gcongr; exact hlog_rpow_y (hM_ge4.trans hy.1)
          _ = 16 * C₁ * y ^ (1 / 4 : ℝ) := by ring
      have hker : ‖secondDiffKernel x h ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤
          12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
        have hy2 : (y ^ 2)⁻¹ = y ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy_pos.le]
          norm_num
        calc ‖secondDiffKernel x h ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖
            ≤ 12 * x ^ (5 / 4 : ℝ) / (-y) ^ 2 :=
              norm_secondDiffKernel_quarter_high (by linarith) hh_pos.le hh2 (neg_ne_zero.mpr hy_pos.ne')
          _ = 12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ) := by
              rw [h_sq, div_eq_mul_inv (12 * x ^ (5 / 4 : ℝ)) (y ^ 2), hy2]
      dsimp [g]
      rw [Complex.ofReal_neg, norm_mul]
      calc ‖-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖ *
            ‖secondDiffKernel x h ((1 / 4 : ℂ) + (-↑y) * Complex.I)‖
          ≤ (16 * C₁ * y ^ (1 / 4 : ℝ)) * (12 * x ^ (5 / 4 : ℝ) * y ^ (-2 : ℝ)) :=
            mul_le_mul (by simpa using hld) (by simpa using hker) (norm_nonneg _) (by positivity)
        _ = 192 * C₁ * x ^ (5 / 4 : ℝ) * (y ^ (1 / 4 : ℝ) * y ^ (-2 : ℝ)) := by ring
        _ = 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add hy_pos]; norm_num
    have h3 : (∫ y : ℝ in M..T', 192 * C₁ * x ^ (5 / 4 : ℝ) * y ^ (-(7 / 4 : ℝ))) =
        (192 * C₁ * x ^ (5 / 4 : ℝ)) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) :=
      intervalIntegral.integral_const_mul _ _
    have h4 := intervalIntegral_rpow_neg_seven_fourths_le hM_pos hM_le_T'
    calc ‖∫ y : ℝ in M..T', g (-y)‖
        ≤ ∫ y : ℝ in M..T', ‖g (-y)‖ := h1
      _ ≤ 192 * C₁ * x ^ (5 / 4 : ℝ) * ∫ y : ℝ in M..T', y ^ (-(7 / 4 : ℝ)) := h2.trans_eq h3
      _ ≤ 192 * C₁ * x ^ (5 / 4 : ℝ) * ((4 / 3 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by gcongr
      _ = 256 * C₁ * (x ^ (5 / 4 : ℝ) * M ^ (-(3 / 4 : ℝ))) := by ring
      _ = 256 * C₁ * h ^ (3 / 4 : ℝ) * Real.sqrt x := by rw [hx_M_eval]; ring
  have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
  have htot : ‖∫ y : ℝ in (-T')..T', g y‖ ≤
      516 * C₁ * (h * x ^ (1 / 4 : ℝ) * Real.log x + h ^ (3 / 4 : ℝ) * Real.sqrt x) := by
    rw [hsplit1, hsplit2]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans ?_
    have ht1 : 0 ≤ C₁ * h * x ^ (1 / 4 : ℝ) * Real.log x := by positivity
    have ht2 : 0 ≤ C₁ * h ^ (3 / 4 : ℝ) * Real.sqrt x := by positivity
    linarith
  rw [norm_mul, hnorm_pre]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in (-T')..T', g y‖
      ≤ (1 / 6) * (516 * C₁ * (h * x ^ (1 / 4 : ℝ) * Real.log x + h ^ (3 / 4 : ℝ) * Real.sqrt x)) :=
        mul_le_mul hdiv_pi htot (norm_nonneg _) (by positivity)
    _ ≤ 90 * C₁ * (h * x ^ (1 / 4 : ℝ) * Real.log x + h ^ (3 / 4 : ℝ) * Real.sqrt x) := by
        have : 0 ≤ C₁ * (h * x ^ (1 / 4 : ℝ) * Real.log x + h ^ (3 / 4 : ℝ) * Real.sqrt x) := by
          positivity
        linarith

private lemma pieceC_one_horiz_tail_bound {C₁ x h T' : ℝ}
    (hC₁ : 0 < C₁) (hx : 100000 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x / 4) (hT' : x ^ 4 ≤ T')
    (hVert2 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hHoriz : ∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + x ^ 4)) ^ 2 ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + x ^ 4)) ^ 2)
    (hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
            secondDiffKernel x h ((u : ℂ) + (T' : ℂ) * Complex.I)) -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
              ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
            secondDiffKernel x h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
        (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      20000 * C₁ := by
  have hx_pos : 0 < x := by linarith
  have hh_pos : 0 < h := by linarith
  have hT'_pos : 0 < T' := lt_of_lt_of_le (by positivity : (0 : ℝ) < x ^ 4) hT'
  have hlog6T_sq : (Real.log (6 + x ^ 4)) ^ 2 ≤ 28 * x ^ 4 := by
    have h6T_pos : 0 < 6 + x ^ 4 := by positivity
    have h1 : Real.log (6 + x ^ 4) ≤ 2 * Real.sqrt (6 + x ^ 4) := by
      have hl : Real.log (6 + x ^ 4) = 2 * Real.log (Real.sqrt (6 + x ^ 4)) := by
        rw [Real.log_sqrt h6T_pos.le]; ring
      have h2 : Real.log (Real.sqrt (6 + x ^ 4)) ≤ Real.sqrt (6 + x ^ 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h6T_pos)
      linarith
    have hX4 : 6 ≤ x ^ 4 := by
      have h2 : 2 ≤ x := by linarith
      have hsq : 4 ≤ x ^ 2 := by nlinarith only [h2]
      nlinarith only [hsq]
    have hlog_nn : 0 ≤ Real.log (6 + x ^ 4) := Real.log_nonneg (by linarith)
    calc (Real.log (6 + x ^ 4)) ^ 2 ≤ (2 * Real.sqrt (6 + x ^ 4)) ^ 2 := by gcongr
      _ = 4 * (Real.sqrt (6 + x ^ 4)) ^ 2 := by ring
      _ = 4 * (6 + x ^ 4) := by rw [Real.sq_sqrt h6T_pos.le]
      _ ≤ 4 * (7 * x ^ 4) := by linarith
      _ = 28 * x ^ 4 := by ring
  have h_edge : ∀ s_im : ℝ, |s_im| = T' →
      (∀ u : ℝ, 1 / 4 ≤ u → u ≤ 2 →
        ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          C₁ * (Real.log (6 + x ^ 4)) ^ 2) →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ u : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
            secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    intro s_im hs_im hld
    have hnorm_pre : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h_int_bnd :
        ‖∫ u : ℝ in (1 / 4 : ℝ)..2,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)) *
              secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          (7 / 4 : ℝ) * (C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8)) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8)) fun u hu ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by norm_num)] at hu
        have hu1 : 1 / 4 ≤ u := hu.1.le
        have hu2 : u ≤ 2 := hu.2
        rw [norm_mul, norm_neg]
        have h1 : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
            C₁ * (28 * x ^ 4) :=
          (hld u hu1 hu2).trans (mul_le_mul_of_nonneg_left hlog6T_sq hC₁.le)
        have hker := norm_secondDiffKernel_strip_le (x := x) (h := h)
          (s := (u : ℂ) + (s_im : ℂ) * Complex.I)
          (by linarith) hh_pos.le hh2 (by simp; linarith) (by simp; exact hu2)
        have him : ((u : ℂ) + (s_im : ℂ) * Complex.I).im = s_im := by simp
        rw [him, hs_im] at hker
        have hker' : ‖secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
            1024 * x ^ 3 / x ^ 8 := by
          refine hker.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
          have hT'x4 : x ^ 4 ≤ 1 + T' := by linarith
          calc x ^ 8 = (x ^ 4) ^ 2 := by ring
            _ ≤ (1 + T') ^ 2 := by gcongr
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (s_im : ℂ) * Complex.I)‖ *
              ‖secondDiffKernel x h ((u : ℂ) + (s_im : ℂ) * Complex.I)‖
            ≤ (C₁ * (28 * x ^ 4)) * (1024 * x ^ 3 / x ^ 8) :=
              mul_le_mul h1 hker' (norm_nonneg _) (by positivity)
          _ = C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8) := by ring
      · rw [show |(2 : ℝ) - 1 / 4| = 7 / 4 by norm_num]; ring
    rw [norm_mul, hnorm_pre]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    have h28x : (28 : ℝ) * x ^ 4 * (1024 * x ^ 3 / x ^ 8) ≤ 1024 := by
      have h28 : 28 ≤ x := by linarith
      calc (28 : ℝ) * x ^ 4 * (1024 * x ^ 3 / x ^ 8)
          = 1024 * (28 / x) := by field_simp [hx_pos.ne']
        _ ≤ 1024 * 1 := by gcongr; rw [div_le_one hx_pos]; exact h28
        _ = 1024 := by ring
    calc (1 / (2 * Real.pi)) * ‖∫ u : ℝ in (1 / 4 : ℝ)..2, _‖
        ≤ (1 / 6) * ((7 / 4 : ℝ) * (C₁ * (28 * x ^ 4) * (1024 * x ^ 3 / x ^ 8))) :=
          mul_le_mul hdiv_pi h_int_bnd (norm_nonneg _) (by positivity)
      _ = C₁ * (7 / 24 * (28 * x ^ 4 * (1024 * x ^ 3 / x ^ 8))) := by ring
      _ ≤ C₁ * (7 / 24 * 1024) := by gcongr
      _ ≤ 5000 * C₁ := by linarith
  have h_top := h_edge T' (abs_of_pos hT'_pos) fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).1
  have h_bot := h_edge (-T') (by rw [abs_neg, abs_of_pos hT'_pos])
    fun u hu1 hu2 ↦ (hHoriz u hu1 hu2).2
  have h_tail :
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 5000 * C₁ := by
    have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have h_integrand_bnd : ∀ t : ℝ,
        ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (8192 * C₁ * x ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
      intro t
      have h1t_pos : 0 < 1 + |t| := by positivity
      rw [norm_mul, norm_neg]
      have hld := (hVert2 t).trans
        (mul_le_mul_of_nonneg_left (real_log_add_five_le_eight_rpow |t| (abs_nonneg t)) hC₁.le)
      have hker := norm_secondDiffKernel_strip_le (x := x) (h := h)
        (s := (2 : ℂ) + (t : ℂ) * Complex.I)
        (by linarith) hh_pos.le hh2 (by simp; norm_num) (by simp)
      have him : ((2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him] at hker
      have hker' : ‖secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          1024 * x ^ 3 * (1 + |t|) ^ (-2 : ℝ) := by
        rwa [Real.rpow_neg h1t_pos.le, Real.rpow_two, ← div_eq_mul_inv]
      calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) * (1024 * x ^ 3 * (1 + |t|) ^ (-2 : ℝ)) :=
            mul_le_mul hld hker' (norm_nonneg _) (by positivity)
        _ = (8192 * C₁ * x ^ 3) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
        _ = (8192 * C₁ * x ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add h1t_pos]; norm_num
    obtain ⟨hIoi74_int, hIoi74_val⟩ := integral_Ioi_one_add_rpow_neg_seven_fourths hT'_pos.le
    have hIoi_rpow_le : (∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ))) ≤ (4 / 3 : ℝ) * x ^ (-3 : ℝ) := by
      rw [hIoi74_val]
      have h1T' : x ^ 4 ≤ 1 + T' := by linarith
      have hpow_le : (1 + T') ^ (-(3 / 4 : ℝ)) ≤ (x ^ 4) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1T' (by norm_num)
      have hx_pow : (x ^ 4) ^ (-(3 / 4 : ℝ)) = x ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx_pos.le, Nat.cast_ofNat]
        congr 1; norm_num
      rw [hx_pow] at hpow_le
      gcongr
    have hcompl_eq : (Set.Icc (-T') T')ᶜ = Set.Iio (-T') ∪ Set.Ioi T' := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
      constructor
      · intro h; by_cases ht : -T' ≤ t; exact Or.inr (h ht); exact Or.inl (not_le.mp ht)
      · rintro (h | h) ht; linarith; exact h
    have hdisj : Disjoint (Set.Iio (-T')) (Set.Ioi T') := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      rw [Set.mem_Iio] at ht1; rw [Set.mem_Ioi] at ht2; linarith
    have hxx : x ^ 3 * x ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_natCast x 3, Nat.cast_ofNat, ← Real.rpow_add hx_pos]; norm_num
    have h_Ioi_tail :
        ‖∫ t : ℝ in Set.Ioi T',
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_pos : 0 < t := hT'_pos.trans ht
        simpa [abs_of_pos ht_pos] using h_integrand_bnd t
      calc ‖∫ t : ℝ in Set.Ioi T', _‖
          ≤ ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * x ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * x ^ 3) * ((4 / 3 : ℝ) * x ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ := by rw [hxx, mul_one]
    have h_Iio_tail :
        ‖∫ t : ℝ in Set.Iio (-T'),
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11000 * C₁ := by
      have himg_neg : Neg.neg '' Set.Ioi T' = Set.Iio (-T') := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨v, hv, rfl⟩; linarith
        · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
      have hcov_neg :
          (∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖) =
            ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                    ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ := by
        rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ ≤
            (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (hT'_pos.trans ht)]
        simpa [ht_abs] using h_integrand_bnd (-t)
      calc ‖∫ t : ℝ in Set.Iio (-T'), _‖
          ≤ ∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ t : ℝ in Set.Ioi T', _ := hcov_neg
        _ ≤ ∫ t : ℝ in Set.Ioi T', (8192 * C₁ * x ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.comp_neg.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (8192 * C₁ * x ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (8192 * C₁ * x ^ 3) * ((4 / 3 : ℝ) * x ^ (-3 : ℝ)) := by gcongr
        _ ≤ 11000 * C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by
            have : 0 ≤ C₁ * (x ^ 3 * x ^ (-3 : ℝ)) := by positivity
            linarith
        _ = 11000 * C₁ := by rw [hxx, mul_one]
    have h_total_tail :
        ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 22000 * C₁ := by
      rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hF₂_int.integrableOn hF₂_int.integrableOn]
      exact (norm_add_le _ _).trans (by linarith)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    rw [norm_mul, hnorm_pre]
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ, _‖
        ≤ (1 / 6) * (22000 * C₁) := mul_le_mul hdiv_pi h_total_tail (norm_nonneg _) (by positivity)
      _ ≤ 5000 * C₁ := by linarith
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  linarith [h_top, h_bot, h_tail]

private lemma theta_sub_theta_le_log_of_sub_le_one {a b B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b - a ≤ 1) (hB1 : 1 ≤ B) (hbB : b ≤ B) :
    Chebyshev.theta b - Chebyshev.theta a ≤ Real.log B := by
  have hfl_le : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hfl_le_succ : ⌊b⌋₊ ≤ ⌊a⌋₊ + 1 := by
    rw [← Nat.floor_add_one ha]
    exact Nat.floor_mono (by linarith)
  have hlogB_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB1
  rcases Nat.le_iff_lt_or_eq.mp hfl_le with hlt | heq
  · have hsucc : ⌊b⌋₊ = ⌊a⌋₊ + 1 := by omega
    unfold Chebyshev.theta
    rw [hsucc, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    simp only [add_sub_cancel_left]
    split_ifs
    · refine Real.log_le_log (by positivity) ?_
      have hcast : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ b := by
        rw [← hsucc]
        exact Nat.floor_le (le_trans ha hab)
      exact le_trans hcast hbB
    · exact hlogB_nonneg
  · unfold Chebyshev.theta
    rw [heq, sub_self]
    exact hlogB_nonneg

end Helpers

/-- Goldston–Heath-Brown Critical-Line Zero-Phase Interference Hypothesis:
For every `0 < ε ≤ 1`, eventually as `x → ∞`, in any valid critical-line zero factorization
`entireL 1 w = G w * ∏_{ρ ∈ L} (w - ρ)` on `[1/4, 2] × [-T', T']` (`T' ∈ [x^4, x^4 + 1]`),
destructive phase interference among the critical-line zeros `ρ` (`ρ.re = 1/2`, `|ρ.im| < T'`) keeps
the real part of the `secondDiffKernel` zero sum at scale `h = ε * √x * log x` at or below `(1 / 2) * h ^ 2`. -/
def CriticalLineZeroCancellation : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (T' : ℝ) (G : ℂ → ℂ) (L : List ℂ),
        x ^ (4 : ℕ) ≤ T' → T' ≤ x ^ (4 : ℕ) + 1 →
        Differentiable ℂ G →
        (∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -T' ≤ w.im → w.im ≤ T' → G w ≠ 0) →
        (∀ w : ℂ, entireL (1 : DirichletCharacter ℂ 1) w =
          G w * (L.map (fun ρ ↦ w - ρ)).prod) →
        (∀ ρ ∈ L, ρ.re = 1 / 2) →
        (((L.filter (fun ρ ↦ |ρ.im| < T')).map
            (secondDiffKernel x (ε * Real.sqrt x * Real.log x))).sum).re ≤
          (1 / 2) * (ε * Real.sqrt x * Real.log x) ^ 2

/-- **T50.1 (Exact Critical-Line Zero-Sum Formula for `secondDiffPsiOne` Under `RiemannHypothesis`)**:
Under `RiemannHypothesis`, `secondDiffPsiOne x h - h ^ 2` equals `-∑_{|ρ.im| < T'} Re(secondDiffKernel x h ρ)`
up to `O(h * x^(1/4) * log x + h^(3/4) * √x)` across all `x ≥ 100,000` and `1 ≤ h ≤ x / 4`. -/
theorem exists_secondDiffPsiOne_criticalLine_zeroSum_of_rh (hRH : RiemannHypothesis) :
    ∃ C₀ C_rem : ℝ, 0 < C₀ ∧ 0 < C_rem ∧
      ∀ {x : ℝ}, 100000 ≤ x →
        ∃ (T' : ℝ) (G : ℂ → ℂ) (L : List ℂ),
          x ^ (4 : ℕ) ≤ T' ∧ T' ≤ x ^ (4 : ℕ) + 1 ∧
          Differentiable ℂ G ∧
          (∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -T' ≤ w.im → w.im ≤ T' → G w ≠ 0) ∧
          (∀ w : ℂ, entireL (1 : DirichletCharacter ℂ 1) w =
            G w * (L.map (fun ρ ↦ w - ρ)).prod) ∧
          (∀ ρ ∈ L, entireL (1 : DirichletCharacter ℂ 1) ρ = 0 ∧ ρ.re = 1 / 2 ∧ |ρ.im| ≤ x ^ (4 : ℕ) + 3) ∧
          (∀ k : ℤ,
            ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
              C₀ * Real.log (5 + |(k : ℝ)|)) ∧
          ∀ {h : ℝ}, 1 ≤ h → h ≤ x / 4 →
            |(secondDiffPsiOne x h - h ^ 2) +
                (((L.filter (fun ρ ↦ |ρ.im| < T')).map (secondDiffKernel x h)).sum).re| ≤
              C_rem * (h * x ^ (1 / 4 : ℝ) * Real.log x + h ^ (3 / 4 : ℝ) * Real.sqrt x) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hVert, hDecomp⟩ := exists_quarterLine_zero_factorization_of_rh hRH
  refine ⟨C₀, 20090 * C₁, hC₀, by positivity, fun {x} hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hT_ge2 : 2 ≤ x ^ (4 : ℕ) := by
    have h2x : 2 ≤ x := by linarith
    have h4x2 : 4 ≤ x ^ 2 := by nlinarith
    calc (2 : ℝ) ≤ 4 * 4 := by norm_num
      _ ≤ x ^ 2 * x ^ 2 := by nlinarith
      _ = x ^ (4 : ℕ) := by ring
  obtain ⟨L, T', G, hT_le, hT'_le, hG_diff, hG_nz, hProd, hL_mem, hL_cnt, hHoriz⟩ :=
    hDecomp (x ^ (4 : ℕ)) hT_ge2
  refine ⟨T', G, L, hT_le, hT'_le, hG_diff, ?_, hProd, ?_, hL_cnt, ?_⟩
  · intro w hw1 hw2 hw3 hw4
    exact hG_nz w hw1 hw2 (by linarith) (by linarith)
  · intro ρ hρ
    refine ⟨?_, (hL_mem ρ hρ).1, (hL_mem ρ hρ).2.1⟩
    rw [hProd ρ]
    have hmem0 : (0 : ℂ) ∈ L.map (fun r ↦ ρ - r) := List.mem_map.mpr ⟨ρ, hρ, sub_self ρ⟩
    rw [List.prod_eq_zero hmem0, mul_zero]
  · intro h hh1 hh2
    have hh_pos : 0 < h := by linarith
    have hlogx_ge2 : 2 < Real.log x := by
      have h2_16 : (2 : ℝ) ^ 16 ≤ x := by norm_num at *; linarith
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log x := by
        have := Real.log_le_log (by positivity) h2_16
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      linarith
    have hT'_pos : 0 < T' := by linarith
    have hG_nz' : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -T' ≤ w.im → w.im ≤ T' → G w ≠ 0 :=
      fun w hw1 hw2 hw3 hw4 ↦ hG_nz w hw1 hw2 (by linarith) (by linarith)
    have hL_mem' : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T' :=
      fun ρ hρ ↦ ⟨(hL_mem ρ hρ).1, (hL_mem ρ hρ).2.2.1, (hL_mem ρ hρ).2.2.2⟩
    have hsp_int : ∀ y : ℝ, 1 ≤ y →
        MeasureTheory.Integrable (fun t : ℝ ↦
          smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      fun y hy ↦ integrable_smoothedPerron_one_re2 (fun t ↦ (hVert t).2) hC₁ hy
    have hi0 := hsp_int x (by linarith)
    have hi1 := hsp_int (x + h) (by linarith)
    have hi2 := hsp_int (x + 2 * h) (by linarith)
    have hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
      have heq : (fun t : ℝ ↦
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ ↦
            (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
                ((2 : ℂ) + (t : ℂ) * Complex.I) -
              2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                ((2 : ℂ) + (t : ℂ) * Complex.I)) +
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((2 : ℂ) + (t : ℂ) * Complex.I) := by
        ext t
        dsimp [smoothedPerronIntegrand, secondDiffKernel]
        ring
      rw [heq]
      exact (hi2.sub (hi1.const_mul 2)).add hi0
    have hcomb :
        ((secondDiffPsiOne x h - h ^ 2 : ℝ) : ℂ) =
          (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      have hp0 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two (by linarith : 1 ≤ x)
      have hp1 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two (by linarith : 1 ≤ x + h)
      have hp2 := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two (by linarith : 1 ≤ x + 2 * h)
      have h_lhs_real :
          secondDiffPsiOne x h - h ^ 2 =
            (psiOne (x + 2 * h) - (x + 2 * h) ^ 2 / 2) -
              2 * (psiOne (x + h) - (x + h) ^ 2 / 2) +
              (psiOne x - x ^ 2 / 2) +
              ((x + 2 * h) - 2 * (x + h) + x) := by
        have hmt := secondDiffPsiOne_mainTerm_eq x h
        dsimp [secondDiffPsiOne]
        linarith
      have h_lhs :
          ((secondDiffPsiOne x h - h ^ 2 : ℝ) : ℂ) =
            ((psiOne (x + 2 * h) - (x + 2 * h) ^ 2 / 2 : ℝ) : ℂ) -
              2 * ((psiOne (x + h) - (x + h) ^ 2 / 2 : ℝ) : ℂ) +
              ((psiOne x - x ^ 2 / 2 : ℝ) : ℂ) +
              (((x + 2 * h : ℝ) : ℂ) - 2 * ((x + h : ℝ) : ℂ) + (x : ℂ)) := by
        simpa using congrArg ((↑) : ℝ → ℂ) h_lhs_real
      have h_int_comb :
          (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) -
            2 * ((1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                  ((2 : ℂ) + (t : ℂ) * Complex.I))) +
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) =
            (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
        have hfactor :
            (1 / (2 * Real.pi) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
                    ((2 : ℂ) + (t : ℂ) * Complex.I)) -
              2 * ((1 / (2 * Real.pi) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                    ((2 : ℂ) + (t : ℂ) * Complex.I))) +
              (1 / (2 * Real.pi) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                    ((2 : ℂ) + (t : ℂ) * Complex.I)) =
              (1 / (2 * Real.pi) : ℂ) *
                ((∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
                    ((2 : ℂ) + (t : ℂ) * Complex.I)) -
                  2 * (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                    ((2 : ℂ) + (t : ℂ) * Complex.I)) +
                  (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                    ((2 : ℂ) + (t : ℂ) * Complex.I))) := by ring
        rw [hfactor]
        congr 1
        rw [← MeasureTheory.integral_const_mul (2 : ℂ),
          ← MeasureTheory.integral_sub hi2 (hi1.const_mul 2)]
        have hadd_eq :
            (∫ a : ℝ,
                smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
                    ((2 : ℂ) + (a : ℂ) * Complex.I) -
                  2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                    ((2 : ℂ) + (a : ℂ) * Complex.I)) +
              ∫ a : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                  ((2 : ℂ) + (a : ℂ) * Complex.I) =
            ∫ a : ℝ,
              (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
                  ((2 : ℂ) + (a : ℂ) * Complex.I) -
                2 * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                  ((2 : ℂ) + (a : ℂ) * Complex.I)) +
                smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                  ((2 : ℂ) + (a : ℂ) * Complex.I) :=
          (MeasureTheory.integral_add (hi2.sub (hi1.const_mul 2)) hi0).symm
        rw [hadd_eq]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp [smoothedPerronIntegrand, secondDiffKernel]
        ring
      rw [h_lhs, hp2, hp1, hp0, ← h_int_comb]
      push_cast
      ring
    have hK_diff : DifferentiableOn ℂ (secondDiffKernel x h)
        (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') := by
      refine (differentiableOn_secondDiffKernel hx_pos hh_pos.le).mono fun s hs ↦ ?_
      have hre : s.re ∈ Set.uIcc (1 / 4 : ℝ) 2 := hs.1
      rw [Set.uIcc_of_le (by norm_num)] at hre
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hre.1
    have hsplit :
        (∫ t : ℝ, (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          (∫ t : ℝ in (-T')..T',
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I)) +
            ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← MeasureTheory.integral_add_compl measurableSet_Icc hF₂_int]
      congr 1
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
    have hsh := rect_shift_logDeriv_quarter_of_factorization
      (f := entireL (1 : DirichletCharacter ℂ 1)) (G := G) (K := secondDiffKernel x h)
      (L := L) (T' := T') hT'_pos hG_diff hG_nz' hProd hL_mem' hK_diff
    have hlog_re14_cont :
        ContinuousOn (fun t : ℝ ↦
          -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))
          (Set.Icc (-T') T') := by
      have hs_cont : Continuous (fun t : ℝ ↦ (1 / 4 : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hld_eq : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
          fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
            entireL (1 : DirichletCharacter ℂ 1) s := by
        ext s; exact logDeriv_apply _ s
      rw [hld_eq]
      have hnum : Continuous (fun t : ℝ ↦
          deriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) :=
        (analyticOnNhd_entireL 1 _).deriv.differentiableOn.continuousOn.comp_continuous hs_cont
          fun _ ↦ Set.mem_univ _
      have hden : Continuous (fun t : ℝ ↦
          entireL (1 : DirichletCharacter ℂ 1) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) :=
        (differentiable_entireL 1).continuous.comp hs_cont
      refine (hnum.continuousOn.div hden.continuousOn fun t ht ↦ ?_).neg
      let w : ℂ := (1 / 4 : ℂ) + (t : ℂ) * Complex.I
      change entireL (1 : DirichletCharacter ℂ 1) w ≠ 0
      rw [hProd w]
      refine mul_ne_zero
        (hG_nz' w (by simp [w]) (by simp [w]; norm_num) (by simp [w]; linarith [ht.1])
          (by simp [w]; linarith [ht.2]))
        (list_prod_sub_ne_zero L w fun ρ hρ h0 ↦ ?_)
      have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
      have hre := congr_arg Complex.re h0
      simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.zero_re, hρ_re] at hre
      norm_num at hre
    have hB := pieceB_one_quarter_line_bound hC₁ hx hh1 hh2 hT_le
      (fun t ↦ (hVert t).1) hlog_re14_cont
    have hC := pieceC_one_horiz_tail_bound hC₁ hx hh1 hh2 hT_le
      (fun t ↦ (hVert t).2) hHoriz hF₂_int
    have h1_le_rem : 1 ≤ h * x ^ (1 / 4 : ℝ) * Real.log x + h ^ (3 / 4 : ℝ) * Real.sqrt x := by
      have hx14_ge1 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hlog1 : 1 ≤ Real.log x := by linarith
      have hterm1 : 1 ≤ h * x ^ (1 / 4 : ℝ) * Real.log x := by
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ h * x ^ (1 / 4 : ℝ) * Real.log x := by gcongr
      have hterm2 : 0 ≤ h ^ (3 / 4 : ℝ) * Real.sqrt x := by positivity
      linarith
    have hC' : 20000 * C₁ ≤
        20000 * C₁ * (h * x ^ (1 / 4 : ℝ) * Real.log x + h ^ (3 / 4 : ℝ) * Real.sqrt x) := by
      calc 20000 * C₁ = 20000 * C₁ * 1 := by ring
        _ ≤ 20000 * C₁ * (h * x ^ (1 / 4 : ℝ) * Real.log x + h ^ (3 / 4 : ℝ) * Real.sqrt x) := by
            gcongr
    have hsum_eq :
        ((secondDiffPsiOne x h - h ^ 2 : ℝ) : ℂ) +
            ((L.filter (fun ρ ↦ |ρ.im| < T')).map (secondDiffKernel x h)).sum =
          (1 / (2 * Real.pi) : ℂ) *
              (∫ y : ℝ in (-T')..T',
                (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
                  secondDiffKernel x h ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
            ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
                (∫ u : ℝ in (1 / 4 : ℝ)..2,
                  (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((u : ℂ) + (T' : ℂ) * Complex.I)) *
                    secondDiffKernel x h ((u : ℂ) + (T' : ℂ) * Complex.I)) -
              (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
                (∫ u : ℝ in (1 / 4 : ℝ)..2,
                  (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                      ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
                    secondDiffKernel x h ((u : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) +
              (1 / (2 * Real.pi) : ℂ) *
                (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
                  (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                    secondDiffKernel x h ((2 : ℂ) + (t : ℂ) * Complex.I))) := by
      rw [hcomb, hsplit, mul_add, hsh]
      ring
    have hre_eq :
        (secondDiffPsiOne x h - h ^ 2) +
            (((L.filter (fun ρ ↦ |ρ.im| < T')).map (secondDiffKernel x h)).sum).re =
          (((secondDiffPsiOne x h - h ^ 2 : ℝ) : ℂ) +
            ((L.filter (fun ρ ↦ |ρ.im| < T')).map (secondDiffKernel x h)).sum).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
    rw [hre_eq]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hsum_eq]
    refine (norm_add_le _ _).trans ?_
    linarith [hB, hC, hC']

/-- **T50.2 (Endgame Gateway 1C — Direct Critical-Line Zero-Sum Minorant Implies `AndricaAt n`)**:
For `nthPrime n ≥ 1,000,000` and `h = √p_n + 1 / 2`, if the critical-line zero sum in any valid
quarter-line factorization with remainder bound `C_rem` is strictly below the `h ^ 2` main term minus
higher prime powers and `Re s = 1 / 4` remainder, then `AndricaAt n` holds! -/
theorem andricaAt_of_criticalLine_zeroSum_lt {n : ℕ} (hn : 1000000 ≤ nthPrime n)
    {C_rem : ℝ} {L' : List ℂ}
    (hrem :
      |(secondDiffPsiOne (nthPrime n : ℝ) (Real.sqrt (nthPrime n : ℝ) + 1 / 2) -
          (Real.sqrt (nthPrime n : ℝ) + 1 / 2) ^ 2) +
        ((L'.map (secondDiffKernel (nthPrime n : ℝ) (Real.sqrt (nthPrime n : ℝ) + 1 / 2))).sum).re| ≤
      C_rem *
        ((Real.sqrt (nthPrime n : ℝ) + 1 / 2) * (nthPrime n : ℝ) ^ (1 / 4 : ℝ) *
            Real.log (nthPrime n : ℝ) +
          (Real.sqrt (nthPrime n : ℝ) + 1 / 2) ^ (3 / 4 : ℝ) * Real.sqrt (nthPrime n : ℝ)))
    (hzero :
      ((L'.map (secondDiffKernel (nthPrime n : ℝ) (Real.sqrt (nthPrime n : ℝ) + 1 / 2))).sum).re <
        (Real.sqrt (nthPrime n : ℝ) + 1 / 2) ^ 2 -
          2 * (Real.sqrt (nthPrime n : ℝ) + 1 / 2) *
            (Real.log ((Real.sqrt (nthPrime n : ℝ) + 1) ^ 2)) ^ 2 -
          C_rem *
            ((Real.sqrt (nthPrime n : ℝ) + 1 / 2) * (nthPrime n : ℝ) ^ (1 / 4 : ℝ) *
                Real.log (nthPrime n : ℝ) +
              (Real.sqrt (nthPrime n : ℝ) + 1 / 2) ^ (3 / 4 : ℝ) * Real.sqrt (nthPrime n : ℝ))) :
    AndricaAt n := by
  by_contra hnot
  set p : ℝ := (nthPrime n : ℝ)
  set h : ℝ := Real.sqrt p + 1 / 2
  set b : ℝ := (Real.sqrt p + 1) ^ 2
  have hp_ge : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hn
  have hp_pos : 0 < p := by linarith
  have hp_ge1 : 1 ≤ p := by linarith
  have hp_ge2 : 2 ≤ p := by linarith
  have hsqrt_ge : 1000 ≤ Real.sqrt p := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh_pos : 0 < h := by
    dsimp [h]
    linarith
  have hb_eq : p + 2 * h = b := by
    dsimp [h, b]
    have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
    nlinarith
  have hpb : p ≤ b := by linarith
  have hb2 : 2 ≤ b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hθ_not : ¬ (Chebyshev.theta p < Chebyshev.theta b) := by
    rw [← andricaAt_iff_theta_lt_sq n]
    exact hnot
  have hθ_eq : Chebyshev.theta b = Chebyshev.theta p :=
    le_antisymm (not_lt.mp hθ_not) (Chebyshev.theta_mono hpb)
  let N : ℕ := ⌊Real.log b / Real.log 2⌋₊
  have hNp : ⌊Real.log p / Real.log 2⌋₊ ≤ N := by
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log hp_pos hpb) (Real.log_pos (by norm_num)).le
  have hψ_b := Chebyshev.psi_eq_theta_add_sum_theta' hb2 (le_rfl : N ≤ N)
  have hψ_p := Chebyshev.psi_eq_theta_add_sum_theta' hp_ge2 hNp
  have hψ_sub :
      Chebyshev.psi b - Chebyshev.psi p =
        ∑ k ∈ Finset.Icc 2 N,
          (Chebyshev.theta (b ^ ((1 : ℝ) / k)) - Chebyshev.theta (p ^ ((1 : ℝ) / k))) := by
    rw [hψ_b, hψ_p, hθ_eq]
    have hcancel :
        (Chebyshev.theta p + ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / n))) -
            (Chebyshev.theta p + ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / n))) =
          (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (b ^ ((1 : ℝ) / n))) -
            (∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (p ^ ((1 : ℝ) / n))) := by
      ring
    rw [hcancel, ← Finset.sum_sub_distrib]
  have hterm :
      ∀ k ∈ Finset.Icc 2 N,
        Chebyshev.theta (b ^ ((1 : ℝ) / k)) - Chebyshev.theta (p ^ ((1 : ℝ) / k)) ≤ Real.log b := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hexp_pos : (0 : ℝ) < (1 : ℝ) / k := by positivity
    have hexp_le_one : (1 : ℝ) / k ≤ 1 := by
      rw [div_le_one hk_pos]
      exact_mod_cast (by omega : 1 ≤ k)
    have hdiff_le : b ^ ((1 : ℝ) / k) - p ^ ((1 : ℝ) / k) ≤ 1 := by
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · have h1 : b ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt p + 1 := by
          dsimp [b]
          norm_num
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
        have h2 : p ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt p := by
          norm_num
          rw [← Real.sqrt_eq_rpow]
        rw [h1, h2]
        linarith
      · have hexp_lt1 : (1 : ℝ) / k < 1 := by
          rw [div_lt_one hk_pos]
          exact_mod_cast (by omega : 1 < k)
        have hmvt := rpow_sub_rpow_le_of_pos hp_pos hpb hexp_pos hexp_lt1
        have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        have hk_inv : (1 : ℝ) / k ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hk3'
        have hexp_sub : (1 : ℝ) / k - 1 ≤ -(1 / 2 : ℝ) := by linarith
        have hrpow_le : p ^ ((1 : ℝ) / k - 1) ≤ (Real.sqrt p)⁻¹ := by
          have hle := Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_sub
          rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow] at hle
          exact hle
        have hbp : b - p = 2 * Real.sqrt p + 1 := by
          dsimp [b]
          have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
          nlinarith
        calc
          b ^ ((1 : ℝ) / k) - p ^ ((1 : ℝ) / k)
            ≤ (1 / (k : ℝ)) * p ^ ((1 : ℝ) / k - 1) * (b - p) := hmvt
          _ ≤ (1 / 3) * (Real.sqrt p)⁻¹ * (2 * Real.sqrt p + 1) := by
              rw [hbp]
              gcongr
          _ = 2 / 3 + 1 / (3 * Real.sqrt p) := by
              have hsq_ne : Real.sqrt p ≠ 0 := (by linarith : 0 < Real.sqrt p).ne'
              field_simp
          _ ≤ 1 := by
              have hinv : 1 / (3 * Real.sqrt p) ≤ 1 / 3 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
              linarith
    have hpow_le : p ^ ((1 : ℝ) / k) ≤ b ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow hp_pos.le hpb hexp_pos.le
    have hpow_le_b : b ^ ((1 : ℝ) / k) ≤ b := by
      simpa using Real.rpow_le_rpow_of_exponent_le hb1 hexp_le_one
    exact theta_sub_theta_le_log_of_sub_le_one (by positivity) hpow_le hdiff_le hb1 hpow_le_b
  have hlog_b_pos : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hN_le : ((Finset.Icc 2 N).card : ℝ) ≤ 2 * Real.log b := by
    have hcard : (Finset.Icc 2 N).card ≤ N := by
      rw [Nat.card_Icc]
      omega
    have hN_real : (N : ℝ) ≤ Real.log b / Real.log 2 :=
      Nat.floor_le (div_nonneg hlog_b_pos (Real.log_pos (by norm_num)).le)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hinv_log2 : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (Real.log_pos (by norm_num)) (by norm_num)]
      linarith
    calc
      ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
      _ ≤ Real.log b / Real.log 2 := hN_real
      _ = Real.log b * (Real.log 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.log b * 2 := mul_le_mul_of_nonneg_left hinv_log2 hlog_b_pos
      _ = 2 * Real.log b := by ring
  have hψ_jump : Chebyshev.psi b - Chebyshev.psi p ≤ 2 * (Real.log b) ^ 2 := by
    rw [hψ_sub]
    calc
      ∑ k ∈ Finset.Icc 2 N,
          (Chebyshev.theta (b ^ ((1 : ℝ) / k)) - Chebyshev.theta (p ^ ((1 : ℝ) / k)))
        ≤ ∑ _k ∈ Finset.Icc 2 N, Real.log b := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 N).card : ℝ) * Real.log b := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log b) * Real.log b := mul_le_mul_of_nonneg_right hN_le hlog_b_pos
      _ = 2 * (Real.log b) ^ 2 := by ring
  have hrem_low := (abs_le.mp hrem).1
  have hsd_gt : 2 * h * (Real.log b) ^ 2 < secondDiffPsiOne p h := by
    dsimp [p, h, b] at hrem_low hzero ⊢
    linarith
  have hsd_le : secondDiffPsiOne p h ≤ h * (Chebyshev.psi b - Chebyshev.psi p) := by
    rw [← hb_eq]
    exact secondDiffPsiOne_le_mul_psi_sub p hh_pos
  have hcontr : h * (Chebyshev.psi b - Chebyshev.psi p) ≤ 2 * h * (Real.log b) ^ 2 := by
    calc h * (Chebyshev.psi b - Chebyshev.psi p)
        ≤ h * (2 * (Real.log b) ^ 2) := mul_le_mul_of_nonneg_left hψ_jump hh_pos.le
      _ = 2 * h * (Real.log b) ^ 2 := by ring
  linarith

/-- **T50.3 (Discharge of `PairCorrelationGapBridge` from `CriticalLineZeroCancellation`)**:
Goldston–Heath-Brown critical-line zero interference implies `primeGap n / (√p_n * log p_n) → 0`
under `DirichletLNonvanishingRightOfHalf`! -/
theorem pairCorrelationGapBridge_of_criticalLine_cancellation
    (hcanc : CriticalLineZeroCancellation) :
    PairCorrelationGapBridge := by
  intro hGRH
  have hRH : RiemannHypothesis := @riemannHypothesis ⟨hGRH⟩
  obtain ⟨C₀, C_rem, _hC₀, hC_rem, hZeroSum⟩ := exists_secondDiffPsiOne_criticalLine_zeroSum_of_rh hRH
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε : ℝ := min (1 / 2) (δ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_one : ε ≤ 1 := by linarith
  have hε_le_δ : ε ≤ δ / 4 := min_le_right _ _
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hcanc ε hε_pos hε_le_one)
  let X₁ : ℝ := max 100000 X₀
  let X₂ : ℝ := max ((1 / ε) ^ 2) ((8 * C_rem / ε) ^ 4)
  let X₃ : ℝ := max ((8 * C_rem / ε ^ (5 / 4 : ℝ)) ^ 8) (Real.exp (144 / ε) + 1)
  let X : ℝ := max X₁ (max X₂ X₃)
  refine ⟨Nat.ceil X, fun n hn ↦ ?_⟩
  set p : ℝ := (nthPrime n : ℝ)
  have hX_le_p : X ≤ p := by
    have h1 : (Nat.ceil X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (n : ℝ) ≤ p := by
      dsimp [p]
      exact_mod_cast Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n)
    exact (Nat.le_ceil X).trans (h1.trans h2)
  have hp_100k : 100000 ≤ p := (le_max_left _ _).trans ((le_max_left _ _).trans hX_le_p)
  have hp_X₀ : X₀ ≤ p := (le_max_right _ _).trans ((le_max_left _ _).trans hX_le_p)
  have hp_X₂ : X₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hX_le_p)
  have hp_X₃ : X₃ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hX_le_p)
  have hp_pos : 0 < p := by linarith
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hlog_ge2 : 2 < Real.log p := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ p := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log p := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlog_pos : 0 < Real.log p := by linarith
  set h : ℝ := ε * Real.sqrt p * Real.log p
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh1 : 1 ≤ h := by
    have hsq_ge : 1 / ε ≤ Real.sqrt p := by
      have hle : (1 / ε) ^ 2 ≤ p := (le_max_left _ _).trans hp_X₂
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / ε)]
      exact Real.sqrt_le_sqrt hle
    have h1_le : 1 ≤ ε * Real.sqrt p := by
      calc (1 : ℝ) = ε * (1 / ε) := by field_simp [hε_pos.ne']
        _ ≤ ε * Real.sqrt p := by gcongr
    have hlog1 : 1 ≤ Real.log p := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (ε * Real.sqrt p) * Real.log p := mul_le_mul h1_le hlog1 zero_le_one (by positivity)
  have hh2 : h ≤ p / 4 := by
    set q4 : ℝ := Real.sqrt (Real.sqrt p)
    have hq4_pos : 0 < q4 := Real.sqrt_pos.mpr hsqrt_pos
    have hq4_sq : q4 ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg p)
    have hq4_pow4 : q4 ^ 4 = p := by
      calc q4 ^ 4 = (q4 ^ 2) ^ 2 := by ring
        _ = (Real.sqrt p) ^ 2 := by rw [hq4_sq]
        _ = p := Real.sq_sqrt hp_pos.le
    have hq4_ge16 : 16 ≤ q4 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq4_pos.le ?_
      rw [hq4_pow4]
      norm_num
      linarith
    have hlog_lt : Real.log p < 4 * q4 := by
      have hlog_eq : Real.log p = 4 * Real.log q4 := by
        rw [← hq4_pow4, Real.log_pow]
        norm_num
      have hlog_q4 : Real.log q4 < q4 :=
        (Real.log_le_sub_one_of_pos hq4_pos).trans_lt (by linarith)
      linarith
    have hlog_le_sqrt : Real.log p ≤ Real.sqrt p / 4 := by
      have h1 : 4 * q4 ≤ q4 ^ 2 / 4 := by nlinarith
      rw [hq4_sq] at h1
      linarith
    calc h = ε * (Real.sqrt p * Real.log p) := by dsimp [h]; ring
      _ ≤ 1 * (Real.sqrt p * (Real.sqrt p / 4)) := by gcongr
      _ = (Real.sqrt p * Real.sqrt p) / 4 := by ring
      _ = p / 4 := by rw [Real.mul_self_sqrt hp_pos.le]
  obtain ⟨T', G, L, hT'_lo, hT'_hi, hG_diff, hG_nz, hProd, hL_mem, _hL_cnt, hrem⟩ :=
    hZeroSum hp_100k
  have hzero_le := hX₀ p hp_X₀ T' G L hT'_lo hT'_hi hG_diff hG_nz hProd
    (fun ρ hρ ↦ (hL_mem ρ hρ).2.1)
  have hrem_h := hrem hh1 hh2
  have hrem_low := (abs_le.mp hrem_h).1
  have hrem1 : C_rem * (h * p ^ (1 / 4 : ℝ) * Real.log p) ≤ (1 / 8) * h ^ 2 := by
    have hle : (8 * C_rem / ε) ^ 4 ≤ p := (le_max_right _ _).trans hp_X₂
    have hrpow : 8 * C_rem / ε ≤ p ^ (1 / 4 : ℝ) := by
      have h1 : ((8 * C_rem / ε) ^ 4) ^ (1 / 4 : ℝ) ≤ p ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hle (by norm_num)
      have h2 : ((8 * C_rem / ε) ^ 4) ^ (1 / 4 : ℝ) = 8 * C_rem / ε := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have hmul : 8 * C_rem * p ^ (1 / 4 : ℝ) ≤ ε * Real.sqrt p := by
      have hp14_pos : 0 < p ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have h1 : 8 * C_rem ≤ ε * p ^ (1 / 4 : ℝ) := by linarith [(div_le_iff₀ hε_pos).mp hrpow]
      have h2 : 8 * C_rem * p ^ (1 / 4 : ℝ) ≤ (ε * p ^ (1 / 4 : ℝ)) * p ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hp14_pos.le
      have h3 : p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) = Real.sqrt p := by
        rw [← Real.rpow_add hp_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
          ← Real.sqrt_eq_rpow]
      calc 8 * C_rem * p ^ (1 / 4 : ℝ)
          ≤ ε * (p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ)) := by linarith
        _ = ε * Real.sqrt p := by rw [h3]
    have hmul2 : 8 * C_rem * (h * p ^ (1 / 4 : ℝ) * Real.log p) ≤ h * h := by
      calc 8 * C_rem * (h * p ^ (1 / 4 : ℝ) * Real.log p)
          = (8 * C_rem * p ^ (1 / 4 : ℝ)) * (h * Real.log p) := by ring
        _ ≤ (ε * Real.sqrt p) * (h * Real.log p) := by gcongr
        _ = h * (ε * Real.sqrt p * Real.log p) := by ring
        _ = h * h := rfl
    linarith
  have hrem2 : C_rem * (h ^ (3 / 4 : ℝ) * Real.sqrt p) ≤ (1 / 8) * h ^ 2 := by
    have hle : (8 * C_rem / ε ^ (5 / 4 : ℝ)) ^ 8 ≤ p := (le_max_left _ _).trans hp_X₃
    have hrpow : 8 * C_rem / ε ^ (5 / 4 : ℝ) ≤ p ^ (1 / 8 : ℝ) := by
      have h1 : ((8 * C_rem / ε ^ (5 / 4 : ℝ)) ^ 8) ^ (1 / 8 : ℝ) ≤ p ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hle (by norm_num)
      have h2 : ((8 * C_rem / ε ^ (5 / 4 : ℝ)) ^ 8) ^ (1 / 8 : ℝ) = 8 * C_rem / ε ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have hε54_pos : 0 < ε ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hε_pos _
    have h1 : 8 * C_rem ≤ ε ^ (5 / 4 : ℝ) * p ^ (1 / 8 : ℝ) := by
      linarith [(div_le_iff₀ hε54_pos).mp hrpow]
    have h2 : 8 * C_rem * Real.sqrt p ≤ h ^ (5 / 4 : ℝ) := by
      have hp58 : p ^ (1 / 8 : ℝ) * Real.sqrt p = (Real.sqrt p) ^ (5 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos, ← Real.rpow_mul hp_pos.le]
        norm_num
      have hlog54 : 1 ≤ (Real.log p) ^ (5 / 4 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      calc 8 * C_rem * Real.sqrt p
          ≤ (ε ^ (5 / 4 : ℝ) * p ^ (1 / 8 : ℝ)) * Real.sqrt p := by gcongr
        _ = ε ^ (5 / 4 : ℝ) * (p ^ (1 / 8 : ℝ) * Real.sqrt p) := by ring
        _ = ε ^ (5 / 4 : ℝ) * (Real.sqrt p) ^ (5 / 4 : ℝ) := by rw [hp58]
        _ = (ε * Real.sqrt p) ^ (5 / 4 : ℝ) := (Real.mul_rpow hε_pos.le hsqrt_pos.le).symm
        _ ≤ (ε * Real.sqrt p) ^ (5 / 4 : ℝ) * (Real.log p) ^ (5 / 4 : ℝ) := by
            nth_rw 1 [← mul_one ((ε * Real.sqrt p) ^ (5 / 4 : ℝ))]
            gcongr
        _ = (ε * Real.sqrt p * Real.log p) ^ (5 / 4 : ℝ) :=
            (Real.mul_rpow (by positivity) hlog_pos.le).symm
        _ = h ^ (5 / 4 : ℝ) := rfl
    have h34_54 : h ^ (3 / 4 : ℝ) * h ^ (5 / 4 : ℝ) = h ^ 2 := by
      rw [← Real.rpow_add hh_pos, show (3 / 4 : ℝ) + 5 / 4 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    calc C_rem * (h ^ (3 / 4 : ℝ) * Real.sqrt p)
        = (1 / 8) * (h ^ (3 / 4 : ℝ) * (8 * C_rem * Real.sqrt p)) := by ring
      _ ≤ (1 / 8) * (h ^ (3 / 4 : ℝ) * h ^ (5 / 4 : ℝ)) := by gcongr
      _ = (1 / 8) * h ^ 2 := by rw [h34_54]
  have hrem_tot :
      C_rem * (h * p ^ (1 / 4 : ℝ) * Real.log p + h ^ (3 / 4 : ℝ) * Real.sqrt p) ≤ (1 / 4) * h ^ 2 := by
    have hdistrib :
        C_rem * (h * p ^ (1 / 4 : ℝ) * Real.log p + h ^ (3 / 4 : ℝ) * Real.sqrt p) =
          C_rem * (h * p ^ (1 / 4 : ℝ) * Real.log p) + C_rem * (h ^ (3 / 4 : ℝ) * Real.sqrt p) := by
      ring
    linarith
  have hsd_ge : (1 / 4) * h ^ 2 ≤ secondDiffPsiOne p h := by
    dsimp [p, h] at hrem_low hzero_le hrem_tot ⊢
    linarith
  have hlog_gt_144 : 144 / ε < Real.log p := by
    have hexp_lt : Real.exp (144 / ε) < p := by
      have h1 : Real.exp (144 / ε) + 1 ≤ p := (le_max_right _ _).trans hp_X₃
      linarith
    exact (Real.lt_log_iff_exp_lt hp_pos).mpr hexp_lt
  have hcost_lt : 36 * Real.sqrt p * h < (1 / 4) * h ^ 2 := by
    have h144 : 144 < ε * Real.log p := by linarith [(div_lt_iff₀ hε_pos).mp hlog_gt_144]
    have h36 : 36 * Real.sqrt p < (1 / 4) * h := by
      calc 36 * Real.sqrt p = (1 / 4) * (144 * Real.sqrt p) := by ring
        _ < (1 / 4) * ((ε * Real.log p) * Real.sqrt p) := by gcongr
        _ = (1 / 4) * h := by dsimp [h]; ring
    nlinarith
  have hsd_le : secondDiffPsiOne p h ≤ h * (Chebyshev.psi (p + 2 * h) - Chebyshev.psi p) :=
    secondDiffPsiOne_le_mul_psi_sub p hh_pos
  have hpsi_sub_theta :
      Chebyshev.psi (p + 2 * h) - Chebyshev.theta (p + 2 * h) ≤ 36 * Real.sqrt p := by
    have h1 := psi_sub_theta_le_explicit (p + 2 * h)
    have hconst : 3 * (Real.log 4 + 4) ≤ 18 := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsqrt_le : Real.sqrt (p + 2 * h) ≤ 2 * Real.sqrt p := by
      have hle4p : p + 2 * h ≤ 2 ^ 2 * p := by linarith
      have hsq4p : Real.sqrt (2 ^ 2 * p) = 2 * Real.sqrt p := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_le_sqrt hle4p).trans_eq hsq4p
    have hsqrt_nn : 0 ≤ Real.sqrt (p + 2 * h) := Real.sqrt_nonneg _
    calc Chebyshev.psi (p + 2 * h) - Chebyshev.theta (p + 2 * h)
        ≤ 3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) := h1
      _ ≤ 18 * Real.sqrt (p + 2 * h) := mul_le_mul_of_nonneg_right hconst hsqrt_nn
      _ ≤ 18 * (2 * Real.sqrt p) := by gcongr
      _ = 36 * Real.sqrt p := by ring
  have htheta_le : Chebyshev.theta p ≤ Chebyshev.psi p := Chebyshev.theta_le_psi p
  have htheta_lt : Chebyshev.theta p < Chebyshev.theta (p + 2 * h) := by
    have hmul_lt : h * (36 * Real.sqrt p) < h * (Chebyshev.psi (p + 2 * h) - Chebyshev.psi p) := by
      linarith
    have hpsi_lt : 36 * Real.sqrt p < Chebyshev.psi (p + 2 * h) - Chebyshev.psi p :=
      lt_of_mul_lt_mul_left hmul_lt hh_pos.le
    linarith
  obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta_lt
  have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
  have hsucc_le : nthPrime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
  have hsucc_le_p2h : (nthPrime (n + 1) : ℝ) ≤ p + 2 * h :=
    (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
  have hgap_cast : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - p := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  have hgap_le : (primeGap n : ℝ) ≤ 2 * h := by linarith
  have hratio_nn : 0 ≤ (primeGap n : ℝ) / (Real.sqrt p * Real.log p) := by positivity
  have hratio_lt : (primeGap n : ℝ) / (Real.sqrt p * Real.log p) < δ := by
    have hden_pos : 0 < Real.sqrt p * Real.log p := mul_pos hsqrt_pos hlog_pos
    calc (primeGap n : ℝ) / (Real.sqrt p * Real.log p)
        ≤ (2 * h) / (Real.sqrt p * Real.log p) := div_le_div_of_nonneg_right hgap_le hden_pos.le
      _ = 2 * ε := by dsimp [h]; field_simp [hsqrt_pos.ne', hlog_pos.ne']
      _ ≤ 2 * (δ / 4) := by gcongr
      _ < δ := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn]
  exact hratio_lt

/-- **T50.4 (Sub-Logarithmic `o(log p_n)` Andrica Root Gaps from Critical-Line Zero Interference)**:
Direct specialization under `[Fact DirichletLNonvanishingRightOfHalf]`. -/
theorem tendsto_andricaDiff_div_log_zero_of_criticalLine_cancellation
    [Fact DirichletLNonvanishingRightOfHalf] (hcanc : CriticalLineZeroCancellation) :
    Filter.Tendsto
      (fun n : ℕ ↦ andricaDiff n / Real.log (nthPrime n : ℝ))
      Filter.atTop (nhds 0) :=
  tendsto_andricaDiff_div_log_zero_of_grh_pair_correlation
    (pairCorrelationGapBridge_of_criticalLine_cancellation hcanc)

end Andrica
