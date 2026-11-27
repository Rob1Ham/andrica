import Andrica.ExplicitBridges
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Task T28 — Cesàro-Smoothed Perron Formula, `O(|t|^{-2})` Decay & Monotone Unsmoothing (`Milestone 2`)

Formalizes the smoothed Cesàro–Riesz Perron machinery (`psiOne x = ∑_{n ≤ x} Λ(n)(x - n)`):
1. `smoothedPerronIntegrand`, `differentiableOn_smoothedPerronIntegrand_rightOfHalf`, and
   `smoothed_perron_vertical_shift_of_grh`: Residue-free GRH contour shift on `[σ₁, σ₂] ×ℂ [-T, T]`.
2. `integrable_smoothedPerron_kernel`: Vertical `O(|t|^{-2})` absolute integrability of
   `1 / ((σ + t * I) * (σ + t * I + 1))` across `ℝ` (`MeasureTheory.volume`) for every `σ > 0`.
3. `psi_le_psiOne_forward_diff` & `psiOne_backward_diff_le_psi`: Exact two-sided monotone
   unsmoothing sandwich `(psiOne x - psiOne (x - h)) / h ≤ Chebyshev.psi x ≤ (psiOne (x + h) - psiOne x) / h`
   for **all** `x : ℝ` and `h > 0`!
4. `abs_psi_sub_self_le_of_psiOne_three_halves` (Ingham's classical `x^{3/4}` unsmoothing from
   `|psiOne y - y^2 / 2| ≤ B * y^(3/2)`) AND `perronPsiLogSqBound_of_smoothed_diff` (discharging
   `PerronPsiLogSqBound A` directly from smoothed `h`-difference bounds!).
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Cesàro-smoothed Chebyshev function `ψ₁(x) = ∑_{0 < n ≤ x} Λ(n) * (x - n)`. -/
noncomputable def psiOne (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ))

/-- Cesàro-smoothed Perron contour integrand `(-logDeriv (entireL χ) s) * (x ^ (s + 1) / (s * (s + 1)))`. -/
noncomputable def smoothedPerronIntegrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ℝ) (s : ℂ) : ℂ :=
  (-logDeriv (entireL χ) s) * ((x : ℂ) ^ (s + 1) / (s * (s + 1)))

/-- **T28a**: Under solved GRH, `smoothedPerronIntegrand χ x` (`x > 0`) is complex-differentiable
on the entire half-plane `{s : ℂ | 1 / 2 < s.re}`. -/
theorem differentiableOn_smoothedPerronIntegrand_rightOfHalf
    [Fact DirichletLNonvanishingRightOfHalf] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (smoothedPerronIntegrand χ x) {s : ℂ | 1 / 2 < s.re} := by
  have h1 : DifferentiableOn ℂ (fun s ↦ -logDeriv (entireL χ) s) {s : ℂ | 1 / 2 < s.re} :=
    (analyticOnNhd_logDeriv_entireL_rightOfHalf χ).differentiableOn.neg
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

/-- **T28b (Residue-Free GRH Smoothed Perron Contour Shift)**: Under solved GRH, shifting the
smoothed Perron vertical integral from `Re s = σ₂` down to `Re s = σ₁` (`1 / 2 < σ₁ ≤ σ₂`, `0 ≤ T`)
encounters zero interior zero-residue terms. -/
theorem smoothed_perron_vertical_shift_of_grh [Fact DirichletLNonvanishingRightOfHalf]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x σ₁ σ₂ T : ℝ}
    (hx : 0 < x) (hσ₁ : 1 / 2 < σ₁) (hσ : σ₁ ≤ σ₂) (hT : 0 ≤ T) :
    Complex.I • (∫ y : ℝ in (-T)..T, smoothedPerronIntegrand χ x ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I • (∫ y : ℝ in (-T)..T, smoothedPerronIntegrand χ x ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ u : ℝ in σ₁..σ₂, smoothedPerronIntegrand χ x ((u : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ u : ℝ in σ₁..σ₂, smoothedPerronIntegrand χ x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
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
    (smoothedPerronIntegrand χ x) z w
    ((differentiableOn_smoothedPerronIntegrand_rightOfHalf χ hx).mono hsub)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect
  simp only [smul_eq_mul] at hrect ⊢
  linear_combination hrect

/-- **T28c (Vertical `O(|t|^{-2})` Kernel Integrability)**: Unlike sharp Perron (`1 / s`), the
smoothed Perron factor `1 / (s * (s + 1))` is absolutely integrable along every vertical line
`s = σ + t * I` (`σ > 0`) over all `t ∈ ℝ`. -/
theorem integrable_smoothedPerron_kernel {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        ‖(1 : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))‖) := by
  have hdom : MeasureTheory.Integrable (fun t : ℝ ↦ (σ ^ 2 + t ^ 2)⁻¹) := by
    have heq : (fun t : ℝ ↦ (σ ^ 2 + t ^ 2)⁻¹) =
        fun t : ℝ ↦ (σ ^ 2)⁻¹ * (1 + (σ⁻¹ * t) ^ 2)⁻¹ := by
      ext t
      field_simp [hσ.ne']
    rw [heq]
    exact (integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).const_mul (σ ^ 2)⁻¹
  have hden_ne : ∀ t : ℝ,
      ((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1) ≠ 0 := by
    intro t
    have h1 : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = 0 := by rw [h0, Complex.zero_re]
      simp at hre
      linarith
    have h2 : ((σ : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := by
      intro h0
      have hre : (((σ : ℂ) + (t : ℂ) * Complex.I) + 1).re = 0 := by rw [h0, Complex.zero_re]
      simp at hre
      linarith
    exact mul_ne_zero h1 h2
  have hcont : Continuous (fun t : ℝ ↦
      ‖(1 : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))‖) := by
    simp_rw [one_div]
    refine Continuous.norm (Continuous.inv₀ ?_ hden_ne)
    have hz : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact hz.mul (hz.add continuous_const)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  change ‖(1 : ℂ) / (z * (z + 1))‖ ≤ (σ ^ 2 + t ^ 2)⁻¹
  rw [norm_div, norm_one, one_div, norm_mul]
  have hz_sq : ‖z‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, pow_two]
  have hz1_sq : ‖z + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, pow_two]
  have hz_le_hz1 : ‖z‖ ≤ ‖z + 1‖ := by
    have hsq : ‖z‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
      rw [hz_sq, hz1_sq]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg z) (norm_nonneg (z + 1))).mp hsq
  have hpos : 0 < σ ^ 2 + t ^ 2 := by positivity
  have hmul : σ ^ 2 + t ^ 2 ≤ ‖z‖ * ‖z + 1‖ := by
    calc σ ^ 2 + t ^ 2 = ‖z‖ ^ 2 := hz_sq.symm
      _ = ‖z‖ * ‖z‖ := sq ‖z‖
      _ ≤ ‖z‖ * ‖z + 1‖ := mul_le_mul_of_nonneg_left hz_le_hz1 (norm_nonneg z)
  exact inv_anti₀ hpos hmul

/-- **T28d (Upper Monotone Unsmoothing Inequality)**: For all `x : ℝ` and `0 < h`,
`Chebyshev.psi x ≤ (psiOne (x + h) - psiOne x) / h`. -/
theorem psi_le_psiOne_forward_diff (x : ℝ) {h : ℝ} (hh : 0 < h) :
    Chebyshev.psi x ≤ (psiOne (x + h) - psiOne x) / h := by
  rw [le_div_iff₀ hh]
  by_cases hx : x < 0
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx.le
    have hpsi : Chebyshev.psi x = 0 := by unfold Chebyshev.psi; rw [hfl]; simp
    have hpsi1 : psiOne x = 0 := by unfold psiOne; rw [hfl]; simp
    rw [hpsi, hpsi1, zero_mul, sub_zero]
    unfold psiOne
    refine Finset.sum_nonneg fun n hn ↦ ?_
    have hn_mem := Finset.mem_Ioc.mp hn
    have hfl_pos : 0 < ⌊x + h⌋₊ := lt_of_lt_of_le hn_mem.1 hn_mem.2
    have hxh_nonneg : 0 ≤ x + h := by
      by_contra hlt
      push Not at hlt
      rw [Nat.floor_of_nonpos hlt.le] at hfl_pos
      exact lt_irrefl 0 hfl_pos
    have hn_le : (n : ℝ) ≤ x + h := (Nat.le_floor_iff hxh_nonneg).mp hn_mem.2
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr hn_le)
  · push Not at hx
    have hfl_le : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.Ioc 0 ⌊x + h⌋₊ := Finset.Ioc_subset_Ioc_right hfl_le
    unfold psiOne Chebyshev.psi
    rw [← Finset.sum_sdiff hsub]
    have hdiff :
        ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x + h - (n : ℝ)) -
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) =
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) * h := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hsdiff_nonneg :
        0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊ \ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * (x + h - (n : ℝ)) := by
      refine Finset.sum_nonneg fun n hn ↦ ?_
      have hn_mem := Finset.mem_Ioc.mp (Finset.mem_sdiff.mp hn).1
      have hn_le : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp hn_mem.2
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr hn_le)
    linarith

/-- **T28e (Lower Monotone Unsmoothing Inequality)**: For all `x : ℝ` and `0 < h`,
`(psiOne x - psiOne (x - h)) / h ≤ Chebyshev.psi x`. -/
theorem psiOne_backward_diff_le_psi (x : ℝ) {h : ℝ} (hh : 0 < h) :
    (psiOne x - psiOne (x - h)) / h ≤ Chebyshev.psi x := by
  rw [div_le_iff₀ hh]
  by_cases hx : x < 0
  · have hfl1 : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx.le
    have hfl2 : ⌊x - h⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
    unfold psiOne Chebyshev.psi
    rw [hfl1, hfl2]
    simp
  · push Not at hx
    by_cases hxh : x - h < 0
    · have hfl2 : ⌊x - h⌋₊ = 0 := Nat.floor_of_nonpos hxh.le
      unfold psiOne Chebyshev.psi
      rw [hfl2]
      simp only [Finset.Ioc_eq_empty_of_le (Nat.zero_le 0), Finset.sum_empty, sub_zero,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · push Not at hxh
      have hfl_le : ⌊x - h⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
      have hsub : Finset.Ioc 0 ⌊x - h⌋₊ ⊆ Finset.Ioc 0 ⌊x⌋₊ := Finset.Ioc_subset_Ioc_right hfl_le
      unfold psiOne Chebyshev.psi
      rw [← Finset.sum_sdiff hsub, Finset.sum_mul, ← Finset.sum_sdiff hsub]
      have hmatch :
          ∑ n ∈ Finset.Ioc 0 ⌊x - h⌋₊, ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) -
            ∑ n ∈ Finset.Ioc 0 ⌊x - h⌋₊, ArithmeticFunction.vonMangoldt n * (x - h - (n : ℝ)) =
          ∑ n ∈ Finset.Ioc 0 ⌊x - h⌋₊, ArithmeticFunction.vonMangoldt n * h := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      have hsdiff_le :
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ \ Finset.Ioc 0 ⌊x - h⌋₊,
            ArithmeticFunction.vonMangoldt n * (x - (n : ℝ)) ≤
          ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ \ Finset.Ioc 0 ⌊x - h⌋₊,
            ArithmeticFunction.vonMangoldt n * h := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_sdiff := Finset.mem_sdiff.mp hn
        have hn_pos : 0 < n := (Finset.mem_Ioc.mp hn_sdiff.1).1
        have hn_not : ¬ (n ≤ ⌊x - h⌋₊) := fun hle ↦
          hn_sdiff.2 (Finset.mem_Ioc.mpr ⟨hn_pos, hle⟩)
        have hlt : ⌊x - h⌋₊ + 1 ≤ n := Nat.lt_of_not_le hn_not
        have hlt_real : x - h < (⌊x - h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x - h)
        have hcast : (⌊x - h⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
        refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
        linarith
      linarith

/-- **T28f (Ingham's Classical `x^{3/4}` Unsmoothing Theorem)**: If `|psiOne y - y^2 / 2| ≤ B * y^(3/2)`
(`0 ≤ B`) on `y ≥ 1`, then optimizing `h = x ^ (3 / 4)` yields an explicit `O(x^{3/4})` bound
`|Chebyshev.psi x - x| ≤ (4 * B + 1 / 2) * x ^ (3 / 4)` for all `x ≥ 16`! -/
theorem abs_psi_sub_self_le_of_psiOne_three_halves {B : ℝ} (hB : 0 ≤ B)
    (hpsi1 : ∀ y : ℝ, 1 ≤ y → |psiOne y - y ^ 2 / 2| ≤ B * y ^ ((3 : ℝ) / 2))
    {x : ℝ} (hx : 16 ≤ x) :
    |Chebyshev.psi x - x| ≤ (4 * B + 1 / 2) * x ^ ((3 : ℝ) / 4) := by
  have hx_pos : 0 < x := by linarith
  let h : ℝ := x ^ ((3 : ℝ) / 4)
  have hh : 0 < h := Real.rpow_pos_of_pos hx_pos _
  have hh_pow4 : h ^ 4 = x ^ 3 := by
    dsimp [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hh_le_half : h ≤ x / 2 := by
    have hpow : (2 * h) ^ 4 ≤ x ^ 4 := by
      calc (2 * h) ^ 4 = 16 * h ^ 4 := by ring
        _ = 16 * x ^ 3 := by rw [hh_pow4]
        _ ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hx (by positivity)
        _ = x ^ 4 := by ring
    have h2h : 2 * h ≤ x :=
      (pow_le_pow_iff_left₀ (by positivity) hx_pos.le (by norm_num : 4 ≠ 0)).mp hpow
    linarith
  have h1_sub : 1 ≤ x - h := by linarith
  have h1_x : 1 ≤ x := by linarith
  have h1_add : 1 ≤ x + h := by linarith
  have h_sub_rpow : (x - h) ^ ((3 : ℝ) / 2) ≤ x ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h2_rpow : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ 3 ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 2 ≠ 0)).mp hsq
  have h_add_rpow : (x + h) ^ ((3 : ℝ) / 2) ≤ 3 * x ^ ((3 : ℝ) / 2) := by
    have hle2x : x + h ≤ 2 * x := by linarith
    calc (x + h) ^ ((3 : ℝ) / 2)
        ≤ (2 * x) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by linarith) hle2x (by norm_num)
      _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ 3 * x ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_right h2_rpow (by positivity)
  have h_rpow_div : x ^ ((3 : ℝ) / 2) / h = x ^ ((3 : ℝ) / 4) := by
    dsimp [h]
    rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
    norm_num
  have hE_add := abs_le.mp (hpsi1 (x + h) h1_add)
  have hE_x := abs_le.mp (hpsi1 x h1_x)
  have hE_sub := abs_le.mp (hpsi1 (x - h) h1_sub)
  have hfwd := psi_le_psiOne_forward_diff x hh
  have hbwd := psiOne_backward_diff_le_psi x hh
  have h_upper : Chebyshev.psi x - x ≤ (4 * B + 1 / 2) * x ^ ((3 : ℝ) / 4) := by
    have h1 : Chebyshev.psi x - x ≤
        h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
      have hid : (psiOne (x + h) - psiOne x) / h - x =
          h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
        field_simp [hh.ne']
        ring
      linarith
    have hnum : (psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2) ≤
        4 * B * x ^ ((3 : ℝ) / 2) := by
      have hB1 : B * (x + h) ^ ((3 : ℝ) / 2) ≤ 3 * B * x ^ ((3 : ℝ) / 2) := by
        calc B * (x + h) ^ ((3 : ℝ) / 2)
            ≤ B * (3 * x ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left h_add_rpow hB
          _ = 3 * B * x ^ ((3 : ℝ) / 2) := by ring
      linarith
    have hdiv : ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
        4 * B * x ^ ((3 : ℝ) / 4) := by
      calc ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h
          ≤ (4 * B * x ^ ((3 : ℝ) / 2)) / h := div_le_div_of_nonneg_right hnum hh.le
        _ = 4 * B * (x ^ ((3 : ℝ) / 2) / h) := by ring
        _ = 4 * B * x ^ ((3 : ℝ) / 4) := by rw [h_rpow_div]
    calc Chebyshev.psi x - x
        ≤ h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := h1
      _ ≤ (1 / 2) * x ^ ((3 : ℝ) / 4) + 4 * B * x ^ ((3 : ℝ) / 4) := by
          dsimp [h] at hdiv ⊢
          linarith
      _ = (4 * B + 1 / 2) * x ^ ((3 : ℝ) / 4) := by ring
  have h_lower : x - Chebyshev.psi x ≤ (4 * B + 1 / 2) * x ^ ((3 : ℝ) / 4) := by
    have h1 : x - Chebyshev.psi x ≤
        h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
      have hid : x - (psiOne x - psiOne (x - h)) / h =
          h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
        field_simp [hh.ne']
        ring
      linarith
    have hnum : (psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2) ≤
        4 * B * x ^ ((3 : ℝ) / 2) := by
      have hB1 : B * (x - h) ^ ((3 : ℝ) / 2) ≤ B * x ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left h_sub_rpow hB
      have hBx_nonneg : 0 ≤ B * x ^ ((3 : ℝ) / 2) := mul_nonneg hB (by positivity)
      linarith
    have hdiv : ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
        4 * B * x ^ ((3 : ℝ) / 4) := by
      calc ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h
          ≤ (4 * B * x ^ ((3 : ℝ) / 2)) / h := div_le_div_of_nonneg_right hnum hh.le
        _ = 4 * B * (x ^ ((3 : ℝ) / 2) / h) := by ring
        _ = 4 * B * x ^ ((3 : ℝ) / 4) := by rw [h_rpow_div]
    calc x - Chebyshev.psi x
        ≤ h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := h1
      _ ≤ (1 / 2) * x ^ ((3 : ℝ) / 4) + 4 * B * x ^ ((3 : ℝ) / 4) := by
          dsimp [h] at hdiv ⊢
          linarith
      _ = (4 * B + 1 / 2) * x ^ ((3 : ℝ) / 4) := by ring
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

/-- **T28g (Discharging `PerronPsiLogSqBound` from Smoothed Difference Bounds)**: If for every
`x ≥ 250,000` there exists a smoothing width `0 < h ≤ 2 * √x * (log x)^2` such that both forward and
backward `h`-differences of `psiOne y - y^2 / 2` are bounded by `(A - 1) * h * √x * (log x)^2`, then
`PerronPsiLogSqBound A` holds! -/
theorem perronPsiLogSqBound_of_smoothed_diff {A : ℝ}
    (hdiff : DirichletLNonvanishingRightOfHalf → ∀ x : ℝ, 250000 ≤ x →
      ∃ h : ℝ, 0 < h ∧ h ≤ 2 * Real.sqrt x * (Real.log x) ^ 2 ∧
        |(psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)| ≤
          (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2 ∧
        |(psiOne x - x ^ 2 / 2) - (psiOne (x - h) - (x - h) ^ 2 / 2)| ≤
          (A - 1) * h * Real.sqrt x * (Real.log x) ^ 2) :
    PerronPsiLogSqBound A := by
  intro hGRH x hx
  obtain ⟨h, hh0, hh_le, hfwd_abs, hbwd_abs⟩ := hdiff hGRH x hx
  have hfwd_bound := (abs_le.mp hfwd_abs).2
  have hbwd_bound := (abs_le.mp hbwd_abs).1
  have hfwd := psi_le_psiOne_forward_diff x hh0
  have hbwd := psiOne_backward_diff_le_psi x hh0
  have hh_half : h / 2 ≤ Real.sqrt x * (Real.log x) ^ 2 := by linarith
  have h_upper : Chebyshev.psi x - x ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : (psiOne (x + h) - psiOne x) / h - x =
        h / 2 + ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
      field_simp [hh0.ne']
      ring
    have h2 : ((psiOne (x + h) - (x + h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
        (A - 1) * Real.sqrt x * (Real.log x) ^ 2 := by
      rw [div_le_iff₀ hh0]
      linarith
    linarith
  have h_lower : x - Chebyshev.psi x ≤ A * Real.sqrt x * (Real.log x) ^ 2 := by
    have h1 : x - (psiOne x - psiOne (x - h)) / h =
        h / 2 + ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h := by
      field_simp [hh0.ne']
      ring
    have h2 : ((psiOne (x - h) - (x - h) ^ 2 / 2) - (psiOne x - x ^ 2 / 2)) / h ≤
        (A - 1) * Real.sqrt x * (Real.log x) ^ 2 := by
      rw [div_le_iff₀ hh0]
      linarith
    linarith
  exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩

end Andrica
