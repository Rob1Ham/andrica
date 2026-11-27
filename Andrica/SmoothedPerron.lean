import Andrica.PerronContour
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Track F — Cesàro-Smoothed Perron Formula, `O(|t|^{-2})` Decay & Monotone Unsmoothing (`T28`)

Formalizes the smoothed Cesàro–Riesz Perron machinery (`psiOne x = ∑_{n ≤ x} Λ(n)(x - n)`):
1. `smoothedPerronIntegrand`, `differentiableOn_smoothedPerronIntegrand_rightOfHalf`, and
   `smoothed_perron_vertical_shift_of_grh`: Residue-free GRH contour shift on `[σ₁, σ₂] ×ℂ [-T, T]`.
2. `integrable_smoothedPerron_kernel`: Vertical `O(|t|^{-2})` absolute integrability of
   `1 / ((σ + t * I) * (σ + t * I + 1))` across `ℝ` (`MeasureTheory.volume`) for every `σ > 0`.
3. `psi_le_psiOne_forward_diff` & `psiOne_backward_diff_le_psi`: Exact two-sided monotone
   unsmoothing sandwich `(psiOne x - psiOne (x - h)) / h ≤ Chebyshev.psi x ≤ (psiOne (x + h) - psiOne x) / h`
   for **all** `x : ℝ` and `h > 0`.
4. `abs_psi_sub_self_le_of_psiOne_three_halves`: Ingham's classical `x^{3/4}` unsmoothing from
   `|psiOne y - y^2 / 2| ≤ B * y^(3/2)`.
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
`|Chebyshev.psi x - x| ≤ (4 * B + 1 / 2) * x ^ (3 / 4)` for all `x ≥ 16`. -/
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

/-! ### Wave 8 (`T32`) — Exact `psiOne` Mellin–Perron Representation on `Re s = 2` -/

private lemma vertical_factors_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 ∧
      ((σ : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro h0
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = 0 := by rw [h0, Complex.zero_re]
    simp at hre
    linarith
  · intro h0
    have hre : (((σ : ℂ) + (t : ℂ) * Complex.I) + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp at hre
    linarith

private lemma integrable_cesaro_kernel {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hs : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hnum : Continuous (fun t : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1)) :=
    (hs.add continuous_const).const_cpow (Or.inl hy_ne)
  have hden : Continuous
      (fun t : ℝ ↦ ((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
    hs.mul (hs.add continuous_const)
  have hcont : Continuous
      (fun t : ℝ ↦
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) :=
    hnum.div₀ hden fun t ↦
      mul_ne_zero (vertical_factors_ne_zero hσ t).1 (vertical_factors_ne_zero hσ t).2
  have hdom := (integrable_smoothedPerron_kernel hσ).const_mul (y ^ (σ + 1))
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_re : (s + 1).re = σ + 1 := by simp [s]
  apply le_of_eq
  calc ‖(y : ℂ) ^ (s + 1) / (s * (s + 1))‖
      = ‖(y : ℂ) ^ (s + 1)‖ * ‖(1 : ℂ) / (s * (s + 1))‖ := by
          rw [← norm_mul, mul_one_div]
    _ = y ^ (σ + 1) * ‖(1 : ℂ) / (s * (s + 1))‖ := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hs_re]
    _ = y ^ (σ + 1) * ‖(1 : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))‖ := rfl

/-- General `σ > 0` Cesàro–Mellin kernel identity via `Mathlib.Analysis.MellinInversion`. -/
theorem mellin_cesaro_kernel_vertical {σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ,
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) =
      ((max (y - 1) 0 : ℝ) : ℂ) := by
  let f₁ : ℝ → ℂ := fun t ↦ ((max (1 - t) 0 : ℝ) : ℂ)
  let g₁ : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  let g₂ : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun u : ℝ ↦ (u : ℂ) ^ (1 : ℂ))
  let g : ℝ → ℂ := fun t ↦ g₁ t - g₂ t
  have hfg : Set.EqOn f₁ g (Set.Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    by_cases ht1 : t ≤ 1
    · have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht_pos, ht1⟩
      simp only [f₁, g, g₁, g₂, Set.indicator_of_mem hmem, Complex.cpow_one,
        max_eq_left (sub_nonneg.mpr ht1)]
      push_cast
      ring
    · push Not at ht1
      have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht1.not_ge h.2
      simp only [f₁, g, g₁, g₂, Set.indicator_of_notMem hnot, sub_zero,
        max_eq_right (sub_nonpos.mpr ht1.le), Complex.ofReal_zero]
  have hhasMellin : ∀ {s : ℂ}, 0 < s.re → HasMellin g s (1 / (s * (s + 1))) := by
    intro s hs
    have h1 : HasMellin g₁ s (1 / s) := hasMellin_one_Ioc hs
    have h2 : HasMellin g₂ s (1 / (s + 1)) :=
      hasMellin_cpow_Ioc (1 : ℂ) (by simpa using add_pos hs zero_lt_one)
    have hsub := hasMellin_sub h1.1 h2.1
    rw [h1.2, h2.2] at hsub
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s + 1 ≠ 0 := fun h ↦ by
      have hre : (s + 1).re = 0 := by rw [h, Complex.zero_re]
      simp at hre
      linarith
    have heq : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by
      field_simp [hs0, hs1]
      ring
    exact ⟨hsub.1, hsub.2.trans heq⟩
  have hf_conv : MellinConvergent f₁ (σ : ℂ) := by
    have hσ_re : 0 < (σ : ℂ).re := by simpa using hσ
    have hg_conv := (hhasMellin hσ_re).1
    refine (MeasureTheory.integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi).mp hg_conv
    simp only [smul_eq_mul, hfg ht]
  have hmellin : ∀ t : ℝ,
      mellin f₁ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        1 / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1)) := by
    intro t
    have hs_re : 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ
    have hg_val := (hhasMellin hs_re).2
    rw [← hg_val]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    simp only [smul_eq_mul, hfg hu]
  have hvert : Complex.VerticalIntegrable (mellin f₁) σ := by
    rw [Complex.VerticalIntegrable]
    have hcongr : (fun t : ℝ ↦ mellin f₁ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          (1 : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      funext hmellin
    rw [hcongr]
    have hs : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous
        (fun t : ℝ ↦
          (1 : ℂ) / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) :=
      continuous_const.div₀ (hs.mul (hs.add continuous_const)) fun t ↦
        mul_ne_zero (vertical_factors_ne_zero hσ t).1 (vertical_factors_ne_zero hσ t).2
    exact (MeasureTheory.integrable_norm_iff hcont.aestronglyMeasurable).mp
      (integrable_smoothedPerron_kernel hσ)
  have hf_cont : ContinuousAt f₁ y⁻¹ := by
    refine Continuous.continuousAt ?_
    exact Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)
  have hinv := mellinInv_mellin_eq σ f₁ (inv_pos.mpr hy) hf_conv hvert hf_cont
  have hinv' : (1 / (2 * Real.pi) : ℂ) *
      (∫ t : ℝ, ((y⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1)))) =
      f₁ y⁻¹ := by
    simpa only [mellinInv, Complex.real_smul, smul_eq_mul, hmellin, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using hinv
  have hmul := congrArg (fun z : ℂ ↦ (y : ℂ) * z) hinv'
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hlhs :
      (y : ℂ) *
        ((1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ, ((y⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
            (1 / (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))))) =
      (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ,
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((σ : ℂ) + (t : ℂ) * Complex.I) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
    rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    change (y : ℂ) * (((y⁻¹ : ℝ) : ℂ) ^ (-s) * (1 / (s * (s + 1)))) =
      (y : ℂ) ^ (s + 1) / (s * (s + 1))
    have hpow : (y : ℂ) ^ (s + 1) = (y : ℂ) * (y : ℂ) ^ s := by
      rw [add_comm s 1, Complex.cpow_add _ _ hy_ne, Complex.cpow_one]
    rw [Complex.ofReal_inv, Complex.cpow_neg, Complex.inv_cpow_ofReal_nonneg hy.le, inv_inv, hpow]
    ring
  have hrhs : (y : ℂ) * f₁ y⁻¹ = ((max (y - 1) 0 : ℝ) : ℂ) := by
    simp only [f₁, ← Complex.ofReal_mul]
    congr 1
    rw [mul_max_of_nonneg _ _ hy.le, mul_sub, mul_one, mul_inv_cancel₀ hy.ne', mul_zero]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **T32a (Cesàro–Mellin Kernel Identity)**: For every `y > 0`, the vertical line integral of
`y ^ (s + 1) / (s * (s + 1))` along `Re s = 2` equals `(y - 1)₊ = max (y - 1) 0`. -/
theorem mellin_cesaro_kernel_vertical_two {y : ℝ} (hy : 0 < y) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ,
          (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
      ((max (y - 1) 0 : ℝ) : ℂ) := by
  simpa using mellin_cesaro_kernel_vertical (by norm_num : (0 : ℝ) < 2) hy

/-- **T32b (Pole-Cleared Cesàro Kernel Identity)**: For every `x ≥ 1`, the vertical line integral
of `x ^ (s + 1) / ((s - 1) * s * (s + 1))` along `Re s = 2` equals `(x - 1) ^ 2 / 2`
(accounting for the residues at `s = 1`, `s = 0`, and `s = -1`). -/
theorem mellin_pole_cesaro_kernel_vertical_two {x : ℝ} (hx : 1 ≤ x) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ,
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            ((((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
              ((2 : ℂ) + (t : ℂ) * Complex.I) *
              (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
      (((x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have h1 := mellin_cesaro_kernel_vertical (by norm_num : (0 : ℝ) < 1) hx_pos
  have h2 := mellin_cesaro_kernel_vertical (by norm_num : (0 : ℝ) < 2) hx_pos
  rw [max_eq_left (sub_nonneg.mpr hx)] at h1 h2
  have hint1 : MeasureTheory.Integrable
      (fun t : ℝ ↦
        (x : ℂ) *
          ((x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1)))) :=
    (integrable_cesaro_kernel (by norm_num : (0 : ℝ) < 1) hx_pos).const_mul (x : ℂ)
  have hint2 : MeasureTheory.Integrable
      (fun t : ℝ ↦
        (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) :=
    integrable_cesaro_kernel (by norm_num : (0 : ℝ) < 2) hx_pos
  have hsplit : ∀ t : ℝ,
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
          ((((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
            ((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) =
        (1 / 2 : ℂ) *
          ((x : ℂ) *
              ((x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1))) -
            (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
    intro t
    let w : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 1) t).1
    have hw1_ne : w + 1 ≠ 0 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 1) t).2
    have hw2_ne : w + 2 ≠ 0 := by
      have h2f := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).2
      convert h2f using 1
      simp [w]
      ring
    have hpow : (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) =
        (x : ℂ) * (x : ℂ) ^ (w + 1) := by
      have hexp : (2 : ℂ) + (t : ℂ) * Complex.I + 1 = 1 + (w + 1) := by
        simp [w]
        ring
      rw [hexp, Complex.cpow_add _ _ hx_ne, Complex.cpow_one]
    have hs2 : (2 : ℂ) + (t : ℂ) * Complex.I = w + 1 := by simp [w]; ring
    have h11 : w + 1 - 1 = w := by ring
    have h12 : w + 1 + 1 = w + 2 := by ring
    rw [hpow, hs2, h11, h12]
    change (x : ℂ) * (x : ℂ) ^ (w + 1) / (w * (w + 1) * (w + 2)) =
      (1 / 2 : ℂ) *
        ((x : ℂ) * ((x : ℂ) ^ (w + 1) / (w * (w + 1))) -
          (x : ℂ) * (x : ℂ) ^ (w + 1) / ((w + 1) * (w + 2)))
    field_simp [hw_ne, hw1_ne, hw2_ne]
    ring
  have hint_eq :
      (∫ t : ℝ,
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            ((((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
              ((2 : ℂ) + (t : ℂ) * Complex.I) *
              (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
        (1 / 2 : ℂ) *
          ((x : ℂ) *
              (∫ t : ℝ,
                (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
                   (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1))) -
            ∫ t : ℝ,
              (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsplit),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hint1 hint2,
      MeasureTheory.integral_const_mul]
  rw [hint_eq]
  have h1_clean :
      (1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ,
            (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
        ((x - 1 : ℝ) : ℂ) := by
    simpa using h1
  have h2_clean :
      (1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ,
            (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) =
        ((x - 1 : ℝ) : ℂ) := by
    simpa using h2
  calc (1 / (2 * Real.pi) : ℂ) *
        ((1 / 2 : ℂ) *
          ((x : ℂ) *
              (∫ t : ℝ,
                (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
                  (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1))) -
            ∫ t : ℝ,
              (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))))
      = (1 / 2 : ℂ) *
          ((x : ℂ) *
              ((1 / (2 * Real.pi) : ℂ) *
                (∫ t : ℝ,
                  (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I + 1) /
                    (((1 : ℂ) + (t : ℂ) * Complex.I) * (((1 : ℂ) + (t : ℂ) * Complex.I) + 1)))) -
            (1 / (2 * Real.pi) : ℂ) *
              (∫ t : ℝ,
                (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                  (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))) := by
          ring
    _ = (1 / 2 : ℂ) * ((x : ℂ) * ((x - 1 : ℝ) : ℂ) - ((x - 1 : ℝ) : ℂ)) := by
          rw [h1_clean, h2_clean]
    _ = (((x - 1) ^ 2 / 2 : ℝ) : ℂ) := by
          push_cast
          ring

private lemma psiOne_term_integrable {x : ℝ} (hx : 0 < x) (n : ℕ) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦
        LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
            ((2 : ℂ) + (t : ℂ) * Complex.I) n *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))) := by
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hs : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hterm : Continuous
        (fun t : ℝ ↦
          LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
            ((2 : ℂ) + (t : ℂ) * Complex.I) n) := by
      have heq : (fun t : ℝ ↦
          LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
            ((2 : ℂ) + (t : ℂ) * Complex.I) n) =
          fun t : ℝ ↦
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
        ext t
        rw [LSeries.term_def₀ (by simp)]
      rw [heq]
      exact continuous_const.mul (hs.neg.const_cpow (Or.inl hn_ne))
    have hnum : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1)) :=
      (hs.add continuous_const).const_cpow (Or.inl hx_ne)
    have hden : Continuous
        (fun t : ℝ ↦ ((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      hs.mul (hs.add continuous_const)
    have hker : Continuous
        (fun t : ℝ ↦
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) :=
      hnum.div₀ hden fun t ↦
        mul_ne_zero (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).1
          (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).2
    have hcont : Continuous
        (fun t : ℝ ↦
          LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
              ((2 : ℂ) + (t : ℂ) * Complex.I) n *
            ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))) :=
      hterm.mul hker
    have hdom := (integrable_smoothedPerron_kernel (by norm_num : (0 : ℝ) < 2)).const_mul
      (ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-2 : ℝ) * x ^ (3 : ℝ))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = 2 := by simp [s]
    have hs1_re : (s + 1).re = 3 := by simp [s]; norm_num
    have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
    rw [LSeries.term_def₀ (by simp), norm_mul, norm_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      hn_cast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, hs_re, hs1_re]
    have h1 : ‖(1 : ℂ) / (s * (s + 1))‖ = 1 / ‖s * (s + 1)‖ := by rw [norm_div, norm_one]
    have hcast2 : (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = s := by simp [s]
    rw [hcast2, h1]
    apply le_of_eq
    ring

/-- **T32c (Termwise `psiOne` Mellin–Perron Representation)**: For every `x > 0`, `psiOne x` equals
the vertical line integral of `LSeries Λ (2 + t * I) * x ^ (3 + t * I) / ((2 + t * I) * (3 + t * I))`. -/
theorem psiOne_eq_lseries_vertical_two {x : ℝ} (hx : 0 < x) :
    ((psiOne x : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ,
          LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
              ((2 : ℂ) + (t : ℂ) * Complex.I) *
            ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
  let Λℂ : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)
  have hΛ0 : Λℂ 0 = 0 := by simp [Λℂ]
  let K : ℝ → ℂ := fun t ↦
    (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
      (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))
  let F : ℕ → ℝ → ℂ := fun n t ↦ LSeries.term Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) n * K t
  have hLsumm : ∀ t : ℝ, LSeriesSummable Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    simpa [Λℂ] using ArithmeticFunction.LSeriesSummable_vonMangoldt
      (s := (2 : ℂ) + (t : ℂ) * Complex.I) (by simp)
  have hL_eq : ∀ t : ℝ, LSeries Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) * K t = ∑' n : ℕ, F n t := by
    intro t
    change (∑' n : ℕ, LSeries.term Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) n) * K t = _
    exact ((hLsumm t).tsum_mul_right (K t)).symm
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (F n) := fun n ↦ psiOne_term_integrable hx n
  have hL2 : LSeriesSummable Λℂ (2 : ℂ) := by
    simpa [Λℂ] using ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)
  have hL2_norm : Summable (fun n : ℕ ↦ ‖LSeries.term Λℂ (2 : ℂ) n‖) :=
    summable_norm_iff.mpr hL2
  let C : ℝ := x ^ (3 : ℝ) *
    ∫ t : ℝ, ‖(1 : ℂ) / (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))‖
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
    have hnorm_eq : ∀ n : ℕ, ∫ t : ℝ, ‖F n t‖ = ‖LSeries.term Λℂ (2 : ℂ) n‖ * C := by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp [F, LSeries.term]
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hfn : (fun t : ℝ ↦ ‖F n t‖) =
            fun t : ℝ ↦
              (‖LSeries.term Λℂ (2 : ℂ) n‖ * x ^ (3 : ℝ)) *
                ‖(1 : ℂ) / (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))‖ := by
          ext t
          let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
          have hs_re : s.re = 2 := by simp [s]
          have hs1_re : (s + 1).re = 3 := by simp [s]; norm_num
          have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
          change ‖LSeries.term Λℂ s n * ((x : ℂ) ^ (s + 1) / (s * (s + 1)))‖ =
            ‖LSeries.term Λℂ (2 : ℂ) n‖ * x ^ (3 : ℝ) * ‖(1 : ℂ) / (s * (s + 1))‖
          rw [norm_mul, LSeries.term_def₀ hΛ0, LSeries.term_def₀ hΛ0, norm_mul, norm_mul,
            norm_div, norm_div, hn_cast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hx,
            Complex.neg_re, hs_re, hs1_re, Complex.neg_re, Complex.re_ofNat, norm_one]
          ring
        rw [hfn, MeasureTheory.integral_const_mul]
        dsimp [C]
        ring
    simp_rw [hnorm_eq]
    exact hL2_norm.mul_right C
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm_eval : ∀ n : ℕ,
      (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, F n t) =
        ((ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 : ℝ) : ℂ) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [F, LSeries.term, Λℂ]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      have hFn : (fun t : ℝ ↦ F n t) =
          fun t : ℝ ↦
            (Λℂ n * (n : ℂ)) *
              (((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
        ext t
        let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
        change LSeries.term Λℂ s n * ((x : ℂ) ^ (s + 1) / (s * (s + 1))) =
          (Λℂ n * (n : ℂ)) * (((x / (n : ℝ) : ℝ) : ℂ) ^ (s + 1) / (s * (s + 1)))
        have hnpow : ((n : ℝ) : ℂ) ^ (1 + s) = ((n : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ s := by
          have hn_r_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
          rw [Complex.cpow_add _ _ hn_r_ne, Complex.cpow_one]
        rw [LSeries.term_def₀ hΛ0, Complex.ofReal_div,
          div_eq_mul_inv (x : ℂ) ((n : ℝ) : ℂ), ← Complex.ofReal_inv,
          Complex.mul_cpow_ofReal_nonneg hx.le (inv_nonneg.mpr hn_pos.le),
          Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hn_pos.le,
          Complex.cpow_neg, add_comm s 1, hnpow]
        have hns : (n : ℂ) ^ s ≠ 0 := by
          rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
          exact Or.inl hn_ne
        have hn_cast : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
        rw [hn_cast]
        field_simp [hn_ne, hns]
      rw [hFn, MeasureTheory.integral_const_mul, mul_left_comm,
        mellin_cesaro_kernel_vertical_two (div_pos hx hn_pos)]
      have hreal : ArithmeticFunction.vonMangoldt n * ((n : ℝ) * max (x / (n : ℝ) - 1) 0) =
          ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 := by
        rw [mul_max_of_nonneg _ _ hn_pos.le, mul_sub, mul_one,
          mul_div_cancel₀ _ hn_pos.ne', mul_zero]
      have hc := congrArg ((↑) : ℝ → ℂ) hreal
      push_cast at hc
      simpa [Λℂ, mul_assoc] using hc
  have hsum_fin :
      (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 : ℝ) : ℂ)) =
        ((psiOne x : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊)]
    · unfold psiOne
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Ioc.mp hn).2
      rw [max_eq_left (sub_nonneg.mpr hn_le)]
    · intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hlt : ⌊x⌋₊ < n := by
          by_contra hle
          push Not at hle
          exact hn (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩)
        have hx_lt : x < (n : ℝ) := (Nat.floor_lt hx.le).mp hlt
        rw [max_eq_right (sub_nonpos.mpr hx_lt.le), mul_zero, Complex.ofReal_zero]
  calc ((psiOne x : ℝ) : ℂ)
      = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * max (x - (n : ℝ)) 0 : ℝ) : ℂ) :=
          hsum_fin.symm
    _ = ∑' n : ℕ, (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, F n t) := by
          refine tsum_congr fun n ↦ (hterm_eval n).symm
    _ = (1 / (2 * Real.pi) : ℂ) * ∑' n : ℕ, ∫ t : ℝ, F n t := by
          rw [tsum_mul_left]
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, ∑' n : ℕ, F n t := by
          rw [hswap]
    _ = (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ,
            LSeries Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) * K t := by
          congr 1
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (hL_eq t).symm)

/-- **T32d (Exact Pole-Cleared `psiOne x - x^2 / 2` Mellin–Perron Representation)**: For every
`x ≥ 1`, `psiOne x - x^2 / 2` is given exactly by the `Re s = 2` vertical integral of
`smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x` minus `x - 1 / 2`
(equivalently `psiOne x - (x - 1)^2 / 2` equals the vertical integral directly). -/
theorem psiOne_sub_half_sq_eq_smoothedPerron_vertical_two {x : ℝ} (hx : 1 ≤ x) :
    ((psiOne x - x ^ 2 / 2 : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
          (∫ t : ℝ,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((2 : ℂ) + (t : ℂ) * Complex.I)) -
        (x : ℂ) + (1 / 2 : ℂ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  let Λℂ : ℕ → ℂ := fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)
  have hΛ0 : Λℂ 0 = 0 := by simp [Λℂ]
  let f : ℝ → ℂ := fun t ↦
    LSeries Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) *
      ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))
  let g : ℝ → ℂ := fun t ↦
    (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
      ((((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
        ((2 : ℂ) + (t : ℂ) * Complex.I) *
        (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))
  have hpoint : ∀ t : ℝ,
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (t : ℂ) * Complex.I) =
        f t - g t := by
    intro t
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : 1 < s.re := by simp [s]
    have hL := LSeries_twist_vonMangoldt_eq_entireL (1 : DirichletCharacter ℂ 1) hs_re
    simp only [↓reduceIte] at hL
    have hcongr : LSeries (fun n ↦ (1 : DirichletCharacter ℂ 1) n * Λℂ n) s = LSeries Λℂ s := by
      refine LSeries_congr (fun {n} _ ↦ ?_) s
      rw [Subsingleton.elim (n : ZMod 1) 1, map_one, one_mul]
    rw [hcongr] at hL
    have hneg : -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s = LSeries Λℂ s - 1 / (s - 1) := by
      linear_combination -hL
    have hs0 : s ≠ 0 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).1
    have hs1 : s + 1 ≠ 0 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t).2
    have hs_sub1 : s - 1 ≠ 0 := by
      have h1 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 1) t).1
      convert h1 using 1
      simp [s]
      ring
    change (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s) *
        ((x : ℂ) ^ (s + 1) / (s * (s + 1))) =
      LSeries Λℂ s * ((x : ℂ) ^ (s + 1) / (s * (s + 1))) -
        (x : ℂ) ^ (s + 1) / ((s - 1) * s * (s + 1))
    rw [hneg]
    field_simp [hs_sub1, hs0, hs1]
  have hf_int : MeasureTheory.Integrable f := by
    have hLsumm : ∀ t : ℝ, LSeriesSummable Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
      simpa [Λℂ] using ArithmeticFunction.LSeriesSummable_vonMangoldt
        (s := (2 : ℂ) + (t : ℂ) * Complex.I) (by simp)
    let C : ℝ := ∑' n : ℕ, ‖LSeries.term Λℂ (2 : ℂ) n‖
    have hf_meas : MeasureTheory.AEStronglyMeasurable f := by
      have hsum_meas : ∀ N : ℕ, MeasureTheory.AEStronglyMeasurable
          (fun t : ℝ ↦ ∑ n ∈ Finset.range N,
            LSeries.term Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) n *
              ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)))) :=
        fun N ↦ (MeasureTheory.integrable_finsetSum (Finset.range N) fun n _ ↦
          psiOne_term_integrable hx_pos n).aestronglyMeasurable
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hsum_meas
        (Filter.Eventually.of_forall fun t ↦ ?_)
      have hhs : HasSum
          (fun n : ℕ ↦ LSeries.term Λℂ ((2 : ℂ) + (t : ℂ) * Complex.I) n *
            ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1) /
               (((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1))))
          (f t) :=
        (hLsumm t).hasSum.mul_right _
      exact hhs.tendsto_sum_nat
    have hdom := (integrable_smoothedPerron_kernel (by norm_num : (0 : ℝ) < 2)).const_mul
      (C * x ^ (3 : ℝ))
    refine hdom.mono' hf_meas (Filter.Eventually.of_forall fun t ↦ ?_)
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hnormL : ‖LSeries Λℂ s‖ ≤ C := by
      have h1 : ‖∑' n : ℕ, LSeries.term Λℂ s n‖ ≤ ∑' n : ℕ, ‖LSeries.term Λℂ s n‖ :=
        norm_tsum_le_tsum_norm (summable_norm_iff.mpr (hLsumm t))
      have h2 : (fun n : ℕ ↦ ‖LSeries.term Λℂ s n‖) = fun n : ℕ ↦ ‖LSeries.term Λℂ (2 : ℂ) n‖ := by
        ext n
        by_cases hn : n = 0
        · simp [hn, LSeries.term]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
          rw [LSeries.term_def₀ hΛ0, LSeries.term_def₀ hΛ0, norm_mul, norm_mul, hn_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          simp [s]
      simpa only [LSeries, h2, C] using h1
    have hs1_re : (s + 1).re = 3 := by simp [s]; norm_num
    have hcast2 : (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = s := by simp [s]
    rw [hcast2]
    calc ‖f t‖
        = ‖LSeries Λℂ s‖ * ‖(x : ℂ) ^ (s + 1) / (s * (s + 1))‖ := norm_mul _ _
      _ = ‖LSeries Λℂ s‖ * (x ^ (3 : ℝ) * ‖(1 : ℂ) / (s * (s + 1))‖) := by
            rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs1_re, norm_div, norm_one]
            ring
      _ ≤ C * (x ^ (3 : ℝ) * ‖(1 : ℂ) / (s * (s + 1))‖) := by
            gcongr
      _ = (C * x ^ (3 : ℝ)) * ‖(1 : ℂ) / (s * (s + 1))‖ := by ring
  have hg_int : MeasureTheory.Integrable g := by
    have hs : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hnum : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I + 1)) :=
      (hs.add continuous_const).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
    have hden : Continuous
        (fun t : ℝ ↦
          (((2 : ℂ) + (t : ℂ) * Complex.I) - 1) *
            ((2 : ℂ) + (t : ℂ) * Complex.I) *
            (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      ((hs.sub continuous_const).mul hs).mul (hs.add continuous_const)
    have hcont : Continuous g := by
      refine hnum.div₀ hden fun t ↦ ?_
      have h0 : ((2 : ℂ) + (t : ℂ) * Complex.I) - 1 ≠ 0 := by
        have h1 := (vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 1) t).1
        convert h1 using 1
        simp
        ring
      obtain ⟨h1, h2⟩ := vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t
      exact mul_ne_zero (mul_ne_zero h0 h1) h2
    have hdom := (integrable_smoothedPerron_kernel (by norm_num : (0 : ℝ) < 2)).const_mul (x ^ (3 : ℝ))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    let s : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    have hs1_re : (s + 1).re = 3 := by simp [s]; norm_num
    have hs_sub1_ge : (1 : ℝ) ≤ ‖s - 1‖ := by
      have hre1 : (s - 1).re = 1 := by simp [s]; norm_num
      calc (1 : ℝ) = |(s - 1).re| := by rw [hre1, abs_one]
        _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm (s - 1)
    have hcast2 : (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = s := by simp [s]
    have hden_pos : 0 < 1 * ‖s * (s + 1)‖ := by
      obtain ⟨h1, h2⟩ := vertical_factors_ne_zero (by norm_num : (0 : ℝ) < 2) t
      exact mul_pos zero_lt_one (norm_pos_iff.mpr (mul_ne_zero h1 h2))
    rw [hcast2]
    calc ‖g t‖
        = ‖(x : ℂ) ^ (s + 1)‖ / (‖s - 1‖ * ‖s * (s + 1)‖) := by
            change ‖(x : ℂ) ^ (s + 1) / ((s - 1) * s * (s + 1))‖ = _
            rw [norm_div, mul_assoc (s - 1), norm_mul (s - 1)]
      _ ≤ x ^ (3 : ℝ) / (1 * ‖s * (s + 1)‖) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs1_re]
            gcongr
      _ = x ^ (3 : ℝ) * ‖(1 : ℂ) / (s * (s + 1))‖ := by
            rw [norm_div, norm_one]
            ring
  have hint_eq :
      (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ, f t) - ∫ t : ℝ, g t := by
    rw [← MeasureTheory.integral_sub hf_int hg_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)
  rw [hint_eq, mul_sub]
  have hT32c := (psiOne_eq_lseries_vertical_two hx_pos).symm
  have hT32b := mellin_pole_cesaro_kernel_vertical_two hx
  change (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, f t) = ((psiOne x : ℝ) : ℂ) at hT32c
  change (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, g t) = (((x - 1) ^ 2 / 2 : ℝ) : ℂ) at hT32b
  rw [hT32c, hT32b]
  push_cast
  ring

end Andrica
