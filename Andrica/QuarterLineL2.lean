import Andrica.GaussianPlancherel
import Andrica.QuarterLineResidue
import Andrica.QuarterLineExplicit
import Andrica.RHZeroDecomp
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Task `T44C` — Critical-Line Trigonometric Polynomial Gaussian $L^2$ & Sharp `O(X^4 η^3 (log X)^2)` Moment

Isolated Neon proof task (`Andrica/Tasks/T44C_SharpSecondDiffL2.lean`).
Combines:
1. Quarter-strip kernel bounds on `symSecondDiffKernel` (`1/4 ≤ s.re ≤ 2`),
2. Gaussian pair-correlation $L^2$ bound `integral_Icc_norm_sq_trigPoly_le` on finite critical-line
   exponential sums (saving TWO full factors of `log X` over `GaussianPlancherel.lean`!), and
3. Rectangle residue shift (`hShift` from `T44A` + `hFact` from `T44B`) from `Re s = 2` to `Re s = 1/4`
   at height `T = X^4`, proving `∫ u in Icc X (3 * X), (symSecondDiffPsiOneErr u η)^2 ≤ K * X^4 * η^3 * (log X)^2`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
Read `research/mathlib_kb/14_wave11_quarter_line_residue_selberg.md` and `Andrica/GaussianPlancherel.lean` first!
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T44C.1**: Extends `norm_symSecondDiffKernel_le_min` down to `1 / 4 ≤ s.re ≤ 1` (`0 < η ≤ 1 / 2`). -/
theorem norm_symSecondDiffKernel_quarter_le_min {η : ℝ} {s : ℂ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hs1 : 1 / 4 ≤ s.re) (hs2 : s.re ≤ 1) :
    ‖symSecondDiffKernel η s‖ ≤ min (16 * η ^ 2) (20 / ‖s‖ ^ 2) := by
  have ha_pos : 0 < 1 + η := by linarith
  have ha_ne : ((1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hs1; linarith
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0
    have : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at this
    linarith
  have hfactor :
      ((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
          ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) +
          ((1 + η : ℝ) : ℂ) =
        (((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) * ((1 + η : ℝ) : ℂ) *
          (((1 + η : ℝ) : ℂ) ^ s - 1) := by
    have h2 : ((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) =
        ((1 + η : ℝ) : ℂ) ^ (s + 1) * ((1 + η : ℝ) : ℂ) ^ (s + 1) := by
      rw [two_mul, Complex.cpow_add _ _ ha_ne]
    have h1 : ((1 + η : ℝ) : ℂ) ^ (s + 1) =
        ((1 + η : ℝ) : ℂ) ^ s * ((1 + η : ℝ) : ℂ) := by
      rw [Complex.cpow_add _ _ ha_ne, Complex.cpow_one]
    have h2eta : ((2 + η : ℝ) : ℂ) = 1 + ((1 + η : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2, h2eta]
    calc ((1 + η : ℝ) : ℂ) ^ (s + 1) * ((1 + η : ℝ) : ℂ) ^ (s + 1) -
          (1 + ((1 + η : ℝ) : ℂ)) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)
        = (((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) *
            (((1 + η : ℝ) : ℂ) ^ (s + 1) - ((1 + η : ℝ) : ℂ)) := by ring
      _ = (((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) *
            (((1 + η : ℝ) : ℂ) ^ s * ((1 + η : ℝ) : ℂ) - ((1 + η : ℝ) : ℂ)) := by rw [← h1]
      _ = (((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) * ((1 + η : ℝ) : ℂ) *
            (((1 + η : ℝ) : ℂ) ^ s - 1) := by ring
  refine le_min ?_ ?_
  · have hker_eq : symSecondDiffKernel η s =
        ((((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) / (s + 1)) * ((1 + η : ℝ) : ℂ) *
          ((((1 + η : ℝ) : ℂ) ^ s - 1) / s) := by
      dsimp [symSecondDiffKernel]
      rw [hfactor]
      field_simp [hs_ne, hs1_ne]
    have hsub1 : ∀ z : ℂ, z ≠ 0 →
        (((1 + η : ℝ) : ℂ) ^ z - 1) / z =
          ∫ u : ℝ in (1 : ℝ)..(1 + η), (u : ℂ) ^ (z - 1) := by
      intro z hz
      have := div_cpow_add_sub_cpow_eq_integral (x := 1) (h := η) zero_lt_one hη0.le hz
      simpa using this
    have hbound1 : ‖(((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) / (s + 1)‖ ≤ η * (1 + η) := by
      rw [hsub1 (s + 1) hs1_ne]
      have hle : ∀ u ∈ Set.uIoc (1 : ℝ) (1 + η), ‖(u : ℂ) ^ ((s + 1) - 1)‖ ≤ 1 + η := by
        intro u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu_pos : 0 < u := by linarith [hu.1]
        rw [add_sub_cancel_right, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        calc u ^ s.re ≤ (1 + η) ^ s.re := Real.rpow_le_rpow hu_pos.le hu.2 (by linarith)
          _ ≤ (1 + η) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hs2
          _ = 1 + η := Real.rpow_one _
      calc ‖∫ u : ℝ in (1 : ℝ)..(1 + η), (u : ℂ) ^ ((s + 1) - 1)‖
          ≤ (1 + η) * |(1 + η) - 1| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hle
        _ = η * (1 + η) := by
            rw [show (1 + η) - 1 = η by ring, abs_of_pos hη0]
            ring
    have hbound2 : ‖(((1 + η : ℝ) : ℂ) ^ s - 1) / s‖ ≤ η := by
      rw [hsub1 s hs_ne]
      have hle : ∀ u ∈ Set.uIoc (1 : ℝ) (1 + η), ‖(u : ℂ) ^ (s - 1)‖ ≤ 1 := by
        intro u hu
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu_pos : 0 < u := by linarith [hu.1]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.sub_re, Complex.one_re]
        calc u ^ (s.re - 1) ≤ (1 : ℝ) ^ (s.re - 1) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one hu.1.le (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖∫ u : ℝ in (1 : ℝ)..(1 + η), (u : ℂ) ^ (s - 1)‖
          ≤ 1 * |(1 + η) - 1| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hle
        _ = η := by
            rw [show (1 + η) - 1 = η by ring, abs_of_pos hη0, one_mul]
    have ha_norm : ‖((1 + η : ℝ) : ℂ)‖ = 1 + η := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    rw [hker_eq, norm_mul, norm_mul, ha_norm]
    calc ‖(((1 + η : ℝ) : ℂ) ^ (s + 1) - 1) / (s + 1)‖ * (1 + η) *
          ‖(((1 + η : ℝ) : ℂ) ^ s - 1) / s‖
        ≤ (η * (1 + η)) * (1 + η) * η := by gcongr
      _ = η ^ 2 * (1 + η) ^ 2 := by ring
      _ ≤ η ^ 2 * (3 / 2 : ℝ) ^ 2 := by gcongr; linarith
      _ ≤ 16 * η ^ 2 := by nlinarith [sq_nonneg η]
  · dsimp [symSecondDiffKernel]
    rw [norm_div]
    have hnum1 : ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1))‖ ≤ (3 / 2 : ℝ) ^ 4 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ha_pos]
      have hre : (2 * (s + 1)).re = 2 * s.re + 2 := by simp; ring
      rw [hre]
      calc (1 + η) ^ (2 * s.re + 2) ≤ (3 / 2 : ℝ) ^ (2 * s.re + 2) :=
            Real.rpow_le_rpow ha_pos.le (by linarith) (by linarith)
        _ ≤ (3 / 2 : ℝ) ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (3 / 2 : ℝ) ^ 4 := by norm_cast
    have hnum2 : ‖((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖ ≤ (5 / 2 : ℝ) * (3 / 2 : ℝ) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_cpow_eq_rpow_re_of_pos ha_pos, Complex.add_re, Complex.one_re]
      have hp : (1 + η) ^ (s.re + 1) ≤ (3 / 2 : ℝ) ^ 2 := by
        calc (1 + η) ^ (s.re + 1) ≤ (3 / 2 : ℝ) ^ (s.re + 1) :=
              Real.rpow_le_rpow ha_pos.le (by linarith) (by linarith)
          _ ≤ (3 / 2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (3 / 2 : ℝ) ^ 2 := by norm_cast
      exact mul_le_mul (by linarith) hp (by positivity) (by positivity)
    have hnum3 : ‖((1 + η : ℝ) : ℂ)‖ ≤ 3 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      linarith
    have hnum : ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
        ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)‖ ≤ 20 := by
      calc ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
            ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)‖
          ≤ ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
              ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖ + ‖((1 + η : ℝ) : ℂ)‖ :=
            norm_add_le _ _
        _ ≤ (‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1))‖ +
              ‖((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖) + ‖((1 + η : ℝ) : ℂ)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ((3 / 2 : ℝ) ^ 4 + (5 / 2 : ℝ) * (3 / 2 : ℝ) ^ 2) + 3 / 2 := by
            linarith
        _ ≤ 20 := by norm_num
    have hden_ge : ‖s‖ ^ 2 ≤ ‖s * (s + 1)‖ := by
      have hs_le_s1 : ‖s‖ ≤ ‖s + 1‖ := by
        rw [← sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1)),
          Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
        nlinarith
      rw [norm_mul, sq]
      exact mul_le_mul_of_nonneg_left hs_le_s1 (norm_nonneg s)
    have hs_norm_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
    calc ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
          ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)‖ /
          ‖s * (s + 1)‖
        ≤ 20 / ‖s * (s + 1)‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ 20 / ‖s‖ ^ 2 := div_le_div_of_nonneg_left (by norm_num) hs_norm_pos hden_ge

/-- **T44C.2**: Coarse high-frequency bound on `symSecondDiffKernel η s` across the entire strip
`1 / 4 ≤ s.re ≤ 2` (`0 < η ≤ 1 / 2`): `‖symSecondDiffKernel η s‖ ≤ 800 / (1 + |s.im|) ^ 2`, and
holomorphicity on `{s : ℂ | 0 < s.re}`. -/
theorem norm_symSecondDiffKernel_strip_le_and_diff {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) :
    DifferentiableOn ℂ (symSecondDiffKernel η) {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 →
        ‖symSecondDiffKernel η s‖ ≤ 800 / (1 + |s.im|) ^ 2 := by
  have ha_pos : 0 < 1 + η := by linarith
  have ha_ne : ((1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  constructor
  · have hnum : Differentiable ℂ (fun s : ℂ ↦
        ((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
          ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)) := by
      have h1 : Differentiable ℂ (fun s : ℂ ↦ ((1 + η : ℝ) : ℂ) ^ (2 * (s + 1))) :=
        Differentiable.const_cpow (differentiable_const 2 |>.mul (differentiable_id.add_const 1))
          (Or.inl ha_ne)
      have h2 : Differentiable ℂ (fun s : ℂ ↦ ((1 + η : ℝ) : ℂ) ^ (s + 1)) :=
        Differentiable.const_cpow (differentiable_id.add_const 1) (Or.inl ha_ne)
      exact (h1.sub (h2.const_mul _)).add_const _
    have hden : Differentiable ℂ (fun s : ℂ ↦ s * (s + 1)) :=
      differentiable_id.mul (differentiable_id.add_const 1)
    refine hnum.differentiableOn.div hden.differentiableOn fun s hs ↦ ?_
    have hs_re : 0 < s.re := hs
    have hs_ne : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs_re; linarith
    have hs1_ne : s + 1 ≠ 0 := by
      intro h0
      have : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.add_re, Complex.one_re] at this
      linarith
    exact mul_ne_zero hs_ne hs1_ne
  · intro s hs1 hs2
    have hs_ne : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs1; linarith
    dsimp [symSecondDiffKernel]
    rw [norm_div]
    have hnum1 : ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1))‖ ≤ (3 / 2 : ℝ) ^ 6 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ha_pos]
      have hre : (2 * (s + 1)).re = 2 * s.re + 2 := by simp; ring
      rw [hre]
      calc (1 + η) ^ (2 * s.re + 2) ≤ (3 / 2 : ℝ) ^ (2 * s.re + 2) :=
            Real.rpow_le_rpow ha_pos.le (by linarith) (by linarith)
        _ ≤ (3 / 2 : ℝ) ^ (6 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (3 / 2 : ℝ) ^ 6 := by norm_cast
    have hnum2 : ‖((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖ ≤
        (5 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Complex.norm_cpow_eq_rpow_re_of_pos ha_pos, Complex.add_re, Complex.one_re]
      have hp : (1 + η) ^ (s.re + 1) ≤ (3 / 2 : ℝ) ^ 3 := by
        calc (1 + η) ^ (s.re + 1) ≤ (3 / 2 : ℝ) ^ (s.re + 1) :=
              Real.rpow_le_rpow ha_pos.le (by linarith) (by linarith)
          _ ≤ (3 / 2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = (3 / 2 : ℝ) ^ 3 := by norm_cast
      exact mul_le_mul (by linarith) hp (by positivity) (by positivity)
    have hnum3 : ‖((1 + η : ℝ) : ℂ)‖ ≤ 3 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      linarith
    have hnum : ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
        ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)‖ ≤ 25 := by
      calc ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
            ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)‖
          ≤ ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
              ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖ + ‖((1 + η : ℝ) : ℂ)‖ :=
            norm_add_le _ _
        _ ≤ (‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1))‖ +
              ‖((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖) + ‖((1 + η : ℝ) : ℂ)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ((3 / 2 : ℝ) ^ 6 + (5 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3) + 3 / 2 := by linarith
        _ ≤ 25 := by norm_num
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
    calc ‖((1 + η : ℝ) : ℂ) ^ (2 * (s + 1)) -
          ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1) + ((1 + η : ℝ) : ℂ)‖ /
          ‖s * (s + 1)‖
        ≤ 25 / ‖s * (s + 1)‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ 25 / ‖s‖ ^ 2 := div_le_div_of_nonneg_left (by norm_num) hs_norm_pos hden_ge
      _ ≤ 25 * (32 / (1 + |s.im|) ^ 2) := by
          have hinv : 1 / ‖s‖ ^ 2 ≤ 32 / (1 + |s.im|) ^ 2 := by
            rw [div_le_div_iff₀ hs_norm_pos h1s_pos]
            linarith
          calc 25 / ‖s‖ ^ 2 = 25 * (1 / ‖s‖ ^ 2) := by ring
            _ ≤ 25 * (32 / (1 + |s.im|) ^ 2) := by gcongr
      _ = 800 / (1 + |s.im|) ^ 2 := by ring

private lemma list_mul_conj_sum (z₁ : ℂ) (L₂ : List ℂ) :
    z₁ * starRingEnd ℂ L₂.sum = (L₂.map (fun z₂ ↦ z₁ * starRingEnd ℂ z₂)).sum := by
  induction L₂ with
  | nil => simp
  | cons a L₂ ih =>
      simp only [List.sum_cons, map_add, mul_add, List.map_cons, ih]

private lemma list_sum_mul_conj_list_sum (L₁ L₂ : List ℂ) :
    L₁.sum * starRingEnd ℂ L₂.sum =
      (L₁.map (fun z₁ ↦ (L₂.map (fun z₂ ↦ z₁ * starRingEnd ℂ z₂)).sum)).sum := by
  induction L₁ with
  | nil => simp
  | cons a L₁ ih =>
      simp only [List.sum_cons, add_mul, List.map_cons, list_mul_conj_sum, ih]

private lemma integrable_list_map_sum {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : List α) (f : α → ℝ → E) (hf : ∀ a ∈ L, MeasureTheory.Integrable (f a)) :
    MeasureTheory.Integrable (fun u : ℝ ↦ (L.map (fun a ↦ f a u)).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf a (List.mem_cons_self ..)).add (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

private lemma integral_list_map_sum {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : List α) (f : α → ℝ → E) (hf : ∀ a ∈ L, MeasureTheory.Integrable (f a)) :
    (∫ u : ℝ, (L.map (fun a ↦ f a u)).sum) = (L.map (fun a ↦ ∫ u : ℝ, f a u)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha : MeasureTheory.Integrable (f a) := hf a (List.mem_cons_self ..)
      have hL_sum : MeasureTheory.Integrable (fun u : ℝ ↦ (L.map (fun b ↦ f b u)).sum) :=
        integrable_list_map_sum L f fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
      rw [MeasureTheory.integral_add ha hL_sum, ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)]

private lemma list_sum_map_norm_le_list_sum (L : List ℂ) : ‖L.sum‖ ≤ (L.map norm).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (norm_add_le a L.sum).trans (add_le_add le_rfl ih)

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a ↦ f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

private lemma list_sum_map_swap {α β : Type*} (L₁ : List α) (L₂ : List β) (f : α → β → ℝ) :
    (L₁.map (fun a ↦ (L₂.map (fun b ↦ f a b)).sum)).sum =
      (L₂.map (fun b ↦ (L₁.map (fun a ↦ f a b)).sum)).sum := by
  induction L₁ with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction L₂ with
      | nil => simp
      | cons b L₂ ih => simp only [List.map_cons, List.sum_cons, zero_add, ← ih]
  | cons a L₁ ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← list_sum_map_add]

/-- **T44C.3 (Gaussian Pair-Correlation $L^2$ Bound for Critical-Line Exponential Sums)**:
For any finite `L : List ℂ`, coefficients `c : ℂ → ℂ`, and window start `v₀ : ℝ`,
`∫ v in Icc v₀ (v₀ + 2), ‖∑_{ρ ∈ L} c ρ * exp(I * ρ.im * v)‖^2` is bounded by
`exp 4 * √π * ∑_{ρ₁ ∈ L} ‖c ρ₁‖^2 * (∑_{ρ₂ ∈ L} exp(-(ρ₁.im - ρ₂.im)^2 / 4))`. -/
theorem integral_Icc_norm_sq_trigPoly_le (L : List ℂ) (c : ℂ → ℂ) (v₀ : ℝ) :
    (∫ v : ℝ in Set.Icc v₀ (v₀ + 2),
        ‖(L.map (fun ρ ↦ c ρ * Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)))).sum‖ ^ 2) ≤
      Real.exp 4 * Real.sqrt Real.pi *
        (L.map (fun ρ₁ ↦
          ‖c ρ₁‖ ^ 2 *
            (L.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum)).sum := by
  let S : ℝ → ℂ := fun v ↦
    (L.map (fun ρ ↦ c ρ * Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)))).sum
  change (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖S v‖ ^ 2) ≤ _
  have hS_cont : Continuous S := by
    dsimp [S]
    clear S
    induction L with
    | nil => simp; exact continuous_const
    | cons ρ L ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).add ih
  let B : ℝ := (L.map (fun ρ ↦ ‖c ρ‖)).sum
  have hS_bound : ∀ v : ℝ, ‖S v‖ ≤ B := by
    intro v
    dsimp [S, B]
    refine (list_sum_map_norm_le_list_sum _).trans ?_
    rw [List.map_map]
    refine le_of_eq_of_le (congr_arg List.sum (List.map_congr_left fun ρ _ ↦ ?_)) le_rfl
    simp only [Function.comp_apply, norm_mul]
    have hexp : ‖Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ))‖ = 1 := by
      have : Complex.I * (ρ.im : ℂ) * (v : ℂ) = ((ρ.im * v : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp, mul_one]
  have hG_int : MeasureTheory.Integrable (fun v : ℝ ↦ Real.exp (-(v - v₀) ^ 2) * ‖S v‖ ^ 2) := by
    have hexp_shift : MeasureTheory.Integrable (fun v : ℝ ↦ Real.exp (-(v - v₀) ^ 2)) := by
      have h1 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
      simpa using h1.comp_sub_right v₀
    refine (hexp_shift.mul_const (B ^ 2)).mono'
      ((Real.continuous_exp.comp ((continuous_id.sub continuous_const).pow 2 |>.neg)).mul
        (hS_cont.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : ‖S v‖ ^ 2 ≤ B ^ 2 := by
      have hB : 0 ≤ B := (norm_nonneg (S v)).trans (hS_bound v)
      nlinarith [norm_nonneg (S v), hS_bound v]
    exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
  have h_dom_Icc :
      Real.exp (-4) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖S v‖ ^ 2) ≤
        ∫ u : ℝ, Real.exp (-u ^ 2) * ‖S (v₀ + u)‖ ^ 2 := by
    have hIcc_int : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖S v‖ ^ 2) (Set.Icc v₀ (v₀ + 2)) :=
      (hS_cont.norm.pow 2).integrableOn_Icc
    have h1 : Real.exp (-4) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖S v‖ ^ 2) =
        ∫ v : ℝ in Set.Icc v₀ (v₀ + 2), Real.exp (-4) * ‖S v‖ ^ 2 :=
      (MeasureTheory.integral_const_mul _ _).symm
    have h2 : (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), Real.exp (-4) * ‖S v‖ ^ 2) ≤
        ∫ v : ℝ in Set.Icc v₀ (v₀ + 2), Real.exp (-(v - v₀) ^ 2) * ‖S v‖ ^ 2 := by
      refine MeasureTheory.setIntegral_mono_on (hIcc_int.const_mul _) hG_int.integrableOn
        measurableSet_Icc fun v hv ↦ ?_
      have hv_sq : (v - v₀) ^ 2 ≤ 4 := by
        have h0 : 0 ≤ v - v₀ := by linarith [hv.1]
        have h2' : v - v₀ ≤ 2 := by linarith [hv.2]
        nlinarith
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)
    have h3 : (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), Real.exp (-(v - v₀) ^ 2) * ‖S v‖ ^ 2) ≤
        ∫ v : ℝ, Real.exp (-(v - v₀) ^ 2) * ‖S v‖ ^ 2 :=
      MeasureTheory.setIntegral_le_integral hG_int (Filter.Eventually.of_forall fun v ↦ by positivity)
    have h4 : (∫ v : ℝ, Real.exp (-(v - v₀) ^ 2) * ‖S v‖ ^ 2) =
        ∫ u : ℝ, Real.exp (-u ^ 2) * ‖S (v₀ + u)‖ ^ 2 := by
      rw [← MeasureTheory.integral_add_left_eq_self
        (fun v : ℝ ↦ Real.exp (-(v - v₀) ^ 2) * ‖S v‖ ^ 2) v₀]
      simp [add_sub_cancel_left]
    exact h1.trans_le (h2.trans (h3.trans_eq h4))
  let H : ℂ → ℂ → ℝ → ℂ := fun ρ₁ ρ₂ u ↦
    ((Real.exp (-u ^ 2) : ℝ) : ℂ) *
      ((c ρ₁ * Complex.exp (Complex.I * (ρ₁.im : ℂ) * ((v₀ + u : ℝ) : ℂ))) *
        starRingEnd ℂ (c ρ₂ * Complex.exp (Complex.I * (ρ₂.im : ℂ) * ((v₀ + u : ℝ) : ℂ))))
  have hH_int : ∀ ρ₁ ρ₂ : ℂ, MeasureTheory.Integrable (H ρ₁ ρ₂) := by
    intro ρ₁ ρ₂
    have hexp1 : MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    have hcont : Continuous (H ρ₁ ρ₂) := by
      dsimp [H]
      refine (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_id.pow 2 |>.neg))).mul ?_
      refine (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.add continuous_id))))).mul ?_
      exact continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.add continuous_id)))))
    refine (hexp1.mul_const (‖c ρ₁‖ * ‖c ρ₂‖)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [H]
    have hexp_n : ∀ γ : ℝ, ‖Complex.exp (Complex.I * (γ : ℂ) * ((v₀ + u : ℝ) : ℂ))‖ = 1 := by
      intro γ
      have : Complex.I * (γ : ℂ) * ((v₀ + u : ℝ) : ℂ) = ((γ * (v₀ + u) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      RCLike.norm_conj, hexp_n, mul_one]
    exact le_rfl
  have hH_eval : ∀ ρ₁ ρ₂ : ℂ,
      ∫ u : ℝ, H ρ₁ ρ₂ u =
        (c ρ₁ * starRingEnd ℂ (c ρ₂) *
          Complex.exp (Complex.I * ((ρ₁.im - ρ₂.im : ℝ) : ℂ) * (v₀ : ℂ))) *
          ((Real.pi / (1 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-((ρ₁.im - ρ₂.im : ℝ) : ℂ) ^ 2 / (4 * (1 : ℂ)))) := by
    intro ρ₁ ρ₂
    have h_eq : (fun u : ℝ ↦ H ρ₁ ρ₂ u) = fun u : ℝ ↦
        (c ρ₁ * starRingEnd ℂ (c ρ₂) *
          Complex.exp (Complex.I * ((ρ₁.im - ρ₂.im : ℝ) : ℂ) * (v₀ : ℂ))) *
          (Complex.exp (Complex.I * ((ρ₁.im - ρ₂.im : ℝ) : ℂ) * (u : ℂ)) *
            Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)) := by
      ext u
      dsimp [H]
      rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofReal]
      have hexp_split :
          Complex.exp (Complex.I * (ρ₁.im : ℂ) * ((v₀ + u : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (ρ₂.im : ℂ) * ((v₀ + u : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((ρ₁.im - ρ₂.im : ℝ) : ℂ) * (v₀ : ℂ)) *
              Complex.exp (Complex.I * ((ρ₁.im - ρ₂.im : ℝ) : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hexp_gauss : ((Real.exp (-u ^ 2) : ℝ) : ℂ) =
          Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      calc ((Real.exp (-u ^ 2) : ℝ) : ℂ) *
            (c ρ₁ * Complex.exp (Complex.I * (ρ₁.im : ℂ) * ((v₀ + u : ℝ) : ℂ)) *
              (starRingEnd ℂ (c ρ₂) *
                Complex.exp (-Complex.I * (ρ₂.im : ℂ) * ((v₀ + u : ℝ) : ℂ))))
          = c ρ₁ * starRingEnd ℂ (c ρ₂) *
              (Complex.exp (Complex.I * (ρ₁.im : ℂ) * ((v₀ + u : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (ρ₂.im : ℂ) * ((v₀ + u : ℝ) : ℂ))) *
              ((Real.exp (-u ^ 2) : ℝ) : ℂ) := by ring
        _ = _ := by rw [hexp_split, hexp_gauss]; ring
    rw [h_eq, MeasureTheory.integral_const_mul,
      _root_.fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) ((ρ₁.im - ρ₂.im : ℝ) : ℂ)]
  have hH_norm : ∀ ρ₁ ρ₂ : ℂ,
      ‖∫ u : ℝ, H ρ₁ ρ₂ u‖ =
        Real.sqrt Real.pi *
          (‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)) := by
    intro ρ₁ ρ₂
    rw [hH_eval ρ₁ ρ₂, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
    have hexp_v0 : ‖Complex.exp (Complex.I * ((ρ₁.im - ρ₂.im : ℝ) : ℂ) * (v₀ : ℂ))‖ = 1 := by
      have : Complex.I * ((ρ₁.im - ρ₂.im : ℝ) : ℂ) * (v₀ : ℂ) =
          (((ρ₁.im - ρ₂.im) * v₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    have hpi_sqrt : ‖((Real.pi : ℂ) / (1 : ℂ)) ^ (1 / 2 : ℂ)‖ = Real.sqrt Real.pi := by
      rw [div_one, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      simp [Real.sqrt_eq_rpow]
    have hexp_q : ‖Complex.exp (-((ρ₁.im - ρ₂.im : ℝ) : ℂ) ^ 2 / (4 * (1 : ℂ)))‖ =
        Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4) := by
      have : -((ρ₁.im - ρ₂.im : ℝ) : ℂ) ^ 2 / (4 * (1 : ℂ)) =
          (((-((ρ₁.im - ρ₂.im) ^ 2) / 4 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hexp_v0, mul_one, norm_mul, hpi_sqrt, hexp_q]
    ring
  have h_complex_int : MeasureTheory.Integrable
      (fun u : ℝ ↦ ((Real.exp (-u ^ 2) : ℝ) : ℂ) * (S (v₀ + u) * starRingEnd ℂ (S (v₀ + u)))) := by
    refine (hG_int.comp_add_left v₀).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_id.pow 2 |>.neg))).mul
        ((hS_cont.comp (continuous_const.add continuous_id)).mul
          (continuous_star.comp (hS_cont.comp (continuous_const.add continuous_id))))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, RCLike.norm_conj, ← sq]
      exact le_rfl
  have h_expand_u : ∀ u : ℝ,
      ((Real.exp (-u ^ 2) : ℝ) : ℂ) * (S (v₀ + u) * starRingEnd ℂ (S (v₀ + u))) =
        (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ H ρ₁ ρ₂ u)).sum)).sum := by
    intro u
    dsimp [S]
    rw [list_sum_mul_conj_list_sum, List.map_map, ← List.sum_map_mul_left]
    refine congr_arg List.sum (List.map_congr_left fun ρ₁ _ ↦ ?_)
    simp only [Function.comp_apply, List.map_map, ← List.sum_map_mul_left]
    rfl
  have h_int_outer :
      (∫ u : ℝ, ((Real.exp (-u ^ 2) : ℝ) : ℂ) * (S (v₀ + u) * starRingEnd ℂ (S (v₀ + u)))) =
        (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).sum)).sum := by
    have h1 :
        (∫ u : ℝ, (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ H ρ₁ ρ₂ u)).sum)).sum) =
          (L.map (fun ρ₁ ↦ ∫ u : ℝ, (L.map (fun ρ₂ ↦ H ρ₁ ρ₂ u)).sum)).sum :=
      integral_list_map_sum L (fun ρ₁ u ↦ (L.map (fun ρ₂ ↦ H ρ₁ ρ₂ u)).sum) fun ρ₁ _ ↦
        integrable_list_map_sum L (fun ρ₂ u ↦ H ρ₁ ρ₂ u) fun ρ₂ _ ↦ hH_int ρ₁ ρ₂
    have h2 : ∀ ρ₁ : ℂ,
        (∫ u : ℝ, (L.map (fun ρ₂ ↦ H ρ₁ ρ₂ u)).sum) =
          (L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).sum := fun ρ₁ ↦
      integral_list_map_sum L (fun ρ₂ u ↦ H ρ₁ ρ₂ u) fun ρ₂ _ ↦ hH_int ρ₁ ρ₂
    calc (∫ u : ℝ, ((Real.exp (-u ^ 2) : ℝ) : ℂ) * (S (v₀ + u) * starRingEnd ℂ (S (v₀ + u))))
        = ∫ u : ℝ, (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ H ρ₁ ρ₂ u)).sum)).sum := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h_expand_u)
      _ = (L.map (fun ρ₁ ↦ ∫ u : ℝ, (L.map (fun ρ₂ ↦ H ρ₁ ρ₂ u)).sum)).sum := h1
      _ = (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).sum)).sum :=
          congr_arg List.sum (List.map_congr_left fun ρ₁ _ ↦ h2 ρ₁)
  have h_gauss_eval :
      (∫ u : ℝ, Real.exp (-u ^ 2) * ‖S (v₀ + u)‖ ^ 2) ≤
        Real.sqrt Real.pi *
          (L.map (fun ρ₁ ↦
            ‖c ρ₁‖ ^ 2 *
              (L.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum)).sum := by
    have h_re :
        (∫ u : ℝ, Real.exp (-u ^ 2) * ‖S (v₀ + u)‖ ^ 2) =
          (∫ u : ℝ, ((Real.exp (-u ^ 2) : ℝ) : ℂ) *
            (S (v₀ + u) * starRingEnd ℂ (S (v₀ + u)))).re := by
      have h1 : (fun u : ℝ ↦ Real.exp (-u ^ 2) * ‖S (v₀ + u)‖ ^ 2) =
          fun u : ℝ ↦ Complex.reCLM
            (((Real.exp (-u ^ 2) : ℝ) : ℂ) * (S (v₀ + u) * starRingEnd ℂ (S (v₀ + u)))) := by
        ext u
        rw [Complex.reCLM_apply, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h1, Complex.reCLM.integral_comp_comm h_complex_int, ← Complex.reCLM_apply]
    have h_tri :
        ‖(L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).sum)).sum‖ ≤
          (L.map (fun ρ₁ ↦
            (L.map (fun ρ₂ ↦
              Real.sqrt Real.pi *
                (‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)))).sum)).sum := by
      have h_list_le : ∀ (L₀ : List ℂ) (f₁ f₂ : ℂ → ℝ), (∀ x, f₁ x ≤ f₂ x) →
          (L₀.map f₁).sum ≤ (L₀.map f₂).sum := by
        intro L₀ f₁ f₂ hf
        induction L₀ with
        | nil => simp
        | cons a L₀ ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hf a) ih
      calc ‖(L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).sum)).sum‖
          ≤ ((L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).sum)).map norm).sum :=
            list_sum_map_norm_le_list_sum _
        _ = (L.map (fun ρ₁ ↦ ‖(L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).sum‖)).sum := by
            rw [List.map_map]; rfl
        _ ≤ (L.map (fun ρ₁ ↦ ((L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).map norm).sum)).sum :=
            h_list_le L _ _ fun ρ₁ ↦ list_sum_map_norm_le_list_sum _
        _ = (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ‖∫ u : ℝ, H ρ₁ ρ₂ u‖)).sum)).sum := by
            refine congr_arg List.sum (List.map_congr_left fun ρ₁ _ ↦ ?_)
            rw [List.map_map]; rfl
        _ = (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ Real.sqrt Real.pi *
              (‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)))).sum)).sum := by
            refine congr_arg List.sum (List.map_congr_left fun ρ₁ _ ↦
              congr_arg List.sum (List.map_congr_left fun ρ₂ _ ↦ hH_norm ρ₁ ρ₂))
    have h_symm_le :
        (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ Real.sqrt Real.pi *
            (‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)))).sum)).sum ≤
          Real.sqrt Real.pi *
            (L.map (fun ρ₁ ↦
              ‖c ρ₁‖ ^ 2 *
                (L.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum)).sum := by
      have h_amgm :
          (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ Real.sqrt Real.pi *
              (‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)))).sum)).sum ≤
            (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ (Real.sqrt Real.pi / 2) *
                ((‖c ρ₁‖ ^ 2 + ‖c ρ₂‖ ^ 2) *
                  Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)))).sum)).sum := by
        have hpt : ∀ ρ₁ ρ₂ : ℂ,
            Real.sqrt Real.pi * (‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)) ≤
              (Real.sqrt Real.pi / 2) *
                ((‖c ρ₁‖ ^ 2 + ‖c ρ₂‖ ^ 2) * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)) := by
          intro ρ₁ ρ₂
          have h2m : ‖c ρ₁‖ * ‖c ρ₂‖ ≤ (‖c ρ₁‖ ^ 2 + ‖c ρ₂‖ ^ 2) / 2 := by
            linarith [two_mul_le_add_sq ‖c ρ₁‖ ‖c ρ₂‖]
          have hsqpi : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
          have hexp : 0 ≤ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4) := (Real.exp_pos _).le
          calc Real.sqrt Real.pi * (‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))
              ≤ Real.sqrt Real.pi *
                  (((‖c ρ₁‖ ^ 2 + ‖c ρ₂‖ ^ 2) / 2) * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)) := by
                gcongr
            _ = _ := by ring
        clear h_tri h_re h_int_outer h_expand_u h_complex_int h_dom_Icc hG_int hS_bound hS_cont S B
        have h_list_le : ∀ (L₁ : List ℂ) (f₁ f₂ : ℂ → ℝ), (∀ x, f₁ x ≤ f₂ x) →
            (L₁.map f₁).sum ≤ (L₁.map f₂).sum := by
          intro L₁ f₁ f₂ hf
          induction L₁ with
          | nil => simp
          | cons a L₁ ih =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (hf a) ih
        exact h_list_le L _ _ fun ρ₁ ↦ h_list_le L _ _ fun ρ₂ ↦ hpt ρ₁ ρ₂
      let w : ℂ → ℂ → ℝ := fun ρ₁ ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4)
      have h_split :
          (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ (Real.sqrt Real.pi / 2) *
              ((‖c ρ₁‖ ^ 2 + ‖c ρ₂‖ ^ 2) * w ρ₁ ρ₂))).sum)).sum =
            (Real.sqrt Real.pi / 2) *
              ((L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ‖c ρ₁‖ ^ 2 * w ρ₁ ρ₂)).sum)).sum +
                (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ‖c ρ₂‖ ^ 2 * w ρ₁ ρ₂)).sum)).sum) := by
        have h_split_inner : ∀ ρ₁ : ℂ,
            (L.map (fun ρ₂ ↦ (Real.sqrt Real.pi / 2) *
                ((‖c ρ₁‖ ^ 2 + ‖c ρ₂‖ ^ 2) * w ρ₁ ρ₂))).sum =
              (Real.sqrt Real.pi / 2) *
                ((L.map (fun ρ₂ ↦ ‖c ρ₁‖ ^ 2 * w ρ₁ ρ₂)).sum +
                  (L.map (fun ρ₂ ↦ ‖c ρ₂‖ ^ 2 * w ρ₁ ρ₂)).sum) := by
          intro ρ₁
          rw [← list_sum_map_add, ← List.sum_map_mul_left]
          refine congr_arg List.sum (List.map_congr_left fun ρ₂ _ ↦ by ring)
        simp_rw [h_split_inner]
        rw [List.sum_map_mul_left, list_sum_map_add]
      have h_swap :
          (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ‖c ρ₂‖ ^ 2 * w ρ₁ ρ₂)).sum)).sum =
            (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ‖c ρ₁‖ ^ 2 * w ρ₁ ρ₂)).sum)).sum := by
        rw [list_sum_map_swap]
        refine congr_arg List.sum (List.map_congr_left fun ρ₂ _ ↦
          congr_arg List.sum (List.map_congr_left fun ρ₁ _ ↦ ?_))
        dsimp [w]
        rw [← neg_sub ρ₂.im ρ₁.im, neg_sq]
      have h_fact :
          (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ‖c ρ₁‖ ^ 2 * w ρ₁ ρ₂)).sum)).sum =
            (L.map (fun ρ₁ ↦ ‖c ρ₁‖ ^ 2 * (L.map (fun ρ₂ ↦ w ρ₁ ρ₂)).sum)).sum :=
        congr_arg List.sum (List.map_congr_left fun ρ₁ _ ↦ by rw [List.sum_map_mul_left])
      refine h_amgm.trans_eq ?_
      rw [h_split, h_swap, h_fact]
      ring
    calc (∫ u : ℝ, Real.exp (-u ^ 2) * ‖S (v₀ + u)‖ ^ 2)
        = (∫ u : ℝ, ((Real.exp (-u ^ 2) : ℝ) : ℂ) *
            (S (v₀ + u) * starRingEnd ℂ (S (v₀ + u)))).re := h_re
      _ = (L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).sum)).sum.re := by
          rw [h_int_outer]
      _ ≤ ‖(L.map (fun ρ₁ ↦ (L.map (fun ρ₂ ↦ ∫ u : ℝ, H ρ₁ ρ₂ u)).sum)).sum‖ :=
          Complex.re_le_norm _
      _ ≤ _ := h_tri
      _ ≤ _ := h_symm_le
  have hexp4 : Real.exp 4 * Real.exp (-4) = 1 := by
    rw [← Real.exp_add]; simp
  calc (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖S v‖ ^ 2)
      = Real.exp 4 * (Real.exp (-4) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖S v‖ ^ 2)) := by
        rw [← mul_assoc, hexp4, one_mul]
    _ ≤ Real.exp 4 * (∫ u : ℝ, Real.exp (-u ^ 2) * ‖S (v₀ + u)‖ ^ 2) := by gcongr
    _ ≤ Real.exp 4 * (Real.sqrt Real.pi *
          (L.map (fun ρ₁ ↦
            ‖c ρ₁‖ ^ 2 *
              (L.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum)).sum) := by gcongr
    _ = Real.exp 4 * Real.sqrt Real.pi *
          (L.map (fun ρ₁ ↦
            ‖c ρ₁‖ ^ 2 *
              (L.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum)).sum := by ring

private lemma list_sum_map_le_sum_finset_filter {α ι : Type*} [DecidableEq ι]
    (L : List α) (B : Finset ι) (w : α → ℝ) (hw : ∀ a ∈ L, 0 ≤ w a)
    (P : ι → α → Prop) [∀ k, DecidablePred (P k)]
    (hcover : ∀ a ∈ L, ∃ k ∈ B, P k a) :
    (L.map w).sum ≤ ∑ k ∈ B, ((L.filter (P k)).map w).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have hsub := ih (fun x hx ↦ hw x (List.mem_cons_of_mem a hx))
        (fun x hx ↦ hcover x (List.mem_cons_of_mem a hx))
      have ha_nn : 0 ≤ w a := hw a (List.mem_cons_self ..)
      have hgrow : ∀ k : ι,
          ((L.filter (P k)).map w).sum ≤ (((a :: L).filter (P k)).map w).sum := by
        intro k
        by_cases hPk : P k a <;> simp [hPk, ha_nn]
      obtain ⟨k₀, hk₀, hPk₀⟩ := hcover a (List.mem_cons_self ..)
      have hsplit1 :
          ∑ k ∈ B, ((L.filter (P k)).map w).sum =
            ((L.filter (P k₀)).map w).sum +
              ∑ k ∈ B.erase k₀, ((L.filter (P k)).map w).sum :=
        (Finset.add_sum_erase B (fun k ↦ ((L.filter (P k)).map w).sum) hk₀).symm
      have hsplit2 :
          ∑ k ∈ B, (((a :: L).filter (P k)).map w).sum =
            (((a :: L).filter (P k₀)).map w).sum +
              ∑ k ∈ B.erase k₀, (((a :: L).filter (P k)).map w).sum :=
        (Finset.add_sum_erase B (fun k ↦ (((a :: L).filter (P k)).map w).sum) hk₀).symm
      have htail :
          ∑ k ∈ B.erase k₀, ((L.filter (P k)).map w).sum ≤
            ∑ k ∈ B.erase k₀, (((a :: L).filter (P k)).map w).sum :=
        Finset.sum_le_sum fun k _ ↦ hgrow k
      have hhead : (((a :: L).filter (P k₀)).map w).sum =
          w a + ((L.filter (P k₀)).map w).sum := by
        simp [hPk₀]
      simp only [List.map_cons, List.sum_cons]
      linarith

private lemma list_sum_map_le_length_mul {α : Type*} (L : List α) (w : α → ℝ) (C : ℝ)
    (hC : ∀ a ∈ L, w a ≤ C) :
    (L.map w).sum ≤ (L.length : ℝ) * C := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      have ha : w a ≤ C := hC a (List.mem_cons_self ..)
      have hL : (L.map w).sum ≤ (L.length : ℝ) * C :=
        ih fun z hz ↦ hC z (List.mem_cons_of_mem a hz)
      linarith

private lemma list_filter_length_mono_pred {α : Type*} (L : List α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (hPQ : ∀ a ∈ L, P a → Q a) :
    (L.filter P).length ≤ (L.filter Q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have hsub := ih (fun x hx ↦ hPQ x (List.mem_cons_of_mem a hx))
      by_cases hP : P a
      · have hQ : Q a := hPQ a (List.mem_cons_self ..) hP
        simp [hP, hQ]
        exact hsub
      · by_cases hQ : Q a <;> simp [hP, hQ] <;> omega

private lemma sum_finset_Icc_int_log_exp_le (N : ℕ) :
    ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (1 + Real.log (2 + |(m : ℝ)|)) * Real.exp (-((m : ℝ) ^ 2) / 16) ≤ 18 * Real.exp 4 := by
  let g : ℕ → ℝ := fun n ↦ (1 + Real.log (2 + (n : ℝ))) * Real.exp (-((n : ℝ) ^ 2) / 16)
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog : 0 ≤ Real.log (2 + (n : ℝ)) := Real.log_nonneg (by linarith)
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hsub : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆
      (Finset.range (N + 1)).image Int.ofNat ∪
        (Finset.range (N + 1)).image (fun n : ℕ ↦ -(n : ℤ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hm0 : 0 ≤ m
    · left
      refine ⟨m.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg hm0⟩
      omega
    · right
      refine ⟨(-m).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · have hneg : 0 ≤ -m := by omega
        rw [Int.toNat_of_nonneg hneg, neg_neg]
  have hterm_eq : ∀ m : ℤ,
      (1 + Real.log (2 + |(m : ℝ)|)) * Real.exp (-((m : ℝ) ^ 2) / 16) = g m.natAbs := by
    intro m
    dsimp [g]
    have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
      have h1 : (|m| : ℤ) = (m.natAbs : ℤ) := Int.abs_eq_natAbs m
      have h2 : ((|m| : ℤ) : ℝ) = ((m.natAbs : ℤ) : ℝ) := congrArg Int.cast h1
      simp only [Int.cast_abs, Int.cast_natCast] at h2
      exact h2
    have hsq : (m : ℝ) ^ 2 = (m.natAbs : ℝ) ^ 2 := by
      rw [← sq_abs (m : ℝ), habs]
    rw [habs, hsq]
  have hsum_le1 :
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m.natAbs ≤
        ∑ m ∈ ((Finset.range (N + 1)).image Int.ofNat ∪
            (Finset.range (N + 1)).image (fun n : ℕ ↦ -(n : ℤ))), g m.natAbs :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hg_nn _
  have hsum_union :
      ∑ m ∈ ((Finset.range (N + 1)).image Int.ofNat ∪
          (Finset.range (N + 1)).image (fun n : ℕ ↦ -(n : ℤ))), g m.natAbs ≤
        (∑ m ∈ (Finset.range (N + 1)).image Int.ofNat, g m.natAbs) +
          ∑ m ∈ (Finset.range (N + 1)).image (fun n : ℕ ↦ -(n : ℤ)), g m.natAbs := by
    have h := Finset.sum_union_inter
      (s₁ := (Finset.range (N + 1)).image Int.ofNat)
      (s₂ := (Finset.range (N + 1)).image (fun n : ℕ ↦ -(n : ℤ)))
      (f := fun m : ℤ ↦ g m.natAbs)
    have hinter_nn : 0 ≤ ∑ m ∈ ((Finset.range (N + 1)).image Int.ofNat ∩
        (Finset.range (N + 1)).image (fun n : ℕ ↦ -(n : ℤ))), g m.natAbs :=
      Finset.sum_nonneg fun _ _ ↦ hg_nn _
    linarith
  have himg1 :
      ∑ m ∈ (Finset.range (N + 1)).image Int.ofNat, g m.natAbs =
        ∑ n ∈ Finset.range (N + 1), g n := by
    rw [Finset.sum_image (fun x _ y _ h ↦ Int.ofNat.inj h)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  have himg2 :
      ∑ m ∈ (Finset.range (N + 1)).image (fun n : ℕ ↦ -(n : ℤ)), g m.natAbs =
        ∑ n ∈ Finset.range (N + 1), g n := by
    rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  have hg_bound : ∀ n : ℕ, g n ≤ 3 * Real.exp 4 * (2 / 3 : ℝ) ^ n := by
    intro n
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlog_le : 1 + Real.log (2 + (n : ℝ)) ≤ 3 + (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + (n : ℝ))
      linarith
    have h3n_le : 3 + (n : ℝ) ≤ 3 * Real.exp ((n : ℝ) / 2) := by
      have h := Real.add_one_le_exp ((n : ℝ) / 2)
      linarith
    have hexp_sq : Real.exp (-((n : ℝ) ^ 2) / 16) ≤ Real.exp 4 * Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ ((n : ℝ) - 8) ^ 2 := sq_nonneg _
      linarith
    have hpow_eq : Real.exp ((n : ℝ) / 2) * Real.exp (-(n : ℝ)) = (Real.exp (-1 / 2)) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring
    have hexp_half : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
      have h := Real.add_one_le_exp (1 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith
    have hpow_le : (Real.exp (-1 / 2 : ℝ)) ^ n ≤ (2 / 3 : ℝ) ^ n :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_half n
    calc g n = (1 + Real.log (2 + (n : ℝ))) * Real.exp (-((n : ℝ) ^ 2) / 16) := rfl
      _ ≤ (3 * Real.exp ((n : ℝ) / 2)) * (Real.exp 4 * Real.exp (-(n : ℝ))) :=
          mul_le_mul (hlog_le.trans h3n_le) hexp_sq (Real.exp_pos _).le (by positivity)
      _ = 3 * Real.exp 4 * (Real.exp ((n : ℝ) / 2) * Real.exp (-(n : ℝ))) := by ring
      _ = 3 * Real.exp 4 * (Real.exp (-1 / 2 : ℝ)) ^ n := by rw [hpow_eq]
      _ ≤ 3 * Real.exp 4 * (2 / 3 : ℝ) ^ n := by gcongr
  have hgeom : ∑ n ∈ Finset.range (N + 1), (2 / 3 : ℝ) ^ n ≤ 3 := by
    have h_eq : ∀ K : ℕ, (1 / 3 : ℝ) * ∑ n ∈ Finset.range K, (2 / 3 : ℝ) ^ n = 1 - (2 / 3 : ℝ) ^ K := by
      intro K
      induction K with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
    have h1 := h_eq (N + 1)
    have hpow_nn : 0 ≤ (2 / 3 : ℝ) ^ (N + 1) := by positivity
    linarith
  calc ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (1 + Real.log (2 + |(m : ℝ)|)) * Real.exp (-((m : ℝ) ^ 2) / 16)
      = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g m.natAbs :=
        Finset.sum_congr rfl fun m _ ↦ hterm_eq m
    _ ≤ 2 * ∑ n ∈ Finset.range (N + 1), g n := by
        have h12 := hsum_le1.trans hsum_union
        rw [himg1, himg2] at h12
        linarith
    _ ≤ 2 * ∑ n ∈ Finset.range (N + 1), (3 * Real.exp 4 * (2 / 3 : ℝ) ^ n) := by
        gcongr with n _
        exact hg_bound n
    _ = 6 * Real.exp 4 * ∑ n ∈ Finset.range (N + 1), (2 / 3 : ℝ) ^ n := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ 6 * Real.exp 4 * 3 := by gcongr
    _ = 18 * Real.exp 4 := by ring

private lemma integral_Ioi_log_sq_div_pow_four_aux {M : ℝ} (hM : 2 ≤ M) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (Real.log t) ^ 2 / t ^ 4) (Set.Ioi M) ∧
      (∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4) =
        (9 * (Real.log M) ^ 2 + 6 * Real.log M + 2) / (27 * M ^ 3) := by
  let F : ℝ → ℝ := fun t ↦ -(9 * (Real.log t) ^ 2 + 6 * Real.log t + 2) / (27 * t ^ 3)
  have hderiv : ∀ t ∈ Set.Ici M, HasDerivAt F ((Real.log t) ^ 2 / t ^ 4) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [show M ≤ t from ht]
    have hlog := Real.hasDerivAt_log ht_pos.ne'
    have hnum : HasDerivAt (fun u ↦ -(9 * (Real.log u) ^ 2 + 6 * Real.log u + 2))
        (-(9 * (2 * (Real.log t) ^ 1 * t⁻¹) + 6 * t⁻¹)) t :=
      ((((hlog.pow 2).const_mul 9).add (hlog.const_mul 6)).add_const 2).neg
    have hden : HasDerivAt (fun u : ℝ ↦ 27 * u ^ 3) (27 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul 27
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    field_simp [ht_pos.ne']
    ring
  have hnonneg : ∀ t ∈ Set.Ioi M, 0 ≤ (Real.log t) ^ 2 / t ^ 4 := fun t _ ↦ by positivity
  have htendsto : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hbound : ∀ᶠ t : ℝ in Filter.atTop, ‖F t‖ ≤ (50 / 27 : ℝ) * (t ^ 2)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      have hlog_sqrt : Real.log t ≤ 2 * Real.sqrt t := by
        have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
          rw [Real.log_sqrt ht_pos.le]; ring
        have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
        linarith
      have hlog_sq : (Real.log t) ^ 2 ≤ 4 * t := by
        calc (Real.log t) ^ 2 ≤ (2 * Real.sqrt t) ^ 2 := by gcongr
          _ = 4 * (Real.sqrt t) ^ 2 := by ring
          _ = 4 * t := by rw [Real.sq_sqrt ht_pos.le]
      have hsqrt_le : Real.sqrt t ≤ t := by
        rw [Real.sqrt_le_left ht_pos.le]
        nlinarith
      have hlog_le : Real.log t ≤ 2 * t := by linarith
      have hnum_le : 9 * (Real.log t) ^ 2 + 6 * Real.log t + 2 ≤ 50 * t := by linarith
      have hnum_nn : 0 ≤ 9 * (Real.log t) ^ 2 + 6 * Real.log t + 2 := by positivity
      dsimp [F]
      rw [abs_div, abs_neg, abs_of_nonneg hnum_nn,
        abs_of_pos (by positivity : 0 < 27 * t ^ 3)]
      calc (9 * (Real.log t) ^ 2 + 6 * Real.log t + 2) / (27 * t ^ 3)
          ≤ (50 * t) / (27 * t ^ 3) := by gcongr
        _ = (50 / 27 : ℝ) * (t ^ 2)⁻¹ := by field_simp [ht_pos.ne']
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (50 / 27 : ℝ) * (t ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by norm_num))
      simpa using tendsto_const_nhds.mul h0
    exact squeeze_zero_norm' hbound hlim
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htendsto, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto]
  dsimp [F]
  ring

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

private lemma exp_cpow_vertical_split_aux (v σ t : ℝ) :
    ((Real.exp v : ℝ) : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) + 1) =
      (((Real.exp v) ^ (σ + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) := by
  have hexp_c : ((Real.exp v : ℝ) : ℂ) = Complex.exp (v : ℂ) := Complex.ofReal_exp v
  have hlog : Complex.log ((Real.exp v : ℝ) : ℂ) = (v : ℂ) := by
    rw [hexp_c, Complex.log_exp]
    · simp [Real.pi_pos]
    · simp [Real.pi_pos.le]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'), hlog]
  have hmul : (v : ℂ) * (((σ : ℂ) + (t : ℂ) * Complex.I) + 1) =
      ((v * (σ + 1) : ℝ) : ℂ) + Complex.I * (t : ℂ) * (v : ℂ) := by
    push_cast; ring
  rw [hmul, Complex.exp_add, ← Complex.ofReal_exp,
    Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp]

private lemma list_prod_sub_ne_zero (L : List ℂ) (w : ℂ) (hw : ∀ ρ ∈ L, w - ρ ≠ 0) :
    (L.map (fun ρ ↦ w - ρ)).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons ρ L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_ne_zero (hw ρ (List.mem_cons_self ..))
        (ih fun r hr ↦ hw r (List.mem_cons_of_mem ρ hr))

private lemma norm_add_three_sq_le (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * ‖x‖ ^ 2 + 3 * ‖y‖ ^ 2 + 3 * ‖z‖ ^ 2 := by
  have htri : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
  have hsq : ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := by gcongr
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]

private lemma pieceA_inner_pair_sum_le
    {C₀ T : ℝ} (hC₀ : 0 < C₀) (L' : List ℂ)
    (hL_mem : ∀ ρ ∈ L', ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 3)
    (hL_cnt : ∀ k : ℤ,
      ((L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|))
    {ρ₁ : ℂ} (hρ₁ : ρ₁ ∈ L') :
    (L'.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum ≤
      (18 * Real.exp 4 * Real.exp 1 * C₀) * Real.log (5 + |ρ₁.im|) := by
  let N_nat : ℕ := Nat.ceil (T + 4)
  let N : ℤ := (N_nat : ℤ)
  have hN_ge : T + 4 ≤ (N : ℝ) := Nat.le_ceil (T + 4)
  have hcover_L' : ∀ ρ ∈ L', ∃ k ∈ Finset.Icc (-N) N,
      (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 := by
    intro ρ hρ
    have hρ_im : |ρ.im| ≤ T + 3 := (hL_mem ρ hρ).2
    refine ⟨⌊ρ.im⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
    · exact Int.le_floor.mpr (by push_cast; linarith [neg_abs_le ρ.im])
    · have h2 : ρ.im < ((N + 1 : ℤ) : ℝ) := by push_cast; linarith [le_abs_self ρ.im]
      have hlt := Int.floor_lt.mpr h2
      omega
  let n₀ : ℤ := ⌊ρ₁.im⌋
  have hρ₁_im : |ρ₁.im| ≤ T + 3 := (hL_mem ρ₁ hρ₁).2
  have hn₀_mem : n₀ ∈ Finset.Icc (-N) N := by
    rw [Finset.mem_Icc]
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith [neg_abs_le ρ₁.im])
    · have h2 : ρ₁.im < ((N + 1 : ℤ) : ℝ) := by push_cast; linarith [le_abs_self ρ₁.im]
      have hlt := Int.floor_lt.mpr h2
      omega
  have hsum1 := list_sum_map_le_sum_finset_filter L' (Finset.Icc (-N) N)
    (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))
    (fun _ _ ↦ (Real.exp_pos _).le)
    (fun k ρ₂ ↦ (k : ℝ) ≤ ρ₂.im ∧ ρ₂.im < (k : ℝ) + 1) hcover_L'
  have hterm_k : ∀ k ∈ Finset.Icc (-N) N,
      ((L'.filter (fun ρ₂ ↦ (k : ℝ) ≤ ρ₂.im ∧ ρ₂.im < (k : ℝ) + 1)).map
        (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum ≤
          C₀ * Real.log (5 + |(k : ℝ)|) *
            (Real.exp 1 * Real.exp (-(((k - n₀ : ℤ) : ℝ) ^ 2) / 16)) := by
    intro k _
    have hpt : ∀ ρ₂ ∈ L'.filter (fun ρ₂ ↦ (k : ℝ) ≤ ρ₂.im ∧ ρ₂.im < (k : ℝ) + 1),
        Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4) ≤
          Real.exp 1 * Real.exp (-(((k - n₀ : ℤ) : ℝ) ^ 2) / 16) := by
      intro ρ₂ hρ₂
      have hk2 := of_decide_eq_true (List.mem_filter.mp hρ₂).2
      have hn₀1 : (n₀ : ℝ) ≤ ρ₁.im := Int.floor_le ρ₁.im
      have hn₀2 : ρ₁.im < (n₀ : ℝ) + 1 := Int.lt_floor_add_one ρ₁.im
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      by_cases hm : |(k - n₀ : ℤ)| ≤ 1
      · have hm_r : |((k - n₀ : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hm
        have hm_sq : ((k - n₀ : ℤ) : ℝ) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ((k - n₀ : ℤ) : ℝ)]
        have h2 : -((ρ₁.im - ρ₂.im) ^ 2) / 4 ≤ 0 := by
          have : 0 ≤ (ρ₁.im - ρ₂.im) ^ 2 := sq_nonneg _
          linarith
        linarith
      · have hm2 : (2 : ℤ) ≤ |(k - n₀ : ℤ)| := by omega
        have hm_r : (2 : ℝ) ≤ |((k - n₀ : ℤ) : ℝ)| := by exact_mod_cast hm2
        have hdiff_abs : |((k - n₀ : ℤ) : ℝ)| - 1 ≤ |ρ₁.im - ρ₂.im| := by
          have hdiff_bnd : |ρ₁.im - ρ₂.im - (n₀ - k : ℝ)| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith [hk2.1, hk2.2]
          have htri := abs_sub_abs_le_abs_sub (n₀ - k : ℝ) (ρ₁.im - ρ₂.im)
          have hsym : |(n₀ - k : ℝ)| = |((k - n₀ : ℤ) : ℝ)| := by
            push_cast; rw [← abs_neg, neg_sub]
          have hsym2 : |(n₀ - k : ℝ) - (ρ₁.im - ρ₂.im)| = |ρ₁.im - ρ₂.im - (n₀ - k : ℝ)| := by
            rw [← abs_neg, neg_sub]
          rw [hsym, hsym2] at htri
          linarith
        have hhalf : |((k - n₀ : ℤ) : ℝ)| / 2 ≤ |ρ₁.im - ρ₂.im| := by linarith
        have hsq : ((k - n₀ : ℤ) : ℝ) ^ 2 / 4 ≤ (ρ₁.im - ρ₂.im) ^ 2 := by
          have h1 : (|((k - n₀ : ℤ) : ℝ)| / 2) ^ 2 ≤ |ρ₁.im - ρ₂.im| ^ 2 := by gcongr
          rw [div_pow, sq_abs, sq_abs] at h1
          linarith
        linarith
    have hlen_sum := list_sum_map_le_length_mul
      (L'.filter (fun ρ₂ ↦ (k : ℝ) ≤ ρ₂.im ∧ ρ₂.im < (k : ℝ) + 1))
      (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))
      (Real.exp 1 * Real.exp (-(((k - n₀ : ℤ) : ℝ) ^ 2) / 16)) hpt
    exact hlen_sum.trans (mul_le_mul_of_nonneg_right (hL_cnt k) (by positivity))
  have hlog_k_le : ∀ k : ℤ,
      Real.log (5 + |(k : ℝ)|) ≤
        Real.log (5 + |ρ₁.im|) * (1 + Real.log (2 + |((k - n₀ : ℤ) : ℝ)|)) := by
    intro k
    have hn₀_abs : |(n₀ : ℝ)| ≤ |ρ₁.im| + 1 := by
      have hn₀1 : (n₀ : ℝ) ≤ ρ₁.im := Int.floor_le ρ₁.im
      have hn₀2 : ρ₁.im < (n₀ : ℝ) + 1 := Int.lt_floor_add_one ρ₁.im
      rw [abs_le]
      constructor <;> linarith [neg_abs_le ρ₁.im, le_abs_self ρ₁.im]
    have hk_abs : |(k : ℝ)| ≤ |ρ₁.im| + 1 + |((k - n₀ : ℤ) : ℝ)| := by
      have h1 : (k : ℝ) = (n₀ : ℝ) + ((k - n₀ : ℤ) : ℝ) := by push_cast; ring
      have h2 : |(k : ℝ)| ≤ |(n₀ : ℝ)| + |((k - n₀ : ℤ) : ℝ)| := by rw [h1]; exact abs_add_le _ _
      linarith
    have hmul_le : 5 + |(k : ℝ)| ≤ (5 + |ρ₁.im|) * (2 + |((k - n₀ : ℤ) : ℝ)|) := by
      nlinarith [abs_nonneg ρ₁.im, abs_nonneg ((k - n₀ : ℤ) : ℝ)]
    have hlog_add : Real.log (5 + |(k : ℝ)|) ≤
        Real.log (5 + |ρ₁.im|) + Real.log (2 + |((k - n₀ : ℤ) : ℝ)|) := by
      calc Real.log (5 + |(k : ℝ)|)
          ≤ Real.log ((5 + |ρ₁.im|) * (2 + |((k - n₀ : ℤ) : ℝ)|)) :=
            Real.log_le_log (by linarith [abs_nonneg (k : ℝ)]) hmul_le
        _ = Real.log (5 + |ρ₁.im|) + Real.log (2 + |((k - n₀ : ℤ) : ℝ)|) :=
            Real.log_mul (by linarith [abs_nonneg ρ₁.im])
              (by linarith [abs_nonneg ((k - n₀ : ℤ) : ℝ)])
    have hlog1_ge1 : 1 ≤ Real.log (5 + |ρ₁.im|) := by
      have hexp1 : Real.exp 1 ≤ 5 + |ρ₁.im| := by
        have := Real.exp_one_lt_d9
        linarith [abs_nonneg ρ₁.im]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp1)
    have hlog2_nn : 0 ≤ Real.log (2 + |((k - n₀ : ℤ) : ℝ)|) :=
      Real.log_nonneg (by linarith [abs_nonneg ((k - n₀ : ℤ) : ℝ)])
    nlinarith
  have hshift_sum :
      ∑ k ∈ Finset.Icc (-N) N,
          (1 + Real.log (2 + |((k - n₀ : ℤ) : ℝ)|)) *
            Real.exp (-(((k - n₀ : ℤ) : ℝ) ^ 2) / 16) ≤ 18 * Real.exp 4 := by
    have himg_sub : (Finset.Icc (-N) N).image (fun k : ℤ ↦ k - n₀) ⊆
        Finset.Icc (-((2 * N_nat : ℕ) : ℤ)) ((2 * N_nat : ℕ) : ℤ) := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨k, hk, rfl⟩ := hm
      rw [Finset.mem_Icc] at hk hn₀_mem ⊢
      dsimp [N] at hk hn₀_mem ⊢
      omega
    have hinj : Set.InjOn (fun k : ℤ ↦ k - n₀) (Finset.Icc (-N) N) :=
      fun _ _ _ _ h ↦ sub_left_inj.mp h
    have h1 :
        ∑ k ∈ Finset.Icc (-N) N,
            (1 + Real.log (2 + |((k - n₀ : ℤ) : ℝ)|)) *
              Real.exp (-(((k - n₀ : ℤ) : ℝ) ^ 2) / 16) =
          ∑ m ∈ (Finset.Icc (-N) N).image (fun k : ℤ ↦ k - n₀),
            (1 + Real.log (2 + |(m : ℝ)|)) * Real.exp (-((m : ℝ) ^ 2) / 16) := by
      rw [Finset.sum_image hinj]
    have h2 :
        ∑ m ∈ (Finset.Icc (-N) N).image (fun k : ℤ ↦ k - n₀),
            (1 + Real.log (2 + |(m : ℝ)|)) * Real.exp (-((m : ℝ) ^ 2) / 16) ≤
          ∑ m ∈ Finset.Icc (-((2 * N_nat : ℕ) : ℤ)) ((2 * N_nat : ℕ) : ℤ),
            (1 + Real.log (2 + |(m : ℝ)|)) * Real.exp (-((m : ℝ) ^ 2) / 16) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun m _ _ ↦ ?_
      have hlog_nn : 0 ≤ Real.log (2 + |(m : ℝ)|) :=
        Real.log_nonneg (by linarith [abs_nonneg (m : ℝ)])
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    exact (h1.trans_le h2).trans (sum_finset_Icc_int_log_exp_le (2 * N_nat))
  have hlog1_nn : 0 ≤ Real.log (5 + |ρ₁.im|) :=
    Real.log_nonneg (by linarith [abs_nonneg ρ₁.im])
  calc (L'.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum
      ≤ ∑ k ∈ Finset.Icc (-N) N,
          ((L'.filter (fun ρ₂ ↦ (k : ℝ) ≤ ρ₂.im ∧ ρ₂.im < (k : ℝ) + 1)).map
            (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum := hsum1
    _ ≤ ∑ k ∈ Finset.Icc (-N) N,
          C₀ * Real.log (5 + |(k : ℝ)|) *
            (Real.exp 1 * Real.exp (-(((k - n₀ : ℤ) : ℝ) ^ 2) / 16)) :=
        Finset.sum_le_sum hterm_k
    _ ≤ ∑ k ∈ Finset.Icc (-N) N,
          C₀ * (Real.log (5 + |ρ₁.im|) * (1 + Real.log (2 + |((k - n₀ : ℤ) : ℝ)|))) *
            (Real.exp 1 * Real.exp (-(((k - n₀ : ℤ) : ℝ) ^ 2) / 16)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hle := hlog_k_le k
        have hexp_nn : 0 ≤ Real.exp 1 * Real.exp (-(((k - n₀ : ℤ) : ℝ) ^ 2) / 16) := by positivity
        gcongr
    _ = (C₀ * Real.exp 1 * Real.log (5 + |ρ₁.im|)) *
          ∑ k ∈ Finset.Icc (-N) N,
            (1 + Real.log (2 + |((k - n₀ : ℤ) : ℝ)|)) *
              Real.exp (-(((k - n₀ : ℤ) : ℝ) ^ 2) / 16) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (C₀ * Real.exp 1 * Real.log (5 + |ρ₁.im|)) * (18 * Real.exp 4) := by gcongr
    _ = (18 * Real.exp 4 * Real.exp 1 * C₀) * Real.log (5 + |ρ₁.im|) := by ring

private lemma pieceA_high_sum_le
    {X η : ℝ} (hX : 100000 ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    {K₀ K₁ : ℤ} (hK₀_ge4 : 4 ≤ K₀) (hK₀_gt_M : 1 / η < (K₀ : ℝ) - 1) :
    (∑ k ∈ Finset.Icc K₀ K₁, (Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4) ≤
      16 * (Real.log X) ^ 2 * η ^ 3 := by
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hlogX_ge_two : 2 < Real.log X := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ X := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  let M : ℝ := 1 / η
  have hM_ge2 : 2 ≤ M := by dsimp [M]; rw [le_div_iff₀ hη_pos]; linarith
  have hM_leX : M ≤ X := by
    dsimp [M]; rw [div_le_iff₀ hη_pos]
    have h1 := mul_le_mul_of_nonneg_right hη1 hX_pos.le
    rw [one_div_mul_cancel hX_pos.ne'] at h1
    linarith
  obtain ⟨hIoi_int, hIoi_val⟩ := integral_Ioi_log_sq_div_pow_four_aux hM_ge2
  have hIoi_le :
      (∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4) ≤ (Real.log X) ^ 2 * η ^ 3 := by
    rw [hIoi_val]
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    have hlogM_le : Real.log M ≤ Real.log X := Real.log_le_log (by linarith) hM_leX
    have hlogM_sq : (Real.log M) ^ 2 ≤ (Real.log X) ^ 2 := by gcongr
    have hlogM_le_sq : Real.log M ≤ (Real.log X) ^ 2 := by
      calc Real.log M ≤ Real.log X := hlogM_le
        _ = Real.log X * 1 := (mul_one _).symm
        _ ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_left (by linarith) hlogX_pos.le
        _ = (Real.log X) ^ 2 := (sq _).symm
    have h1_le_sq : (1 : ℝ) ≤ (Real.log X) ^ 2 := by
      have h1 : (1 : ℝ) ≤ Real.log X := by linarith
      nlinarith only [h1]
    have hnum_le : 9 * (Real.log M) ^ 2 + 6 * Real.log M + 2 ≤ 27 * (Real.log X) ^ 2 := by linarith
    calc (9 * (Real.log M) ^ 2 + 6 * Real.log M + 2) / (27 * M ^ 3)
        ≤ (27 * (Real.log X) ^ 2) / (27 * M ^ 3) := by gcongr
      _ = (Real.log X) ^ 2 * (M⁻¹) ^ 3 := by
          rw [mul_div_mul_left _ _ (by norm_num : (27 : ℝ) ≠ 0), div_eq_mul_inv, inv_pow]
      _ = (Real.log X) ^ 2 * η ^ 3 := by dsimp [M]; rw [one_div, inv_inv]
  have hk_int_le : ∀ k ∈ Finset.Icc K₀ K₁,
      (Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4 ≤
        16 * ∫ t : ℝ in Set.Ioc ((k : ℝ) - 1) (k : ℝ), (Real.log t) ^ 2 / t ^ 4 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK₀_ge4.trans hk.1
    have hpw : ∀ t ∈ Set.Ioc ((k : ℝ) - 1) (k : ℝ),
        (Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4 ≤ 16 * ((Real.log t) ^ 2 / t ^ 4) := by
      intro t ht
      have ht_ge3 : 3 ≤ t := by linarith [ht.1]
      have ht_pos : 0 < t := by linarith
      have ht_le_k : t ≤ (k : ℝ) := ht.2
      have h5k_le_t4 : 5 + (k : ℝ) ≤ t ^ 4 := by
        have hk_sub : (k : ℝ) - 1 ≤ t := ht.1.le
        have hk1 : (3 : ℝ) ≤ (k : ℝ) - 1 := by linarith
        have hsq : (9 : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by nlinarith only [hk1]
        have h9 : 5 + (k : ℝ) ≤ 9 * ((k : ℝ) - 1) := by linarith
        have h4 : 9 * ((k : ℝ) - 1) ≤ ((k : ℝ) - 1) ^ 4 := by
          calc 9 * ((k : ℝ) - 1) ≤ ((k : ℝ) - 1) ^ 2 * ((k : ℝ) - 1) := by gcongr
            _ ≤ ((k : ℝ) - 1) ^ 2 * ((k : ℝ) - 1) ^ 2 := by gcongr; nlinarith only [hk1]
            _ = ((k : ℝ) - 1) ^ 4 := by ring
        have h1 : (5 + (k : ℝ)) ≤ ((k : ℝ) - 1) ^ 4 := h9.trans h4
        have h2 : ((k : ℝ) - 1) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by linarith) hk_sub 4
        linarith
      have hlog_le : Real.log (5 + (k : ℝ)) ≤ 4 * Real.log t := by
        calc Real.log (5 + (k : ℝ)) ≤ Real.log (t ^ 4) := Real.log_le_log (by linarith) h5k_le_t4
          _ = 4 * Real.log t := by rw [Real.log_pow]; norm_num
      have hlog_nn : 0 ≤ Real.log (5 + (k : ℝ)) := Real.log_nonneg (by linarith)
      have hlog_sq : (Real.log (5 + (k : ℝ))) ^ 2 ≤ 16 * (Real.log t) ^ 2 := by
        calc (Real.log (5 + (k : ℝ))) ^ 2 ≤ (4 * Real.log t) ^ 2 := by gcongr
          _ = 16 * (Real.log t) ^ 2 := by ring
      have ht4_le : t ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ ht_pos.le ht_le_k 4
      have hdiv : (Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4 ≤
          (16 * (Real.log t) ^ 2) / t ^ 4 :=
        div_le_div₀ (by positivity) hlog_sq (by positivity) ht4_le
      calc (Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4
          ≤ (16 * (Real.log t) ^ 2) / t ^ 4 := hdiv
        _ = 16 * ((Real.log t) ^ 2 / t ^ 4) := by ring
    have hsub_Ioi : Set.Ioc ((k : ℝ) - 1) (k : ℝ) ⊆ Set.Ioi M := by
      intro t ht
      have hk_ge_K0 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      exact (by linarith [hK₀_gt_M] : M < (k : ℝ) - 1).trans ht.1
    have hIoc_int : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ 16 * ((Real.log t) ^ 2 / t ^ 4)) (Set.Ioc ((k : ℝ) - 1) (k : ℝ)) :=
      (hIoi_int.mono_set hsub_Ioi).const_mul 16
    have hconst_int : MeasureTheory.IntegrableOn
        (fun _ : ℝ ↦ (Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4)
        (Set.Ioc ((k : ℝ) - 1) (k : ℝ)) :=
      MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono := MeasureTheory.setIntegral_mono_on hconst_int hIoc_int measurableSet_Ioc hpw
    have hvol : MeasureTheory.volume.real (Set.Ioc ((k : ℝ) - 1) (k : ℝ)) = 1 := by
      rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol, one_mul,
      MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hdisj : (Finset.Icc K₀ K₁ : Set ℤ).PairwiseDisjoint
      (fun k : ℤ ↦ Set.Ioc ((k : ℝ) - 1) (k : ℝ)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (Set.Ioc ((k₁ : ℝ) - 1) (k₁ : ℝ)) (Set.Ioc ((k₂ : ℝ) - 1) (k₂ : ℝ))
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have : (k₁ : ℝ) ≤ (k₂ : ℝ) - 1 := by exact_mod_cast (show k₁ ≤ k₂ - 1 by omega)
      linarith [ht1.2, ht2.1]
    · have : (k₂ : ℝ) ≤ (k₁ : ℝ) - 1 := by exact_mod_cast (show k₂ ≤ k₁ - 1 by omega)
      linarith [ht2.2, ht1.1]
  have hunion_sub : (⋃ k ∈ Finset.Icc K₀ K₁, Set.Ioc ((k : ℝ) - 1) (k : ℝ)) ⊆ Set.Ioi M := by
    intro t ht
    simp only [Set.mem_iUnion, Finset.mem_Icc] at ht
    obtain ⟨k, hk, ht_mem⟩ := ht
    have hk_ge_K0 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    exact (by linarith [hK₀_gt_M] : M < (k : ℝ) - 1).trans ht_mem.1
  have hsum_int :
      (∑ k ∈ Finset.Icc K₀ K₁,
          ∫ t : ℝ in Set.Ioc ((k : ℝ) - 1) (k : ℝ), (Real.log t) ^ 2 / t ^ 4) =
        ∫ t : ℝ in (⋃ k ∈ Finset.Icc K₀ K₁, Set.Ioc ((k : ℝ) - 1) (k : ℝ)),
          (Real.log t) ^ 2 / t ^ 4 := by
    symm
    refine MeasureTheory.integral_biUnion_finset (Finset.Icc K₀ K₁)
      (fun _ _ ↦ measurableSet_Ioc) hdisj fun k hk ↦ ?_
    refine hIoi_int.mono_set fun t ht ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_ge_K0 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    exact (by linarith [hK₀_gt_M] : M < (k : ℝ) - 1).trans ht.1
  have hmono_set :
      (∫ t : ℝ in (⋃ k ∈ Finset.Icc K₀ K₁, Set.Ioc ((k : ℝ) - 1) (k : ℝ)),
          (Real.log t) ^ 2 / t ^ 4) ≤
        ∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4 :=
    MeasureTheory.setIntegral_mono_set hIoi_int
      (Filter.Eventually.of_forall fun t ↦ by positivity)
      (Filter.Eventually.of_forall fun _ h ↦ hunion_sub h)
  calc ∑ k ∈ Finset.Icc K₀ K₁, (Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4
      ≤ ∑ k ∈ Finset.Icc K₀ K₁,
          16 * ∫ t : ℝ in Set.Ioc ((k : ℝ) - 1) (k : ℝ), (Real.log t) ^ 2 / t ^ 4 :=
        Finset.sum_le_sum hk_int_le
    _ = 16 * ∑ k ∈ Finset.Icc K₀ K₁,
          ∫ t : ℝ in Set.Ioc ((k : ℝ) - 1) (k : ℝ), (Real.log t) ^ 2 / t ^ 4 :=
        (Finset.mul_sum _ _ _).symm
    _ = 16 * ∫ t : ℝ in (⋃ k ∈ Finset.Icc K₀ K₁, Set.Ioc ((k : ℝ) - 1) (k : ℝ)),
          (Real.log t) ^ 2 / t ^ 4 := by rw [hsum_int]
    _ ≤ 16 * ∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4 := by gcongr
    _ ≤ 16 * ((Real.log X) ^ 2 * η ^ 3) := by gcongr
    _ = 16 * (Real.log X) ^ 2 * η ^ 3 := by ring

private lemma pieceA_critical_line_L2_bound
    {C₀ X η T : ℝ} (hC₀ : 0 < C₀) (hX : 100000 ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (L' : List ℂ) (_hT : 2 ≤ T)
    (hL_mem : ∀ ρ ∈ L', ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 3)
    (hL_cnt : ∀ k : ℤ,
      ((L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|)) :
    (∫ v : ℝ in Set.Icc (Real.log X) (Real.log (3 * X)),
        Real.exp v *
          ‖-(L'.map (fun ρ ↦ ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) * symSecondDiffKernel η ρ)).sum‖ ^ 2) ≤
      (81 * Real.exp 4 * Real.sqrt Real.pi * (4096 + 217600) *
          (18 * Real.exp 4 * Real.exp 1 * C₀) * C₀) *
        X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hlogX_ge_two : 2 < Real.log X := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ X := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  let C_pair : ℝ := 18 * Real.exp 4 * Real.exp 1 * C₀
  let S : Set ℝ := Set.Icc (Real.log X) (Real.log (3 * X))
  have hS_sub : S ⊆ Set.Icc (Real.log X) (Real.log X + 2) := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    have hlog3 : Real.log 3 ≤ 2 := by
      have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hexp2 : (3 : ℝ) < Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      exact (Real.log_le_log (by norm_num) hexp2.le).trans_eq (Real.log_exp 2)
    have hlog3X : Real.log (3 * X) = Real.log 3 + Real.log X :=
      Real.log_mul (by norm_num) hX_pos.ne'
    linarith [hv.2]
  let A_exp : ℝ → ℂ := fun v ↦
    -(L'.map (fun ρ ↦ ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) * symSecondDiffKernel η ρ)).sum
  let S_L : ℝ → ℂ := fun v ↦
    (L'.map (fun ρ ↦ symSecondDiffKernel η ρ * Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)))).sum
  have hA_exp_eq : ∀ v : ℝ,
      A_exp v = -(((Real.exp v) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * S_L v := by
    intro v
    dsimp [A_exp, S_L]
    rw [neg_mul, ← List.sum_map_mul_left]
    refine congr_arg Neg.neg (congr_arg List.sum (List.map_congr_left fun ρ hρ ↦ ?_))
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
      calc ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
        _ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by rw [hρ_re]; norm_num
    have hsplit : ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) =
        (((Real.exp v) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)) := by
      have h0 := exp_cpow_vertical_split_aux v (1 / 2) ρ.im
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h0
      rw [hρ_eq]
      simpa using h0
    rw [hsplit]
    ring
  have hS_L_cont : Continuous S_L := by
    have hL' : ∀ L₀ : List ℂ, Continuous (fun v : ℝ ↦
        (L₀.map (fun ρ ↦ symSecondDiffKernel η ρ *
          Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)))).sum) := by
      intro L₀
      induction L₀ with
      | nil => simp; exact continuous_const
      | cons ρ L₁ ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).add ih
    exact hL' L'
  have hA_cont : Continuous A_exp := by
    have heq : A_exp = fun v : ℝ ↦ -(((Real.exp v) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * S_L v :=
      funext hA_exp_eq
    rw [heq]
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.rpow_const
      fun v ↦ Or.inl (Real.exp_pos v).ne')).neg.mul hS_L_cont
  have hA_sq : ∀ v : ℝ, Real.exp v * ‖A_exp v‖ ^ 2 = (Real.exp v) ^ (4 : ℝ) * ‖S_L v‖ ^ 2 := by
    intro v
    rw [hA_exp_eq v, norm_mul, norm_neg, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos v).le _),
      ← Real.rpow_natCast ((Real.exp v) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (Real.exp_pos v).le, Nat.cast_ofNat]
    have hpow : Real.exp v * (Real.exp v) ^ ((3 / 2 : ℝ) * 2) = (Real.exp v) ^ (4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (Real.exp v)]
      rw [← Real.rpow_add (Real.exp_pos v)]
      congr 1; norm_num
    rw [← mul_assoc, hpow]
  have hA_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ Real.exp v * ‖A_exp v‖ ^ 2) S :=
    (Real.continuous_exp.mul (hA_cont.norm.pow 2)).integrableOn_Icc
  have hS_L_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ (81 * X ^ 4) * ‖S_L v‖ ^ 2) S :=
    (continuous_const.mul (hS_L_cont.norm.pow 2)).integrableOn_Icc
  have hS_L_int_win : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖S_L v‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) :=
    (hS_L_cont.norm.pow 2).integrableOn_Icc
  have hmono1 :
      (∫ v : ℝ in S, Real.exp v * ‖A_exp v‖ ^ 2) ≤ (81 * X ^ 4) * ∫ v : ℝ in S, ‖S_L v‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hA_int_S hS_L_int_S measurableSet_Icc fun v hv ↦ ?_
    rw [hA_sq v]
    have hv_exp_le : Real.exp v ≤ 3 * X := by
      simpa [Real.exp_log (by linarith : 0 < 3 * X)] using Real.exp_le_exp.mpr hv.2
    have hpow_le : (Real.exp v) ^ (4 : ℝ) ≤ 81 * X ^ 4 := by
      calc (Real.exp v) ^ (4 : ℝ) ≤ (3 * X) ^ (4 : ℝ) :=
            Real.rpow_le_rpow (Real.exp_pos v).le hv_exp_le (by norm_num)
        _ = (3 * X) ^ 4 := by norm_cast
        _ = 81 * X ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
  have hmono2 :
      (∫ v : ℝ in S, ‖S_L v‖ ^ 2) ≤
        ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖S_L v‖ ^ 2 :=
    MeasureTheory.setIntegral_mono_set hS_L_int_win
      (Filter.Eventually.of_forall fun v ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ hS_sub h)
  have htrig := integral_Icc_norm_sq_trigPoly_le L' (fun ρ ↦ symSecondDiffKernel η ρ) (Real.log X)
  let N_nat : ℕ := Nat.ceil (T + 4)
  let N : ℤ := (N_nat : ℤ)
  have hN_ge : T + 4 ≤ (N : ℝ) := Nat.le_ceil (T + 4)
  have hcover_L' : ∀ ρ ∈ L', ∃ k ∈ Finset.Icc (-N) N,
      (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 := by
    intro ρ hρ
    have hρ_im : |ρ.im| ≤ T + 3 := (hL_mem ρ hρ).2
    refine ⟨⌊ρ.im⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
    · exact Int.le_floor.mpr (by push_cast; linarith [neg_abs_le ρ.im])
    · have h2 : ρ.im < ((N + 1 : ℤ) : ℝ) := by push_cast; linarith [le_abs_self ρ.im]
      have hlt := Int.floor_lt.mpr h2
      omega
  have h_inner_bound : ∀ ρ₁ ∈ L',
      (L'.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum ≤
        C_pair * Real.log (5 + |ρ₁.im|) :=
    fun _ hρ₁ ↦ pieceA_inner_pair_sum_le hC₀ L' hL_mem hL_cnt hρ₁
  let M : ℝ := 1 / η
  have hM_ge2 : 2 ≤ M := by dsimp [M]; rw [le_div_iff₀ hη_pos]; linarith
  have hM_leX : M ≤ X := by
    dsimp [M]; rw [div_le_iff₀ hη_pos]
    have h1 := mul_le_mul_of_nonneg_right hη1 hX_pos.le
    rw [one_div_mul_cancel hX_pos.ne'] at h1
    linarith
  let K₀_nat : ℕ := Nat.floor M + 2
  let K₀ : ℤ := (K₀_nat : ℤ)
  have hK₀_ge4 : 4 ≤ K₀ := by
    have hfl2 : (2 : ℕ) ≤ Nat.floor M := Nat.le_floor (by exact_mod_cast hM_ge2)
    dsimp [K₀, K₀_nat]; omega
  have hK₀_gt_M : M < (K₀ : ℝ) - 1 := by
    have h1 : M < (Nat.floor M : ℝ) + 1 := Nat.lt_floor_add_one M
    dsimp [K₀, K₀_nat]; push_cast; linarith
  have hK₀_le_M2 : (K₀ : ℝ) - 1 ≤ M + 1 := by
    have h1 : (Nat.floor M : ℝ) ≤ M := Nat.floor_le (by positivity)
    dsimp [K₀, K₀_nat]; push_cast; linarith
  have houter_split1 :
      (L'.map (fun ρ₁ ↦
          ‖symSecondDiffKernel η ρ₁‖ ^ 2 *
            (L'.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum)).sum ≤
        C_pair *
          (L'.map (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))).sum := by
    rw [← List.sum_map_mul_left]
    have h_list_le_mem : ∀ (L₀ : List ℂ) (f₁ f₂ : ℂ → ℝ),
        (∀ x ∈ L₀, f₁ x ≤ f₂ x) → (L₀.map f₁).sum ≤ (L₀.map f₂).sum := by
      intro L₀ f₁ f₂ hf
      induction L₀ with
      | nil => simp
      | cons a L₀ ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hf a (List.mem_cons_self ..))
            (ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
    refine h_list_le_mem L' _ _ fun ρ₁ hρ₁ ↦ ?_
    have hb := h_inner_bound ρ₁ hρ₁
    calc ‖symSecondDiffKernel η ρ₁‖ ^ 2 *
          (L'.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum
        ≤ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * (C_pair * Real.log (5 + |ρ₁.im|)) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ = C_pair * (‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|)) := by ring
  have houter_split2 :
      (L'.map (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))).sum ≤
        ∑ k ∈ Finset.Icc (-N) N,
          ((L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1)).map
            (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))).sum :=
    list_sum_map_le_sum_finset_filter L' (Finset.Icc (-N) N)
      (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))
      (fun ρ₁ _ ↦ mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith [abs_nonneg ρ₁.im])))
      (fun k ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1) hcover_L'
  let B_low : Finset ℤ := Finset.Icc (-(K₀ - 1)) (K₀ - 1)
  let B_hi_pos : Finset ℤ := Finset.Icc K₀ N
  let B_hi_neg : Finset ℤ := Finset.Icc (-N) (-K₀)
  let term_outer : ℤ → ℝ := fun k ↦
    ((L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1)).map
      (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))).sum
  have hterm_nn : ∀ k : ℤ, 0 ≤ term_outer k := by
    intro k
    dsimp [term_outer]
    have h_nonneg : ∀ (L₀ : List ℂ) (f : ℂ → ℝ), (∀ x ∈ L₀, 0 ≤ f x) → 0 ≤ (L₀.map f).sum := by
      intro L₀ f hf
      induction L₀ with
      | nil => simp
      | cons a L₀ ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (hf a (List.mem_cons_self ..))
            (ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
    refine h_nonneg _ _ fun ρ₁ _ ↦ ?_
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith [abs_nonneg ρ₁.im]))
  have hB_cover : Finset.Icc (-N) N ⊆ B_low ∪ (B_hi_pos ∪ B_hi_neg) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    simp only [Finset.mem_union, B_low, B_hi_pos, B_hi_neg, Finset.mem_Icc]
    omega
  have hsum_parts :
      ∑ k ∈ Finset.Icc (-N) N, term_outer k ≤
        (∑ k ∈ B_low, term_outer k) +
          ((∑ k ∈ B_hi_pos, term_outer k) + ∑ k ∈ B_hi_neg, term_outer k) := by
    have h1 : ∑ k ∈ Finset.Icc (-N) N, term_outer k ≤
        ∑ k ∈ (B_low ∪ (B_hi_pos ∪ B_hi_neg)), term_outer k :=
      Finset.sum_le_sum_of_subset_of_nonneg hB_cover fun k _ _ ↦ hterm_nn k
    have h2 : ∑ k ∈ (B_low ∪ (B_hi_pos ∪ B_hi_neg)), term_outer k ≤
        (∑ k ∈ B_low, term_outer k) + ∑ k ∈ (B_hi_pos ∪ B_hi_neg), term_outer k := by
      have hu := Finset.sum_union_inter (s₁ := B_low) (s₂ := B_hi_pos ∪ B_hi_neg) (f := term_outer)
      have hinter : 0 ≤ ∑ k ∈ (B_low ∩ (B_hi_pos ∪ B_hi_neg)), term_outer k :=
        Finset.sum_nonneg fun k _ ↦ hterm_nn k
      linarith
    have h3 : ∑ k ∈ (B_hi_pos ∪ B_hi_neg), term_outer k ≤
        (∑ k ∈ B_hi_pos, term_outer k) + ∑ k ∈ B_hi_neg, term_outer k := by
      have hu := Finset.sum_union_inter (s₁ := B_hi_pos) (s₂ := B_hi_neg) (f := term_outer)
      have hinter : 0 ≤ ∑ k ∈ (B_hi_pos ∩ B_hi_neg), term_outer k :=
        Finset.sum_nonneg fun k _ ↦ hterm_nn k
      linarith
    linarith
  have hlow_part :
      (∑ k ∈ B_low, term_outer k) ≤ 4096 * C₀ * η ^ 3 * (Real.log X) ^ 2 := by
    have hterm_low : ∀ k ∈ B_low, term_outer k ≤ 1024 * C₀ * η ^ 4 * (Real.log X) ^ 2 := by
      intro k hk
      dsimp [B_low] at hk
      rw [Finset.mem_Icc] at hk
      have hk_abs : |(k : ℝ)| ≤ M + 1 := by
        rw [abs_le]
        have h1 : (-(K₀ - 1) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have h2 : (k : ℝ) ≤ (K₀ - 1 : ℝ) := by exact_mod_cast hk.2
        constructor <;> linarith
      have h5k_le : 5 + |(k : ℝ)| ≤ X ^ 2 := by nlinarith
      have hlog5k : Real.log (5 + |(k : ℝ)|) ≤ 2 * Real.log X := by
        calc Real.log (5 + |(k : ℝ)|) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) h5k_le
          _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
      have hpt : ∀ ρ₁ ∈ L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1),
          ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|) ≤
            512 * η ^ 4 * Real.log X := by
        intro ρ₁ hρ₁
        have hmem := List.mem_filter.mp hρ₁
        have hk12 := of_decide_eq_true hmem.2
        have hρ₁_re : ρ₁.re = 1 / 2 := (hL_mem ρ₁ hmem.1).1
        have hker := norm_symSecondDiffKernel_le_min hη_pos hη2
          (by rw [hρ₁_re]) (by rw [hρ₁_re]; norm_num)
        have hker_sq : ‖symSecondDiffKernel η ρ₁‖ ^ 2 ≤ 256 * η ^ 4 := by
          have h1 : ‖symSecondDiffKernel η ρ₁‖ ≤ 16 * η ^ 2 := hker.trans (min_le_left _ _)
          calc ‖symSecondDiffKernel η ρ₁‖ ^ 2 ≤ (16 * η ^ 2) ^ 2 := by gcongr
            _ = 256 * η ^ 4 := by ring
        have him_abs : |ρ₁.im| ≤ M + 2 := by
          rw [abs_le]
          have h3 := abs_le.mp hk_abs
          constructor <;> linarith [hk12.1, hk12.2]
        have h5im_le : 5 + |ρ₁.im| ≤ X ^ 2 := by nlinarith
        have hlog5im : Real.log (5 + |ρ₁.im|) ≤ 2 * Real.log X := by
          calc Real.log (5 + |ρ₁.im|) ≤ Real.log (X ^ 2) :=
                Real.log_le_log (by positivity) h5im_le
            _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
        have hlog_nn : 0 ≤ Real.log (5 + |ρ₁.im|) := Real.log_nonneg (by linarith [abs_nonneg ρ₁.im])
        calc ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|)
            ≤ (256 * η ^ 4) * (2 * Real.log X) := by gcongr
          _ = 512 * η ^ 4 * Real.log X := by ring
      have hsum_k := list_sum_map_le_length_mul
        (L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1))
        (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))
        (512 * η ^ 4 * Real.log X) hpt
      have hlen_k :
          ((L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1)).length : ℝ) ≤
            2 * C₀ * Real.log X := by
        calc ((L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1)).length : ℝ)
            ≤ C₀ * Real.log (5 + |(k : ℝ)|) := hL_cnt k
          _ ≤ C₀ * (2 * Real.log X) := by gcongr
          _ = 2 * C₀ * Real.log X := by ring
      calc term_outer k
          ≤ ((L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1)).length : ℝ) *
              (512 * η ^ 4 * Real.log X) := hsum_k
        _ ≤ (2 * C₀ * Real.log X) * (512 * η ^ 4 * Real.log X) := by gcongr
        _ = 1024 * C₀ * η ^ 4 * (Real.log X) ^ 2 := by ring
    have hcard_le : (B_low.card : ℝ) ≤ 4 / η := by
      have hcard : B_low.card = (2 * (K₀ - 1) + 1).toNat := by
        dsimp [B_low]; rw [Int.card_Icc]; omega
      have hcard_r : (B_low.card : ℝ) = 2 * ((K₀ : ℝ) - 1) + 1 := by
        rw [hcard]
        have hnn : 0 ≤ 2 * (K₀ - 1) + 1 := by omega
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcard_r]
      calc 2 * ((K₀ : ℝ) - 1) + 1 ≤ 2 * (M + 1) + 1 := by linarith
        _ = 2 * M + 3 := by ring
        _ ≤ 4 * M := by linarith
        _ = 4 / η := by dsimp [M]; ring
    calc ∑ k ∈ B_low, term_outer k
        ≤ ∑ _k ∈ B_low, 1024 * C₀ * η ^ 4 * (Real.log X) ^ 2 := Finset.sum_le_sum hterm_low
      _ = (B_low.card : ℝ) * (1024 * C₀ * η ^ 4 * (Real.log X) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 / η) * (1024 * C₀ * η ^ 4 * (Real.log X) ^ 2) := by gcongr
      _ = 4096 * C₀ * η ^ 3 * (Real.log X) ^ 2 := by field_simp [hη_pos.ne']; ring
  have h_int_sum_log_sq_div4 : ∀ K₁ : ℤ, K₀ ≤ K₁ →
      (∑ k ∈ Finset.Icc K₀ K₁, (Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4) ≤
        16 * (Real.log X) ^ 2 * η ^ 3 :=
    fun _ _ ↦ pieceA_high_sum_le hX hη1 hη2 hK₀_ge4 hK₀_gt_M
  have hhi_pos_part :
      (∑ k ∈ B_hi_pos, term_outer k) ≤ 12800 * C₀ * η ^ 3 * (Real.log X) ^ 2 := by
    have hterm_pos : ∀ k ∈ B_hi_pos,
        term_outer k ≤ 800 * C₀ * ((Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4) := by
      intro k hk
      dsimp [B_hi_pos] at hk
      rw [Finset.mem_Icc] at hk
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK₀_ge4.trans hk.1
      have hk_pos : 0 < (k : ℝ) := by linarith
      have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_pos hk_pos
      have hpt : ∀ ρ₁ ∈ L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1),
          ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|) ≤
            800 * (Real.log (5 + (k : ℝ)) / (k : ℝ) ^ 4) := by
        intro ρ₁ hρ₁
        have hmem := List.mem_filter.mp hρ₁
        have hk12 := of_decide_eq_true hmem.2
        have hρ₁_re : ρ₁.re = 1 / 2 := (hL_mem ρ₁ hmem.1).1
        have hker := norm_symSecondDiffKernel_le_min hη_pos hη2
          (by rw [hρ₁_re]) (by rw [hρ₁_re]; norm_num)
        have hnorm_ge : (k : ℝ) ^ 2 ≤ ‖ρ₁‖ ^ 2 := by
          have h1 : (k : ℝ) ^ 2 ≤ ρ₁.im ^ 2 := pow_le_pow_left₀ hk_pos.le hk12.1 2
          rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
          exact h1.trans (le_add_of_nonneg_left (sq_nonneg ρ₁.re))
        have hker_le : ‖symSecondDiffKernel η ρ₁‖ ≤ 20 / (k : ℝ) ^ 2 :=
          hker.trans ((min_le_right _ _).trans
            (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hk_pos) hnorm_ge))
        have hker_sq : ‖symSecondDiffKernel η ρ₁‖ ^ 2 ≤ 400 / (k : ℝ) ^ 4 := by
          calc ‖symSecondDiffKernel η ρ₁‖ ^ 2 ≤ (20 / (k : ℝ) ^ 2) ^ 2 := by gcongr
            _ = 400 / (k : ℝ) ^ 4 := by ring
        have him_le : 5 + |ρ₁.im| ≤ (5 + (k : ℝ)) ^ 2 := by
          have h1 : 0 ≤ ρ₁.im := by linarith [hk12.1]
          rw [abs_of_nonneg h1]
          have h2 : 5 + ρ₁.im ≤ 5 + (k : ℝ) + 1 := by linarith [hk12.2]
          nlinarith only [hk4, h2]
        have hlog_le : Real.log (5 + |ρ₁.im|) ≤ 2 * Real.log (5 + (k : ℝ)) := by
          calc Real.log (5 + |ρ₁.im|) ≤ Real.log ((5 + (k : ℝ)) ^ 2) :=
                Real.log_le_log (by positivity) him_le
            _ = 2 * Real.log (5 + (k : ℝ)) := by rw [Real.log_pow]; norm_num
        have hlog_nn : 0 ≤ Real.log (5 + |ρ₁.im|) := Real.log_nonneg (by linarith [abs_nonneg ρ₁.im])
        calc ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|)
            ≤ (400 / (k : ℝ) ^ 4) * (2 * Real.log (5 + (k : ℝ))) := by gcongr
          _ = 800 * (Real.log (5 + (k : ℝ)) / (k : ℝ) ^ 4) := by ring
      have hsum_k := list_sum_map_le_length_mul
        (L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1))
        (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))
        (800 * (Real.log (5 + (k : ℝ)) / (k : ℝ) ^ 4)) hpt
      have hlen_k :
          ((L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1)).length : ℝ) ≤
            C₀ * Real.log (5 + (k : ℝ)) := by
        have h1 := hL_cnt k
        rw [hk_abs] at h1
        exact h1
      have hlog_nn : 0 ≤ Real.log (5 + (k : ℝ)) := Real.log_nonneg (by linarith)
      calc term_outer k
          ≤ ((L'.filter (fun ρ₁ ↦ (k : ℝ) ≤ ρ₁.im ∧ ρ₁.im < (k : ℝ) + 1)).length : ℝ) *
              (800 * (Real.log (5 + (k : ℝ)) / (k : ℝ) ^ 4)) := hsum_k
        _ ≤ (C₀ * Real.log (5 + (k : ℝ))) *
              (800 * (Real.log (5 + (k : ℝ)) / (k : ℝ) ^ 4)) := by gcongr
        _ = 800 * C₀ * ((Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4) := by ring
    by_cases hKN : K₀ ≤ N
    · calc ∑ k ∈ B_hi_pos, term_outer k
          ≤ ∑ k ∈ Finset.Icc K₀ N, 800 * C₀ * ((Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4) :=
            Finset.sum_le_sum hterm_pos
        _ = 800 * C₀ * ∑ k ∈ Finset.Icc K₀ N, (Real.log (5 + (k : ℝ))) ^ 2 / (k : ℝ) ^ 4 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 800 * C₀ * (16 * (Real.log X) ^ 2 * η ^ 3) := by gcongr; exact h_int_sum_log_sq_div4 N hKN
        _ = 12800 * C₀ * η ^ 3 * (Real.log X) ^ 2 := by ring
    · have hempty : B_hi_pos = ∅ := by dsimp [B_hi_pos]; rw [Finset.Icc_eq_empty_iff]; omega
      rw [hempty, Finset.sum_empty]
      positivity
  have hhi_neg_part :
      (∑ k ∈ B_hi_neg, term_outer k) ≤ 204800 * C₀ * η ^ 3 * (Real.log X) ^ 2 := by
    have himg : B_hi_neg = B_hi_pos.image Neg.neg := by
      ext k
      simp only [B_hi_neg, B_hi_pos, Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro hk; exact ⟨-k, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
    have hterm_neg : ∀ j ∈ B_hi_pos,
        term_outer (-j) ≤ 12800 * C₀ * ((Real.log (5 + (j : ℝ))) ^ 2 / (j : ℝ) ^ 4) := by
      intro j hj
      dsimp [B_hi_pos] at hj
      rw [Finset.mem_Icc] at hj
      have hj4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hK₀_ge4.trans hj.1
      have hj_pos : 0 < (j : ℝ) := by linarith
      have hj_abs : |((-j : ℤ) : ℝ)| = (j : ℝ) := by
        push_cast; rw [abs_neg, abs_of_pos hj_pos]
      have hpt : ∀ ρ₁ ∈ L'.filter (fun ρ₁ ↦ ((-j : ℤ) : ℝ) ≤ ρ₁.im ∧ ρ₁.im < ((-j : ℤ) : ℝ) + 1),
          ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|) ≤
            12800 * (Real.log (5 + (j : ℝ)) / (j : ℝ) ^ 4) := by
        intro ρ₁ hρ₁
        have hmem := List.mem_filter.mp hρ₁
        have hk12 := of_decide_eq_true hmem.2
        have hρ₁_re : ρ₁.re = 1 / 2 := (hL_mem ρ₁ hmem.1).1
        have hker := norm_symSecondDiffKernel_le_min hη_pos hη2
          (by rw [hρ₁_re]) (by rw [hρ₁_re]; norm_num)
        have him_neg : ρ₁.im < -(j : ℝ) + 1 := by have h := hk12.2; push_cast at h; exact h
        have him_lo : -(j : ℝ) ≤ ρ₁.im := by have h := hk12.1; push_cast at h; exact h
        have him_gt : (j : ℝ) / 2 ≤ -ρ₁.im := by linarith
        have hnorm_ge : (j : ℝ) ^ 2 / 4 ≤ ‖ρ₁‖ ^ 2 := by
          have h1 : ((j : ℝ) / 2) ^ 2 ≤ (-ρ₁.im) ^ 2 := pow_le_pow_left₀ (by positivity) him_gt 2
          rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
          have h2 : (j : ℝ) ^ 2 / 4 ≤ ρ₁.im ^ 2 := by linarith
          exact h2.trans (le_add_of_nonneg_left (sq_nonneg ρ₁.re))
        have hker_le : ‖symSecondDiffKernel η ρ₁‖ ≤ 80 / (j : ℝ) ^ 2 := by
          have h1 := hker.trans ((min_le_right _ _).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm_ge))
          calc ‖symSecondDiffKernel η ρ₁‖ ≤ 20 / ((j : ℝ) ^ 2 / 4) := h1
            _ = 80 / (j : ℝ) ^ 2 := by ring
        have hker_sq : ‖symSecondDiffKernel η ρ₁‖ ^ 2 ≤ 6400 / (j : ℝ) ^ 4 := by
          calc ‖symSecondDiffKernel η ρ₁‖ ^ 2 ≤ (80 / (j : ℝ) ^ 2) ^ 2 := by gcongr
            _ = 6400 / (j : ℝ) ^ 4 := by ring
        have him_abs : |ρ₁.im| ≤ (j : ℝ) := by rw [abs_le]; constructor <;> linarith
        have h5im_le : 5 + |ρ₁.im| ≤ (5 + (j : ℝ)) ^ 2 := by
          have h1 : 5 + |ρ₁.im| ≤ 5 + (j : ℝ) := by linarith
          nlinarith only [hj4, h1]
        have hlog_le : Real.log (5 + |ρ₁.im|) ≤ 2 * Real.log (5 + (j : ℝ)) := by
          calc Real.log (5 + |ρ₁.im|) ≤ Real.log ((5 + (j : ℝ)) ^ 2) :=
                Real.log_le_log (by positivity) h5im_le
            _ = 2 * Real.log (5 + (j : ℝ)) := by rw [Real.log_pow]; norm_num
        have hlog_nn : 0 ≤ Real.log (5 + |ρ₁.im|) := Real.log_nonneg (by linarith [abs_nonneg ρ₁.im])
        calc ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|)
            ≤ (6400 / (j : ℝ) ^ 4) * (2 * Real.log (5 + (j : ℝ))) := by gcongr
          _ = 12800 * (Real.log (5 + (j : ℝ)) / (j : ℝ) ^ 4) := by ring
      have hsum_k := list_sum_map_le_length_mul
        (L'.filter (fun ρ₁ ↦ ((-j : ℤ) : ℝ) ≤ ρ₁.im ∧ ρ₁.im < ((-j : ℤ) : ℝ) + 1))
        (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))
        (12800 * (Real.log (5 + (j : ℝ)) / (j : ℝ) ^ 4)) hpt
      have hlen_k :
          ((L'.filter (fun ρ₁ ↦ ((-j : ℤ) : ℝ) ≤ ρ₁.im ∧ ρ₁.im < ((-j : ℤ) : ℝ) + 1)).length : ℝ) ≤
            C₀ * Real.log (5 + (j : ℝ)) := by
        have h1 := hL_cnt (-j)
        rw [hj_abs] at h1
        exact h1
      have hlog_nn : 0 ≤ Real.log (5 + (j : ℝ)) := Real.log_nonneg (by linarith)
      calc term_outer (-j)
          ≤ ((L'.filter (fun ρ₁ ↦ ((-j : ℤ) : ℝ) ≤ ρ₁.im ∧ ρ₁.im < ((-j : ℤ) : ℝ) + 1)).length : ℝ) *
              (12800 * (Real.log (5 + (j : ℝ)) / (j : ℝ) ^ 4)) := hsum_k
        _ ≤ (C₀ * Real.log (5 + (j : ℝ))) *
              (12800 * (Real.log (5 + (j : ℝ)) / (j : ℝ) ^ 4)) := by gcongr
        _ = 12800 * C₀ * ((Real.log (5 + (j : ℝ))) ^ 2 / (j : ℝ) ^ 4) := by ring
    rw [himg, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    by_cases hKN : K₀ ≤ N
    · calc ∑ j ∈ B_hi_pos, term_outer (-j)
          ≤ ∑ j ∈ Finset.Icc K₀ N, 12800 * C₀ * ((Real.log (5 + (j : ℝ))) ^ 2 / (j : ℝ) ^ 4) :=
            Finset.sum_le_sum hterm_neg
        _ = 12800 * C₀ * ∑ j ∈ Finset.Icc K₀ N, (Real.log (5 + (j : ℝ))) ^ 2 / (j : ℝ) ^ 4 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 12800 * C₀ * (16 * (Real.log X) ^ 2 * η ^ 3) := by gcongr; exact h_int_sum_log_sq_div4 N hKN
        _ = 204800 * C₀ * η ^ 3 * (Real.log X) ^ 2 := by ring
    · have hempty : B_hi_pos = ∅ := by dsimp [B_hi_pos]; rw [Finset.Icc_eq_empty_iff]; omega
      rw [hempty, Finset.sum_empty]
      positivity
  have houter_total :
      (L'.map (fun ρ₁ ↦
          ‖symSecondDiffKernel η ρ₁‖ ^ 2 *
            (L'.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum)).sum ≤
        (4096 + 217600) * C_pair * C₀ * η ^ 3 * (Real.log X) ^ 2 := by
    have h1 : (L'.map (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))).sum ≤
        (4096 + 217600) * C₀ * η ^ 3 * (Real.log X) ^ 2 := by
      calc (L'.map (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))).sum
          ≤ ∑ k ∈ Finset.Icc (-N) N, term_outer k := houter_split2
        _ ≤ (∑ k ∈ B_low, term_outer k) +
              ((∑ k ∈ B_hi_pos, term_outer k) + ∑ k ∈ B_hi_neg, term_outer k) := hsum_parts
        _ ≤ 4096 * C₀ * η ^ 3 * (Real.log X) ^ 2 +
              (12800 * C₀ * η ^ 3 * (Real.log X) ^ 2 +
                204800 * C₀ * η ^ 3 * (Real.log X) ^ 2) :=
            add_le_add hlow_part (add_le_add hhi_pos_part hhi_neg_part)
        _ = (4096 + 217600) * C₀ * η ^ 3 * (Real.log X) ^ 2 := by ring
    calc (L'.map (fun ρ₁ ↦
            ‖symSecondDiffKernel η ρ₁‖ ^ 2 *
              (L'.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum)).sum
        ≤ C_pair *
            (L'.map (fun ρ₁ ↦ ‖symSecondDiffKernel η ρ₁‖ ^ 2 * Real.log (5 + |ρ₁.im|))).sum :=
          houter_split1
      _ ≤ C_pair * ((4096 + 217600) * C₀ * η ^ 3 * (Real.log X) ^ 2) := by gcongr
      _ = (4096 + 217600) * C_pair * C₀ * η ^ 3 * (Real.log X) ^ 2 := by ring
  calc (∫ v : ℝ in S, Real.exp v * ‖A_exp v‖ ^ 2)
      ≤ (81 * X ^ 4) * ∫ v : ℝ in S, ‖S_L v‖ ^ 2 := hmono1
    _ ≤ (81 * X ^ 4) * ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖S_L v‖ ^ 2 := by gcongr
    _ ≤ (81 * X ^ 4) * (Real.exp 4 * Real.sqrt Real.pi *
          (L'.map (fun ρ₁ ↦
            ‖symSecondDiffKernel η ρ₁‖ ^ 2 *
              (L'.map (fun ρ₂ ↦ Real.exp (-((ρ₁.im - ρ₂.im) ^ 2) / 4))).sum)).sum) := by gcongr
    _ ≤ (81 * X ^ 4) * (Real.exp 4 * Real.sqrt Real.pi *
          ((4096 + 217600) * C_pair * C₀ * η ^ 3 * (Real.log X) ^ 2)) := by gcongr
    _ = (81 * Real.exp 4 * Real.sqrt Real.pi * (4096 + 217600) * C_pair * C₀) *
          X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by ring

private lemma pieceB_quarter_line_L2_bound
    {C₁ X η T' : ℝ} (hC₁ : 0 < C₁) (hX : 100000 ≤ X) (hη1 : 1 / X ≤ η) (hη2 : η ≤ 1 / 2)
    (hT' : 0 < T')
    (hVert14 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hlog14_cont : ContinuousOn (fun t : ℝ ↦
      -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc (-T') T')) :
    (∫ v : ℝ in Set.Icc (Real.log X) (Real.log (3 * X)),
        Real.exp v *
          ‖(1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
              (((Real.exp v : ℝ) : ℂ) ^ (((1 / 4 : ℂ) + (y : ℂ) * Complex.I) + 1) *
                symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I))‖ ^ 2) ≤
      (81 * (Real.exp 4 / (2 * Real.pi)) * (2048 + 12800) * C₁ ^ 2) *
        X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hlogX_ge_two : 2 < Real.log X := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ X := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  let S : Set ℝ := Set.Icc (Real.log X) (Real.log (3 * X))
  have hS_sub : S ⊆ Set.Icc (Real.log X) (Real.log X + 2) := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    have hlog3 : Real.log 3 ≤ 2 := by
      have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hexp2 : (3 : ℝ) < Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      exact (Real.log_le_log (by norm_num) hexp2.le).trans_eq (Real.log_exp 2)
    have hlog3X : Real.log (3 * X) = Real.log 3 + Real.log X :=
      Real.log_mul (by norm_num) hX_pos.ne'
    linarith [hv.2]
  let g_q : ℝ → ℂ := Set.indicator (Set.Icc (-T') T') fun y ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
      symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)
  have hg_q_contOn : ContinuousOn (fun y : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
        symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc (-T') T') := by
    have hs_cont : Continuous (fun y : ℝ ↦ (1 / 4 : ℂ) + (y : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hker_cont : Continuous (fun y : ℝ ↦
        symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) :=
      (norm_symSecondDiffKernel_strip_le_and_diff hη_pos hη2).1.continuousOn.comp_continuous hs_cont
        fun y ↦ by simp
    exact hlog14_cont.mul hker_cont.continuousOn
  have hg_q1 : MeasureTheory.Integrable g_q :=
    hg_q_contOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hg_q2 : MeasureTheory.Integrable (fun t : ℝ ↦ ‖g_q t‖ ^ 2) := by
    have hsq_contOn : ContinuousOn (fun y : ℝ ↦
        ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) (Set.Icc (-T') T') :=
      (hg_q_contOn.norm).pow 2
    have heq : (fun t : ℝ ↦ ‖g_q t‖ ^ 2) = Set.indicator (Set.Icc (-T') T') (fun y : ℝ ↦
        ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) := by
      ext t
      by_cases ht : t ∈ Set.Icc (-T') T' <;> simp [g_q, ht]
    rw [heq]
    exact hsq_contOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  let Φ_q : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, g_q y * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))
  have hΦ_q_cont : Continuous Φ_q := by
    have hexp_norm : ∀ y v : ℝ, ‖Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))‖ = 1 := by
      intro y v
      have : Complex.I * (y : ℂ) * (v : ℂ) = ((y * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    refine continuous_const.mul (MeasureTheory.continuous_of_dominated (bound := fun y ↦ ‖g_q y‖)
      ?_ ?_ hg_q1.norm ?_)
    · intro v
      exact hg_q1.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
    · intro v
      refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [norm_mul, hexp_norm y v, mul_one]
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
  let B_exp : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
        (((Real.exp v : ℝ) : ℂ) ^ (((1 / 4 : ℂ) + (y : ℂ) * Complex.I) + 1) *
          symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I))
  have hB_exp_eq : ∀ v : ℝ, B_exp v = (((Real.exp v) ^ (5 / 4 : ℝ) : ℝ) : ℂ) * Φ_q v := by
    intro v
    dsimp [B_exp, Φ_q]
    rw [intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    have hcongr : (Set.indicator (Set.Icc (-T') T') fun y : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          (((Real.exp v : ℝ) : ℂ) ^ (((1 / 4 : ℂ) + (y : ℂ) * Complex.I) + 1) *
            symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I))) =
        fun y : ℝ ↦ (((Real.exp v) ^ (5 / 4 : ℝ) : ℝ) : ℂ) *
          (g_q y * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))) := by
      ext y
      by_cases hy : y ∈ Set.Icc (-T') T'
      · simp only [Set.indicator_of_mem hy, g_q]
        have hsplit := exp_cpow_vertical_split_aux v (1 / 4) y
        rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hsplit
        push_cast at hsplit ⊢
        rw [hsplit]
        ring
      · simp [Set.indicator_of_notMem hy, g_q]
    rw [hcongr, MeasureTheory.integral_const_mul]
    ring
  have hB_cont : Continuous B_exp := by
    have heq : B_exp = fun v : ℝ ↦ (((Real.exp v) ^ (5 / 4 : ℝ) : ℝ) : ℂ) * Φ_q v :=
      funext hB_exp_eq
    rw [heq]
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.rpow_const
      fun v ↦ Or.inl (Real.exp_pos v).ne')).mul hΦ_q_cont
  have hB_sq : ∀ v : ℝ, Real.exp v * ‖B_exp v‖ ^ 2 = (Real.exp v) ^ (7 / 2 : ℝ) * ‖Φ_q v‖ ^ 2 := by
    intro v
    rw [hB_exp_eq v, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos v).le _),
      ← Real.rpow_natCast ((Real.exp v) ^ (5 / 4 : ℝ)) 2,
      ← Real.rpow_mul (Real.exp_pos v).le, Nat.cast_ofNat]
    have hpow : Real.exp v * (Real.exp v) ^ ((5 / 4 : ℝ) * 2) = (Real.exp v) ^ (7 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (Real.exp v)]
      rw [← Real.rpow_add (Real.exp_pos v)]
      congr 1; norm_num
    rw [← mul_assoc, hpow]
  have hB_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ Real.exp v * ‖B_exp v‖ ^ 2) S :=
    (Real.continuous_exp.mul (hB_cont.norm.pow 2)).integrableOn_Icc
  have hΦq_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ (81 * X ^ 4) * ‖Φ_q v‖ ^ 2) S :=
    (continuous_const.mul (hΦ_q_cont.norm.pow 2)).integrableOn_Icc
  have hΦq_int_win : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖Φ_q v‖ ^ 2)
      (Set.Icc (Real.log X) (Real.log X + 2)) :=
    (hΦ_q_cont.norm.pow 2).integrableOn_Icc
  have hmono1 :
      (∫ v : ℝ in S, Real.exp v * ‖B_exp v‖ ^ 2) ≤ (81 * X ^ 4) * ∫ v : ℝ in S, ‖Φ_q v‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hB_int_S hΦq_int_S measurableSet_Icc fun v hv ↦ ?_
    rw [hB_sq v]
    have hv_exp_le : Real.exp v ≤ 3 * X := by
      simpa [Real.exp_log (by linarith : 0 < 3 * X)] using Real.exp_le_exp.mpr hv.2
    have hpow_le : (Real.exp v) ^ (7 / 2 : ℝ) ≤ 81 * X ^ 4 := by
      calc (Real.exp v) ^ (7 / 2 : ℝ) ≤ (3 * X) ^ (7 / 2 : ℝ) :=
            Real.rpow_le_rpow (Real.exp_pos v).le hv_exp_le (by norm_num)
        _ ≤ (3 * X) ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (3 * X) ^ 4 := by norm_cast
        _ = 81 * X ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
  have hmono2 :
      (∫ v : ℝ in S, ‖Φ_q v‖ ^ 2) ≤
        ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_q v‖ ^ 2 :=
    MeasureTheory.setIntegral_mono_set hΦq_int_win
      (Filter.Eventually.of_forall fun v ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦ hS_sub h)
  have hplanch := integral_Icc_norm_sq_fourier_le_gaussian hg_q1 hg_q2 (Real.log X)
  let M : ℝ := 1 / η
  have hM_ge2 : 2 ≤ M := by dsimp [M]; rw [le_div_iff₀ hη_pos]; linarith
  have hM_leX : M ≤ X := by
    dsimp [M]; rw [div_le_iff₀ hη_pos]
    have h1 := mul_le_mul_of_nonneg_right hη1 hX_pos.le
    rw [one_div_mul_cancel hX_pos.ne'] at h1
    linarith
  have hg_q_L2 :
      (∫ t : ℝ, ‖g_q t‖ ^ 2) ≤ (2048 + 12800) * C₁ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
    have hsplit := (MeasureTheory.integral_add_compl (s := Set.Icc (-M) M) measurableSet_Icc hg_q2).symm
    have hg_q_pw : ∀ t : ℝ,
        ‖g_q t‖ ≤ C₁ * Real.log (5 + |t|) *
          min (16 * η ^ 2) (20 / ‖(1 / 4 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2) := by
      intro t
      by_cases ht : t ∈ Set.Icc (-T') T'
      · simp only [g_q, Set.indicator_of_mem ht, norm_mul, norm_neg]
        have h1 := hVert14 t
        have h2 := norm_symSecondDiffKernel_quarter_le_min hη_pos hη2
          (s := (1 / 4 : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; norm_num)
        have hlog_nn : 0 ≤ Real.log (5 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      · simp only [g_q, Set.indicator_of_notMem ht, norm_zero]
        have : 0 ≤ Real.log (5 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
        have hmin : 0 ≤ min (16 * η ^ 2) (20 / ‖(1 / 4 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2) :=
          le_min (by positivity) (by positivity)
        positivity
    have h_low :
        (∫ t : ℝ in Set.Icc (-M) M, ‖g_q t‖ ^ 2) ≤ 2048 * C₁ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
      have hpw : ∀ t ∈ Set.Icc (-M) M,
          ‖g_q t‖ ^ 2 ≤ 1024 * C₁ ^ 2 * η ^ 4 * (Real.log X) ^ 2 := by
        intro t ht
        have ht_abs : |t| ≤ M := abs_le.mpr ht
        have h5t_le : 5 + |t| ≤ X ^ 2 := by nlinarith
        have hlog_bnd : Real.log (5 + |t|) ≤ 2 * Real.log X := by
          calc Real.log (5 + |t|) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) h5t_le
            _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
        have h1 : ‖g_q t‖ ≤ 32 * C₁ * η ^ 2 * Real.log X := by
          calc ‖g_q t‖
              ≤ C₁ * Real.log (5 + |t|) *
                  min (16 * η ^ 2) (20 / ‖(1 / 4 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2) := hg_q_pw t
            _ ≤ C₁ * (2 * Real.log X) * (16 * η ^ 2) := by
                have hmin := min_le_left (16 * η ^ 2)
                  (20 / ‖(1 / 4 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2)
                have hlog_nn : 0 ≤ Real.log (5 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
                exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_bnd hC₁.le) hmin
                  (le_min (by positivity) (by positivity)) (by positivity)
            _ = 32 * C₁ * η ^ 2 * Real.log X := by ring
        calc ‖g_q t‖ ^ 2 ≤ (32 * C₁ * η ^ 2 * Real.log X) ^ 2 := by gcongr
          _ = 1024 * C₁ ^ 2 * η ^ 4 * (Real.log X) ^ 2 := by ring
      have hvol : MeasureTheory.volume.real (Set.Icc (-M) M) = 2 * M := by
        rw [Real.volume_real_Icc_of_le (by linarith)]; ring
      have hconst_int :
          MeasureTheory.IntegrableOn (fun _ : ℝ ↦ 1024 * C₁ ^ 2 * η ^ 4 * (Real.log X) ^ 2)
            (Set.Icc (-M) M) :=
        MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)
      calc (∫ t : ℝ in Set.Icc (-M) M, ‖g_q t‖ ^ 2)
          ≤ ∫ _t : ℝ in Set.Icc (-M) M, (1024 * C₁ ^ 2 * η ^ 4 * (Real.log X) ^ 2) :=
            MeasureTheory.setIntegral_mono_on hg_q2.integrableOn hconst_int measurableSet_Icc hpw
        _ = (MeasureTheory.volume.real (Set.Icc (-M) M)) *
              (1024 * C₁ ^ 2 * η ^ 4 * (Real.log X) ^ 2) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        _ = (2 / η) * (1024 * C₁ ^ 2 * η ^ 4 * (Real.log X) ^ 2) := by
            rw [hvol]; dsimp [M]; ring
        _ = 2048 * C₁ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
            field_simp [hη_pos.ne']; ring
    have h_high_tail : ∀ t : ℝ, M < |t| →
        ‖g_q t‖ ^ 2 ≤ 6400 * C₁ ^ 2 * ((Real.log |t|) ^ 2 / |t| ^ 4) := by
      intro t ht
      have ht_ge2 : 2 ≤ |t| := by linarith
      have ht_pos : 0 < |t| := by linarith
      have h5t_le : 5 + |t| ≤ |t| ^ 4 := by
        have hsq : 4 ≤ |t| ^ 2 := by nlinarith
        have hcu : 4 * |t| ≤ |t| ^ 3 := by nlinarith
        have h4 : 4 * |t| ^ 2 ≤ |t| ^ 4 := by nlinarith
        nlinarith
      have hlog_bnd : Real.log (5 + |t|) ≤ 4 * Real.log |t| := by
        calc Real.log (5 + |t|) ≤ Real.log (|t| ^ 4) := Real.log_le_log (by positivity) h5t_le
          _ = 4 * Real.log |t| := by rw [Real.log_pow]; norm_num
      have hs_ge_abs : |t| ^ 2 ≤ ‖(1 / 4 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sq_abs]
        rw [sq]
        linarith
      have hker2 : min (16 * η ^ 2) (20 / ‖(1 / 4 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2) ≤
          20 / |t| ^ 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ht_pos) hs_ge_abs)
      have hg_t : ‖g_q t‖ ≤ 80 * C₁ * (Real.log |t| / |t| ^ 2) := by
        have hlog_nn : 0 ≤ Real.log (5 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
        have hlogt_nn : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
        calc ‖g_q t‖
            ≤ C₁ * Real.log (5 + |t|) *
                min (16 * η ^ 2) (20 / ‖(1 / 4 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2) := hg_q_pw t
          _ ≤ (C₁ * (4 * Real.log |t|)) * (20 / |t| ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_bnd hC₁.le) hker2
                (le_min (by positivity) (by positivity)) (by positivity)
          _ = 80 * C₁ * (Real.log |t| / |t| ^ 2) := by ring
      calc ‖g_q t‖ ^ 2 ≤ (80 * C₁ * (Real.log |t| / |t| ^ 2)) ^ 2 := by gcongr
        _ = 6400 * C₁ ^ 2 * ((Real.log |t|) ^ 2 / |t| ^ 4) := by ring
    obtain ⟨hIoi_int, hIoi_val⟩ := integral_Ioi_log_sq_div_pow_four_aux hM_ge2
    have hIoi_le :
        (∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4) ≤ (Real.log X) ^ 2 * η ^ 3 := by
      rw [hIoi_val]
      have hlogM_le : Real.log M ≤ Real.log X := Real.log_le_log (by linarith) hM_leX
      have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
      have hlogM_sq : (Real.log M) ^ 2 ≤ (Real.log X) ^ 2 := by gcongr
      have hlogM_le_sq : Real.log M ≤ (Real.log X) ^ 2 := by
        calc Real.log M ≤ Real.log X := hlogM_le
          _ = Real.log X * 1 := (mul_one _).symm
          _ ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_left (by linarith) hlogX_pos.le
          _ = (Real.log X) ^ 2 := (sq _).symm
      have h1_le_sq : (1 : ℝ) ≤ (Real.log X) ^ 2 := by
        have h1 : (1 : ℝ) ≤ Real.log X := by linarith
        nlinarith
      have hnum_le : 9 * (Real.log M) ^ 2 + 6 * Real.log M + 2 ≤ 27 * (Real.log X) ^ 2 := by linarith
      calc (9 * (Real.log M) ^ 2 + 6 * Real.log M + 2) / (27 * M ^ 3)
          ≤ (27 * (Real.log X) ^ 2) / (27 * M ^ 3) := by gcongr
        _ = (Real.log X) ^ 2 * (M⁻¹) ^ 3 := by
            rw [mul_div_mul_left _ _ (by norm_num : (27 : ℝ) ≠ 0), div_eq_mul_inv, inv_pow]
        _ = (Real.log X) ^ 2 * η ^ 3 := by dsimp [M]; rw [one_div, inv_inv]
    have h_Ioi : (∫ t : ℝ in Set.Ioi M, ‖g_q t‖ ^ 2) ≤ 6400 * C₁ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
      have hpw : ∀ t ∈ Set.Ioi M,
          ‖g_q t‖ ^ 2 ≤ 6400 * C₁ ^ 2 * ((Real.log t) ^ 2 / t ^ 4) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_abs : |t| = t := abs_of_pos (by linarith)
        simpa [ht_abs] using h_high_tail t (by rwa [ht_abs])
      calc (∫ t : ℝ in Set.Ioi M, ‖g_q t‖ ^ 2)
          ≤ ∫ t : ℝ in Set.Ioi M, 6400 * C₁ ^ 2 * ((Real.log t) ^ 2 / t ^ 4) :=
            MeasureTheory.setIntegral_mono_on hg_q2.integrableOn (hIoi_int.const_mul _)
              measurableSet_Ioi hpw
        _ = 6400 * C₁ ^ 2 * ∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4 :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ 6400 * C₁ ^ 2 * ((Real.log X) ^ 2 * η ^ 3) := by gcongr
        _ = 6400 * C₁ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by ring
    have h_Iio : (∫ t : ℝ in Set.Iio (-M), ‖g_q t‖ ^ 2) ≤ 6400 * C₁ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
      have himg_neg : Neg.neg '' Set.Ioi M = Set.Iio (-M) := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨u, hu, rfl⟩; linarith
        · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
      have hcov_neg :
          (∫ t : ℝ in Set.Iio (-M), ‖g_q t‖ ^ 2) = ∫ t : ℝ in Set.Ioi M, ‖g_q (-t)‖ ^ 2 := by
        rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp
      have hpw : ∀ t ∈ Set.Ioi M,
          ‖g_q (-t)‖ ^ 2 ≤ 6400 * C₁ ^ 2 * ((Real.log t) ^ 2 / t ^ 4) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (by linarith)]
        simpa [ht_abs] using h_high_tail (-t) (by rwa [ht_abs])
      rw [hcov_neg]
      calc (∫ t : ℝ in Set.Ioi M, ‖g_q (-t)‖ ^ 2)
          ≤ ∫ t : ℝ in Set.Ioi M, 6400 * C₁ ^ 2 * ((Real.log t) ^ 2 / t ^ 4) :=
            MeasureTheory.setIntegral_mono_on hg_q2.comp_neg.integrableOn (hIoi_int.const_mul _)
              measurableSet_Ioi hpw
        _ = 6400 * C₁ ^ 2 * ∫ t : ℝ in Set.Ioi M, (Real.log t) ^ 2 / t ^ 4 :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ 6400 * C₁ ^ 2 * ((Real.log X) ^ 2 * η ^ 3) := by gcongr
        _ = 6400 * C₁ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by ring
    have hcompl_eq : (Set.Icc (-M) M)ᶜ = Set.Iio (-M) ∪ Set.Ioi M := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
      constructor
      · intro h; by_cases ht : -M ≤ t; exact Or.inr (h ht); exact Or.inl (not_le.mp ht)
      · rintro (h | h) ht; linarith; exact h
    have hdisj : Disjoint (Set.Iio (-M)) (Set.Ioi M) := by
      rw [Set.disjoint_left]; intro t ht1 ht2
      rw [Set.mem_Iio] at ht1; rw [Set.mem_Ioi] at ht2; linarith
    have h_high : (∫ t : ℝ in (Set.Icc (-M) M)ᶜ, ‖g_q t‖ ^ 2) ≤
        12800 * C₁ ^ 2 * η ^ 3 * (Real.log X) ^ 2 := by
      rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hg_q2.integrableOn hg_q2.integrableOn]
      linarith
    rw [hsplit]
    linarith
  calc (∫ v : ℝ in S, Real.exp v * ‖B_exp v‖ ^ 2)
      ≤ (81 * X ^ 4) * ∫ v : ℝ in S, ‖Φ_q v‖ ^ 2 := hmono1
    _ ≤ (81 * X ^ 4) * ∫ v : ℝ in Set.Icc (Real.log X) (Real.log X + 2), ‖Φ_q v‖ ^ 2 := by gcongr
    _ ≤ (81 * X ^ 4) * ((Real.exp 4 / (2 * Real.pi)) * ∫ t : ℝ, ‖g_q t‖ ^ 2) := by gcongr
    _ ≤ (81 * X ^ 4) * ((Real.exp 4 / (2 * Real.pi)) *
          ((2048 + 12800) * C₁ ^ 2 * η ^ 3 * (Real.log X) ^ 2)) := by gcongr
    _ = (81 * (Real.exp 4 / (2 * Real.pi)) * (2048 + 12800) * C₁ ^ 2) *
          X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by ring

private lemma pieceC_horiz_tail_pointwise
    {C₁ X η T' u : ℝ} (hC₁ : 0 < C₁) (hX : 100000 ≤ X) (hη0 : 0 < η) (hη2 : η ≤ 1 / 2)
    (hT' : X ^ 4 ≤ T') (hu1 : X ≤ u) (hu2 : u ≤ 3 * X)
    (hVert2 : ∀ t : ℝ,
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₁ * Real.log (5 + |t|))
    (hHoriz : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 →
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + X ^ 4)) ^ 2 ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
        C₁ * (Real.log (6 + X ^ 4)) ^ 2)
    (hF₂_int : MeasureTheory.Integrable (fun t : ℝ ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
          symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I)))) :
    ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ x : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (T' : ℂ) * Complex.I)) *
            ((u : ℂ) ^ (((x : ℂ) + (T' : ℂ) * Complex.I) + 1) *
              symSecondDiffKernel η ((x : ℂ) + (T' : ℂ) * Complex.I))) -
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ x : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
            ((u : ℂ) ^ (((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I) + 1) *
              symSecondDiffKernel η ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I))) +
        (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
              symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
      120000 * C₁ := by
  have hX_pos : 0 < X := by linarith
  have hu_pos : 0 < u := by linarith
  have hT'_pos : 0 < T' := lt_of_lt_of_le (by positivity : (0 : ℝ) < X ^ 4) hT'
  have hlog6T_sq : (Real.log (6 + X ^ 4)) ^ 2 ≤ 28 * X ^ 4 := by
    have h6T_pos : 0 < 6 + X ^ 4 := by positivity
    have h1 : Real.log (6 + X ^ 4) ≤ 2 * Real.sqrt (6 + X ^ 4) := by
      have hl : Real.log (6 + X ^ 4) = 2 * Real.log (Real.sqrt (6 + X ^ 4)) := by
        rw [Real.log_sqrt h6T_pos.le]; ring
      have h2 : Real.log (Real.sqrt (6 + X ^ 4)) ≤ Real.sqrt (6 + X ^ 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h6T_pos)
      linarith
    have hX4 : 6 ≤ X ^ 4 := by
      have h2 : 2 ≤ X := by linarith
      have hsq : 4 ≤ X ^ 2 := by nlinarith only [h2]
      nlinarith only [hsq]
    have hlog_nn : 0 ≤ Real.log (6 + X ^ 4) := Real.log_nonneg (by linarith)
    calc (Real.log (6 + X ^ 4)) ^ 2 ≤ (2 * Real.sqrt (6 + X ^ 4)) ^ 2 := by gcongr
      _ = 4 * (Real.sqrt (6 + X ^ 4)) ^ 2 := by ring
      _ = 4 * (6 + X ^ 4) := by rw [Real.sq_sqrt h6T_pos.le]
      _ ≤ 4 * (7 * X ^ 4) := by linarith
      _ = 28 * X ^ 4 := by ring
  have h_edge : ∀ s_im : ℝ, |s_im| = T' →
      (∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 →
        ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
          C₁ * (Real.log (6 + X ^ 4)) ^ 2) →
      ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ x : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (s_im : ℂ) * Complex.I)) *
            ((u : ℂ) ^ (((x : ℂ) + (s_im : ℂ) * Complex.I) + 1) *
              symSecondDiffKernel η ((x : ℂ) + (s_im : ℂ) * Complex.I))‖ ≤ 10000 * C₁ := by
    intro s_im hs_im hld
    have hnorm_pre : ‖(1 / (2 * (Real.pi : ℂ) * Complex.I))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h_int_bnd :
        ‖∫ x : ℝ in (1 / 4 : ℝ)..2,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (s_im : ℂ) * Complex.I)) *
              ((u : ℂ) ^ (((x : ℂ) + (s_im : ℂ) * Complex.I) + 1) *
                symSecondDiffKernel η ((x : ℂ) + (s_im : ℂ) * Complex.I))‖ ≤
          (7 / 4 : ℝ) * (C₁ * (28 * X ^ 4) * (27 * X ^ 3) * (800 / X ^ 8)) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := C₁ * (28 * X ^ 4) * (27 * X ^ 3) * (800 / X ^ 8)) fun x hx ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by norm_num)] at hx
        have hx1 : 1 / 4 ≤ x := hx.1.le
        have hx2 : x ≤ 2 := hx.2
        rw [norm_mul, norm_neg]
        have h1 : ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
            C₁ * (28 * X ^ 4) :=
          (hld x hx1 hx2).trans (mul_le_mul_of_nonneg_left hlog6T_sq hC₁.le)
        have hK_u : ‖(u : ℂ) ^ (((x : ℂ) + (s_im : ℂ) * Complex.I) + 1) *
              symSecondDiffKernel η ((x : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤
            (27 * X ^ 3) * (800 / X ^ 8) := by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
          have hre : (((x : ℂ) + (s_im : ℂ) * Complex.I) + 1).re = x + 1 := by simp
          rw [hre]
          have hu_pow : u ^ (x + 1) ≤ 27 * X ^ 3 := by
            calc u ^ (x + 1) ≤ (3 * X) ^ (x + 1) := Real.rpow_le_rpow hu_pos.le hu2 (by linarith)
              _ ≤ (3 * X) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = (3 * X) ^ 3 := by norm_cast
              _ = 27 * X ^ 3 := by ring
          have hker := (norm_symSecondDiffKernel_strip_le_and_diff hη0 hη2).2
            ((x : ℂ) + (s_im : ℂ) * Complex.I) (by simp; linarith) (by simp; exact hx2)
          have him : ((x : ℂ) + (s_im : ℂ) * Complex.I).im = s_im := by simp
          rw [him, hs_im] at hker
          have hker' : ‖symSecondDiffKernel η ((x : ℂ) + (s_im : ℂ) * Complex.I)‖ ≤ 800 / X ^ 8 := by
            refine hker.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
            have hT'X4 : X ^ 4 ≤ 1 + T' := by linarith
            calc X ^ 8 = (X ^ 4) ^ 2 := by ring
              _ ≤ (1 + T') ^ 2 := by gcongr
          exact mul_le_mul hu_pow hker' (norm_nonneg _) (by positivity)
        calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (s_im : ℂ) * Complex.I)‖ *
              ‖(u : ℂ) ^ (((x : ℂ) + (s_im : ℂ) * Complex.I) + 1) *
                symSecondDiffKernel η ((x : ℂ) + (s_im : ℂ) * Complex.I)‖
            ≤ (C₁ * (28 * X ^ 4)) * ((27 * X ^ 3) * (800 / X ^ 8)) :=
              mul_le_mul h1 hK_u (norm_nonneg _) (by positivity)
          _ = C₁ * (28 * X ^ 4) * (27 * X ^ 3) * (800 / X ^ 8) := by ring
      · rw [show |(2 : ℝ) - 1 / 4| = 7 / 4 by norm_num]; ring
    rw [norm_mul, hnorm_pre]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    have h28X : (28 : ℝ) * X ^ 4 * (27 * X ^ 3) * (800 / X ^ 8) ≤ 21600 := by
      have h28 : 28 ≤ X := by linarith
      calc (28 : ℝ) * X ^ 4 * (27 * X ^ 3) * (800 / X ^ 8)
          = 21600 * (28 / X) := by field_simp [hX_pos.ne']; ring
        _ ≤ 21600 * 1 := by gcongr; rw [div_le_one hX_pos]; exact h28
        _ = 21600 := by ring
    calc (1 / (2 * Real.pi)) * ‖∫ x : ℝ in (1 / 4 : ℝ)..2,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (s_im : ℂ) * Complex.I)) *
            ((u : ℂ) ^ (((x : ℂ) + (s_im : ℂ) * Complex.I) + 1) *
              symSecondDiffKernel η ((x : ℂ) + (s_im : ℂ) * Complex.I))‖
        ≤ (1 / 6) * ((7 / 4 : ℝ) * (C₁ * (28 * X ^ 4) * (27 * X ^ 3) * (800 / X ^ 8))) :=
          mul_le_mul hdiv_pi h_int_bnd (norm_nonneg _) (by positivity)
      _ = C₁ * (7 / 24 * (28 * X ^ 4 * (27 * X ^ 3) * (800 / X ^ 8))) := by ring
      _ ≤ C₁ * (7 / 24 * 21600) := by gcongr
      _ ≤ 10000 * C₁ := by linarith
  have h_top := h_edge T' (abs_of_pos hT'_pos) fun x hx1 hx2 ↦ (hHoriz x hx1 hx2).1
  have h_bot := h_edge (-T') (by rw [abs_neg, abs_of_pos hT'_pos])
    fun x hx1 hx2 ↦ (hHoriz x hx1 hx2).2
  have h_tail :
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
              symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 100000 * C₁ := by
    have hnorm_pre : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have h_integrand_bnd : ∀ t : ℝ,
        ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
              symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          (172800 * C₁ * X ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
      intro t
      have h1t_pos : 0 < 1 + |t| := by positivity
      rw [norm_mul, norm_mul, norm_neg]
      have hld := (hVert2 t).trans
        (mul_le_mul_of_nonneg_left (real_log_add_five_le_eight_rpow |t| (abs_nonneg t)) hC₁.le)
      have hu_pow : ‖(u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ ≤ 27 * X ^ 3 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : (((2 : ℂ) + (t : ℂ) * Complex.I) + 1).re = 3 := by simp; norm_num
        rw [hre]
        calc u ^ (3 : ℝ) ≤ (3 * X) ^ (3 : ℝ) := Real.rpow_le_rpow hu_pos.le hu2 (by norm_num)
          _ = (3 * X) ^ 3 := by norm_cast
          _ = 27 * X ^ 3 := by ring
      have hker := (norm_symSecondDiffKernel_strip_le_and_diff hη0 hη2).2
        ((2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp)
      have him : ((2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [him] at hker
      have hker' : ‖symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          800 * (1 + |t|) ^ (-2 : ℝ) := by
        rwa [Real.rpow_neg h1t_pos.le, Real.rpow_two, ← div_eq_mul_inv]
      calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
            (‖(u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ *
              ‖symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I)‖)
          ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) *
              ((27 * X ^ 3) * (800 * (1 + |t|) ^ (-2 : ℝ))) :=
            mul_le_mul hld (mul_le_mul hu_pow hker' (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = (172800 * C₁ * X ^ 3) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
        _ = (172800 * C₁ * X ^ 3) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add h1t_pos]; norm_num
    obtain ⟨hIoi74_int, hIoi74_val⟩ := integral_Ioi_one_add_rpow_neg_seven_fourths hT'_pos.le
    have hIoi_rpow_le : (∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ))) ≤ (4 / 3 : ℝ) * X ^ (-3 : ℝ) := by
      rw [hIoi74_val]
      have h1T' : X ^ 4 ≤ 1 + T' := by linarith
      have hpow_le : (1 + T') ^ (-(3 / 4 : ℝ)) ≤ (X ^ 4) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1T' (by norm_num)
      have hX_pow : (X ^ 4) ^ (-(3 / 4 : ℝ)) = X ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast X 4, ← Real.rpow_mul hX_pos.le, Nat.cast_ofNat]
        congr 1; norm_num
      rw [hX_pow] at hpow_le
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
    have hXX : X ^ 3 * X ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_natCast X 3, Nat.cast_ofNat, ← Real.rpow_add hX_pos]; norm_num
    have h_Ioi_tail :
        ‖∫ t : ℝ in Set.Ioi T',
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
                symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 230400 * C₁ := by
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
                symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
            (172800 * C₁ * X ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_pos : 0 < t := hT'_pos.trans ht
        simpa [abs_of_pos ht_pos] using h_integrand_bnd t
      calc ‖∫ t : ℝ in Set.Ioi T', _‖
          ≤ ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
                    symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ in Set.Ioi T', (172800 * C₁ * X ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (172800 * C₁ * X ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (172800 * C₁ * X ^ 3) * ((4 / 3 : ℝ) * X ^ (-3 : ℝ)) := by gcongr
        _ = 230400 * C₁ * (X ^ 3 * X ^ (-3 : ℝ)) := by ring
        _ = 230400 * C₁ := by rw [hXX, mul_one]
    have h_Iio_tail :
        ‖∫ t : ℝ in Set.Iio (-T'),
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
                symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 230400 * C₁ := by
      have himg_neg : Neg.neg '' Set.Ioi T' = Set.Iio (-T') := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨v, hv, rfl⟩; linarith
        · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
      have hcov_neg :
          (∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
                    symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I))‖) =
            ∫ t : ℝ in Set.Ioi T',
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
                  ((u : ℂ) ^ (((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) + 1) *
                    symSecondDiffKernel η ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))‖ := by
        rw [← himg_neg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp
      have hpw : ∀ t ∈ Set.Ioi T',
          ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) *
              ((u : ℂ) ^ (((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) + 1) *
                symSecondDiffKernel η ((2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))‖ ≤
            (172800 * C₁ * X ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) := by
        intro t ht
        rw [Set.mem_Ioi] at ht
        have ht_abs : |-t| = t := by rw [abs_neg, abs_of_pos (hT'_pos.trans ht)]
        simpa [ht_abs] using h_integrand_bnd (-t)
      calc ‖∫ t : ℝ in Set.Iio (-T'), _‖
          ≤ ∫ t : ℝ in Set.Iio (-T'),
              ‖(-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                  ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
                    symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ t : ℝ in Set.Ioi T', _ := hcov_neg
        _ ≤ ∫ t : ℝ in Set.Ioi T', (172800 * C₁ * X ^ 3) * (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.setIntegral_mono_on hF₂_int.norm.comp_neg.integrableOn
              (hIoi74_int.const_mul _) measurableSet_Ioi hpw
        _ = (172800 * C₁ * X ^ 3) * ∫ t : ℝ in Set.Ioi T', (1 + t) ^ (-(7 / 4 : ℝ)) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (172800 * C₁ * X ^ 3) * ((4 / 3 : ℝ) * X ^ (-3 : ℝ)) := by gcongr
        _ = 230400 * C₁ * (X ^ 3 * X ^ (-3 : ℝ)) := by ring
        _ = 230400 * C₁ := by rw [hXX, mul_one]
    have h_total_tail :
        ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              ((u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
                symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 460800 * C₁ := by
      rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hF₂_int.integrableOn hF₂_int.integrableOn]
      exact (norm_add_le _ _).trans (by linarith)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    rw [norm_mul, hnorm_pre]
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ in (Set.Icc (-T') T')ᶜ, _‖
        ≤ (1 / 6) * (460800 * C₁) := mul_le_mul hdiv_pi h_total_tail (norm_nonneg _) (by positivity)
      _ ≤ 100000 * C₁ := by linarith
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  linarith [h_top, h_bot, h_tail]

/-- **T44C.4 (Sharp `O(X^4 η^3 (log X)^2)` Second-Difference $L^2$ Moment Under RH)**:
Combines the rectangle residue shift `hShift` (`T44A.4`), the quarter-line factorization `hFact`
(`T44B.1`), `integral_Icc_norm_sq_fourier_le_gaussian` (on `Re s = 1/4`), and
`integral_Icc_norm_sq_trigPoly_le` (on `Re s = 1/2`), saving two full factors of `log X`! -/
theorem exists_symSecondDiff_sharp_L2_of_rh_factorization
    (hShift : ∀ {f G K : ℂ → ℂ} {L : List ℂ} {T' : ℝ},
      0 < T' →
      Differentiable ℂ G →
      (∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -T' ≤ w.im → w.im ≤ T' → G w ≠ 0) →
      (∀ w : ℂ, f w = G w * (L.map (fun ρ ↦ w - ρ)).prod) →
      (∀ ρ ∈ L, ρ.re = 1 / 2 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T') →
      DifferentiableOn ℂ K (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') →
      (1 / (2 * Real.pi) : ℂ) *
          (∫ y : ℝ in (-T')..T',
            (-logDeriv f ((2 : ℂ) + (y : ℂ) * Complex.I)) *
              K ((2 : ℂ) + (y : ℂ) * Complex.I)) =
        -((L.filter (fun ρ ↦ |ρ.im| < T')).map K).sum +
          (1 / (2 * Real.pi) : ℂ) *
            (∫ y : ℝ in (-T')..T',
              (-logDeriv f ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
                K ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) +
          (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (∫ x : ℝ in (1 / 4 : ℝ)..2,
              (-logDeriv f ((x : ℂ) + (T' : ℂ) * Complex.I)) *
                K ((x : ℂ) + (T' : ℂ) * Complex.I)) -
          (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (∫ x : ℝ in (1 / 4 : ℝ)..2,
              (-logDeriv f ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
                K ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)))
    (hFact : RiemannHypothesis →
      ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
        (∀ t : ℝ,
          ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C₁ * Real.log (5 + |t|) ∧
          ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C₁ * Real.log (5 + |t|)) ∧
        (∀ T : ℝ, 2 ≤ T →
          ∃ (L : List ℂ) (T' : ℝ) (G : ℂ → ℂ),
            T ≤ T' ∧ T' ≤ T + 1 ∧
            Differentiable ℂ G ∧
            (∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -(T + 1) ≤ w.im → w.im ≤ T + 1 → G w ≠ 0) ∧
            (∀ w : ℂ, entireL (1 : DirichletCharacter ℂ 1) w = G w * (L.map (fun ρ ↦ w - ρ)).prod) ∧
            (∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 3 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T') ∧
            (∀ k : ℤ,
              ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
                C₀ * Real.log (5 + |(k : ℝ)|)) ∧
            (∀ x : ℝ, 1 / 4 ≤ x → x ≤ 2 →
              ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (T' : ℂ) * Complex.I)‖ ≤
                C₁ * (Real.log (6 + T)) ^ 2 ∧
              ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1))
                  ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)‖ ≤
                C₁ * (Real.log (6 + T)) ^ 2)))
    (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hVert, hDecomp⟩ := hFact hRH
  let C_pair : ℝ := 18 * Real.exp 4 * Real.exp 1 * C₀
  let K_A : ℝ := 81 * Real.exp 4 * Real.sqrt Real.pi * (4096 + 217600) * C_pair * C₀
  let K_B : ℝ := 81 * (Real.exp 4 / (2 * Real.pi)) * (2048 + 12800) * C₁ ^ 2
  let K_C : ℝ := 6 * (120000 * C₁) ^ 2
  let K_total : ℝ := 3 * K_A + 3 * K_B + 3 * K_C
  have hK_pos : 0 < K_total := by positivity
  refine ⟨K_total, hK_pos, fun X η hX hη1 hη2 ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hlogX_ge_two : 2 < Real.log X := by
    have h2_16 : (2 : ℝ) ^ 16 ≤ X := by norm_num at *; linarith
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog_pow : (16 : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) h2_16
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  let T : ℝ := X ^ 4
  have hT_ge2 : 2 ≤ T := by
    dsimp [T]
    have h2X : 2 ≤ X := by linarith
    have h4X2 : 4 ≤ X ^ 2 := by nlinarith
    nlinarith
  obtain ⟨L, T', G, hT_le, hT'_le, hG_diff, hG_nz, hProd, hL_mem, hL_cnt, hHoriz⟩ :=
    hDecomp T hT_ge2
  have hT'_pos : 0 < T' := by
    have : 2 ≤ T' := hT_ge2.trans hT_le
    linarith
  have hG_nz' : ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 2 → -T' ≤ w.im → w.im ≤ T' → G w ≠ 0 :=
    fun w hw1 hw2 hw3 hw4 ↦ hG_nz w hw1 hw2 (by linarith) (by linarith)
  have hL_mem' : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ ρ.im ≠ T' ∧ ρ.im ≠ -T' :=
    fun ρ hρ ↦ ⟨(hL_mem ρ hρ).1, (hL_mem ρ hρ).2.2.1, (hL_mem ρ hρ).2.2.2⟩
  let K_fn : ℝ → ℂ → ℂ := fun u s ↦ (u : ℂ) ^ (s + 1) * symSecondDiffKernel η s
  have hK_diff : ∀ u : ℝ, 0 < u →
      DifferentiableOn ℂ (K_fn u) (Set.uIcc (1 / 4 : ℝ) 2 ×ℂ Set.uIcc (-T') T') := by
    intro u hu
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hpow : Differentiable ℂ (fun s : ℂ ↦ (u : ℂ) ^ (s + 1)) :=
      Differentiable.const_cpow (differentiable_id.add_const 1) (Or.inl hu_ne)
    have hker := (norm_symSecondDiffKernel_strip_le_and_diff hη_pos hη2).1
    refine hpow.differentiableOn.mul (hker.mono fun s hs ↦ ?_)
    have hre : s.re ∈ Set.uIcc (1 / 4 : ℝ) 2 := hs.1
    rw [Set.uIcc_of_le (by norm_num)] at hre
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hre.1
  have hlog_re2_cont :
      Continuous (fun t : ℝ ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1))
        ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hld_eq : logDeriv (entireL (1 : DirichletCharacter ℂ 1)) =
        fun s ↦ deriv (entireL (1 : DirichletCharacter ℂ 1)) s /
          entireL (1 : DirichletCharacter ℂ 1) s := by
      ext s; exact logDeriv_apply _ s
    have hld_cont : ContinuousOn (fun s ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s)
        {s : ℂ | 1 / 2 < s.re} := by
      rw [hld_eq]
      exact ((analyticOnNhd_entireL 1 _).deriv.div (analyticOnNhd_entireL 1 _)
        fun _ hs ↦ entireL_one_ne_zero_of_rh hRH hs).differentiableOn.continuousOn.neg
    exact hld_cont.comp_continuous hs_cont fun t ↦ by simp; norm_num
  have hlog_re14_cont :
      ContinuousOn (fun t : ℝ ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1))
        ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) (Set.Icc (-T') T') := by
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
    refine mul_ne_zero (hG_nz' w (by simp [w]) (by simp [w]; norm_num) (by simp [w]; linarith [ht.1])
      (by simp [w]; linarith [ht.2])) (list_prod_sub_ne_zero L w fun ρ hρ h0 ↦ ?_)
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
    have hre := congr_arg Complex.re h0
    simp only [w, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.zero_re, hρ_re] at hre
    norm_num at hre
  have hint_rpow74 : MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) := by
    have h := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ)
      (r := (7 / 4 : ℝ)) (by simp; norm_num)
    simpa [Real.norm_eq_abs] using h
  have hsp_re2_int : ∀ y : ℝ, 1 ≤ y →
      MeasureTheory.Integrable (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    intro y hy
    have hy_pos : 0 < y := by linarith
    have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hs_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := fun t h0 ↦ by
      have := congr_arg Complex.re h0; simp at this
    have hs1_ne : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * Complex.I) + 1 ≠ 0 := fun t h0 ↦ by
      have := congr_arg Complex.re h0; simp at this; norm_num at this
    have hpow_cont : Continuous (fun t : ℝ ↦ (y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      Continuous.const_cpow (hs_cont.add continuous_const)
        (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))
    have hden_cont : Continuous (fun t : ℝ ↦
        ((2 : ℂ) + (t : ℂ) * Complex.I) * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      hs_cont.mul (hs_cont.add continuous_const)
    have hcont : Continuous (fun t : ℝ ↦
        smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      hlog_re2_cont.mul (hpow_cont.div₀ hden_cont fun t ↦ mul_ne_zero (hs_ne t) (hs1_ne t))
    refine (hint_rpow74.const_mul (16 * C₁ * y ^ 3)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [smoothedPerronIntegrand]
    rw [norm_mul, norm_neg, norm_div]
    have hld := (hVert t).2
    have hlog_bnd : Real.log (5 + |t|) ≤ 8 * (1 + |t|) ^ (1 / 4 : ℝ) :=
      real_log_add_five_le_eight_rpow |t| (abs_nonneg t)
    have hnum_norm : ‖(y : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)‖ = y ^ 3 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      have hre : (((2 : ℂ) + (t : ℂ) * Complex.I) + 1).re = 3 := by simp; norm_num
      rw [hre]
      norm_cast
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
        simp
        norm_num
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
  let g₂ : ℝ → ℂ := fun t ↦
    (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I)
  have hg₂_cont : Continuous g₂ := by
    have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hker_cont : Continuous (fun t : ℝ ↦ symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I)) :=
      (norm_symSecondDiffKernel_strip_le_and_diff hη_pos hη2).1.continuousOn.comp_continuous hs_cont
        fun t ↦ by simp
    exact hlog_re2_cont.mul hker_cont
  have hg₂_bound : ∀ t : ℝ, ‖g₂ t‖ ≤ (6400 * C₁) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
    intro t
    have h1t_pos : 0 < 1 + |t| := by positivity
    dsimp [g₂]
    rw [norm_mul, norm_neg]
    have hld := (hVert t).2
    have hlog_bnd : Real.log (5 + |t|) ≤ 8 * (1 + |t|) ^ (1 / 4 : ℝ) :=
      real_log_add_five_le_eight_rpow |t| (abs_nonneg t)
    have hker := (norm_symSecondDiffKernel_strip_le_and_diff hη_pos hη2).2
      ((2 : ℂ) + (t : ℂ) * Complex.I) (by simp; norm_num) (by simp)
    have him : ((2 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [him] at hker
    have hker' : ‖symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        800 * (1 + |t|) ^ (-2 : ℝ) := by
      rwa [Real.rpow_neg h1t_pos.le, Real.rpow_two, ← div_eq_mul_inv]
    calc ‖logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖symSecondDiffKernel η ((2 : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (C₁ * (8 * (1 + |t|) ^ (1 / 4 : ℝ))) * (800 * (1 + |t|) ^ (-2 : ℝ)) :=
          mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_bnd hC₁.le)) hker'
            (norm_nonneg _) (by positivity)
      _ = (6400 * C₁) * ((1 + |t|) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (-2 : ℝ)) := by ring
      _ = (6400 * C₁) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
          rw [← Real.rpow_add h1t_pos]; norm_num
  have hg₂_int : MeasureTheory.Integrable g₂ :=
    (hint_rpow74.const_mul (6400 * C₁)).mono' hg₂_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hg₂_bound)
  have herr_re2 : ∀ u : ℝ, 1 ≤ u →
      ((symSecondDiffPsiOneErr u η : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            K_fn u ((2 : ℂ) + (t : ℂ) * Complex.I) := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have h1η_pos : 0 < 1 + η := by linarith
    have h1η_ne : ((1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1η_pos.ne'
    have hu1 : 1 ≤ u * (1 + η) := by nlinarith
    have hu2 : 1 ≤ u * (1 + η) ^ 2 := by nlinarith
    have hpsi : ∀ y : ℝ, 1 ≤ y →
        ((psiOneCentered y : ℝ) : ℂ) =
          (1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y
              ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      intro y hy
      have h := psiOne_sub_half_sq_eq_smoothedPerron_vertical_two hy
      dsimp [psiOneCentered]
      push_cast at h ⊢
      linear_combination h
    have hi0 := hsp_re2_int u hu
    have hi1 := hsp_re2_int (u * (1 + η)) hu1
    have hi2 := hsp_re2_int (u * (1 + η) ^ 2) hu2
    dsimp [symSecondDiffPsiOneErr]
    push_cast
    rw [hpsi _ hu2, hpsi _ hu1, hpsi _ hu]
    have hfactor_pi :
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η) ^ 2)
              ((2 : ℂ) + (t : ℂ) * Complex.I)) -
          ((2 + η : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η))
              ((2 : ℂ) + (t : ℂ) * Complex.I))) +
          ((1 + η : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) u
              ((2 : ℂ) + (t : ℂ) * Complex.I))) =
          (1 / (2 * Real.pi) : ℂ) *
            ((∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η) ^ 2)
              ((2 : ℂ) + (t : ℂ) * Complex.I)) -
              ((2 + η : ℝ) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η))
                  ((2 : ℂ) + (t : ℂ) * Complex.I)) +
              ((1 + η : ℝ) : ℂ) *
                (∫ t : ℝ, smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) u
                  ((2 : ℂ) + (t : ℂ) * Complex.I))) := by ring
    push_cast at hfactor_pi
    rw [hfactor_pi]
    congr 1
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub hi2 (hi1.const_mul _)]
    have hadd_eq :
        (∫ a : ℝ,
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η) ^ 2)
                ((2 : ℂ) + (a : ℂ) * Complex.I) -
              ((2 + η : ℝ) : ℂ) * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                (u * (1 + η)) ((2 : ℂ) + (a : ℂ) * Complex.I)) +
          ∫ a : ℝ,
            ((1 + η : ℝ) : ℂ) * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) u
              ((2 : ℂ) + (a : ℂ) * Complex.I) =
        ∫ a : ℝ,
          (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (u * (1 + η) ^ 2)
                ((2 : ℂ) + (a : ℂ) * Complex.I) -
              ((2 + η : ℝ) : ℂ) * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1)
                (u * (1 + η)) ((2 : ℂ) + (a : ℂ) * Complex.I)) +
            ((1 + η : ℝ) : ℂ) * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) u
              ((2 : ℂ) + (a : ℂ) * Complex.I) :=
      (MeasureTheory.integral_add (hi2.sub (hi1.const_mul _)) (hi0.const_mul _)).symm
    push_cast at hadd_eq
    rw [hadd_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [smoothedPerronIntegrand, K_fn, symSecondDiffKernel]
    have hcp1 : ((u * (1 + η) : ℝ) : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) =
        (u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
          ((1 + η : ℝ) : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu_pos.le h1η_pos.le]
    have hcp2 : ((u * (1 + η) ^ 2 : ℝ) : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) =
        (u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) *
          ((1 + η : ℝ) : ℂ) ^ (2 * (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) := by
      have hsq : ((1 + η) ^ 2 : ℝ) = (1 + η) * (1 + η) := sq (1 + η)
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu_pos.le (sq_nonneg _),
        hsq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h1η_pos.le h1η_pos.le,
        ← Complex.cpow_add _ _ h1η_ne, ← two_mul]
    rw [hcp1, hcp2]
    push_cast
    ring
  let L' : List ℂ := L.filter (fun ρ ↦ |ρ.im| < T')
  let A : ℝ → ℂ := fun u ↦ -(L'.map (K_fn u)).sum
  let B : ℝ → ℂ := fun u ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ in (-T')..T',
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
        K_fn u ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)
  let H_top : ℝ → ℂ := fun u ↦
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ x : ℝ in (1 / 4 : ℝ)..2,
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + (T' : ℂ) * Complex.I)) *
        K_fn u ((x : ℂ) + (T' : ℂ) * Complex.I)
  let H_bot : ℝ → ℂ := fun u ↦
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ x : ℝ in (1 / 4 : ℝ)..2,
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)) *
        K_fn u ((x : ℂ) + ((-T' : ℝ) : ℂ) * Complex.I)
  let Tail : ℝ → ℂ := fun u ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        K_fn u ((2 : ℂ) + (t : ℂ) * Complex.I)
  let C_err : ℝ → ℂ := fun u ↦ H_top u - H_bot u + Tail u
  have hF₂_int : ∀ u : ℝ, 1 ≤ u →
      MeasureTheory.Integrable (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          K_fn u ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have heq : (fun t : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
          K_fn u ((2 : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ g₂ t * (u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1) := by
      ext t; dsimp [g₂, K_fn]; ring
    rw [heq]
    have hs_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hpow_cont : Continuous (fun t : ℝ ↦ (u : ℂ) ^ (((2 : ℂ) + (t : ℂ) * Complex.I) + 1)) :=
      Continuous.const_cpow (hs_cont.add continuous_const)
        (Or.inl (Complex.ofReal_ne_zero.mpr hu_pos.ne'))
    refine (hg₂_int.norm.const_mul (u ^ 3)).mono'
      (hg₂_cont.mul hpow_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (((2 : ℂ) + (t : ℂ) * Complex.I) + 1).re = 3 := by norm_num
    rw [hre, show u ^ (3 : ℝ) = u ^ 3 by norm_cast, mul_comm (u ^ 3) ‖g₂ t‖]
  have herr_decomp : ∀ u : ℝ, 1 ≤ u →
      ((symSecondDiffPsiOneErr u η : ℝ) : ℂ) = A u + B u + C_err u := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    have hsplit :
        (∫ t : ℝ, (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            K_fn u ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          (∫ t : ℝ in (-T')..T',
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
              K_fn u ((2 : ℂ) + (t : ℂ) * Complex.I)) +
            ∫ t : ℝ in (Set.Icc (-T') T')ᶜ,
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
                K_fn u ((2 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← (MeasureTheory.integral_add_compl measurableSet_Icc (hF₂_int u hu))]
      congr 1
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
    have hsh := hShift (f := entireL (1 : DirichletCharacter ℂ 1)) (G := G) (K := K_fn u)
      (L := L) (T' := T') hT'_pos hG_diff hG_nz' hProd hL_mem' (hK_diff u hu_pos)
    rw [herr_re2 u hu, hsplit, mul_add]
    dsimp [A, B, C_err, H_top, H_bot, Tail, L']
    rw [hsh]
    ring
  let S : Set ℝ := Set.Icc (Real.log X) (Real.log (3 * X))
  have himage : Real.exp '' S = Set.Icc X (3 * X) := by
    ext u
    simp only [Set.mem_image, S, Set.mem_Icc]
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      exact ⟨(Real.exp_log hX_pos).symm.trans_le (Real.exp_le_exp.mpr hv1),
        (Real.exp_le_exp.mpr hv2).trans_eq (Real.exp_log (by linarith))⟩
    · rintro ⟨hu1, hu2⟩
      have hu_pos : 0 < u := by linarith
      exact ⟨Real.log u, ⟨Real.log_le_log hX_pos hu1, Real.log_le_log hu_pos hu2⟩, Real.exp_log hu_pos⟩
  have hcov :
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) =
        ∫ v : ℝ in S, Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 := by
    rw [← himage, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun v _ ↦ (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    rw [abs_of_pos (Real.exp_pos v), smul_eq_mul]
  let Φ₂ : ℝ → ℂ := fun v ↦
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, g₂ t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))
  have hΦ₂_cont : Continuous Φ₂ := by
    have hexp_norm : ∀ t v : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ = 1 := by
      intro t v
      have : Complex.I * (t : ℂ) * (v : ℂ) = ((t * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    refine continuous_const.mul (MeasureTheory.continuous_of_dominated (bound := fun t ↦ ‖g₂ t‖)
      ?_ ?_ hg₂_int.norm ?_)
    · intro v
      exact hg₂_int.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
    · intro v
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [norm_mul, hexp_norm t v, mul_one]
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
  have herr_exp_contOn : ContinuousOn (fun v : ℝ ↦ symSecondDiffPsiOneErr (Real.exp v) η) S := by
    have hcont : Continuous (fun v : ℝ ↦ (((Real.exp v) ^ (3 : ℝ) : ℝ) : ℂ) * Φ₂ v) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.rpow_const
        fun v ↦ Or.inl (Real.exp_pos v).ne')).mul hΦ₂_cont
    have hre_cont : Continuous (fun v : ℝ ↦ ((((Real.exp v) ^ (3 : ℝ) : ℝ) : ℂ) * Φ₂ v).re) :=
      Complex.continuous_re.comp hcont
    refine hre_cont.continuousOn.congr fun v hv ↦ ?_
    have hv_exp_ge : X ≤ Real.exp v := by
      simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
    have hv1 : 1 ≤ Real.exp v := by linarith
    have hc := herr_re2 (Real.exp v) hv1
    have hc_eq : ((symSecondDiffPsiOneErr (Real.exp v) η : ℝ) : ℂ) =
        (((Real.exp v) ^ (3 : ℝ) : ℝ) : ℂ) * Φ₂ v := by
      rw [hc]
      dsimp [Φ₂]
      have hcongr : (fun t : ℝ ↦
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            K_fn (Real.exp v) ((2 : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ ↦ (((Real.exp v) ^ (3 : ℝ) : ℝ) : ℂ) *
            (g₂ t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
        ext t
        dsimp [K_fn, g₂]
        have hsp := exp_cpow_vertical_split_aux v 2 t
        rw [show (2 : ℝ) + 1 = 3 by norm_num] at hsp
        push_cast at hsp ⊢
        rw [hsp]
        ring
      rw [hcongr, MeasureTheory.integral_const_mul]
      ring
    simpa using congr_arg Complex.re hc_eq
  have hA_cont : Continuous (fun v : ℝ ↦ A (Real.exp v)) := by
    have hL' : ∀ L₀ : List ℂ, Continuous (fun v : ℝ ↦
        (L₀.map (fun ρ ↦ ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) * symSecondDiffKernel η ρ)).sum) := by
      intro L₀
      induction L₀ with
      | nil => simp; exact continuous_const
      | cons ρ L₁ ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : Continuous (fun v : ℝ ↦
              ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) * symSecondDiffKernel η ρ) :=
            ((Complex.continuous_ofReal.comp Real.continuous_exp).cpow continuous_const
              fun v ↦ Or.inl (by
                change 0 < (((Real.exp v : ℝ) : ℂ)).re
                rw [Complex.ofReal_re]
                exact Real.exp_pos v)).mul continuous_const
          exact h1.add ih
    exact (hL' L').neg
  have hB_cont : Continuous (fun v : ℝ ↦ B (Real.exp v)) := by
    let g_q : ℝ → ℂ := Set.indicator (Set.Icc (-T') T') fun y ↦
      (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
        symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)
    have hg_q_contOn : ContinuousOn (fun y : ℝ ↦
        (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
          symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc (-T') T') := by
      have hs_cont : Continuous (fun y : ℝ ↦ (1 / 4 : ℂ) + (y : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hker_cont : Continuous (fun y : ℝ ↦
          symSecondDiffKernel η ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) :=
        (norm_symSecondDiffKernel_strip_le_and_diff hη_pos hη2).1.continuousOn.comp_continuous hs_cont
          fun y ↦ by simp
      exact hlog_re14_cont.mul hker_cont.continuousOn
    have hg_q1 : MeasureTheory.Integrable g_q :=
      hg_q_contOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
    let Φ_q : ℝ → ℂ := fun v ↦
      (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ, g_q y * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))
    have hΦ_q_cont : Continuous Φ_q := by
      have hexp_norm : ∀ y v : ℝ, ‖Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))‖ = 1 := by
        intro y v
        have : Complex.I * (y : ℂ) * (v : ℂ) = ((y * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this]
        exact Complex.norm_exp_ofReal_mul_I _
      refine continuous_const.mul (MeasureTheory.continuous_of_dominated (bound := fun y ↦ ‖g_q y‖)
        ?_ ?_ hg_q1.norm ?_)
      · intro v
        exact hg_q1.aestronglyMeasurable.mul
          ((Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
      · intro v
        refine Filter.Eventually.of_forall fun y ↦ ?_
        rw [norm_mul, hexp_norm y v, mul_one]
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
    have heq : (fun v : ℝ ↦ B (Real.exp v)) =
        fun v : ℝ ↦ (((Real.exp v) ^ (5 / 4 : ℝ) : ℝ) : ℂ) * Φ_q v := by
      ext v
      dsimp [B, Φ_q]
      rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      have hcongr : (Set.indicator (Set.Icc (-T') T') fun y : ℝ ↦
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) *
            K_fn (Real.exp v) ((1 / 4 : ℂ) + (y : ℂ) * Complex.I)) =
          fun y : ℝ ↦ (((Real.exp v) ^ (5 / 4 : ℝ) : ℝ) : ℂ) *
            (g_q y * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))) := by
        ext y
        by_cases hy : y ∈ Set.Icc (-T') T'
        · simp only [Set.indicator_of_mem hy, g_q, K_fn]
          have hsplit := exp_cpow_vertical_split_aux v (1 / 4) y
          rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at hsplit
          push_cast at hsplit ⊢
          rw [hsplit]
          ring
        · simp [Set.indicator_of_notMem hy, g_q]
      rw [hcongr, MeasureTheory.integral_const_mul]
      ring
    rw [heq]
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.rpow_const
      fun v ↦ Or.inl (Real.exp_pos v).ne')).mul hΦ_q_cont
  have hC_contOn : ContinuousOn (fun v : ℝ ↦ C_err (Real.exp v)) S := by
    have heq : ∀ v ∈ S, C_err (Real.exp v) =
        ((symSecondDiffPsiOneErr (Real.exp v) η : ℝ) : ℂ) - A (Real.exp v) - B (Real.exp v) := by
      intro v hv
      have hv_exp_ge : X ≤ Real.exp v := by
        simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
      have h := herr_decomp (Real.exp v) (by linarith)
      linear_combination -h
    exact (((Complex.continuous_ofReal.comp_continuousOn herr_exp_contOn).sub
      hA_cont.continuousOn).sub hB_cont.continuousOn).congr heq
  -- Apply the 3 modular piece bounds
  have hPieceA :
      (∫ v : ℝ in S, Real.exp v * ‖A (Real.exp v)‖ ^ 2) ≤
        K_A * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
    refine pieceA_critical_line_L2_bound hC₀ hX hη1 hη2 L' hT_ge2 ?_ ?_
    · intro ρ hρ
      have hρL : ρ ∈ L := (List.mem_filter.mp hρ).1
      exact ⟨(hL_mem ρ hρL).1, (hL_mem ρ hρL).2.1⟩
    · intro k
      have h1 : (L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length ≤
          (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length := by
        have heq : L'.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1) =
            L.filter (fun ρ ↦ |ρ.im| < T' ∧ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1) := by
          dsimp [L']
          rw [List.filter_filter]
          refine List.filter_congr fun ρ _ ↦ ?_
          simp [Bool.decide_and, Bool.and_comm]
        rw [heq]
        exact list_filter_length_mono_pred L _ _ fun _ _ h ↦ h.2
      exact (Nat.cast_le.mpr h1).trans (hL_cnt k)
  have hPieceB :
      (∫ v : ℝ in S, Real.exp v * ‖B (Real.exp v)‖ ^ 2) ≤
        K_B * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 :=
    pieceB_quarter_line_L2_bound hC₁ hX hη1 hη2 hT'_pos (fun t ↦ (hVert t).1) hlog_re14_cont
  have hPieceC :
      (∫ v : ℝ in S, Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) ≤
        K_C * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by
    have hC_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) S :=
      (Real.continuous_exp.continuousOn.mul (hC_contOn.norm.pow 2)).integrableOn_Icc
    have hconst_int_S :
        MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (3 * X) * (120000 * C₁) ^ 2) S :=
      MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmono :
        (∫ v : ℝ in S, Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) ≤
          ∫ _v : ℝ in S, (3 * X) * (120000 * C₁) ^ 2 := by
      refine MeasureTheory.setIntegral_mono_on hC_int_S hconst_int_S measurableSet_Icc fun v hv ↦ ?_
      have hv_exp_ge : X ≤ Real.exp v := by
        simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
      have hv_exp_le : Real.exp v ≤ 3 * X := by
        simpa [Real.exp_log (by linarith : 0 < 3 * X)] using Real.exp_le_exp.mpr hv.2
      have hc := pieceC_horiz_tail_pointwise hC₁ hX hη_pos hη2 hT_le hv_exp_ge hv_exp_le
        (fun t ↦ (hVert t).2) hHoriz (hF₂_int (Real.exp v) (by linarith))
      have hsq : ‖C_err (Real.exp v)‖ ^ 2 ≤ (120000 * C₁) ^ 2 := by gcongr
      exact mul_le_mul hv_exp_le hsq (sq_nonneg _) (by positivity)
    have hvol_S : MeasureTheory.volume.real S ≤ 2 := by
      dsimp [S]
      have hle : Real.log X ≤ Real.log (3 * X) := Real.log_le_log hX_pos (by linarith)
      rw [Real.volume_real_Icc_of_le hle, Real.log_mul (by norm_num) hX_pos.ne']
      have hlog3 : Real.log 3 ≤ 2 := by
        have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have hexp2 : (3 : ℝ) < Real.exp 2 := by
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        exact (Real.log_le_log (by norm_num) hexp2.le).trans_eq (Real.log_exp 2)
      linarith
    have h1_le_X3eta3 : 1 ≤ X ^ 3 * η ^ 3 := by
      have h1 : 1 ≤ X * η := by
        have h := mul_le_mul_of_nonneg_left hη1 hX_pos.le
        rwa [mul_one_div_cancel hX_pos.ne'] at h
      calc (1 : ℝ) = (1 : ℝ) ^ 3 := by norm_num
        _ ≤ (X * η) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        _ = X ^ 3 * η ^ 3 := by ring
    have h1_le_logX_sq : 1 ≤ (Real.log X) ^ 2 := by
      have h1 : 1 ≤ Real.log X := by linarith
      nlinarith
    calc (∫ v : ℝ in S, Real.exp v * ‖C_err (Real.exp v)‖ ^ 2)
        ≤ ∫ _v : ℝ in S, (3 * X) * (120000 * C₁) ^ 2 := hmono
      _ = MeasureTheory.volume.real S * ((3 * X) * (120000 * C₁) ^ 2) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ 2 * ((3 * X) * (120000 * C₁) ^ 2) := by gcongr
      _ = K_C * X := by dsimp [K_C]; ring
      _ = K_C * X * 1 * 1 := by ring
      _ ≤ K_C * X * (X ^ 3 * η ^ 3) * (Real.log X) ^ 2 := by gcongr
      _ = K_C * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by ring
  -- Combine Pieces (A), (B), (C)
  have herr_int_S : MeasureTheory.IntegrableOn
      (fun v : ℝ ↦ Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2) S :=
    (Real.continuous_exp.continuousOn.mul (herr_exp_contOn.pow 2)).integrableOn_Icc
  have hA_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ Real.exp v * ‖A (Real.exp v)‖ ^ 2) S :=
    (Real.continuous_exp.mul (hA_cont.norm.pow 2)).integrableOn_Icc
  have hB_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ Real.exp v * ‖B (Real.exp v)‖ ^ 2) S :=
    (Real.continuous_exp.mul (hB_cont.norm.pow 2)).integrableOn_Icc
  have hC_int_S : MeasureTheory.IntegrableOn (fun v : ℝ ↦ Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) S :=
    (Real.continuous_exp.continuousOn.mul (hC_contOn.norm.pow 2)).integrableOn_Icc
  have h_sum_mono :
      (∫ v : ℝ in S, Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2) ≤
        ∫ v : ℝ in S,
          3 * (Real.exp v * ‖A (Real.exp v)‖ ^ 2) +
            3 * (Real.exp v * ‖B (Real.exp v)‖ ^ 2) +
            3 * (Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) := by
    refine MeasureTheory.setIntegral_mono_on herr_int_S
      (((hA_int_S.const_mul 3).add (hB_int_S.const_mul 3)).add (hC_int_S.const_mul 3))
      measurableSet_Icc fun v hv ↦ ?_
    have hv_exp_ge : X ≤ Real.exp v := by
      simpa [Real.exp_log hX_pos] using Real.exp_le_exp.mpr hv.1
    have hdecomp := herr_decomp (Real.exp v) (by linarith)
    have hnorm_sq : (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 =
        ‖((symSecondDiffPsiOneErr (Real.exp v) η : ℝ) : ℂ)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq3 : (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 ≤
        3 * ‖A (Real.exp v)‖ ^ 2 + 3 * ‖B (Real.exp v)‖ ^ 2 + 3 * ‖C_err (Real.exp v)‖ ^ 2 := by
      rw [hnorm_sq, hdecomp]
      exact norm_add_three_sq_le _ _ _
    have hexp_pos := (Real.exp_pos v).le
    calc Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2
        ≤ Real.exp v * (3 * ‖A (Real.exp v)‖ ^ 2 + 3 * ‖B (Real.exp v)‖ ^ 2 + 3 * ‖C_err (Real.exp v)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq3 hexp_pos
      _ = 3 * (Real.exp v * ‖A (Real.exp v)‖ ^ 2) + 3 * (Real.exp v * ‖B (Real.exp v)‖ ^ 2) +
            3 * (Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) := by
          ring
  have h_sum_eval :
      (∫ v : ℝ in S,
          3 * (Real.exp v * ‖A (Real.exp v)‖ ^ 2) +
            3 * (Real.exp v * ‖B (Real.exp v)‖ ^ 2) +
            3 * (Real.exp v * ‖C_err (Real.exp v)‖ ^ 2)) =
        3 * (∫ v : ℝ in S, Real.exp v * ‖A (Real.exp v)‖ ^ 2) +
          3 * (∫ v : ℝ in S, Real.exp v * ‖B (Real.exp v)‖ ^ 2) +
          3 * (∫ v : ℝ in S, Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) := by
    have hAB : MeasureTheory.IntegrableOn
        (fun v : ℝ ↦ 3 * (Real.exp v * ‖A (Real.exp v)‖ ^ 2) +
          3 * (Real.exp v * ‖B (Real.exp v)‖ ^ 2)) S :=
      (hA_int_S.const_mul 3).add (hB_int_S.const_mul 3)
    calc (∫ v : ℝ in S,
            (3 * (Real.exp v * ‖A (Real.exp v)‖ ^ 2) +
              3 * (Real.exp v * ‖B (Real.exp v)‖ ^ 2)) +
              3 * (Real.exp v * ‖C_err (Real.exp v)‖ ^ 2))
        = (∫ v : ℝ in S,
            3 * (Real.exp v * ‖A (Real.exp v)‖ ^ 2) +
              3 * (Real.exp v * ‖B (Real.exp v)‖ ^ 2)) +
            ∫ v : ℝ in S, 3 * (Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) :=
          MeasureTheory.integral_add hAB (hC_int_S.const_mul 3)
      _ = ((∫ v : ℝ in S, 3 * (Real.exp v * ‖A (Real.exp v)‖ ^ 2)) +
            ∫ v : ℝ in S, 3 * (Real.exp v * ‖B (Real.exp v)‖ ^ 2)) +
            ∫ v : ℝ in S, 3 * (Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) := by
          congr 1
          exact MeasureTheory.integral_add (hA_int_S.const_mul 3) (hB_int_S.const_mul 3)
      _ = 3 * (∫ v : ℝ in S, Real.exp v * ‖A (Real.exp v)‖ ^ 2) +
            3 * (∫ v : ℝ in S, Real.exp v * ‖B (Real.exp v)‖ ^ 2) +
            3 * (∫ v : ℝ in S, Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul]
  calc (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2)
      = ∫ v : ℝ in S, Real.exp v * (symSecondDiffPsiOneErr (Real.exp v) η) ^ 2 := hcov
    _ ≤ 3 * (∫ v : ℝ in S, Real.exp v * ‖A (Real.exp v)‖ ^ 2) +
          3 * (∫ v : ℝ in S, Real.exp v * ‖B (Real.exp v)‖ ^ 2) +
          3 * (∫ v : ℝ in S, Real.exp v * ‖C_err (Real.exp v)‖ ^ 2) :=
        h_sum_mono.trans_eq h_sum_eval
    _ ≤ 3 * (K_A * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) +
          3 * (K_B * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) +
          3 * (K_C * X ^ 4 * η ^ 3 * (Real.log X) ^ 2) :=
        add_le_add (add_le_add (by gcongr) (by gcongr)) (by gcongr)
    _ = K_total * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 := by dsimp [K_total]; ring


/-- **T44C.5 (Zero-Bridge Sharp `O(X^4 η^3 (log X)^2)` Second-Difference $L^2$ Moment Down to `X ≥ 100,000`)**:
Wires `rect_shift_logDeriv_quarter_of_factorization` (`Andrica/QuarterLineResidue.lean`) and
`exists_quarterLine_zero_factorization_of_rh` (`Andrica/QuarterLineExplicit.lean`) directly into
`exists_symSecondDiff_sharp_L2_of_rh_factorization`! -/
theorem exists_symSecondDiff_sharp_L2_of_rh (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ X η : ℝ, 100000 ≤ X → 1 / X ≤ η → η ≤ 1 / 2 →
      (∫ u : ℝ in Set.Icc X (3 * X), (symSecondDiffPsiOneErr u η) ^ 2) ≤
        K * X ^ 4 * η ^ 3 * (Real.log X) ^ 2 :=
  exists_symSecondDiff_sharp_L2_of_rh_factorization
    (fun hT' hGd hGne hfeq hL hK ↦
      rect_shift_logDeriv_quarter_of_factorization hT' hGd hGne hfeq hL hK)
    exists_quarterLine_zero_factorization_of_rh hRH

end Andrica
