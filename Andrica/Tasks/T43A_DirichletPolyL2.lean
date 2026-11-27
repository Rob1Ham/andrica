import Andrica.GaussianPlancherel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Task `T43A` — Shifted-Pole Fourier Bound, Finite Gaussian-Bucket $L^2$ & `dslope` Kernel Bounds

Isolated Neon proof task (`Andrica/Tasks/T43A_DirichletPolyL2.lean`).
Read `research/mathlib_kb/14_wave11_selberg_dirichlet_poly_hyperbola.md` and
`research/mathlib_kb/13_wave10_gaussian_plancherel_fejer_hyperbolic.md` first.

Proves the three standalone complex/harmonic-analysis building blocks that upgrade our short-interval
second-difference $L^2$ moment from `O(X^4 * η^3 * (log X)^4)` to Selberg's sharp `O(X^4 * η^3 * (log X)^2)`:
1. `norm_shifted_pole_fourier_le_twelve`: Uniform `O(1)` bound (independent of both `δ > 0` and `v ≥ 1`!)
   on the truncated pole Fourier integral `∫_{-9/8}^{9/8} exp(I * y * v) / (δ + y * I) dy`.
2. `integral_Icc_norm_sq_exp_sum_le_buckets`: Finite Dirichlet/exponential polynomial $L^2$ inequality
   on `[v₀, v₀ + 2]` via Gaussian windowing (`_root_.fourierIntegral_gaussian`) and unit integer buckets.
3. `norm_dslope_symSecondDiffKernel_le_min`: `δ⁻¹`-free two-regime bound on `dslope (symSecondDiffKernel η) ρ s`.

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T43A.1 (Uniform Shifted-Pole Fourier Bound)**:
For all `δ > 0` and `v ≥ 1`, the truncated pole Fourier transform on `[-9/8, 9/8]` is uniformly
bounded by `12` with zero `δ⁻¹` or `log v` loss (split into real/imaginary even/odd parts; bound the
even `y * sin(y * v) / (δ^2 + y^2)` integral on `[0, min (9/8) (1/v)]` via `|sin x| ≤ |x|` and on
`[1/v, 9/8]` via integration by parts `intervalIntegral.integral_mul_deriv_eq_deriv_mul`). -/
theorem norm_shifted_pole_fourier_le_twelve {δ v : ℝ} (hδ : 0 < δ) (hv : 1 ≤ v) :
    ‖∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8),
        Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) / ((δ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 12 := by
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hden_pos : ∀ y : ℝ, 0 < δ ^ 2 + y ^ 2 := fun y ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg y)
  let f₁ : ℝ → ℝ := fun y ↦ (δ * Real.cos (y * v) + y * Real.sin (y * v)) / (δ ^ 2 + y ^ 2)
  let f₂ : ℝ → ℝ := fun y ↦ (δ * Real.sin (y * v) - y * Real.cos (y * v)) / (δ ^ 2 + y ^ 2)
  have hf₁_cont : Continuous f₁ := by
    refine Continuous.div ?_ ?_ (fun y ↦ (hden_pos y).ne')
    · exact (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).add
        (continuous_id.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
    · exact continuous_const.add (continuous_id.pow 2)
  have hf₂_cont : Continuous f₂ := by
    refine Continuous.div ?_ ?_ (fun y ↦ (hden_pos y).ne')
    · exact (continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))).sub
        (continuous_id.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
    · exact continuous_const.add (continuous_id.pow 2)
  have hsplit : ∀ y : ℝ,
      Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) / ((δ : ℂ) + (y : ℂ) * Complex.I) =
        ((f₁ y : ℝ) : ℂ) + ((f₂ y : ℝ) : ℂ) * Complex.I := by
    intro y
    have hden_ne : (δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have hre : ((δ : ℂ) + (y : ℂ) * Complex.I).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
      linarith
    have hden_sq_ne : (δ : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
      have : ((δ ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hden_pos y).ne'
      simpa using this
    rw [div_eq_iff hden_ne]
    have hexp : Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) =
        ((Real.cos (y * v) : ℝ) : ℂ) + ((Real.sin (y * v) : ℝ) : ℂ) * Complex.I := by
      have harg : Complex.I * (y : ℂ) * (v : ℂ) = ((y * v : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      dsimp [f₁, f₂]
      field_simp [(hden_pos y).ne']
      ring
    · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      dsimp [f₁, f₂]
      field_simp [(hden_pos y).ne']
      ring
  rw [intervalIntegral.integral_congr fun y _ ↦ hsplit y]
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ ((f₁ y : ℝ) : ℂ))
      MeasureTheory.volume (-9 / 8) (9 / 8) :=
    (Complex.continuous_ofReal.comp hf₁_cont).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ ((f₂ y : ℝ) : ℂ) * Complex.I)
      MeasureTheory.volume (-9 / 8) (9 / 8) :=
    ((Complex.continuous_ofReal.comp hf₂_cont).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2]
  have hofReal1 :
      ∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), ((f₁ y : ℝ) : ℂ) =
        ((∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₁ y : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm (hf₁_cont.intervalIntegrable _ _)
  have hofReal2 :
      ∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), ((f₂ y : ℝ) : ℂ) * Complex.I =
        ((∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₂ y : ℝ) : ℂ) * Complex.I := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    exact Complex.ofRealCLM.intervalIntegral_comp_comm (hf₂_cont.intervalIntegrable _ _)
  have hf₂_zero : ∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₂ y = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg f₂ (a := -9 / 8) (b := 9 / 8)
    have hneg_eq : (fun y : ℝ ↦ f₂ (-y)) = fun y : ℝ ↦ -f₂ y := by
      ext y
      dsimp [f₂]
      rw [show (-y) * v = -(y * v) by ring, Real.sin_neg, Real.cos_neg]
      ring
    rw [hneg_eq, intervalIntegral.integral_neg] at hcomp
    simp only [neg_neg, neg_div] at hcomp
    linarith
  rw [hofReal1, hofReal2, hf₂_zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real]
  let g₁ : ℝ → ℝ := fun y ↦ δ * Real.cos (y * v) / (δ ^ 2 + y ^ 2)
  let g₂ : ℝ → ℝ := fun y ↦ y * Real.sin (y * v) / (δ ^ 2 + y ^ 2)
  have hg₁_cont : Continuous g₁ := by
    refine Continuous.div ?_ ?_ (fun y ↦ (hden_pos y).ne')
    · exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    · exact continuous_const.add (continuous_id.pow 2)
  have hg₂_cont : Continuous g₂ := by
    refine Continuous.div ?_ ?_ (fun y ↦ (hden_pos y).ne')
    · exact continuous_id.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))
    · exact continuous_const.add (continuous_id.pow 2)
  have hf₁_eq : f₁ = fun y ↦ g₁ y + g₂ y := by
    ext y
    dsimp [f₁, g₁, g₂]
    ring
  rw [hf₁_eq, intervalIntegral.integral_add (hg₁_cont.intervalIntegrable _ _)
    (hg₂_cont.intervalIntegrable _ _)]
  have hg₁_bound : |∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), g₁ y| ≤ 4 := by
    have h1 : |∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), g₁ y| ≤
        ∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), |g₁ y| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (a := (-9 / 8 : ℝ)) (b := (9 / 8 : ℝ))
          (f := g₁) (μ := MeasureTheory.volume) (by norm_num)
    have hmono :
        (∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), |g₁ y|) ≤
          ∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), δ * (δ ^ 2 + y ^ 2)⁻¹ := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hg₁_cont.abs.intervalIntegrable _ _)
        ((continuous_const.mul (Continuous.inv₀ (continuous_const.add (continuous_id.pow 2))
          fun y ↦ (hden_pos y).ne')).intervalIntegrable _ _)
        fun y _ ↦ ?_
      dsimp [g₁]
      rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (hden_pos y), div_eq_mul_inv]
      calc (δ * |Real.cos (y * v)|) * (δ ^ 2 + y ^ 2)⁻¹
          ≤ (δ * 1) * (δ ^ 2 + y ^ 2)⁻¹ := by
            gcongr
            exact Real.abs_cos_le_one _
        _ = δ * (δ ^ 2 + y ^ 2)⁻¹ := by ring
    have heval : (∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), δ * (δ ^ 2 + y ^ 2)⁻¹) =
        Real.arctan ((9 / 8) / δ) - Real.arctan ((-9 / 8) / δ) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hδ.ne']
      field_simp [hδ.ne']
    have hpi : Real.arctan ((9 / 8) / δ) - Real.arctan ((-9 / 8) / δ) ≤ Real.pi := by
      linarith [Real.arctan_lt_pi_div_two ((9 / 8) / δ), Real.neg_pi_div_two_lt_arctan ((-9 / 8) / δ)]
    linarith [Real.pi_lt_four]
  have hg₂_even : ∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), g₂ y =
      2 * ∫ y : ℝ in (0 : ℝ)..(9 / 8), g₂ y := by
    have hsplit_zero := intervalIntegral.integral_add_adjacent_intervals
      (hg₂_cont.intervalIntegrable (μ := MeasureTheory.volume) (-9 / 8) 0)
      (hg₂_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (9 / 8))
    have hcomp := intervalIntegral.integral_comp_neg g₂ (a := (-9 / 8 : ℝ)) (b := (0 : ℝ))
    have hneg_eq : (fun y : ℝ ↦ g₂ (-y)) = g₂ := by
      ext y
      dsimp [g₂]
      rw [show (-y) * v = -(y * v) by ring, Real.sin_neg]
      ring
    rw [hneg_eq, neg_zero, show -(-9 / 8 : ℝ) = 9 / 8 by ring] at hcomp
    linarith
  let c : ℝ := 1 / v
  have hc_pos : 0 < c := div_pos zero_lt_one hv_pos
  have hc_le : c ≤ 9 / 8 := by
    have : 1 / v ≤ 1 := div_le_one_of_le₀ hv (by positivity)
    linarith
  have hg₂_half : |∫ y : ℝ in (0 : ℝ)..(9 / 8), g₂ y| ≤ 4 := by
    have hsplit_c := intervalIntegral.integral_add_adjacent_intervals
      (hg₂_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 c)
      (hg₂_cont.intervalIntegrable (μ := MeasureTheory.volume) c (9 / 8))
    have hpart1 : |∫ y : ℝ in (0 : ℝ)..c, g₂ y| ≤ 1 := by
      have hnorm : |∫ y : ℝ in (0 : ℝ)..c, g₂ y| ≤ ∫ y : ℝ in (0 : ℝ)..c, |g₂ y| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := c)
            (f := g₂) (μ := MeasureTheory.volume) hc_pos.le
      have hmono : (∫ y : ℝ in (0 : ℝ)..c, |g₂ y|) ≤ ∫ _y : ℝ in (0 : ℝ)..c, v := by
        refine intervalIntegral.integral_mono_on hc_pos.le
          (hg₂_cont.abs.intervalIntegrable _ _) intervalIntegrable_const fun y hy ↦ ?_
        have hy0 : 0 ≤ y := hy.1
        dsimp [g₂]
        rw [abs_div, abs_mul, abs_of_nonneg hy0, abs_of_pos (hden_pos y)]
        have hsin : |Real.sin (y * v)| ≤ y * v := by
          calc |Real.sin (y * v)| ≤ |y * v| := Real.abs_sin_le_abs
            _ = y * v := abs_of_nonneg (mul_nonneg hy0 hv_pos.le)
        have hsq_le : y ^ 2 ≤ δ ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg δ)
        calc y * |Real.sin (y * v)| / (δ ^ 2 + y ^ 2)
            ≤ y * (y * v) / (δ ^ 2 + y ^ 2) := by gcongr
          _ = (y ^ 2 / (δ ^ 2 + y ^ 2)) * v := by ring
          _ ≤ 1 * v := by
            gcongr
            exact (div_le_one (hden_pos y)).mpr hsq_le
          _ = v := one_mul v
      have hconst : (∫ _y : ℝ in (0 : ℝ)..c, v) = 1 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp [c]
        field_simp [hv_pos.ne']
      linarith
    have hpart2 : |∫ y : ℝ in c..(9 / 8), g₂ y| ≤ 3 := by
      let u : ℝ → ℝ := fun y ↦ y / (δ ^ 2 + y ^ 2)
      let u' : ℝ → ℝ := fun y ↦ (δ ^ 2 - y ^ 2) / (δ ^ 2 + y ^ 2) ^ 2
      let w : ℝ → ℝ := fun y ↦ -Real.cos (y * v) / v
      let w' : ℝ → ℝ := fun y ↦ Real.sin (y * v)
      have hu_deriv : ∀ y ∈ Set.uIcc c (9 / 8), HasDerivAt u (u' y) y := by
        intro y _
        have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 y := hasDerivAt_id y
        have h2 : HasDerivAt (fun x : ℝ ↦ δ ^ 2 + x ^ 2) (0 + 2 * y) y := by
          have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by
            convert hasDerivAt_pow 2 y using 1
            simp
          exact (hasDerivAt_const y (δ ^ 2)).add hp
        have hdiv := h1.div h2 (hden_pos y).ne'
        convert hdiv using 1
        dsimp [u']
        ring
      have hw_deriv : ∀ y ∈ Set.uIcc c (9 / 8), HasDerivAt w (w' y) y := by
        intro y _
        have hmul : HasDerivAt (fun x : ℝ ↦ x * v) (1 * v) y := (hasDerivAt_id y).mul_const v
        have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (x * v)) (-Real.sin (y * v) * (1 * v)) y :=
          hmul.cos
        have hneg : HasDerivAt (fun x : ℝ ↦ -Real.cos (x * v) / v)
            (-(-Real.sin (y * v) * (1 * v)) / v) y := hcos.neg.div_const v
        convert hneg using 1
        dsimp [w']
        field_simp [hv_pos.ne']
      have hu'_cont : Continuous u' := by
        refine Continuous.div ?_ ?_ (fun y ↦ pow_ne_zero 2 (hden_pos y).ne')
        · exact continuous_const.sub (continuous_id.pow 2)
        · exact (continuous_const.add (continuous_id.pow 2)).pow 2
      have hw'_cont : Continuous w' := Real.continuous_sin.comp (continuous_id.mul continuous_const)
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        hu_deriv hw_deriv (hu'_cont.intervalIntegrable c (9 / 8)) (hw'_cont.intervalIntegrable c (9 / 8))
      have hprod_eq : (fun y : ℝ ↦ u y * w' y) = g₂ := by
        ext y
        dsimp [u, w', g₂]
        ring
      rw [hprod_eq] at hibp
      have hu_le_inv : ∀ y : ℝ, 0 < y → |u y| ≤ 1 / y := by
        intro y hy
        dsimp [u]
        rw [abs_div, abs_of_pos hy, abs_of_pos (hden_pos y)]
        have hy2 : y ^ 2 ≤ δ ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg δ)
        calc y / (δ ^ 2 + y ^ 2) ≤ y / y ^ 2 :=
              div_le_div_of_nonneg_left hy.le (sq_pos_of_pos hy) hy2
          _ = 1 / y := by rw [sq]; field_simp [hy.ne']
      have hw_le_inv : ∀ y : ℝ, |w y| ≤ 1 / v := by
        intro y
        dsimp [w]
        rw [abs_div, abs_neg, abs_of_pos hv_pos]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hv_pos.le
      have hb1 : |u (9 / 8) * w (9 / 8)| ≤ 1 := by
        rw [abs_mul]
        calc |u (9 / 8)| * |w (9 / 8)|
            ≤ (1 / (9 / 8 : ℝ)) * (1 / v) :=
              mul_le_mul (hu_le_inv (9 / 8) (by norm_num)) (hw_le_inv (9 / 8)) (abs_nonneg _) (by positivity)
          _ ≤ 1 * 1 := by
              gcongr
              · norm_num
              · exact div_le_one_of_le₀ hv (by positivity)
          _ = 1 := one_mul 1
      have hb2 : |u c * w c| ≤ 1 := by
        rw [abs_mul]
        calc |u c| * |w c|
            ≤ (1 / c) * (1 / v) :=
              mul_le_mul (hu_le_inv c hc_pos) (hw_le_inv c) (abs_nonneg _) (by positivity)
          _ = 1 := by
              dsimp [c]
              field_simp [hv_pos.ne']
      have hint_bound : |∫ y : ℝ in c..(9 / 8), u' y * w y| ≤ 1 := by
        have hnorm : |∫ y : ℝ in c..(9 / 8), u' y * w y| ≤
            ∫ y : ℝ in c..(9 / 8), |u' y * w y| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (a := c) (b := (9 / 8 : ℝ))
              (f := fun y ↦ u' y * w y) (μ := MeasureTheory.volume) hc_le
        have hw_cont : Continuous w :=
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)).neg.div_const v
        have hu'w_cont : Continuous (fun y : ℝ ↦ |u' y * w y|) :=
          (hu'_cont.mul hw_cont).abs
        have hinv_cont : ContinuousOn (fun y : ℝ ↦ (1 / v) * y⁻¹ ^ 2) (Set.Icc c (9 / 8)) := by
          refine continuousOn_const.mul ((continuousOn_id.inv₀ fun y hy ↦ ?_).pow 2)
          exact (lt_of_lt_of_le hc_pos hy.1).ne'
        have hmono : (∫ y : ℝ in c..(9 / 8), |u' y * w y|) ≤
            ∫ y : ℝ in c..(9 / 8), (1 / v) * y⁻¹ ^ 2 := by
          refine intervalIntegral.integral_mono_on hc_le
            (hu'w_cont.intervalIntegrable c (9 / 8))
            (hinv_cont.intervalIntegrable_of_Icc hc_le) fun y hy ↦ ?_
          have hy_pos : 0 < y := lt_of_lt_of_le hc_pos hy.1
          rw [abs_mul]
          have hu'_le : |u' y| ≤ y⁻¹ ^ 2 := by
            dsimp [u']
            rw [abs_div, abs_of_pos (sq_pos_of_pos (hden_pos y))]
            have hnum : |δ ^ 2 - y ^ 2| ≤ δ ^ 2 + y ^ 2 := by
              calc |δ ^ 2 - y ^ 2| ≤ |δ ^ 2| + |y ^ 2| := abs_sub _ _
                _ = δ ^ 2 + y ^ 2 := by rw [abs_of_nonneg (sq_nonneg δ), abs_of_nonneg (sq_nonneg y)]
            have hden : y ^ 2 ≤ δ ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg δ)
            calc |δ ^ 2 - y ^ 2| / (δ ^ 2 + y ^ 2) ^ 2
                ≤ (δ ^ 2 + y ^ 2) / (δ ^ 2 + y ^ 2) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg _)
              _ = 1 / (δ ^ 2 + y ^ 2) := by
                  have hne := (hden_pos y).ne'
                  field_simp [hne]
              _ ≤ 1 / y ^ 2 :=
                  div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hy_pos) hden
              _ = y⁻¹ ^ 2 := by rw [inv_pow, one_div]
          calc |u' y| * |w y|
              ≤ y⁻¹ ^ 2 * (1 / v) :=
                mul_le_mul hu'_le (hw_le_inv y) (abs_nonneg _) (by positivity)
            _ = (1 / v) * y⁻¹ ^ 2 := mul_comm _ _
        have hftc : (∫ y : ℝ in c..(9 / 8), (1 / v) * y⁻¹ ^ 2) =
            (1 / v) * (c⁻¹ - (9 / 8 : ℝ)⁻¹) := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          have hderiv_inv : ∀ y ∈ Set.uIcc c (9 / 8),
              HasDerivAt (fun x : ℝ ↦ -x⁻¹) (y⁻¹ ^ 2) y := by
            intro y hy
            rw [Set.uIcc_of_le hc_le] at hy
            have hy_pos : 0 < y := lt_of_lt_of_le hc_pos hy.1
            convert (hasDerivAt_inv hy_pos.ne').neg using 1
            rw [inv_pow, neg_neg]
          have hint_inv : IntervalIntegrable (fun y : ℝ ↦ y⁻¹ ^ 2) MeasureTheory.volume c (9 / 8) := by
            refine ContinuousOn.intervalIntegrable_of_Icc hc_le ?_
            refine ContinuousOn.pow (continuousOn_id.inv₀ fun y hy ↦ ?_) 2
            exact (lt_of_lt_of_le hc_pos hy.1).ne'
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hint_inv]
          ring
        have hval_le : (1 / v) * (c⁻¹ - (9 / 8 : ℝ)⁻¹) ≤ 1 := by
          have hc_inv : c⁻¹ = v := by dsimp [c]; field_simp [hv_pos.ne']
          rw [hc_inv]
          have hsub : v - (9 / 8 : ℝ)⁻¹ ≤ v := by linarith [show (0 : ℝ) ≤ (9 / 8 : ℝ)⁻¹ by positivity]
          calc (1 / v) * (v - (9 / 8 : ℝ)⁻¹)
              ≤ (1 / v) * v := by gcongr
            _ = 1 := by field_simp [hv_pos.ne']
        linarith
      rw [hibp]
      calc |u (9 / 8) * w (9 / 8) - u c * w c - ∫ y : ℝ in c..(9 / 8), u' y * w y|
          ≤ |u (9 / 8) * w (9 / 8) - u c * w c| + |∫ y : ℝ in c..(9 / 8), u' y * w y| :=
            abs_sub _ _
        _ ≤ (|u (9 / 8) * w (9 / 8)| + |u c * w c|) + |∫ y : ℝ in c..(9 / 8), u' y * w y| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (1 + 1) + 1 := by linarith
        _ = 3 := by norm_num
    rw [← hsplit_c]
    exact ((abs_add_le _ _).trans (add_le_add hpart1 hpart2)).trans (by norm_num)
  have hg₂_bound : |∫ y : ℝ in (-9 / 8 : ℝ)..(9 / 8), g₂ y| ≤ 8 := by
    rw [hg₂_even, abs_mul, abs_of_nonneg (by norm_num)]
    linarith
  exact ((abs_add_le _ _).trans (add_le_add hg₁_bound hg₂_bound)).trans (by norm_num)

/-- **T43A.2 (Finite Exponential-Sum $L^2$ Gaussian-Bucket Inequality)**:
Majorizes `1_{[v₀, v₀ + 2]}(v)` by `exp 4 * exp(-(v - v₀)^2)` (or `exp 2 * exp(-(v - v₀)^2 / 2)`),
interchanges `∫ u : ℝ` with the finite double sum over `L`, evaluates each pair via
`_root_.fourierIntegral_gaussian`, and groups into unit integer buckets `m = ⌊ρ.im⌋` via `2ab ≤ a^2 + b^2`. -/
private lemma list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → β) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.length_cons]
      rw [List.map_cons, List.sum_cons, Fin.sum_univ_succ]
      change f a + (List.map f L).sum = f a + ∑ i : Fin L.length, f (L.get i)
      rw [ih]

private lemma sum_fin_filter_eq_list_filter_map_sum (L : List ℂ) (g : ℂ → ℝ) (m : ℤ) :
    (∑ i : Fin L.length, if (m : ℝ) ≤ (L.get i).im ∧ (L.get i).im < (m : ℝ) + 1
        then g (L.get i) else 0) =
      ((L.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)).map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      change (if (m : ℝ) ≤ a.im ∧ a.im < (m : ℝ) + 1 then g a else 0) +
          (∑ i : Fin L.length,
            if (m : ℝ) ≤ (L.get i).im ∧ (L.get i).im < (m : ℝ) + 1
            then g (L.get i) else 0) = _
      rw [ih]
      by_cases h : (m : ℝ) ≤ a.im ∧ a.im < (m : ℝ) + 1
      · simp [h]
      · simp [h]

theorem integral_Icc_norm_sq_exp_sum_le_buckets (L : List ℂ) (c : ℂ → ℂ) (v₀ : ℝ) (M : ℕ)
    (hM : ∀ ρ ∈ L, |ρ.im| ≤ (M : ℝ)) :
    (∫ v : ℝ in Set.Icc v₀ (v₀ + 2),
        ‖(L.map (fun ρ ↦ c ρ * Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)))).sum‖ ^ 2) ≤
      1000 * ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((L.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)).map
          (fun ρ ↦ ‖c ρ‖)).sum ^ 2 := by
  let S : ℝ → ℂ := fun v ↦
    (L.map (fun ρ ↦ c ρ * Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)))).sum
  have hS_cont : Continuous S := by
    suffices ∀ L' : List ℂ,
        Continuous fun v : ℝ ↦
          (L'.map (fun ρ ↦ c ρ * Complex.exp (Complex.I * (ρ.im : ℂ) * (v : ℂ)))).sum from
      this L
    intro L'
    induction L' with
    | nil => simpa using continuous_const
    | cons a L'' ih =>
        simp only [List.map_cons, List.sum_cons]
        refine Continuous.add ?_ ih
        exact continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal))
  let a : Fin L.length → ℂ := fun i ↦
    c (L.get i) * Complex.exp (Complex.I * ((L.get i).im : ℂ) * (v₀ : ℂ))
  let γ : Fin L.length → ℝ := fun i ↦ (L.get i).im
  have ha_norm : ∀ i : Fin L.length, ‖a i‖ = ‖c (L.get i)‖ := by
    intro i
    have hexp : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ) * (v₀ : ℂ))‖ = 1 := by
      intro r
      rw [show Complex.I * (r : ℂ) * (v₀ : ℂ) = ((r * v₀ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    change ‖c (L.get i) * Complex.exp (Complex.I * ((L.get i).im : ℂ) * (v₀ : ℂ))‖ = ‖c (L.get i)‖
    rw [norm_mul, hexp _, mul_one]
  have hS_shift : ∀ u : ℝ,
      S (v₀ + u) = ∑ i : Fin L.length, a i * Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ)) := by
    intro u
    dsimp [S]
    rw [list_map_sum_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c (L.get i) * Complex.exp (Complex.I * ((L.get i).im : ℂ) * ((v₀ + u : ℝ) : ℂ)) =
      (c (L.get i) * Complex.exp (Complex.I * ((L.get i).im : ℂ) * (v₀ : ℂ))) *
        Complex.exp (Complex.I * ((L.get i).im : ℂ) * (u : ℂ))
    rw [mul_assoc (c (L.get i)), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hexp_gauss_int : MeasureTheory.Integrable (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  let C_norm : ℝ := ∑ i : Fin L.length, ‖c (L.get i)‖
  have hS_bound : ∀ v : ℝ, ‖S v‖ ≤ C_norm := by
    intro v
    dsimp [S]
    rw [list_map_sum_eq_fin_sum]
    calc ‖∑ i : Fin L.length, c (L.get i) * Complex.exp (Complex.I * ((L.get i).im : ℂ) * (v : ℂ))‖
        ≤ ∑ i : Fin L.length, ‖c (L.get i) * Complex.exp (Complex.I * ((L.get i).im : ℂ) * (v : ℂ))‖ :=
          norm_sum_le _ _
      _ = C_norm := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, show Complex.I * ((L.get i).im : ℂ) * (v : ℂ) =
              (((L.get i).im * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
  have h_prod_int : MeasureTheory.Integrable
      (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2) := by
    refine (hexp_gauss_int.const_mul (C_norm ^ 2)).mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul
        ((hS_cont.comp (continuous_const.add continuous_id)).norm.pow 2)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), mul_comm (C_norm ^ 2)]
      gcongr
      exact hS_bound (v₀ + u)
  have h_dom_Icc : Real.exp (-2) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖S v‖ ^ 2) ≤
      ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2 := by
    have hIcc_int : MeasureTheory.IntegrableOn (fun v : ℝ ↦ ‖S v‖ ^ 2) (Set.Icc v₀ (v₀ + 2)) :=
      (hS_cont.norm.pow 2).continuousOn.integrableOn_Icc
    have h_mul_int : MeasureTheory.IntegrableOn
        (fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S v‖ ^ 2)
        (Set.Icc v₀ (v₀ + 2)) := by
      have hcont : Continuous (fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S v‖ ^ 2) :=
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).mul
          (hS_cont.norm.pow 2)
      exact hcont.continuousOn.integrableOn_Icc
    have hmono : Real.exp (-2) * (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖S v‖ ^ 2) ≤
        ∫ v : ℝ in Set.Icc v₀ (v₀ + 2), Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S v‖ ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on (hIcc_int.const_mul _) h_mul_int
        measurableSet_Icc fun v hv ↦ ?_
      have hv_sq : (v - v₀) ^ 2 ≤ 4 := by
        have h1 : 0 ≤ v - v₀ := sub_nonneg.mpr hv.1
        have h2 : v - v₀ ≤ 2 := by linarith [hv.2]
        nlinarith
      have hexp : Real.exp (-2) ≤ Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
    have h_global_int : MeasureTheory.Integrable
        (fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S v‖ ^ 2) := by
      have hshift_eq : (fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S v‖ ^ 2) =
          fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S (v₀ + (v - v₀))‖ ^ 2 := by
        ext v; ring_nf
      rw [hshift_eq]
      exact h_prod_int.comp_sub_right v₀
    have hset_le : (∫ v : ℝ in Set.Icc v₀ (v₀ + 2),
          Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S v‖ ^ 2) ≤
        ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S v‖ ^ 2 :=
      MeasureTheory.setIntegral_le_integral h_global_int
        (Filter.Eventually.of_forall fun v ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have htrans : (∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S v‖ ^ 2) =
        ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2 := by
      rw [← MeasureTheory.integral_add_left_eq_self
        (fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (v - v₀) ^ 2) * ‖S v‖ ^ 2) v₀]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      simp only [add_sub_cancel_left]
    linarith
  let H : Fin L.length → Fin L.length → ℝ → ℂ := fun i j u ↦
    (a i * starRingEnd ℂ (a j)) *
      (Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ)) *
        Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2))
  have hH_int : ∀ i j : Fin L.length, MeasureTheory.Integrable (H i j) := by
    intro i j
    refine (hexp_gauss_int.const_mul (‖a i‖ * ‖a j‖)).mono' ?_ ?_
    · refine (continuous_const.mul ((Complex.continuous_exp.comp ?_).mul
        (Complex.continuous_exp.comp ?_))).aestronglyMeasurable
      · exact continuous_const.mul Complex.continuous_ofReal
      · exact continuous_const.mul (Complex.continuous_ofReal.pow 2)
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have hexp1 : ‖Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ))‖ = 1 := by
        rw [show Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ) =
            (((γ i - γ j) * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hexp2 : ‖Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)‖ = Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
        rw [show -(1 / 2 : ℂ) * (u : ℂ) ^ 2 = ((-(1 / 2 : ℝ) * u ^ 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖H i j u‖
          = ‖a i * starRingEnd ℂ (a j)‖ *
              ‖Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ)) *
                Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)‖ := by
              change ‖(a i * starRingEnd ℂ (a j)) *
                (Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ)) *
                  Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2))‖ = _
              rw [norm_mul]
        _ = (‖a i‖ * ‖a j‖) *
              (‖Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ))‖ *
                ‖Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)‖) :=
              congr_arg₂ (· * ·)
                ((norm_mul (a i) (starRingEnd ℂ (a j))).trans (by rw [RCLike.norm_conj]))
                (norm_mul _ _)
        _ ≤ ‖a i‖ * ‖a j‖ * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
              rw [hexp1, hexp2, one_mul]
  have h_re_eq :
      (∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2) =
        (∑ i : Fin L.length, ∑ j : Fin L.length, ∫ u : ℝ, H i j u).re := by
    have h_point : ∀ u : ℝ,
        Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2 =
          (∑ i : Fin L.length, ∑ j : Fin L.length, H i j u).re := by
      intro u
      have h1 : ((‖S (v₀ + u)‖ ^ 2 : ℝ) : ℂ) = S (v₀ + u) * starRingEnd ℂ (S (v₀ + u)) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow]
      have h2 : ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) *
            (S (v₀ + u) * starRingEnd ℂ (S (v₀ + u))) =
          ∑ i : Fin L.length, ∑ j : Fin L.length, H i j u := by
        rw [hS_shift u, map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [H]
        rw [map_mul]
        have hconj_exp :
            starRingEnd ℂ (Complex.exp (Complex.I * (γ j : ℂ) * (u : ℂ))) =
              Complex.exp (-Complex.I * (γ j : ℂ) * (u : ℂ)) := by
          rw [← Complex.exp_conj]
          congr 1
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        have hexp_gauss :
            ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) =
              Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2) := by
          rw [Complex.ofReal_exp]
          congr 1
          push_cast
          ring
        have hexp_comb :
            Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ)) *
                Complex.exp (-Complex.I * (γ j : ℂ) * (u : ℂ)) =
              Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hconj_exp]
        calc ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) *
              (a i * Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ)) *
                (starRingEnd ℂ (a j) * Complex.exp (-Complex.I * (γ j : ℂ) * (u : ℂ))))
            = Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2) *
                (a i * starRingEnd ℂ (a j) *
                  (Complex.exp (Complex.I * (γ i : ℂ) * (u : ℂ)) *
                    Complex.exp (-Complex.I * (γ j : ℂ) * (u : ℂ)))) := by
                rw [hexp_gauss]; ring
          _ = (a i * starRingEnd ℂ (a j)) *
                (Complex.exp (Complex.I * ((γ i - γ j : ℝ) : ℂ) * (u : ℂ)) *
                  Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)) := by
                rw [hexp_comb]; ring
      have h3 : ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : Fin L.length, ∑ j : Fin L.length, H i j u := by
        rw [Complex.ofReal_mul, h1, h2]
      calc Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2
          = ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2 : ℝ) : ℂ).re := rfl
        _ = (∑ i : Fin L.length, ∑ j : Fin L.length, H i j u).re := by rw [h3]
    have h_complex_int : MeasureTheory.Integrable
        (fun u : ℝ ↦ ∑ i : Fin L.length, ∑ j : Fin L.length, H i j u) :=
      MeasureTheory.integrable_finsetSum _ fun i _ ↦
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ hH_int i j
    have h_eq_int :
        (∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2) =
          (∫ u : ℝ, ∑ i : Fin L.length, ∑ j : Fin L.length, H i j u).re := by
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h_point)]
      change (∫ u : ℝ, Complex.reCLM (∑ i : Fin L.length, ∑ j : Fin L.length, H i j u)) =
        Complex.reCLM (∫ u : ℝ, ∑ i : Fin L.length, ∑ j : Fin L.length, H i j u)
      exact Complex.reCLM.integral_comp_comm h_complex_int
    rw [h_eq_int]
    congr 1
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hH_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact MeasureTheory.integral_finsetSum _ fun j _ ↦ hH_int i j
  have h_inner_eval : ∀ i j : Fin L.length,
      ‖∫ u : ℝ, H i j u‖ =
        Real.sqrt (2 * Real.pi) *
          (‖c (L.get i)‖ * ‖c (L.get j)‖ * Real.exp (-(1 / 2 : ℝ) * (γ i - γ j) ^ 2)) := by
    intro i j
    have heq : (∫ u : ℝ, H i j u) =
        (a i * starRingEnd ℂ (a j)) *
          ((Real.pi / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (-((γ i - γ j : ℝ) : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)))) := by
      dsimp [H]
      rw [MeasureTheory.integral_const_mul,
        _root_.fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) ((γ i - γ j : ℝ) : ℂ)]
    rw [heq, norm_mul, norm_mul, RCLike.norm_conj, ha_norm i, ha_norm j, norm_mul]
    have hsqrt : ‖((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)‖ = Real.sqrt (2 * Real.pi) := by
      rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp [Real.sqrt_eq_rpow]
    have hexp_q : ‖Complex.exp (-((γ i - γ j : ℝ) : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)))‖ =
        Real.exp (-(1 / 2 : ℝ) * (γ i - γ j) ^ 2) := by
      have : -((γ i - γ j : ℝ) : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) =
          (((-(1 / 2 : ℝ) * (γ i - γ j) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hsqrt, hexp_q]
    ring
  let m_of : Fin L.length → ℤ := fun i ↦ ⌊γ i⌋
  let I_M : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hm_mem : ∀ i : Fin L.length, m_of i ∈ I_M := by
    intro i
    have hi_M : |γ i| ≤ (M : ℝ) := hM (L.get i) (List.get_mem L i)
    have hlo : (-(M : ℤ) : ℝ) ≤ γ i := by push_cast; linarith [neg_abs_le (γ i)]
    have hhi : γ i ≤ (M : ℝ) := by linarith [le_abs_self (γ i)]
    refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr hlo, ?_⟩
    exact Int.floor_le_iff.mpr (by push_cast; linarith)
  let w : ℤ → ℝ := fun k ↦ Real.exp (-(1 / 2 : ℝ) * (max (0 : ℝ) (|(k : ℝ)| - 1)) ^ 2)
  have hw_nonneg : ∀ k : ℤ, 0 ≤ w k := fun k ↦ (Real.exp_pos _).le
  have hw_symm : ∀ k : ℤ, w (-k) = w k := by
    intro k
    dsimp [w]
    simp only [Int.cast_neg, abs_neg]
  have h_gap : ∀ i j : Fin L.length,
      Real.exp (-(1 / 2 : ℝ) * (γ i - γ j) ^ 2) ≤ w (m_of i - m_of j) := by
    intro i j
    dsimp [w]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (m_of i : ℝ) ≤ γ i := Int.floor_le (γ i)
    have h2 : γ i < (m_of i : ℝ) + 1 := Int.lt_floor_add_one (γ i)
    have h3 : (m_of j : ℝ) ≤ γ j := Int.floor_le (γ j)
    have h4 : γ j < (m_of j : ℝ) + 1 := Int.lt_floor_add_one (γ j)
    have hd_le : max (0 : ℝ) (|((m_of i - m_of j : ℤ) : ℝ)| - 1) ≤ |γ i - γ j| := by
      refine max_le (abs_nonneg _) ?_
      push_cast
      rw [sub_le_iff_le_add, abs_sub_le_iff]
      constructor
      · linarith [le_abs_self (γ i - γ j)]
      · linarith [neg_abs_le (γ i - γ j)]
    have hsq_le : (max (0 : ℝ) (|((m_of i - m_of j : ℤ) : ℝ)| - 1)) ^ 2 ≤ (γ i - γ j) ^ 2 := by
      rw [← sq_abs (γ i - γ j)]
      exact sq_le_sq' (by linarith [le_max_left (0 : ℝ) (|((m_of i - m_of j : ℤ) : ℝ)| - 1)]) hd_le
    linarith
  let B : ℤ → ℝ := fun m ↦
    ((L.filter (fun ρ ↦ (m : ℝ) ≤ ρ.im ∧ ρ.im < (m : ℝ) + 1)).map (fun ρ ↦ ‖c ρ‖)).sum
  have hB_eq : ∀ m : ℤ,
      B m = ∑ i ∈ Finset.univ.filter (fun i : Fin L.length ↦ m_of i = m), ‖c (L.get i)‖ := by
    intro m
    dsimp [B]
    rw [← sum_fin_filter_eq_list_filter_map_sum L (fun ρ ↦ ‖c ρ‖) m, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff : m_of i = m ↔ (m : ℝ) ≤ (L.get i).im ∧ (L.get i).im < (m : ℝ) + 1 :=
      Int.floor_eq_iff
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mpr h1) h2
    · exact absurd (hiff.mp h2) h1
    · rfl
  have h_group :
      (∑ i : Fin L.length, ∑ j : Fin L.length,
          ‖c (L.get i)‖ * ‖c (L.get j)‖ * w (m_of i - m_of j)) =
        ∑ m₁ ∈ I_M, ∑ m₂ ∈ I_M, B m₁ * B m₂ * w (m₁ - m₂) := by
    have hsplit_i : ∀ f : Fin L.length → ℝ,
        (∑ i : Fin L.length, f i) =
          ∑ m ∈ I_M, ∑ i ∈ Finset.univ.filter (fun i : Fin L.length ↦ m_of i = m), f i := by
      intro f
      exact (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hm_mem i) f).symm
    rw [hsplit_i]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    have hinner_j : ∀ i ∈ Finset.univ.filter (fun i : Fin L.length ↦ m_of i = m₁),
        (∑ j : Fin L.length, ‖c (L.get i)‖ * ‖c (L.get j)‖ * w (m_of i - m_of j)) =
          ‖c (L.get i)‖ * ∑ m₂ ∈ I_M, B m₂ * w (m₁ - m₂) := by
      intro i hi
      have hm1 : m_of i = m₁ := (Finset.mem_filter.mp hi).2
      rw [hm1, hsplit_i]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [hB_eq m₂, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hm2 : m_of j = m₂ := (Finset.mem_filter.mp hj).2
      rw [hm2]
      ring
    rw [Finset.sum_congr rfl hinner_j, ← Finset.sum_mul, ← hB_eq m₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    ring
  have hw_Icc_bound : ∀ N : ℕ,
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w k) ≤ 7 := by
    have h_ind : ∀ N : ℕ,
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w k) ≤
          1 + 2 * ∑ n ∈ Finset.range N, (2 / 3 : ℝ) ^ n := by
      intro N
      induction N with
      | zero =>
          simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
            Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
          dsimp [w]
          simp
      | succ n ih =>
          have h_split_top :
              Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
                insert ((n + 1 : ℕ) : ℤ)
                  (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
            omega
          have h1_not : ((n + 1 : ℕ) : ℤ) ∉
              insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
            omega
          have h2_not : (-((n + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
            simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]
            omega
          rw [h_split_top, Finset.sum_insert h1_not, Finset.sum_insert h2_not, hw_symm, Nat.cast_succ]
          have hw_step : w ((n : ℤ) + 1) ≤ (2 / 3 : ℝ) ^ n := by
            dsimp [w]
            have hcast : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
            rw [hcast, abs_of_nonneg (by positivity), add_sub_cancel_right,
              max_eq_right (Nat.cast_nonneg n)]
            have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              rcases n with _ | k
              · simp
              · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
                nlinarith
            have hexp1 : Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ 2) ≤
                Real.exp (-(1 / 2 : ℝ) * (n : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
            have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
              have hle : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
                linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
              rw [Real.exp_neg]
              exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
            calc Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ 2)
                ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ)) := hexp1
              _ = Real.exp ((n : ℕ) * (-(1 / 2 : ℝ))) := by ring_nf
              _ = (Real.exp (-(1 / 2 : ℝ))) ^ n := by rw [Real.exp_nat_mul]
              _ ≤ (2 / 3 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half n
          rw [Finset.sum_range_succ]
          linarith
    have hgeom : ∀ N : ℕ, (∑ n ∈ Finset.range N, (2 / 3 : ℝ) ^ n) ≤ 3 := by
      intro N
      rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
      have hpow : 0 ≤ (2 / 3 : ℝ) ^ N := pow_nonneg (by norm_num) N
      rw [show ((2 / 3 : ℝ) ^ N - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ N) by ring]
      linarith
    intro N
    linarith [h_ind N, hgeom N]
  have hw_row_bound : ∀ m₁ ∈ I_M, (∑ m₂ ∈ I_M, w (m₁ - m₂)) ≤ 7 := by
    intro m₁ hm₁
    have hsub : Finset.image (fun m₂ : ℤ ↦ m₁ - m₂) I_M ⊆
        Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m₂, hm₂, rfl⟩
      rw [Finset.mem_Icc] at hm₁ hm₂ ⊢
      have h2M : ((2 * M : ℕ) : ℤ) = 2 * (M : ℤ) := by push_cast; ring
      rw [h2M]
      omega
    have heq : (∑ m₂ ∈ I_M, w (m₁ - m₂)) =
        ∑ k ∈ Finset.image (fun m₂ : ℤ ↦ m₁ - m₂) I_M, w k := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      dsimp only at hxy
      omega
    rw [heq]
    calc (∑ k ∈ Finset.image (fun m₂ : ℤ ↦ m₁ - m₂) I_M, w k)
        ≤ ∑ k ∈ Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ), w k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ hw_nonneg k)
      _ ≤ 7 := hw_Icc_bound (2 * M)
  have h_bucket_bound :
      (∑ m₁ ∈ I_M, ∑ m₂ ∈ I_M, B m₁ * B m₂ * w (m₁ - m₂)) ≤
        7 * ∑ m ∈ I_M, B m ^ 2 := by
    have h2 : (∑ m₁ ∈ I_M, ∑ m₂ ∈ I_M, B m₁ * B m₂ * w (m₁ - m₂)) ≤
        ∑ m₁ ∈ I_M, ∑ m₂ ∈ I_M, ((B m₁ ^ 2 + B m₂ ^ 2) / 2) * w (m₁ - m₂) := by
      refine Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ ?_
      have hsq : B m₁ * B m₂ ≤ (B m₁ ^ 2 + B m₂ ^ 2) / 2 := by
        linarith [two_mul_le_add_sq (B m₁) (B m₂)]
      exact mul_le_mul_of_nonneg_right hsq (hw_nonneg _)
    have hsplit_sum :
        (∑ m₁ ∈ I_M, ∑ m₂ ∈ I_M, ((B m₁ ^ 2 + B m₂ ^ 2) / 2) * w (m₁ - m₂)) =
          (1 / 2 : ℝ) * (∑ m₁ ∈ I_M, B m₁ ^ 2 * ∑ m₂ ∈ I_M, w (m₁ - m₂)) +
            (1 / 2 : ℝ) * (∑ m₂ ∈ I_M, B m₂ ^ 2 * ∑ m₁ ∈ I_M, w (m₁ - m₂)) := by
      have h1 : ∀ m₁ m₂ : ℤ,
          ((B m₁ ^ 2 + B m₂ ^ 2) / 2) * w (m₁ - m₂) =
            (1 / 2 : ℝ) * (B m₁ ^ 2 * w (m₁ - m₂)) +
              (1 / 2 : ℝ) * (B m₂ ^ 2 * w (m₁ - m₂)) := fun m₁ m₂ ↦ by ring
      have hsum_left : (∑ m₁ ∈ I_M, ∑ m₂ ∈ I_M, B m₁ ^ 2 * w (m₁ - m₂)) =
          ∑ m₁ ∈ I_M, B m₁ ^ 2 * ∑ m₂ ∈ I_M, w (m₁ - m₂) :=
        Finset.sum_congr rfl fun m₁ _ ↦ (Finset.mul_sum ..).symm
      have hsum_right : (∑ m₁ ∈ I_M, ∑ m₂ ∈ I_M, B m₂ ^ 2 * w (m₁ - m₂)) =
          ∑ m₂ ∈ I_M, B m₂ ^ 2 * ∑ m₁ ∈ I_M, w (m₁ - m₂) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m₂ _ ↦ (Finset.mul_sum ..).symm
      simp_rw [h1, Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      rw [hsum_right]
    have hleft : (∑ m₁ ∈ I_M, B m₁ ^ 2 * ∑ m₂ ∈ I_M, w (m₁ - m₂)) ≤ 7 * ∑ m ∈ I_M, B m ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m₁ hm₁ ↦ ?_
      rw [mul_comm 7 (B m₁ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hw_row_bound m₁ hm₁) (sq_nonneg _)
    have hright : (∑ m₂ ∈ I_M, B m₂ ^ 2 * ∑ m₁ ∈ I_M, w (m₁ - m₂)) ≤ 7 * ∑ m ∈ I_M, B m ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m₂ hm₂ ↦ ?_
      have hrow2 : (∑ m₁ ∈ I_M, w (m₁ - m₂)) ≤ 7 := by
        have : (∑ m₁ ∈ I_M, w (m₁ - m₂)) = ∑ m₁ ∈ I_M, w (m₂ - m₁) := by
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          rw [← hw_symm (m₂ - m₁), neg_sub]
        rw [this]
        exact hw_row_bound m₂ hm₂
      rw [mul_comm 7 (B m₂ ^ 2)]
      exact mul_le_mul_of_nonneg_left hrow2 (sq_nonneg _)
    linarith
  have hexp2_lt : Real.exp 2 < 9 := by
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [he2]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 := by
    have h2pi : 2 * Real.pi < 9 := by linarith [Real.pi_lt_four]
    calc Real.sqrt (2 * Real.pi) < Real.sqrt (3 ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have h_sumB_nonneg : 0 ≤ ∑ m ∈ I_M, B m ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h_int_u_bound :
      (∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2) ≤
        Real.sqrt (2 * Real.pi) * (7 * ∑ m ∈ I_M, B m ^ 2) := by
    calc (∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) * ‖S (v₀ + u)‖ ^ 2)
        = (∑ i : Fin L.length, ∑ j : Fin L.length, ∫ u : ℝ, H i j u).re := h_re_eq
      _ ≤ ‖∑ i : Fin L.length, ∑ j : Fin L.length, ∫ u : ℝ, H i j u‖ := Complex.re_le_norm _
      _ ≤ ∑ i : Fin L.length, ∑ j : Fin L.length, ‖∫ u : ℝ, H i j u‖ := by
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
      _ = Real.sqrt (2 * Real.pi) *
            ∑ i : Fin L.length, ∑ j : Fin L.length,
              ‖c (L.get i)‖ * ‖c (L.get j)‖ * Real.exp (-(1 / 2 : ℝ) * (γ i - γ j) ^ 2) := by
          simp_rw [h_inner_eval, ← Finset.mul_sum]
      _ ≤ Real.sqrt (2 * Real.pi) *
            ∑ i : Fin L.length, ∑ j : Fin L.length,
              ‖c (L.get i)‖ * ‖c (L.get j)‖ * w (m_of i - m_of j) := by
          gcongr with i _ j _
          exact h_gap i j
      _ = Real.sqrt (2 * Real.pi) * ∑ m₁ ∈ I_M, ∑ m₂ ∈ I_M, B m₁ * B m₂ * w (m₁ - m₂) := by
          rw [h_group]
      _ ≤ Real.sqrt (2 * Real.pi) * (7 * ∑ m ∈ I_M, B m ^ 2) := by
          gcongr
  have hexp2_mul : Real.exp 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_add]
    simp
  calc (∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖S v‖ ^ 2)
      = Real.exp 2 * (Real.exp (-2) * ∫ v : ℝ in Set.Icc v₀ (v₀ + 2), ‖S v‖ ^ 2) := by
        rw [← mul_assoc, hexp2_mul, one_mul]
    _ ≤ Real.exp 2 * (Real.sqrt (2 * Real.pi) * (7 * ∑ m ∈ I_M, B m ^ 2)) :=
        mul_le_mul_of_nonneg_left (h_dom_Icc.trans h_int_u_bound) (Real.exp_pos 2).le
    _ = (Real.exp 2 * Real.sqrt (2 * Real.pi) * 7) * ∑ m ∈ I_M, B m ^ 2 := by ring
    _ ≤ 1000 * ∑ m ∈ I_M, B m ^ 2 := by
        gcongr
        nlinarith [Real.exp_pos (2 : ℝ), Real.sqrt_nonneg (2 * Real.pi)]

/-- **T43A.3 (`δ⁻¹`-Free Two-Regime Bound on `dslope (symSecondDiffKernel η)`)**:
Splits on `1 / 8 ≤ ‖s - ρ‖` (direct quotient bound) vs `‖s - ρ‖ < 1 / 8` (Cauchy derivative bound
on `Metric.closedBall ρ (1 / 8)` inside `Metric.closedBall ρ (1 / 4) ⊆ {w | 1 / 4 ≤ w.re ∧ w.re ≤ 3 / 4}`
plus `Convex.norm_image_sub_le_of_norm_deriv_le`). -/
private lemma norm_symSecondDiffKernel_le_min_quarter {η : ℝ} {s : ℂ}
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
    have hnum2 : ‖((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (s + 1)‖ ≤
        (5 / 2 : ℝ) * (3 / 2 : ℝ) ^ 2 := by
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

private lemma differentiableAt_symSecondDiffKernel {η : ℝ} {w : ℂ}
    (hη0 : 0 < η) (hw : 0 < w.re) :
    DifferentiableAt ℂ (symSecondDiffKernel η) w := by
  have ha_ne : ((1 + η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hw; linarith
  have hw1_ne : w + 1 ≠ 0 := by
    intro h0
    have : (w + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at this
    linarith
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ ((1 + η : ℝ) : ℂ) ^ (2 * (z + 1))) w := by
    refine DifferentiableAt.const_cpow ?_ (Or.inl ha_ne)
    exact (differentiableAt_id.add (differentiableAt_const _)).const_mul 2
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (z + 1)) w := by
    refine (DifferentiableAt.const_cpow ?_ (Or.inl ha_ne)).const_mul _
    exact differentiableAt_id.add (differentiableAt_const _)
  have hnum : DifferentiableAt ℂ
      (fun z : ℂ ↦ ((1 + η : ℝ) : ℂ) ^ (2 * (z + 1)) -
        ((2 + η : ℝ) : ℂ) * ((1 + η : ℝ) : ℂ) ^ (z + 1) + ((1 + η : ℝ) : ℂ)) w :=
    (h1.sub h2).add (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1)) w :=
    differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _))
  exact hnum.div hden (mul_ne_zero hw_ne hw1_ne)

private lemma norm_sq_ge_one_add_im_div_eight {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    (1 + |s.im|) ^ 2 ≤ 8 * ‖s‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : 1 / 4 ≤ s.re * s.re := by nlinarith
  have him_sq : s.im * s.im = |s.im| ^ 2 := by rw [sq_abs]; ring
  have h2ab : 2 * |s.im| ≤ 1 + |s.im| ^ 2 := by nlinarith [sq_nonneg (|s.im| - 1)]
  nlinarith

private lemma norm_sq_ge_one_add_im_div_thirty {ρ s : ℂ}
    (hρ : ρ.re = 1 / 2) (him : |ρ.im - s.im| ≤ 9 / 8) :
    (1 + |s.im|) ^ 2 ≤ 30 * ‖ρ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hρ]
  have hsim : |s.im| ≤ |ρ.im| + 9 / 8 := by
    have : |s.im| - |ρ.im| ≤ |s.im - ρ.im| := abs_sub_abs_le_abs_sub s.im ρ.im
    rw [abs_sub_comm] at him
    linarith
  have h0 : 0 ≤ 1 + |s.im| := by positivity
  have hsq : (1 + |s.im|) ^ 2 ≤ (17 / 8 + |ρ.im|) ^ 2 := by nlinarith
  have h2ab : 2 * (17 / 8 : ℝ) * |ρ.im| ≤ (17 / 8 : ℝ) * (1 + |ρ.im| ^ 2) := by
    nlinarith [sq_nonneg (|ρ.im| - 1)]
  have him_sq : ρ.im * ρ.im = |ρ.im| ^ 2 := by rw [sq_abs]; ring
  nlinarith

private lemma norm_sq_ge_one_add_im_div_sixty {w s : ℂ}
    (hw : 1 / 4 ≤ w.re) (him : |w.im - s.im| ≤ 3 / 8) :
    (1 + |s.im|) ^ 2 ≤ 60 * ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : 1 / 16 ≤ w.re * w.re := by nlinarith
  have hsim : |s.im| ≤ |w.im| + 3 / 8 := by
    have : |s.im| - |w.im| ≤ |s.im - w.im| := abs_sub_abs_le_abs_sub s.im w.im
    rw [abs_sub_comm] at him
    linarith
  have h0 : 0 ≤ 1 + |s.im| := by positivity
  have hsq : (1 + |s.im|) ^ 2 ≤ (11 / 8 + |w.im|) ^ 2 := by nlinarith
  have h2ab : 2 * (11 / 8 : ℝ) * |w.im| ≤ (11 / 8 : ℝ) * (1 + |w.im| ^ 2) := by
    nlinarith [sq_nonneg (|w.im| - 1)]
  have him_sq : w.im * w.im = |w.im| ^ 2 := by rw [sq_abs]; ring
  nlinarith

theorem norm_dslope_symSecondDiffKernel_le_min {η : ℝ} {ρ s : ℂ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hρ : ρ.re = 1 / 2)
    (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re ≤ 3 / 4) (him : |ρ.im - s.im| ≤ 9 / 8) :
    ‖dslope (symSecondDiffKernel η) ρ s‖ ≤ min (512 * η ^ 2) (20000 / (1 + |s.im|) ^ 2) := by
  have hρ_bound : ‖symSecondDiffKernel η ρ‖ ≤ min (16 * η ^ 2) (20 / ‖ρ‖ ^ 2) :=
    norm_symSecondDiffKernel_le_min_quarter hη0 hη (by linarith) (by linarith)
  have hs_bound : ‖symSecondDiffKernel η s‖ ≤ min (16 * η ^ 2) (20 / ‖s‖ ^ 2) :=
    norm_symSecondDiffKernel_le_min_quarter hη0 hη (by linarith) (by linarith)
  have h1s_pos : 0 < (1 + |s.im|) ^ 2 := sq_pos_of_pos (by positivity)
  by_cases hfar : 1 / 8 ≤ ‖s - ρ‖
  · have hs_ne : s ≠ ρ := by
      intro h0
      rw [h0, sub_self, norm_zero] at hfar
      linarith
    rw [dslope_of_ne _ hs_ne, slope_def_field, norm_div]
    have hquot_le : ‖symSecondDiffKernel η s - symSecondDiffKernel η ρ‖ / ‖s - ρ‖ ≤
        8 * (‖symSecondDiffKernel η s‖ + ‖symSecondDiffKernel η ρ‖) := by
      calc ‖symSecondDiffKernel η s - symSecondDiffKernel η ρ‖ / ‖s - ρ‖
          ≤ (‖symSecondDiffKernel η s‖ + ‖symSecondDiffKernel η ρ‖) / (1 / 8) :=
            div_le_div₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_sub_le _ _)
              (by norm_num) hfar
        _ = 8 * (‖symSecondDiffKernel η s‖ + ‖symSecondDiffKernel η ρ‖) := by ring
    refine hquot_le.trans (le_min ?_ ?_)
    · have h1 := hs_bound.trans (min_le_left _ _)
      have h2 := hρ_bound.trans (min_le_left _ _)
      nlinarith [sq_nonneg η]
    · have h1 := hs_bound.trans (min_le_right _ _)
      have h2 := hρ_bound.trans (min_le_right _ _)
      have hs_sq_ge : (1 + |s.im|) ^ 2 ≤ 8 * ‖s‖ ^ 2 :=
        norm_sq_ge_one_add_im_div_eight hs1
      have hρ_sq_ge : (1 + |s.im|) ^ 2 ≤ 30 * ‖ρ‖ ^ 2 :=
        norm_sq_ge_one_add_im_div_thirty hρ him
      have hs_pos : 0 < ‖s‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith only [hs1, sq_nonneg s.im]
      have hρ_pos : 0 < ‖ρ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hρ]
        nlinarith only [sq_nonneg ρ.im]
      have h1' : 20 / ‖s‖ ^ 2 ≤ 160 / (1 + |s.im|) ^ 2 := by
        rw [div_le_div_iff₀ hs_pos h1s_pos]
        nlinarith only [hs_sq_ge]
      have h2' : 20 / ‖ρ‖ ^ 2 ≤ 600 / (1 + |s.im|) ^ 2 := by
        rw [div_le_div_iff₀ hρ_pos h1s_pos]
        nlinarith only [hρ_sq_ge]
      calc 8 * (‖symSecondDiffKernel η s‖ + ‖symSecondDiffKernel η ρ‖)
          ≤ 8 * (20 / ‖s‖ ^ 2 + 20 / ‖ρ‖ ^ 2) := by gcongr
        _ ≤ 8 * (160 / (1 + |s.im|) ^ 2 + 600 / (1 + |s.im|) ^ 2) := by gcongr
        _ = 6080 / (1 + |s.im|) ^ 2 := by ring
        _ ≤ 20000 / (1 + |s.im|) ^ 2 := by gcongr; norm_num
  · push Not at hfar
    have hs_in_ball : s ∈ Metric.closedBall ρ (1 / 8) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hfar.le
    have hρ_in_ball : ρ ∈ Metric.closedBall ρ (1 / 8) := by
      rw [Metric.mem_closedBall, dist_self]
      norm_num
    have hball_sub : ∀ z ∈ Metric.closedBall ρ (1 / 8),
        Metric.closedBall z (1 / 8) ⊆ Metric.closedBall ρ (1 / 4) := by
      intro z hz w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hz hw ⊢
      calc ‖w - ρ‖ = ‖(w - z) + (z - ρ)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - ρ‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 8 := add_le_add hw hz
        _ = 1 / 4 := by norm_num
    have hquarter_re : ∀ w ∈ Metric.closedBall ρ (1 / 4), 1 / 4 ≤ w.re ∧ w.re ≤ 3 / 4 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hre : |w.re - ρ.re| ≤ ‖w - ρ‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - ρ)
      rw [hρ] at hre
      constructor <;> linarith [abs_le.mp (hre.trans hw)]
    have hquarter_diff : ∀ w ∈ Metric.closedBall ρ (1 / 4),
        DifferentiableAt ℂ (symSecondDiffKernel η) w := by
      intro w hw
      exact differentiableAt_symSecondDiffKernel hη0 (by linarith [(hquarter_re w hw).1])
    have hquarter_bound : ∀ w ∈ Metric.closedBall ρ (1 / 4),
        ‖symSecondDiffKernel η w‖ ≤ min (16 * η ^ 2) (1200 / (1 + |s.im|) ^ 2) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := hquarter_re w hw
      have hw_min := norm_symSecondDiffKernel_le_min_quarter hη0 hη hw1 (by linarith)
      refine hw_min.trans (min_le_min le_rfl ?_)
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hw_im : |w.im - ρ.im| ≤ 1 / 4 := by
        calc |w.im - ρ.im| = |(w - ρ).im| := by simp
          _ ≤ ‖w - ρ‖ := Complex.abs_im_le_norm _
          _ ≤ 1 / 4 := hw
      have hs_im : |s.im - ρ.im| ≤ 1 / 8 := by
        calc |s.im - ρ.im| = |(s - ρ).im| := by simp
          _ ≤ ‖s - ρ‖ := Complex.abs_im_le_norm _
          _ ≤ 1 / 8 := hfar.le
      have hw_im_s : |w.im - s.im| ≤ 3 / 8 := by
        calc |w.im - s.im| = |(w.im - ρ.im) - (s.im - ρ.im)| := by ring_nf
          _ ≤ |w.im - ρ.im| + |s.im - ρ.im| := abs_sub _ _
          _ ≤ 1 / 4 + 1 / 8 := add_le_add hw_im hs_im
          _ = 3 / 8 := by norm_num
      have hw_sq_ge : (1 + |s.im|) ^ 2 ≤ 60 * ‖w‖ ^ 2 :=
        norm_sq_ge_one_add_im_div_sixty hw1 hw_im_s
      have hw_pos : 0 < ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith only [hw1, sq_nonneg w.im]
      rw [div_le_div_iff₀ hw_pos h1s_pos]
      nlinarith only [hw_sq_ge]
    let C_ball : ℝ := min (16 * η ^ 2) (1200 / (1 + |s.im|) ^ 2)
    have hderiv_ball : ∀ z ∈ Metric.closedBall ρ (1 / 8),
        ‖deriv (symSecondDiffKernel η) z‖ ≤ 8 * C_ball := by
      intro z hz
      have hdiff_on_cl : DiffContOnCl ℂ (symSecondDiffKernel η) (Metric.ball z (1 / 8)) := by
        have hsub_cl : closure (Metric.ball z (1 / 8)) ⊆ Metric.closedBall ρ (1 / 4) :=
          Metric.closure_ball_subset_closedBall.trans (hball_sub z hz)
        refine ⟨fun w hw ↦ (hquarter_diff w (hsub_cl (subset_closure hw))).differentiableWithinAt,
          fun w hw ↦ (hquarter_diff w (hsub_cl hw)).continuousAt.continuousWithinAt⟩
      have hsphere : ∀ w ∈ Metric.sphere z (1 / 8), ‖symSecondDiffKernel η w‖ ≤ C_ball := by
        intro w hw
        exact hquarter_bound w (hball_sub z hz (Metric.sphere_subset_closedBall hw))
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (by norm_num : (0 : ℝ) < 1 / 8) hdiff_on_cl hsphere
      simpa [div_div] using hcauchy.trans_eq (by ring)
    have h_dslope_bound : ‖dslope (symSecondDiffKernel η) ρ s‖ ≤ 8 * C_ball := by
      by_cases hsr : s = ρ
      · rw [hsr, dslope_same]
        exact hderiv_ball ρ hρ_in_ball
      · rw [dslope_of_ne _ hsr, slope_def_field, norm_div]
        have hdiff_ball : ∀ z ∈ Metric.closedBall ρ (1 / 8),
            DifferentiableAt ℂ (symSecondDiffKernel η) z :=
          fun z hz ↦ hquarter_diff z (hball_sub ρ hρ_in_ball (by
            rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
            linarith))
        have hmvt := (convex_closedBall ρ (1 / 8)).norm_image_sub_le_of_norm_deriv_le
          hdiff_ball hderiv_ball hρ_in_ball hs_in_ball
        have hnorm_pos : 0 < ‖s - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsr)
        exact (div_le_iff₀ hnorm_pos).mpr hmvt
    refine h_dslope_bound.trans (le_min ?_ ?_)
    · have : C_ball ≤ 16 * η ^ 2 := min_le_left _ _
      nlinarith [sq_nonneg η]
    · have : C_ball ≤ 1200 / (1 + |s.im|) ^ 2 := min_le_right _ _
      calc 8 * C_ball ≤ 8 * (1200 / (1 + |s.im|) ^ 2) := by gcongr
        _ = 9600 / (1 + |s.im|) ^ 2 := by ring
        _ ≤ 20000 / (1 + |s.im|) ^ 2 := by gcongr; norm_num

end Andrica
