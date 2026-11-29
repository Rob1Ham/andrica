import Andrica.PairedPerronKernel
import Andrica.SparseProductSquareRecurrence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lower bounds for the magnitude of a weighted Perron integral on the inverse-width band
-/

namespace Andrica

private theorem width_norm (d t : ℝ) (hd : 0 ≤ d) (ht : 0 < t) :
    ‖perronWidthKernel d t‖ = |2 * Real.sin (t * Real.log (1 + d) / 2)| / t := by
  rw [perronWidthKernel_of_ne_zero d t hd ht.ne', norm_div, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    mul_comm ((t * Real.log (1 + d) : ℝ) : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

/-- The damped difference of the short and long interval kernels retains a fixed fraction
of the short width on the band 1 ≤ t*d ≤ 2. -/
theorem damped_paired_perron_band_lower {d b t η : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hb : 16 * d ≤ b)
    (ht1 : 1 ≤ t * d) (ht2 : t * d ≤ 2) (hηt : η * t ≤ 1 / 2) :
    d / 16 ≤ Real.exp (-η * t) *
      ‖perronWidthKernel d t - ((d / b : ℝ) : ℂ) * perronWidthKernel b t‖ := by
  have ht : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans_le ht1) hd.le
  have hb0 : 0 < b := by linarith
  have hloglo : d / 2 ≤ Real.log (1 + d) := by
    have hx : 0 < 1+d := by positivity
    have h := Real.one_sub_inv_le_log_of_pos hx
    have hhalf : d / 2 ≤ d / (1 + d) := by
      apply (le_div_iff₀ hx).mpr
      nlinarith [mul_le_mul_of_nonneg_left hd1 hd.le]
    have heq : d / (1 + d) = 1 - (1+d)⁻¹ := by field_simp; ring
    exact hhalf.trans (heq ▸ h)
  have hloghi : Real.log (1+d) ≤ d := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+d)]
  let v := t * Real.log (1+d) / 2
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg ht.le (Real.log_nonneg (by linarith))) (by norm_num)
  have hv1 : v ≤ 1 := by dsimp [v]; nlinarith [mul_le_mul_of_nonneg_left hloghi ht.le]
  have hπ : (1/2:ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hsin : v / 2 ≤ Real.sin v := by
    have h := Real.mul_le_sin hv0 (by linarith [Real.pi_gt_three])
    linarith [mul_le_mul_of_nonneg_right hπ hv0]
  have hshort : d / 4 ≤ ‖perronWidthKernel d t‖ := by
    rw [width_norm d t hd.le ht, le_div_iff₀ ht]
    change _ ≤ |2 * Real.sin v|
    have hl := mul_le_mul_of_nonneg_left hloglo ht.le
    dsimp only [v] at hsin
    nlinarith [le_abs_self (2 * Real.sin (t * Real.log (1+d) / 2))]
  have hlong : ‖perronWidthKernel b t‖ ≤ 2 / t := by
    rw [width_norm b t hb0.le ht]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [abs_mul]
    nlinarith [Real.abs_sin_le_one (t * Real.log (1+b) / 2), abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hlong' : ‖((d / b : ℝ) : ℂ) * perronWidthKernel b t‖ ≤ d / 8 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd.le hb0.le)]
    have h1 : d / b ≤ 1/16 := (div_le_iff₀ hb0).mpr (by linarith)
    have h2 : 2 / t ≤ 2*d := (div_le_iff₀ ht).mpr (by nlinarith)
    nlinarith [mul_le_mul h1 (hlong.trans h2) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/16)]
  have hdiff : d/8 ≤ ‖perronWidthKernel d t - ((d/b:ℝ):ℂ) * perronWidthKernel b t‖ := by
    linarith [norm_sub_norm_le (perronWidthKernel d t) (((d/b:ℝ):ℂ)*perronWidthKernel b t)]
  have hexp : 1/2 ≤ Real.exp (-η*t) := by linarith [Real.add_one_le_exp (-η*t)]
  nlinarith only [mul_le_mul hexp hdiff (by positivity : 0 ≤ d/8) (by positivity : 0 ≤ Real.exp (-η*t))]

/-- The damped paired Perron kernel captures a fixed fraction of coefficient energy
on its inverse-width band when the Dirichlet polynomial is sufficiently short. -/
theorem damped_paired_perron_weighted_square_band_lower
    {d b η : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hb : 16*d ≤ b)
    (hη : 0 ≤ η) (hηd : 2*η/d ≤ 1/2) (N : ℕ) (a : ℕ → ℂ)
    (hN : 40*(N : ℝ) ≤ 1/d) :
    (1/32 : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖^2 ≤
      ∫ t in (1/d)..(2/d), Real.exp (-η*t) *
        ‖perronWidthKernel d t - ((d/b : ℝ) : ℂ) * perronWidthKernel b t‖ *
        ‖dirichletOn (Finset.Icc 1 N) a t‖^2 := by
  let F := dirichletOn (Finset.Icc 1 N) a
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : 0 < 1/d := by positivity
  have hab : 1/d ≤ 2/d := div_le_div_of_nonneg_right (by norm_num) hd.le
  have hF : Continuous F := dirichletOn_continuous _ (fun n hn => (Finset.mem_Icc.mp hn).1) a
  have hpow : Continuous (fun t => ‖F t‖^2) := hF.norm.pow 2
  have hsum : (1/d-20*(N : ℝ))*E ≤ ∫ t in (1/d)..(2/d), ‖F t‖^2 := by
    simpa only [E, F, dirichletOn, show 1/d+1/d = 2/d by ring] using
      dirichletPoly_integral_shift_norm_sq_ge (1/d) hT.le N a
  have hk (s : ℝ) (hs : 0 ≤ s) :
      ContinuousOn (perronWidthKernel s) (Set.Icc (1/d) (2/d)) := by
    have hn : Continuous (fun t : ℝ =>
        Complex.exp (((t * Real.log (1+s) : ℝ) : ℂ)*Complex.I) - 1) := by fun_prop
    have he : Continuous (fun t : ℝ => (t : ℂ)*Complex.I) := by fun_prop
    have hne (t : ℝ) (ht : t ∈ Set.Icc (1/d) (2/d)) : t ≠ 0 := (hT.trans_le ht.1).ne'
    exact (hn.continuousOn.div he.continuousOn (fun t ht =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hne t ht)) Complex.I_ne_zero)).congr
      (fun t ht => perronWidthKernel_of_ne_zero s t hs (hne t ht))
  have hker := ((hk d hd.le).sub
    (continuousOn_const.mul (hk b (by linarith)) :
      ContinuousOn (fun t => ((d/b : ℝ) : ℂ)*perronWidthKernel b t)
        (Set.Icc (1/d) (2/d)))).norm
  have hexp : Continuous (fun t : ℝ => Real.exp (-η*t)) := by fun_prop
  calc
    (1/32 : ℝ)*E = (d/16)*((1/d/2)*E) := by field_simp [hd.ne']; ring
    _ ≤ (d/16)*((1/d-20*(N : ℝ))*E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hE) (by positivity)
    _ ≤ (d/16)*(∫ t in (1/d)..(2/d), ‖F t‖^2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∫ t in (1/d)..(2/d), (d/16)*‖F t‖^2 := (intervalIntegral.integral_const_mul ..).symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab
        ((continuous_const.mul hpow).intervalIntegrable _ _)
        (((hexp.continuousOn.mul hker).mul hpow.continuousOn).intervalIntegrable_of_Icc hab)
      intro t ht
      have hηt : η*t ≤ 1/2 := calc
        η*t ≤ η*(2/d) := mul_le_mul_of_nonneg_left ht.2 hη
        _ = 2*η/d := by ring
        _ ≤ 1/2 := hηd
      exact mul_le_mul_of_nonneg_right (damped_paired_perron_band_lower hd hd1 hb
        ((div_le_iff₀ hd).mp ht.1) ((le_div_iff₀ hd).mp ht.2) hηt) (sq_nonneg _)

end Andrica
