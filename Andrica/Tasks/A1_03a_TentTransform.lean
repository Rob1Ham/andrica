import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace Andrica

private theorem integral_tent_cos (L u : ℝ) (hL : 0 < L) :
    (∫ t in (0 : ℝ)..L, 2 * (1 - t / L) * Real.cos (t * u)) =
      L * Real.sinc (L * u / 2) ^ 2 := by
  by_cases hu : u = 0
  · subst u
    simp only [mul_zero, zero_div, Real.sinc_zero, Real.cos_zero, mul_one, one_pow]
    have hd (t : ℝ) : HasDerivAt (fun y : ℝ ↦ 2 * y - y ^ 2 / L)
        (2 * (1 - t / L)) t := by
      convert ((hasDerivAt_id t).const_mul 2).sub (((hasDerivAt_id t).pow 2).div_const L)
        using 1
      · funext y; rfl
      · dsimp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by fun_prop : Continuous (fun t : ℝ ↦ 2 * (1 - t / L))).intervalIntegrable _ _)]
    field_simp; ring
  · let F := fun t : ℝ ↦ 2 * ((1 - t / L) * Real.sin (t * u) / u -
        Real.cos (t * u) / (L * u ^ 2))
    have hd (t : ℝ) : HasDerivAt F (2 * (1 - t / L) * Real.cos (t * u)) t := by
      have hv := (hasDerivAt_id t).mul_const u
      have hw := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const L)
      convert ((((hw.mul hv.sin).div_const u).sub (hv.cos.div_const (L * u ^ 2))).const_mul 2)
        using 1 <;> dsimp [F]
      field_simp
      ring
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
      (fun t _ ↦ hd t)
      ((by fun_prop : Continuous (fun t : ℝ ↦ 2 * (1 - t / L) * Real.cos (t * u))).intervalIntegrable _ _)
    rw [hI, Real.sinc_of_ne_zero (by positivity : L * u / 2 ≠ 0)]
    have hc : Real.cos (L * u) = 1 - 2 * Real.sin (L * u / 2) ^ 2 := by
      convert Real.cos_two_mul_eq_one_sub (L * u / 2) using 2
      ring
    simp only [F, div_self hL.ne', sub_self, zero_mul, zero_div, Real.cos_zero, Real.sin_zero, hc]
    field_simp
    ring

/-- Fourier integral of the compact triangular time weight at arbitrary real frequency. -/
theorem intervalIntegral_tent_cexp (L u : ℝ) (hL : 0 < L) :
    (∫ t in (-L)..L, ((1 - |t|/L : ℝ) : ℂ) * Complex.exp (((t*u : ℝ) : ℂ) * Complex.I)) =
      ((L * Real.sinc (L*u/2)^2 : ℝ) : ℂ) := by
  let f := fun t : ℝ ↦ ((1 - |t|/L : ℝ) : ℂ) * Complex.exp (((t*u : ℝ) : ℂ) * Complex.I)
  have hf : Continuous f := by dsimp [f]; fun_prop
  change (∫ t in (-L)..L, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-L) 0)
    (hf.intervalIntegrable 0 L)]
  have hreflect : (∫ t in (-L)..0, f t) = ∫ t in (0 : ℝ)..L, f (-t) := by
    simp [intervalIntegral.integral_comp_neg]
  have hn : Continuous (fun t : ℝ ↦ f (-t)) := hf.comp continuous_neg
  rw [hreflect, ← intervalIntegral.integral_add
    (hn.intervalIntegrable 0 L) (hf.intervalIntegrable 0 L)]
  calc
    _ = ∫ t in (0 : ℝ)..L, ((2 * (1 - t / L) * Real.cos (t * u) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' := (Set.mem_Icc.mp ((Set.uIcc_of_le hL.le) ▸ ht)).1
      simp only [f, abs_neg, abs_of_nonneg ht', neg_mul, Complex.ofReal_neg, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_cos]
      ring
    _ = _ := by rw [intervalIntegral.integral_ofReal, integral_tent_cos L u hL]

end Andrica
