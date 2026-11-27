import Andrica.SmoothedPerron
import Andrica.ShortIntervalKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Task `T39A` — Second-Difference Cesàro Kernel & Two-Regime Iterated FTC Bounds

Isolated Neon proof task (`Andrica/Tasks/T39A_SecondDiffKernel.lean`).
Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- Second forward difference `ψ₁(x + 2h) - 2ψ₁(x + h) + ψ₁(x)` (physical triangle/hat kernel on `(x, x + 2h)`). -/
noncomputable def secondDiffPsiOne (x h : ℝ) : ℝ :=
  psiOne (x + 2 * h) - 2 * psiOne (x + h) + psiOne x

/-- Second-difference Cesàro–Perron Mellin kernel
`(((x + 2h)^(s + 1) - 2(x + h)^(s + 1) + x^(s + 1)) / (s * (s + 1)))`. -/
noncomputable def secondDiffKernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
    (s * (s + 1))

/-- **T39A.1**: Convexity / non-negativity of `psiOne`: `0 ≤ secondDiffPsiOne x h` for all `x : ℝ` and `0 < h`. -/
theorem secondDiffPsiOne_nonneg (x : ℝ) {h : ℝ} (hh : 0 < h) :
    0 ≤ secondDiffPsiOne x h := by
  have h1 := (div_le_iff₀ hh).mp (psiOne_backward_diff_le_psi (x + h) hh)
  have h2 := (le_div_iff₀ hh).mp (psi_le_psiOne_forward_diff (x + h) hh)
  rw [add_sub_cancel_right] at h1
  rw [show x + h + h = x + 2 * h by ring] at h2
  unfold secondDiffPsiOne
  linarith

/-- **T39A.2**: Upper monotone sandwich `secondDiffPsiOne x h ≤ h * (Chebyshev.psi (x + 2 * h) - Chebyshev.psi x)`
for all `x : ℝ` and `0 < h`. -/
theorem secondDiffPsiOne_le_mul_psi_sub (x : ℝ) {h : ℝ} (hh : 0 < h) :
    secondDiffPsiOne x h ≤ h * (Chebyshev.psi (x + 2 * h) - Chebyshev.psi x) := by
  have h1 := (div_le_iff₀ hh).mp (psiOne_backward_diff_le_psi (x + 2 * h) hh)
  have h2 := (le_div_iff₀ hh).mp (psi_le_psiOne_forward_diff x hh)
  rw [show x + 2 * h - h = x + h by ring] at h1
  unfold secondDiffPsiOne
  linarith

/-- **T39A.3**: Exact main-term cancellation: the second difference of `(y - 1)^2 / 2` equals `h^2`. -/
theorem secondDiffPsiOne_mainTerm_eq (x h : ℝ) :
    (x + 2 * h - 1) ^ 2 / 2 - 2 * ((x + h - 1) ^ 2 / 2) + (x - 1) ^ 2 / 2 = h ^ 2 := by
  ring

/-- **T39A.4**: Exact iterated FTC integral identity for `secondDiffKernel` (`x > 0`, `h ≥ 0`, `s ≠ 0`, `s + 1 ≠ 0`). -/
theorem secondDiffKernel_eq_iterated_integral {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    secondDiffKernel x h s =
      ∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, ((x + u + v : ℝ) : ℂ) ^ (s - 1) := by
  have hinner :
      (∫ u : ℝ in (0 : ℝ)..h, ∫ v : ℝ in (0 : ℝ)..h, ((x + u + v : ℝ) : ℂ) ^ (s - 1)) =
        ∫ u : ℝ in (0 : ℝ)..h, (((x + u + h : ℝ) : ℂ) ^ s - ((x + u : ℝ) : ℂ) ^ s) / s := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hh] at hu
    have hxu : 0 < x + u := by linarith [hu.1]
    have hshift :
        (∫ v : ℝ in (0 : ℝ)..h, ((x + u + v : ℝ) : ℂ) ^ (s - 1)) =
          ∫ w : ℝ in (x + u)..(x + u + h), (w : ℂ) ^ (s - 1) := by
      have hcomp := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := h)
        (fun w : ℝ ↦ (w : ℂ) ^ (s - 1)) (x + u)
      simpa [add_assoc] using hcomp
    rw [hshift, div_cpow_add_sub_cpow_eq_integral hxu hh hs0]
  have hf_cont : ContinuousOn (fun u : ℝ ↦ ((x + u + h : ℝ) : ℂ) ^ s) (Set.uIcc 0 h) := by
    refine ContinuousOn.cpow_const ?_ ?_
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.add continuous_id).add continuous_const)).continuousOn
    · intro u hu
      rw [Set.uIcc_of_le hh] at hu
      exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hu.1])
  have hg_cont : ContinuousOn (fun u : ℝ ↦ ((x + u : ℝ) : ℂ) ^ s) (Set.uIcc 0 h) := by
    refine ContinuousOn.cpow_const ?_ ?_
    · exact (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
    · intro u hu
      rw [Set.uIcc_of_le hh] at hu
      exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hu.1])
  have hf_shift :
      (∫ u : ℝ in (0 : ℝ)..h, ((x + u + h : ℝ) : ℂ) ^ s) =
        ∫ w : ℝ in (x + h)..(x + 2 * h), (w : ℂ) ^ s := by
    have hcomp := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := h)
      (fun w : ℝ ↦ (w : ℂ) ^ s) (x + h)
    have hfn : (fun u : ℝ ↦ ((x + u + h : ℝ) : ℂ) ^ s) =
        (fun u : ℝ ↦ ((u + (x + h) : ℝ) : ℂ) ^ s) := by
      ext u; ring_nf
    rw [hfn, hcomp, zero_add, show h + (x + h) = x + 2 * h by ring]
  have hg_shift :
      (∫ u : ℝ in (0 : ℝ)..h, ((x + u : ℝ) : ℂ) ^ s) =
        ∫ w : ℝ in x..(x + h), (w : ℂ) ^ s := by
    have hcomp := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := h)
      (fun w : ℝ ↦ (w : ℂ) ^ s) x
    simpa using hcomp
  have hdiv1 := div_cpow_add_sub_cpow_eq_integral (by linarith : 0 < x + h) hh hs1
  have hdiv2 := div_cpow_add_sub_cpow_eq_integral hx hh hs1
  simp only [add_sub_cancel_right] at hdiv1 hdiv2
  rw [show x + h + h = x + 2 * h by ring] at hdiv1
  rw [hinner, intervalIntegral.integral_div,
    intervalIntegral.integral_sub hf_cont.intervalIntegrable hg_cont.intervalIntegrable,
    hf_shift, hg_shift, ← hdiv1, ← hdiv2]
  unfold secondDiffKernel
  field_simp
  ring

/-- **T39A.5**: Two-regime second-difference kernel bound on `0 ≤ s.re ≤ 1`: cancels BOTH `s` and `s + 1`
at low frequencies (`h^2 * x^(s.re - 1)`) while retaining `O(|s|^{-2})` decay at high frequencies! -/
theorem norm_secondDiffKernel_le_min {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {s : ℂ} (hre0 : 0 ≤ s.re) (hre1 : s.re ≤ 1) :
    ‖secondDiffKernel x h s‖ ≤
      min (h ^ 2 * x ^ (s.re - 1))
        (4 * (x + 2 * h) ^ (s.re + 1) / (‖s‖ * ‖s + 1‖)) := by
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have hre : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith
  refine le_min ?_ ?_
  · rcases eq_or_ne s 0 with rfl | hs0
    · simp only [secondDiffKernel, zero_mul, div_zero, norm_zero]
      positivity
    · rw [secondDiffKernel_eq_iterated_integral hx hh hs0 hs1]
      have houter : ∀ u ∈ Set.uIoc 0 h,
          ‖∫ v : ℝ in (0 : ℝ)..h, ((x + u + v : ℝ) : ℂ) ^ (s - 1)‖ ≤ h * x ^ (s.re - 1) := by
        intro u hu
        rw [Set.uIoc_of_le hh] at hu
        have hinner : ∀ v ∈ Set.uIoc 0 h,
            ‖((x + u + v : ℝ) : ℂ) ^ (s - 1)‖ ≤ x ^ (s.re - 1) := by
          intro v hv
          rw [Set.uIoc_of_le hh] at hv
          have hxuv : 0 < x + u + v := by linarith [hu.1, hv.1]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hxuv]
          simpa using Real.rpow_le_rpow_of_nonpos hx (by linarith [hu.1, hv.1])
            (by linarith : s.re - 1 ≤ 0)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hinner
        rw [sub_zero, abs_of_nonneg hh, mul_comm] at hle
        exact hle
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const houter
      rw [sub_zero, abs_of_nonneg hh] at hle
      nlinarith [hle]
  · unfold secondDiffKernel
    rw [norm_div, norm_mul]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1)))
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    calc
      ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)‖
        ≤ ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1)‖ +
            ‖(x : ℂ) ^ (s + 1)‖ := norm_add_le _ _
      _ ≤ ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1)‖ + ‖2 * ((x + h : ℝ) : ℂ) ^ (s + 1)‖ +
            ‖(x : ℂ) ^ (s + 1)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = (x + 2 * h) ^ (s.re + 1) + 2 * (x + h) ^ (s.re + 1) + x ^ (s.re + 1) := by
          rw [norm_mul, h2, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
            Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.add_re, Complex.one_re]
      _ ≤ (x + 2 * h) ^ (s.re + 1) + 2 * (x + 2 * h) ^ (s.re + 1) + (x + 2 * h) ^ (s.re + 1) := by
          have h1 : (x + h) ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          have h3 : x ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
            Real.rpow_le_rpow hx.le (by linarith) (by linarith)
          linarith
      _ = 4 * (x + 2 * h) ^ (s.re + 1) := by ring

/-- **T39A.6**: Holomorphicity of `secondDiffKernel x h` on `{s : ℂ | 0 < s.re}` (`0 < x`, `0 ≤ h`). -/
theorem differentiableOn_secondDiffKernel {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
    DifferentiableOn ℂ (secondDiffKernel x h) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs_re : (0 : ℝ) < s.re := hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs_re
    linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have hre : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith
  have hden_ne : s * (s + 1) ≠ 0 := mul_ne_zero hs0 hs1
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hxh_ne : ((x + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hx2h_ne : ((x + 2 * h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hnum : DifferentiableAt ℂ
      (fun z : ℂ ↦ ((x + 2 * h : ℝ) : ℂ) ^ (z + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (z + 1) +
        (x : ℂ) ^ (z + 1)) s :=
    (((differentiableAt_id.add_const 1).const_cpow (Or.inl hx2h_ne)).sub
      (((differentiableAt_id.add_const 1).const_cpow (Or.inl hxh_ne)).const_mul 2)).add
      ((differentiableAt_id.add_const 1).const_cpow (Or.inl hx_ne))
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  exact (hnum.div hden hden_ne).differentiableWithinAt

end Andrica
