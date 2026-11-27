import Andrica.ShortIntervalKernel
import Andrica.RHZeroDecomp
import Andrica.SmoothedPerron
import Andrica.ExplicitBridges
import Andrica.RH
import Andrica.Asymptotic
import Andrica.Verified
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Task `T39C` — Second-Difference `O(h √x log x)` Zero-Sum Bound & Discharge of `CramerGapBridge`

Isolated Neon proof task (`Andrica/Tasks/T39C_CramerBridgeDischarge.lean`).
Adapts the `dslope` rectangle method of `Andrica/ZeroBridgeDischarge.lean` from the first difference
`smoothedDiffKernel` (`O(h √x log² x)`) to the **second difference**
`ψ₁(x + 2h) - 2ψ₁(x + h) + ψ₁(x)` (`O(h √x log x)` — saving a full factor of `log x` because the
low-frequency kernel bound `3 * h^2 / √x` has NO `(1 + |t|)⁻¹` logarithmic integral loss!),
discharging `CramerGapBridge` (`Andrica/RH.lean`) and proving the all-`n` `O(log p_n)` Andrica bound!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-! ### Private Helpers for `T39C.1` -/

private lemma log_gt_of_ge_250k {x : ℝ} (hx : 250000 ≤ x) : 4.8 < Real.log x := by
  have hpow : (2 : ℝ) ^ (7 : ℕ) ≤ x := by norm_num at *; linarith
  have hlog7 : ((7 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x :=
    Real.le_log_of_pow_le (by norm_num) hpow
  have h2 := Real.log_two_gt_d9
  norm_num at hlog7
  linarith

private lemma one_add_abs_im_le_of_re_ge {r : ℝ} (hr : 0 < r) {s : ℂ} (hre : r ≤ s.re) :
    1 + |s.im| ≤ (r⁻¹ + 1) * ‖s‖ := by
  have hre_norm : s.re ≤ ‖s‖ := (le_abs_self s.re).trans (Complex.abs_re_le_norm s)
  have him_norm : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have h1 : 1 ≤ r⁻¹ * ‖s‖ := by
    have := mul_le_mul_of_nonneg_left (hre.trans hre_norm) (inv_nonneg.mpr hr.le)
    rwa [inv_mul_cancel₀ hr.ne'] at this
  linarith

private lemma norm_le_norm_add_one_of_re_nonneg {s : ℂ} (hre : 0 ≤ s.re) :
    ‖s‖ ≤ ‖s + 1‖ := by
  refine (sq_le_sq₀ (norm_nonneg s) (norm_nonneg (s + 1))).mp ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  nlinarith

private lemma continuous_smoothedPerronIntegrand_vertical_of_rh
    (hRH : RiemannHypothesis) {y σ : ℝ} (hy : 0 < y) (hσ : 1 / 2 < σ) :
    Continuous (fun t : ℝ ↦
      smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hcont_logDeriv :
      ContinuousOn (fun s : ℂ ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s)
        {s : ℂ | 1 / 2 < s.re} := by
    have heq : (fun s : ℂ ↦ -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s) =
        fun s : ℂ ↦ -deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s /
          DirichletCharacter.LFunctionTrivChar₁ 1 s := by
      ext s
      rw [logDeriv_apply]
      unfold entireL
      simp only [↓reduceIte]
      ring
    rw [heq]
    refine (DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ 1).mono ?_
    intro s hs
    rcases eq_or_ne s 1 with rfl | hs1
    · exact Or.inl rfl
    · right
      change DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0
      rw [DirichletCharacter.LFunction_modOne_eq]
      exact riemannZeta_ne_zero_of_half_lt_re hRH hs hs1
  have hcont_ker :
      ContinuousOn (fun s : ℂ ↦ (y : ℂ) ^ (s + 1) / (s * (s + 1))) {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hs_re : (1 / 2 : ℝ) < s.re := hs
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hs_re
      linarith
    have hs1 : s + 1 ≠ 0 := by
      intro h0
      have hre : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
      simp only [Complex.add_re, Complex.one_re] at hre
      linarith
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ (y : ℂ) ^ (z + 1)) s :=
      (differentiableAt_id.add_const 1).const_cpow (Or.inl hy_ne)
    have hden : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1)) s :=
      differentiableAt_id.mul (differentiableAt_id.add_const 1)
    exact (hnum.div hden (mul_ne_zero hs0 hs1)).continuousAt.continuousWithinAt
  have hcont_prod :
      ContinuousOn (smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) y)
        {s : ℂ | 1 / 2 < s.re} := by
    change ContinuousOn
      (fun s : ℂ ↦ (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s) *
        ((y : ℂ) ^ (s + 1) / (s * (s + 1)))) {s : ℂ | 1 / 2 < s.re}
    exact hcont_logDeriv.mul hcont_ker
  refine hcont_prod.comp_continuous
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ ?_
  simpa using hσ

private noncomputable def secondDiffKernel (x h : ℝ) (s : ℂ) : ℂ :=
  (((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
    (s * (s + 1))

private lemma differentiableOn_secondDiffKernel {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h) :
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
  have hx0_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hx1_ne : ((x + h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hx2_ne : ((x + 2 * h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hnum : DifferentiableAt ℂ
      (fun z : ℂ ↦ ((x + 2 * h : ℝ) : ℂ) ^ (z + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (z + 1) +
        (x : ℂ) ^ (z + 1)) s :=
    (((differentiableAt_id.add_const 1).const_cpow (Or.inl hx2_ne)).sub
      (((differentiableAt_id.add_const 1).const_cpow (Or.inl hx1_ne)).const_mul 2)).add
      ((differentiableAt_id.add_const 1).const_cpow (Or.inl hx0_ne))
  have hden : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const 1)
  exact (hnum.div hden hden_ne).differentiableWithinAt

private lemma continuous_secondDiffKernel_vertical {x h σ : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hcont_re : ContinuousOn (secondDiffKernel x h) {s : ℂ | 0 < s.re} :=
    (differentiableOn_secondDiffKernel hx hh).continuousOn
  have hline : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine hcont_re.comp_continuous hline fun t ↦ ?_
  simpa using hσ

private lemma b_rpow_sigma_le {b x σ : ℝ} (hb1 : 1 ≤ b) (hbx : b ≤ 2 * x)
    (hx : 250000 ≤ x) (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹) :
    b ^ σ ≤ 6 * Real.sqrt x ∧ b ^ (σ + 1) ≤ 12 * x * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hx_gt1 : 1 < x := by linarith
  have hlog_gt := log_gt_of_ge_250k hx
  have hσ_pos : 0 < σ := by
    rw [hσ_eq]
    have : 0 < Real.log x := by linarith
    positivity
  have hσ_le_one : σ ≤ 1 := by
    rw [hσ_eq]
    have : (Real.log x)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hxσ : x ^ σ = Real.exp 1 * Real.sqrt x := by
    rw [hσ_eq]
    exact rpow_half_add_inv_log hx_gt1
  have h2σ : (2 : ℝ) ^ σ ≤ 2 := by
    calc
      (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ_le_one
      _ = 2 := Real.rpow_one 2
  have hbσ : b ^ σ ≤ 6 * Real.sqrt x := by
    calc
      b ^ σ ≤ (2 * x) ^ σ := Real.rpow_le_rpow (by linarith) hbx hσ_pos.le
      _ = (2 : ℝ) ^ σ * x ^ σ := Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ 2 * (Real.exp 1 * Real.sqrt x) := by
          rw [hxσ]
          gcongr
      _ ≤ 2 * (3 * Real.sqrt x) := by
          have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          gcongr
      _ = 6 * Real.sqrt x := by ring
  have hbσ1 : b ^ (σ + 1) ≤ 12 * x * Real.sqrt x := by
    have hb_pos : 0 < b := by linarith
    calc
      b ^ (σ + 1) = b ^ σ * b := by rw [Real.rpow_add hb_pos, Real.rpow_one]
      _ ≤ (6 * Real.sqrt x) * (2 * x) := by gcongr
      _ = 12 * x * Real.sqrt x := by ring
  exact ⟨hbσ, hbσ1⟩

private lemma norm_secondDiffKernel_le_mul_rpow {x h : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    {s : ℂ} (hre0 : 0 ≤ s.re) (hre1 : s.re ≤ 1) (hs0 : s ≠ 0) :
    ‖secondDiffKernel x h s‖ ≤ h ^ 2 * x ^ (s.re - 1) := by
  have hs1 : s + 1 ≠ 0 := by
    intro h0
    have hre : (s + 1).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith
  have hxh_pos : 0 < x + h := by linarith
  have hsplit : secondDiffKernel x h s =
      ((((x + h + h : ℝ) : ℂ) ^ (s + 1) - ((x + h : ℝ) : ℂ) ^ (s + 1)) / (s + 1) -
        (((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s + 1)) * s⁻¹ := by
    unfold secondDiffKernel
    rw [show x + h + h = x + 2 * h by ring]
    field_simp [hs0, hs1]
    ring
  have hI1 := div_cpow_add_sub_cpow_eq_integral hxh_pos hh hs1
  have hI2 := div_cpow_add_sub_cpow_eq_integral hx hh hs1
  rw [add_sub_cancel_right] at hI1 hI2
  have hshift1 :
      ∫ u : ℝ in (x + h)..(x + h + h), (u : ℂ) ^ s =
        ∫ u : ℝ in (0 : ℝ)..h, ((x + u + h : ℝ) : ℂ) ^ s := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ (u : ℂ) ^ s) (x + h) (a := 0) (b := h)
    rw [zero_add, add_comm h (x + h)] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show u + (x + h) = x + u + h by ring]
  have hshift2 :
      ∫ u : ℝ in x..(x + h), (u : ℂ) ^ s =
        ∫ u : ℝ in (0 : ℝ)..h, ((x + u : ℝ) : ℂ) ^ s := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ (u : ℂ) ^ s) x (a := 0) (b := h)
    rw [zero_add, add_comm h x] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show u + x = x + u by ring]
  have hcont_pow : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ s) (Set.Ioi (0 : ℝ)) :=
    fun y hy ↦ (Complex.continuousAt_ofReal_cpow_const y s (Or.inr hy.ne')).continuousWithinAt
  have hcont1 : ContinuousOn (fun u : ℝ ↦ ((x + u + h : ℝ) : ℂ) ^ s) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    exact hcont_pow.comp ((continuous_const.add continuous_id).add continuous_const).continuousOn
      fun u hu ↦ by change 0 < x + u + h; linarith [hu.1]
  have hcont2 : ContinuousOn (fun u : ℝ ↦ ((x + u : ℝ) : ℂ) ^ s) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh]
    exact hcont_pow.comp (continuous_const.add continuous_id).continuousOn
      fun u hu ↦ by change 0 < x + u; linarith [hu.1]
  have hint_eq : secondDiffKernel x h s =
      ∫ u : ℝ in (0 : ℝ)..h, (((x + u + h : ℝ) : ℂ) ^ s - ((x + u : ℝ) : ℂ) ^ s) / s := by
    rw [hsplit, hI1, hI2, hshift1, hshift2,
      ← intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [div_eq_mul_inv]
  rw [hint_eq]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) h,
      ‖(((x + u + h : ℝ) : ℂ) ^ s - ((x + u : ℝ) : ℂ) ^ s) / s‖ ≤ h * x ^ (s.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hh] at hu
    have hxu_pos : 0 < x + u := by linarith [hu.1]
    have hmin := norm_shortIntervalKernel_le_min hxu_pos hh hre0 hre1
    rw [show (x + u) + h = x + u + h by ring] at hmin
    have h1 := hmin.trans (min_le_left _ _)
    have hrpow : (x + u) ^ (s.re - 1) ≤ x ^ (s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hx (by linarith [hu.1]) (by linarith)
    calc
      ‖(((x + u + h : ℝ) : ℂ) ^ s - ((x + u : ℝ) : ℂ) ^ s) / s‖
        ≤ h * (x + u) ^ (s.re - 1) := h1
      _ ≤ h * x ^ (s.re - 1) := mul_le_mul_of_nonneg_left hrpow hh
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have habs : |h - 0| = h := by rw [sub_zero, abs_of_nonneg hh]
  rw [habs] at hle
  calc
    ‖∫ u : ℝ in (0 : ℝ)..h, (((x + u + h : ℝ) : ℂ) ^ s - ((x + u : ℝ) : ℂ) ^ s) / s‖
      ≤ h * x ^ (s.re - 1) * h := hle
    _ = h ^ 2 * x ^ (s.re - 1) := by ring

private lemma norm_secondDiffKernel_bound {x h σ : ℝ} {s : ℂ}
    (hx : 250000 ≤ x) (hh0 : 0 ≤ h) (hh_le : h ≤ x / 4)
    (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ σ) :
    ‖secondDiffKernel x h s‖ ≤
      min (3 * h ^ 2 / Real.sqrt x) (1200 * x * Real.sqrt x / (1 + |s.im|) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hx_gt1 : 1 < x := by linarith
  have hlog_gt := log_gt_of_ge_250k hx
  have hσ_le_one : σ ≤ 1 := by
    rw [hσ_eq]
    have : (Real.log x)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hre0 : 0 ≤ s.re := by linarith
  have hre1 : s.re ≤ 1 := hre_hi.trans hσ_le_one
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre_lo
    linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hxσ : x ^ σ = Real.exp 1 * Real.sqrt x := by
    rw [hσ_eq]
    exact rpow_half_add_inv_log hx_gt1
  have hx_rpow_le : x ^ (s.re - 1) ≤ 3 / Real.sqrt x := by
    have h1 : x ^ (s.re - 1) ≤ x ^ (σ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by linarith)
    have h2 : x ^ (σ - 1) = Real.exp 1 / Real.sqrt x := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one, hxσ]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hsqrt_pos.ne']
      linarith [hsq]
    have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    calc
      x ^ (s.re - 1) ≤ Real.exp 1 / Real.sqrt x := h1.trans_eq h2
      _ ≤ 3 / Real.sqrt x := div_le_div_of_nonneg_right hexp hsqrt_pos.le
  refine le_min ?_ ?_
  · calc
      ‖secondDiffKernel x h s‖ ≤ h ^ 2 * x ^ (s.re - 1) :=
        norm_secondDiffKernel_le_mul_rpow hx_pos hh0 hre0 hre1 hs0
      _ ≤ h ^ 2 * (3 / Real.sqrt x) := mul_le_mul_of_nonneg_left hx_rpow_le (sq_nonneg h)
      _ = 3 * h ^ 2 / Real.sqrt x := by ring
  · have hb1 : 1 ≤ x + 2 * h := by linarith
    have hbx : x + 2 * h ≤ 2 * x := by linarith
    obtain ⟨_, hbσ1⟩ := b_rpow_sigma_le hb1 hbx hx hσ_eq
    have hbs1_le : (x + 2 * h) ^ (s.re + 1) ≤ 12 * x * Real.sqrt x :=
      (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)).trans hbσ1
    have hxh1_le : (x + h) ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hx1_le : x ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
      Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith)
    have hnum_le :
        ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
          (x : ℂ) ^ (s + 1)‖ ≤ 48 * x * Real.sqrt x := by
      have htri1 :
          ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
            (x : ℂ) ^ (s + 1)‖ ≤
          ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1)‖ + 2 * ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ +
            ‖(x : ℂ) ^ (s + 1)‖ := by
        have ha := norm_add_le
          (((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1))
          ((x : ℂ) ^ (s + 1))
        have hb := norm_sub_le
          (((x + 2 * h : ℝ) : ℂ) ^ (s + 1)) (2 * ((x + h : ℝ) : ℂ) ^ (s + 1))
        rw [norm_mul, Complex.norm_ofNat] at hb
        linarith
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
        Complex.add_re, Complex.one_re] at htri1
      linarith
    have him_le : 1 + |s.im| ≤ 5 * ‖s‖ := by
      have h1 := one_add_abs_im_le_of_re_ge (by norm_num : (0 : ℝ) < 1 / 4) hre_lo
      norm_num at h1
      exact h1
    have hs_le_s1 : ‖s‖ ≤ ‖s + 1‖ := norm_le_norm_add_one_of_re_nonneg hre0
    have hsq : (1 + |s.im|) ^ 2 ≤ 25 * (‖s‖ * ‖s + 1‖) := by
      calc
        (1 + |s.im|) ^ 2 ≤ (5 * ‖s‖) ^ 2 := by gcongr
        _ = 25 * (‖s‖ * ‖s‖) := by ring
        _ ≤ 25 * (‖s‖ * ‖s + 1‖) := by gcongr
    have hpos1 : 0 < (1 + |s.im|) ^ 2 := by positivity
    unfold secondDiffKernel
    rw [norm_div, norm_mul]
    calc
      ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
          (x : ℂ) ^ (s + 1)‖ / (‖s‖ * ‖s + 1‖)
        ≤ (48 * x * Real.sqrt x) / (‖s‖ * ‖s + 1‖) :=
          div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (1200 * x * Real.sqrt x) / (25 * (‖s‖ * ‖s + 1‖)) := by ring
      _ ≤ (1200 * x * Real.sqrt x) / (1 + |s.im|) ^ 2 := by gcongr

private lemma norm_secondDiffKernel_div_im_sq {x h σ : ℝ} {s : ℂ}
    (hx : 250000 ≤ x) (hh0 : 0 ≤ h) (hh_le : h ≤ x / 4)
    (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hre0 : 0 ≤ s.re) (hre_hi : s.re ≤ σ) (him : s.im ≠ 0) :
    ‖secondDiffKernel x h s‖ ≤ 48 * x * Real.sqrt x / s.im ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hb1 : 1 ≤ x + 2 * h := by linarith
  have hbx : x + 2 * h ≤ 2 * x := by linarith
  obtain ⟨_, hbσ1⟩ := b_rpow_sigma_le hb1 hbx hx hσ_eq
  have hbs1_le : (x + 2 * h) ^ (s.re + 1) ≤ 12 * x * Real.sqrt x :=
    (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)).trans hbσ1
  have hxh1_le : (x + h) ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hx1_le : x ^ (s.re + 1) ≤ (x + 2 * h) ^ (s.re + 1) :=
    Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith)
  have hnum_le :
      ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
        (x : ℂ) ^ (s + 1)‖ ≤ 48 * x * Real.sqrt x := by
    have htri1 :
        ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
          (x : ℂ) ^ (s + 1)‖ ≤
        ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1)‖ + 2 * ‖((x + h : ℝ) : ℂ) ^ (s + 1)‖ +
          ‖(x : ℂ) ^ (s + 1)‖ := by
      have ha := norm_add_le
        (((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1))
        ((x : ℂ) ^ (s + 1))
      have hb := norm_sub_le
        (((x + 2 * h : ℝ) : ℂ) ^ (s + 1)) (2 * ((x + h : ℝ) : ℂ) ^ (s + 1))
      rw [norm_mul, Complex.norm_ofNat] at hb
      linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos,
      Complex.add_re, Complex.one_re] at htri1
    linarith
  have him_norm : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have him_pos : 0 < s.im ^ 2 := sq_pos_of_ne_zero him
  have hsq : s.im ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    have hle1 : |s.im| ≤ ‖s + 1‖ := him_norm.trans (norm_le_norm_add_one_of_re_nonneg hre0)
    calc
      s.im ^ 2 = |s.im| * |s.im| := by rw [← sq, sq_abs]
      _ ≤ ‖s‖ * ‖s + 1‖ := mul_le_mul him_norm hle1 (abs_nonneg _) (norm_nonneg _)
  unfold secondDiffKernel
  rw [norm_div, norm_mul]
  calc
    ‖((x + 2 * h : ℝ) : ℂ) ^ (s + 1) - 2 * ((x + h : ℝ) : ℂ) ^ (s + 1) +
        (x : ℂ) ^ (s + 1)‖ / (‖s‖ * ‖s + 1‖)
      ≤ (48 * x * Real.sqrt x) / (‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (48 * x * Real.sqrt x) / s.im ^ 2 := by gcongr

private lemma list_filter_map_sum {α β : Type*} [AddCommMonoid β]
    (L : List α) (P : α → Prop) [DecidablePred P] (g : α → β) :
    ((L.filter P).map g).sum = (L.map (fun a ↦ if P a then g a else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

private lemma length_filter_eq_sum_ite {α : Type*}
    (L : List α) (P : α → Prop) [DecidablePred P] :
    (L.filter P).length = (L.map (fun a ↦ if P a then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : P a
    · simp [h, ih, add_comm]
    · simp [h, ih]

private lemma intervalIntegrable_list_map {α : Type*} (L : List α) (f : α → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ x ∈ L, IntervalIntegrable (f x) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ (L.map (fun x ↦ f x t)).sum) MeasureTheory.volume a b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf x (by simp)).add (ih fun z hz ↦ hf z (by simp [hz]))

private lemma intervalIntegral_list_map {α : Type*} (L : List α) (f : α → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ x ∈ L, IntervalIntegrable (f x) MeasureTheory.volume a b) :
    (∫ t : ℝ in a..b, (L.map (fun x ↦ f x t)).sum) =
      (L.map (fun x ↦ ∫ t : ℝ in a..b, f x t)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : IntervalIntegrable (f x) MeasureTheory.volume a b := hf x (by simp)
    have hL : IntervalIntegrable (fun t ↦ (L.map (fun y ↦ f y t)).sum) MeasureTheory.volume a b :=
      intervalIntegrable_list_map L f a b fun z hz ↦ hf z (by simp [hz])
    simp only [List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add hx hL, ih fun z hz ↦ hf z (by simp [hz])]

private lemma norm_list_map_sum_le {α : Type*} (L : List α) (g : α → ℂ) :
    ‖(L.map g).sum‖ ≤ (L.map (fun x ↦ ‖g x‖)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma sum_Ico_telescope (g : ℕ → ℝ) {K N : ℕ} (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), (g (j - 1) - g j) = g K - g N := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N hKN ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

private lemma sum_inv_sq_le {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), ((1 : ℝ) / (j : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have hterm : ∀ j ∈ Finset.Ico (K + 1) (N + 1),
      ((1 : ℝ) / (j : ℝ) ^ 2) ≤ 1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := le_trans (Nat.succ_le_succ hK) (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    rw [hcast]
    have hsub_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hid : 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) = 1 / (((j : ℝ) - 1) * (j : ℝ)) := by
      field_simp [hsub_pos.ne', hj_pos.ne']
      ring
    rw [hid]
    have hden : ((j : ℝ) - 1) * (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden
  have hsum := Finset.sum_le_sum hterm
  rw [sum_Ico_telescope (fun n ↦ (1 : ℝ) / (n : ℝ)) hKN] at hsum
  have hN_nonneg : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
  linarith

private lemma sum_rpow_neg_three_halves_le {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ j ∈ Finset.Ico (K + 1) (N + 1), (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hterm : ∀ j ∈ Finset.Ico (K + 1) (N + 1),
      (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        2 * ((j - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * (j : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro j hj
    have hj2 : 2 ≤ j := le_trans (Nat.succ_le_succ hK) (Finset.mem_Ico.mp hj).1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    set u : ℝ := Real.sqrt ((j - 1 : ℕ) : ℝ)
    set v : ℝ := Real.sqrt (j : ℝ)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hj1_pos
    have hv_pos : 0 < v := Real.sqrt_pos.mpr hj_pos
    have hu_sq : u ^ 2 = (j : ℝ) - 1 := by
      rw [Real.sq_sqrt hj1_pos.le, Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hv_sq : v ^ 2 = (j : ℝ) := Real.sq_sqrt hj_pos.le
    have huv_diff : (v - u) * (v + u) = 1 := by linarith
    have hu_lt_v : u < v := by
      have : u ^ 2 < v ^ 2 := by linarith
      nlinarith
    have hu_rpow : ((j - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [Real.rpow_neg hj1_pos.le, ← Real.sqrt_eq_rpow]
    have hv_rpow : (j : ℝ) ^ (-(1 / 2 : ℝ)) = v⁻¹ := by
      rw [Real.rpow_neg hj_pos.le, ← Real.sqrt_eq_rpow]
    have hj_rpow : (j : ℝ) ^ (-(3 / 2 : ℝ)) = (v ^ 3)⁻¹ := by
      rw [Real.rpow_neg hj_pos.le, show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num,
        Real.rpow_mul hj_pos.le, ← Real.sqrt_eq_rpow]
      norm_num
      rfl
    rw [hu_rpow, hv_rpow, hj_rpow]
    have hid : 2 * u⁻¹ - 2 * v⁻¹ = 2 / ((v + u) * u * v) := by
      have : v - u = 1 / (v + u) := by
        field_simp [(add_pos hv_pos hu_pos).ne']
        linarith
      field_simp [hu_pos.ne', hv_pos.ne', (add_pos hv_pos hu_pos).ne']
      linarith
    rw [hid, inv_eq_one_div]
    have h1 : 1 / (v ^ 3) = 2 / (2 * v ^ 3) := by ring
    rw [h1]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [sum_Ico_telescope (fun n ↦ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) hKN] at hsum
  have hN_nonneg : 0 ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  linarith

private lemma integral_log_five_add_div_sq_le {X T : ℝ} (hX : 2 ≤ X) (hXT : X ≤ T) :
    ∫ t : ℝ in X..T, Real.log (5 + t) / t ^ 2 ≤ (Real.log (5 + X) + 4) / X := by
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := by linarith
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc X T := by
    rw [Set.uIcc_of_le hXT]
    intro h0
    linarith [h0.1]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ Real.log (5 + t) / t ^ 2) (Set.uIcc X T) := by
    rw [Set.uIcc_of_le hXT]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hX_pos ht.1
    refine ContinuousAt.continuousWithinAt ?_
    exact (Real.continuousAt_log (by change 5 + t ≠ 0; linarith)).comp
      (continuousAt_const.add continuousAt_id)
      |>.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')
  have hg_cont : ContinuousOn
      (fun t : ℝ ↦ Real.log (5 + X) * t ^ (-2 : ℝ) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)))
      (Set.uIcc X T) := by
    rw [Set.uIcc_of_le hXT]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hX_pos ht.1
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl ht_pos.ne'))).add
      (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl ht_pos.ne')))
  have hmono :
      ∫ t : ℝ in X..T, Real.log (5 + t) / t ^ 2 ≤
        ∫ t : ℝ in X..T,
          Real.log (5 + X) * t ^ (-2 : ℝ) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hXT
      (hf_cont.intervalIntegrable) (hg_cont.intervalIntegrable) fun t ht ↦ ?_
    have htX : X ≤ t := ht.1
    have ht_pos : 0 < t := lt_of_lt_of_le hX_pos htX
    have hratio : (5 + t) / (5 + X) ≤ t / X := by
      rw [div_le_div_iff₀ (by linarith) hX_pos]
      nlinarith
    have hlog_le : Real.log (5 + t) ≤ Real.log (5 + X) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := by
      have h1 : Real.log (5 + t) = Real.log (5 + X) + Real.log ((5 + t) / (5 + X)) := by
        rw [Real.log_div (by linarith) (by linarith)]
        ring
      have h2 : Real.log ((5 + t) / (5 + X)) ≤ Real.log (t / X) :=
        Real.log_le_log (by positivity) hratio
      have h3 : Real.log (t / X) ≤ 2 * Real.sqrt (t / X) := by
        have hsqrt_pos : 0 < Real.sqrt (t / X) := Real.sqrt_pos.mpr (div_pos ht_pos hX_pos)
        have hsq : Real.sqrt (t / X) ^ 2 = t / X := Real.sq_sqrt (div_pos ht_pos hX_pos).le
        have hl := Real.log_le_sub_one_of_pos hsqrt_pos
        calc
          Real.log (t / X) = Real.log (Real.sqrt (t / X) ^ 2) := by rw [hsq]
          _ = 2 * Real.log (Real.sqrt (t / X)) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * (Real.sqrt (t / X) - 1) := by linarith
          _ ≤ 2 * Real.sqrt (t / X) := by linarith
      have h4 : Real.sqrt (t / X) = X ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_div ht_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          Real.rpow_neg hX_pos.le, div_eq_mul_inv, mul_comm]
      linarith
    have hdiv : Real.log (5 + t) / t ^ 2 ≤
        (Real.log (5 + X) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) / t ^ 2 :=
      div_le_div_of_nonneg_right hlog_le (sq_nonneg t)
    have hr1 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [Real.rpow_neg ht_pos.le]
      norm_cast
    have hr2 : t ^ (1 / 2 : ℝ) / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht_pos]
      congr 1
      norm_num
    calc
      Real.log (5 + t) / t ^ 2
        ≤ (Real.log (5 + X) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) / t ^ 2 := hdiv
      _ = Real.log (5 + X) * (t ^ 2)⁻¹ + 2 * X ^ (-(1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) / t ^ 2) := by
          ring
      _ = Real.log (5 + X) * t ^ (-2 : ℝ) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
          rw [hr1, hr2]
  have hint_rpow1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℝ)) MeasureTheory.volume X T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hXT]
    exact fun t ht ↦ (continuousAt_id.rpow continuousAt_const
      (Or.inl (lt_of_lt_of_le hX_pos ht.1).ne')).continuousWithinAt
  have hint_rpow2 :
      IntervalIntegrable (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) MeasureTheory.volume X T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hXT]
    exact fun t ht ↦ (continuousAt_id.rpow continuousAt_const
      (Or.inl (lt_of_lt_of_le hX_pos ht.1).ne')).continuousWithinAt
  have heval1 : ∫ t : ℝ in X..T, t ^ (-2 : ℝ) ≤ X⁻¹ := by
    rw [integral_rpow (Or.inr ⟨by norm_num, h0_not_mem⟩)]
    have hT1 : T ^ (-2 + 1 : ℝ) = T⁻¹ := by
      norm_num
      exact Real.rpow_neg_one T
    have hX1 : X ^ (-2 + 1 : ℝ) = X⁻¹ := by
      norm_num
      exact Real.rpow_neg_one X
    rw [hT1, hX1]
    have hT_nonneg : 0 ≤ T⁻¹ := by positivity
    norm_num
    linarith
  have heval2 : ∫ t : ℝ in X..T, t ^ (-(3 / 2 : ℝ)) ≤ 2 * X ^ (-(1 / 2 : ℝ)) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, h0_not_mem⟩)]
    have hT_nonneg : 0 ≤ T ^ (-(3 / 2 : ℝ) + 1) := Real.rpow_nonneg hT_pos.le _
    have hexp : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp] at hT_nonneg ⊢
    linarith
  have hadd :
      ∫ t : ℝ in X..T,
          Real.log (5 + X) * t ^ (-2 : ℝ) + 2 * X ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) =
        Real.log (5 + X) * (∫ t : ℝ in X..T, t ^ (-2 : ℝ)) +
          2 * X ^ (-(1 / 2 : ℝ)) * (∫ t : ℝ in X..T, t ^ (-(3 / 2 : ℝ))) := by
    rw [intervalIntegral.integral_add (hint_rpow1.const_mul _) (hint_rpow2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hlog5X : 0 ≤ Real.log (5 + X) := Real.log_nonneg (by linarith)
  have hXhalf_sq : X ^ (-(1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ)) = X⁻¹ := by
    rw [← Real.rpow_add hX_pos]
    norm_num
    exact Real.rpow_neg_one X
  calc
    ∫ t : ℝ in X..T, Real.log (5 + t) / t ^ 2
      ≤ Real.log (5 + X) * (∫ t : ℝ in X..T, t ^ (-2 : ℝ)) +
          2 * X ^ (-(1 / 2 : ℝ)) * (∫ t : ℝ in X..T, t ^ (-(3 / 2 : ℝ))) := hmono.trans_eq hadd
    _ ≤ Real.log (5 + X) * X⁻¹ + 2 * X ^ (-(1 / 2 : ℝ)) * (2 * X ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = Real.log (5 + X) * X⁻¹ + 4 * (X ^ (-(1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ))) := by ring
    _ = (Real.log (5 + X) + 4) / X := by rw [hXhalf_sq]; ring

private lemma part1_integral_bound_secondDiff {x h σ T C₁ : ℝ} {E : ℝ → ℂ}
    (hx : 250000 ≤ x) (hh1 : 1 ≤ h) (hh_le : h ≤ x / 4)
    (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hX_le : x / h ≤ T) (hC₁ : 0 < C₁)
    (hE_int : IntervalIntegrable
      (fun t : ℝ ↦ E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume (-T) T)
    (hE_bound : ∀ t : ℝ, -T ≤ t → t ≤ T → ‖E t‖ ≤ C₁ * Real.log (5 + |t|)) :
    ‖∫ t : ℝ in (-T)..T, E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      300 * C₁ * h * Real.sqrt x * Real.log x := by
  have hh0 : 0 ≤ h := by linarith
  set X : ℝ := x / h
  have hX_ge4 : 4 ≤ X := by
    dsimp [X]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hX_ge : 2 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_gt := log_gt_of_ge_250k hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hσ_lo : 1 / 4 ≤ σ := by
    rw [hσ_eq]
    have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog_pos
    linarith
  have hσ_re0 : 0 ≤ σ := by linarith
  have hnorm_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) T := hE_int.norm
  have hsub1 : -T ≤ -X := by linarith
  have hsub2 : -X ≤ X := by linarith
  have hsub3 : X ≤ T := hX_le
  have hint_TX : IntervalIntegrable
      (fun t : ℝ ↦ ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) (-X) :=
    hnorm_int.mono_set (by rw [Set.uIcc_of_le hsub1, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right (by linarith))
  have hint_XX : IntervalIntegrable
      (fun t : ℝ ↦ ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-X) X :=
    hnorm_int.mono_set (by rw [Set.uIcc_of_le hsub2, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc hsub1 hsub3)
  have hint_XT : IntervalIntegrable
      (fun t : ℝ ↦ ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume X T :=
    hnorm_int.mono_set (by rw [Set.uIcc_of_le hsub3, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_left (by linarith))
  have hint_TX_X : IntervalIntegrable
      (fun t : ℝ ↦ ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      MeasureTheory.volume (-T) X :=
    hint_TX.trans hint_XX
  have hsplit :
      ∫ t : ℝ in (-T)..T, ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
        (∫ t : ℝ in (-T)..(-X), ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖) +
        (∫ t : ℝ in (-X)..X, ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖) +
        (∫ t : ℝ in X..T, ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_TX_X hint_XT,
      ← intervalIntegral.integral_add_adjacent_intervals hint_TX hint_XX]
  have hX_le_x : X ≤ x := by
    dsimp [X]
    exact div_le_self hx_pos.le hh1
  have hlog6_lt : Real.log 6 < Real.log x := Real.log_lt_log (by norm_num) (by linarith)
  have hlog_5X : Real.log (5 + X) ≤ 2 * Real.log x := by
    have h1 : 5 + X ≤ 6 * x := by linarith
    have h2 : Real.log (5 + X) ≤ Real.log (6 * x) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2
    linarith
  have hxX : x / X = h := by
    dsimp [X]
    field_simp [hh0]
  have hx_div_sqrt : x / Real.sqrt x = Real.sqrt x := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    field_simp [hsqrt_pos.ne']
    linarith [hsq]
  have hbound_XX :
      ∫ t : ℝ in (-X)..X, ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        12 * C₁ * h * Real.sqrt x * Real.log x := by
    let M : ℝ := 2 * C₁ * Real.log x * (3 * h ^ 2 / Real.sqrt x)
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    have hle_const :
        ∫ t : ℝ in (-X)..X, ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∫ _t : ℝ in (-X)..X, M := by
      refine intervalIntegral.integral_mono_on hsub2 hint_XX (intervalIntegrable_const) fun t ht ↦ ?_
      have ht_abs : |t| ≤ X := abs_le.mpr ht
      have ht_T : -T ≤ t ∧ t ≤ T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hE_t : ‖E t‖ ≤ 2 * C₁ * Real.log x := by
        have h1 := hE_bound t ht_T.1 ht_T.2
        have h2 : Real.log (5 + |t|) ≤ Real.log (5 + X) :=
          Real.log_le_log (by positivity) (by linarith)
        have h3 : Real.log (5 + |t|) ≤ 2 * Real.log x := h2.trans hlog_5X
        nlinarith
      have hK_t : ‖secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          3 * h ^ 2 / Real.sqrt x := by
        have hmin := norm_secondDiffKernel_bound hx hh0 hh_le hσ_eq
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ_lo) (by simp)
        exact hmin.trans (min_le_left _ _)
      rw [norm_mul]
      calc
        ‖E t‖ * ‖secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (2 * C₁ * Real.log x) * (3 * h ^ 2 / Real.sqrt x) :=
              mul_le_mul hE_t hK_t (norm_nonneg _) (by positivity)
        _ = M := rfl
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_const
    have hXh_eq : X * h = x := by
      dsimp [X]
      field_simp [hh0]
    calc
      ∫ t : ℝ in (-X)..X, ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (X - -X) * M := hle_const
      _ = 12 * C₁ * (X * h) * h / Real.sqrt x * Real.log x := by dsimp [M]; ring
      _ = 12 * C₁ * h * (x / Real.sqrt x) * Real.log x := by rw [hXh_eq]; ring
      _ = 12 * C₁ * h * Real.sqrt x * Real.log x := by rw [hx_div_sqrt]
  have hcont_log_div : ContinuousOn (fun t : ℝ ↦ Real.log (5 + t) / t ^ 2) (Set.Icc X T) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hX_pos ht.1
    refine ContinuousAt.continuousWithinAt ?_
    exact (Real.continuousAt_log (by change 5 + t ≠ 0; linarith)).comp
      (continuousAt_const.add continuousAt_id)
      |>.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht_pos.ne')
  have hbound_XT :
      ∫ t : ℝ in X..T, ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        144 * C₁ * h * Real.sqrt x * Real.log x := by
    let M : ℝ := C₁ * 48 * x * Real.sqrt x
    have hmono :
        ∫ t : ℝ in X..T, ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∫ t : ℝ in X..T, M * (Real.log (5 + t) / t ^ 2) := by
      refine intervalIntegral.integral_mono_on hsub3 hint_XT
        ((hcont_log_div.const_mul M).mono (by rw [Set.uIcc_of_le hsub3]) |>.intervalIntegrable)
        fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hX_pos ht.1
      have ht_T : -T ≤ t ∧ t ≤ T := ⟨by linarith [ht.1], ht.2⟩
      have hE_t : ‖E t‖ ≤ C₁ * Real.log (5 + t) := by
        simpa [abs_of_pos ht_pos] using hE_bound t ht_T.1 ht_T.2
      have hK_t : ‖secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          48 * x * Real.sqrt x / t ^ 2 := by
        simpa using norm_secondDiffKernel_div_im_sq hx hh0 hh_le hσ_eq
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ_re0) (by simp)
          (by simpa using ht_pos.ne')
      rw [norm_mul]
      calc
        ‖E t‖ * ‖secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C₁ * Real.log (5 + t)) * (48 * x * Real.sqrt x / t ^ 2) :=
              mul_le_mul hE_t hK_t (norm_nonneg _)
                (mul_nonneg hC₁.le (Real.log_nonneg (by linarith)))
        _ = M * (Real.log (5 + t) / t ^ 2) := by dsimp [M]; ring
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_log := integral_log_five_add_div_sq_le hX_ge hX_le
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    have hnum : Real.log (5 + X) + 4 ≤ 3 * Real.log x := by linarith
    calc
      ∫ t : ℝ in X..T, ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ M * ((Real.log (5 + X) + 4) / X) :=
            hmono.trans (mul_le_mul_of_nonneg_left hint_log hM_nonneg)
      _ ≤ M * ((3 * Real.log x) / X) := by gcongr
      _ = 144 * C₁ * (x / X) * Real.sqrt x * Real.log x := by dsimp [M]; ring
      _ = 144 * C₁ * h * Real.sqrt x * Real.log x := by rw [hxX]
  have hbound_TX :
      ∫ t : ℝ in (-T)..(-X), ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        144 * C₁ * h * Real.sqrt x * Real.log x := by
    let M : ℝ := C₁ * 48 * x * Real.sqrt x
    have hcont_neg : ContinuousOn (fun t : ℝ ↦ Real.log (5 + (-t)) / (-t) ^ 2) (Set.Icc (-T) (-X)) := by
      intro t ht
      have ht_neg : 0 < -t := by linarith [ht.2]
      refine ContinuousAt.continuousWithinAt ?_
      exact ((Real.continuousAt_log (by change 5 + -t ≠ 0; linarith)).comp
        (continuousAt_const.add continuousAt_id.neg)).div
        (continuousAt_id.neg.pow 2) (pow_ne_zero 2 ht_neg.ne')
    have hmono :
        ∫ t : ℝ in (-T)..(-X), ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∫ t : ℝ in (-T)..(-X), M * (Real.log (5 + (-t)) / (-t) ^ 2) := by
      refine intervalIntegral.integral_mono_on hsub1 hint_TX
        ((hcont_neg.const_mul M).mono (by rw [Set.uIcc_of_le hsub1]) |>.intervalIntegrable)
        fun t ht ↦ ?_
      have ht_neg : t < 0 := by linarith [ht.2]
      have ht_T : -T ≤ t ∧ t ≤ T := ⟨ht.1, by linarith [ht.2]⟩
      have hE_t : ‖E t‖ ≤ C₁ * Real.log (5 + (-t)) := by
        simpa [abs_of_neg ht_neg] using hE_bound t ht_T.1 ht_T.2
      have hK_t : ‖secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          48 * x * Real.sqrt x / (-t) ^ 2 := by
        have h1 := norm_secondDiffKernel_div_im_sq hx hh0 hh_le hσ_eq
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ_re0) (by simp)
          (by simpa using ht_neg.ne)
        simpa [neg_sq] using h1
      rw [norm_mul]
      calc
        ‖E t‖ * ‖secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ (C₁ * Real.log (5 + (-t))) * (48 * x * Real.sqrt x / (-t) ^ 2) :=
              mul_le_mul hE_t hK_t (norm_nonneg _)
                (mul_nonneg hC₁.le (Real.log_nonneg (by linarith)))
        _ = M * (Real.log (5 + (-t)) / (-t) ^ 2) := by dsimp [M]; ring
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun u : ℝ ↦ Real.log (5 + u) / u ^ 2) (a := -T) (b := -X),
      neg_neg, neg_neg] at hmono
    have hint_log := integral_log_five_add_div_sq_le hX_ge hX_le
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    have hnum : Real.log (5 + X) + 4 ≤ 3 * Real.log x := by linarith
    calc
      ∫ t : ℝ in (-T)..(-X), ‖E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ M * ((Real.log (5 + X) + 4) / X) :=
            hmono.trans (mul_le_mul_of_nonneg_left hint_log hM_nonneg)
      _ ≤ M * ((3 * Real.log x) / X) := by gcongr
      _ = 144 * C₁ * (x / X) * Real.sqrt x * Real.log x := by dsimp [M]; ring
      _ = 144 * C₁ * h * Real.sqrt x * Real.log x := by rw [hxX]
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (by linarith : -T ≤ T)
    (f := fun t : ℝ ↦ E t * secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I))
  linarith

private lemma integral_inv_vertical_symm_le {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) :
    ‖∫ t : ℝ in (γ - 9 / 8)..(γ + 9 / 8),
        (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I -
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))⁻¹‖ ≤ Real.pi := by
  have hshift :
      (∫ t : ℝ in (γ - 9 / 8)..(γ + 9 / 8),
        (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I -
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))⁻¹) =
      ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), ((δ : ℂ) + (u : ℂ) * Complex.I)⁻¹ := by
    have h := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I -
        ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))⁻¹) γ (a := -9 / 8) (b := 9 / 8)
    rw [show (-9 / 8 : ℝ) + γ = γ - 9 / 8 by ring,
      show (9 / 8 : ℝ) + γ = γ + 9 / 8 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hshift]
  let f₁ : ℝ → ℝ := fun u ↦ δ * (δ ^ 2 + u ^ 2)⁻¹
  let f₂ : ℝ → ℝ := fun u ↦ u * (δ ^ 2 + u ^ 2)⁻¹
  have hf₁_cont : Continuous f₁ := by
    refine continuous_const.mul (Continuous.inv₀ (continuous_const.add (continuous_id.pow 2)) fun u ↦ ?_)
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg u)).ne'
  have hf₂_cont : Continuous f₂ := by
    refine continuous_id.mul (Continuous.inv₀ (continuous_const.add (continuous_id.pow 2)) fun u ↦ ?_)
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg u)).ne'
  have hsplit : ∀ u : ℝ, ((δ : ℂ) + (u : ℂ) * Complex.I)⁻¹ =
      ((f₁ u : ℝ) : ℂ) - ((f₂ u : ℝ) : ℂ) * Complex.I := by
    intro u
    have hreal_ne : δ ^ 2 + u ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg u)).ne'
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [f₁, f₂]
    have hcomplex_ne : (δ : ℂ) ^ 2 + (u : ℂ) ^ 2 ≠ 0 := by
      have : ((δ ^ 2 + u ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hreal_ne
      simpa using this
    push_cast
    field_simp [hcomplex_ne]
    calc
      ((δ : ℂ) + (u : ℂ) * Complex.I) * ((δ : ℂ) - (u : ℂ) * Complex.I)
        = (δ : ℂ) ^ 2 - (u : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (δ : ℂ) ^ 2 + (u : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [intervalIntegral.integral_congr fun u _ ↦ hsplit u]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ ((f₁ u : ℝ) : ℂ)) MeasureTheory.volume (-9 / 8) (9 / 8) :=
    (Complex.continuous_ofReal.comp hf₁_cont).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ ((f₂ u : ℝ) : ℂ) * Complex.I)
      MeasureTheory.volume (-9 / 8) (9 / 8) :=
    ((Complex.continuous_ofReal.comp hf₂_cont).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hofReal1 :
      ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), ((f₁ u : ℝ) : ℂ) =
        ((∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₁ u : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm (hf₁_cont.intervalIntegrable _ _)
  have hofReal2 :
      ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), ((f₂ u : ℝ) : ℂ) * Complex.I =
        ((∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₂ u : ℝ) : ℂ) * Complex.I := by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    exact Complex.ofRealCLM.intervalIntegral_comp_comm (hf₂_cont.intervalIntegrable _ _)
  have hf₂_zero : ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₂ u = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg f₂ (a := -9 / 8) (b := 9 / 8)
    have hneg_eq : (fun u : ℝ ↦ f₂ (-u)) = fun u : ℝ ↦ -f₂ u := by
      ext u
      dsimp [f₂]
      ring
    rw [hneg_eq, intervalIntegral.integral_neg] at hcomp
    simp only [neg_neg, neg_div] at hcomp
    linarith
  rw [hofReal1, hofReal2, hf₂_zero, Complex.ofReal_zero, zero_mul, sub_zero, Complex.norm_real]
  have hf₁_eval : ∫ u : ℝ in (-9 / 8 : ℝ)..(9 / 8), f₁ u =
      Real.arctan ((9 / 8) / δ) - Real.arctan ((-9 / 8) / δ) := by
    dsimp [f₁]
    rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hδ.ne']
    field_simp [hδ.ne']
  rw [hf₁_eval, Real.norm_of_nonneg (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by norm_num) hδ.le)))]
  linarith [Real.arctan_lt_pi_div_two ((9 / 8) / δ), Real.neg_pi_div_two_lt_arctan ((-9 / 8) / δ)]

private lemma dslope_secondDiffKernel_rect_bound {x h σ : ℝ} {ρ : ℂ}
    (hx : 250000 ≤ x) (hh0 : 0 ≤ h) (hh_le : h ≤ x / 4)
    (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹) (hρ_re : ρ.re = 1 / 2) :
    ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope (secondDiffKernel x h) ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      min (66 * h ^ 2 / Real.sqrt x)
        (132000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hlog_gt := log_gt_of_ge_250k hx
  have hσ_lo : 1 / 2 < σ := by
    rw [hσ_eq]
    have : 0 < (Real.log x)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hσ_hi : σ ≤ 3 / 4 := by
    rw [hσ_eq]
    have : (Real.log x)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      linarith
    linarith
  let K := secondDiffKernel x h
  have hK_diff : DifferentiableOn ℂ K {s : ℂ | 0 < s.re} :=
    differentiableOn_secondDiffKernel hx_pos hh0
  have hnhds : {s : ℂ | 0 < s.re} ∈ nhds ρ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (0 : ℝ) < ρ.re by linarith)
  have hdslope_diff : DifferentiableOn ℂ (dslope K ρ) {s : ℂ | 0 < s.re} :=
    (Complex.differentiableOn_dslope hnhds).mpr hK_diff
  let z₀ : ℂ := ((1 / 4 : ℝ) : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I
  let w₀ : ℂ := (σ : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I
  have hz_re : z₀.re = 1 / 4 := by simp [z₀]
  have hw_re : w₀.re = σ := by simp [w₀]
  have hz_im : z₀.im = ρ.im - 9 / 8 := by simp [z₀]
  have hw_im : w₀.im = ρ.im + 9 / 8 := by simp [w₀]
  have hrect_sub : Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    rw [Complex.mem_reProdIm, hz_re, hw_re, Set.uIcc_of_le (by linarith)] at hs
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hs.1.1
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope K ρ) z₀ w₀
    (hdslope_diff.mono hrect_sub)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect
  have hright_eq :
      Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I)) -
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I)) := by
    linear_combination hrect
  have hnorm_right :
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖∫ u : ℝ in (1 / 4 : ℝ)..σ,
          dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I)‖ +
        ‖∫ u : ℝ in (1 / 4 : ℝ)..σ,
          dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I)‖ := by
    have hnormI : ‖Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I))‖ =
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
    rw [← hnormI, hright_eq]
    have h1 := norm_sub_le
      (Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I)))
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I))
    have h2 := norm_add_le
      (Complex.I • (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      (∫ u : ℝ in (1 / 4 : ℝ)..σ,
        dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I))
    rw [norm_smul, Complex.norm_I, one_mul] at h2
    linarith
  let M : ℝ := min (6 * h ^ 2 / Real.sqrt x)
    (12000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact le_min (by positivity) (by positivity)
  have hK_ρ : ‖K ρ‖ ≤ min (3 * h ^ 2 / Real.sqrt x)
      (1200 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) :=
    norm_secondDiffKernel_bound hx hh0 hh_le hσ_eq (by linarith) (by linarith)
  have hKw_add_ρ : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ σ → |s.im - ρ.im| ≤ 9 / 8 →
      ‖K s‖ + ‖K ρ‖ ≤ M := by
    intro s hs_lo hs_hi hsim
    have hs_bound := norm_secondDiffKernel_bound hx hh0 hh_le hσ_eq hs_lo hs_hi
    have him_comp : 1 + |ρ.im| ≤ 3 * (1 + |s.im|) := by
      have h1 : |ρ.im| ≤ |s.im| + |ρ.im - s.im| := by
        simpa [sub_eq_add_neg] using abs_add_le s.im (ρ.im - s.im)
      rw [abs_sub_comm] at h1
      linarith [abs_nonneg s.im]
    have him_pos : 0 < 1 + |ρ.im| := by positivity
    have hsim_pos : 0 < 1 + |s.im| := by positivity
    have hK_s_le : ‖K s‖ ≤ min (3 * h ^ 2 / Real.sqrt x)
        (10800 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
      refine le_min ?_ ?_
      · exact hs_bound.trans (min_le_left _ _)
      · have h1 := hs_bound.trans (min_le_right _ _)
        have hsq : (1 + |ρ.im|) ^ 2 ≤ 9 * (1 + |s.im|) ^ 2 := by nlinarith
        calc
          ‖K s‖ ≤ 1200 * x * Real.sqrt x / (1 + |s.im|) ^ 2 := h1
          _ = 10800 * x * Real.sqrt x / (9 * (1 + |s.im|) ^ 2) := by
              field_simp [hsim_pos.ne']
              ring
          _ ≤ 10800 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := by gcongr
    refine le_min ?_ ?_
    · calc
        ‖K s‖ + ‖K ρ‖
          ≤ 3 * h ^ 2 / Real.sqrt x + 3 * h ^ 2 / Real.sqrt x :=
              add_le_add (hK_s_le.trans (min_le_left _ _)) (hK_ρ.trans (min_le_left _ _))
        _ = 6 * h ^ 2 / Real.sqrt x := by ring
    · calc
        ‖K s‖ + ‖K ρ‖
          ≤ 10800 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 +
              1200 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 :=
              add_le_add (hK_s_le.trans (min_le_right _ _)) (hK_ρ.trans (min_le_right _ _))
        _ = 12000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := by ring
  have hdslope_bound : ∀ {s : ℂ} {d : ℝ}, 0 < d → d ≤ ‖s - ρ‖ →
      1 / 4 ≤ s.re → s.re ≤ σ → |s.im - ρ.im| ≤ 9 / 8 →
      ‖dslope K ρ s‖ ≤ M / d := by
    intro s d hd hdist hs_lo hs_hi hsim
    have hs_ne : s ≠ ρ := by
      intro h0
      rw [h0, sub_self, norm_zero] at hdist
      linarith
    rw [dslope_of_ne K hs_ne, slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
    have hnum : ‖K s - K ρ‖ ≤ M := (norm_sub_le _ _).trans (hKw_add_ρ s hs_lo hs_hi hsim)
    calc
      ‖K s - K ρ‖ / ‖s - ρ‖ ≤ M / ‖s - ρ‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ M / d := div_le_div_of_nonneg_left hM_nonneg hd hdist
  have hleft :
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 9 * M := by
    have hle_direct := intervalIntegral.norm_integral_le_of_norm_le_const (a := ρ.im - 9 / 8)
      (b := ρ.im + 9 / 8) (C := 4 * M)
      (f := fun t : ℝ ↦ dslope K ρ (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) fun t ht ↦ ?_
    · have habs : |ρ.im + 9 / 8 - (ρ.im - 9 / 8)| = 9 / 4 := by norm_num
      rw [habs] at hle_direct
      linarith
    · rw [Set.uIoc_of_le (by linarith)] at ht
      have hdist : (1 / 4 : ℝ) ≤ ‖(((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ‖ := by
        have hre : ((((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ).re = -1 / 4 := by
          simp [hρ_re]; norm_num
        calc
          (1 / 4 : ℝ) = |(-1 / 4 : ℝ)| := by norm_num
          _ = |((((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ).re| := by rw [hre]
          _ ≤ ‖(((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - ρ‖ := Complex.abs_re_le_norm _
      have him : |((((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I).im - ρ.im)| ≤ 9 / 8 := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        rw [abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hb := hdslope_bound (by norm_num : (0 : ℝ) < 1 / 4) hdist (by simp) (by simp; linarith) him
      linarith
  have htop :
      ‖∫ u : ℝ in (1 / 4 : ℝ)..σ,
          dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I)‖ ≤ M := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 4) (b := σ)
      (C := M) (f := fun u : ℝ ↦ dslope K ρ ((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I))
      fun u hu ↦ ?_
    · have habs : |σ - 1 / 4| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      nlinarith
    · rw [Set.uIoc_of_le (by linarith)] at hu
      have hdist : (1 : ℝ) ≤ ‖((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ‖ := by
        have him : (((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ).im = 9 / 8 := by
          simp
        calc
          (1 : ℝ) ≤ |(9 / 8 : ℝ)| := by norm_num
          _ = |(((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ).im| := by rw [him]
          _ ≤ ‖((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ‖ := Complex.abs_im_le_norm _
      have him : |(((u : ℂ) + ((ρ.im + 9 / 8 : ℝ) : ℂ) * Complex.I).im - ρ.im)| ≤ 9 / 8 := by
        simp; norm_num
      have hb := hdslope_bound (by norm_num : (0 : ℝ) < 1) hdist (by simp; linarith [hu.1])
        (by simp; linarith [hu.2]) him
      simpa using hb
  have hbot :
      ‖∫ u : ℝ in (1 / 4 : ℝ)..σ,
          dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I)‖ ≤ M := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 4) (b := σ)
      (C := M) (f := fun u : ℝ ↦ dslope K ρ ((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I))
      fun u hu ↦ ?_
    · have habs : |σ - 1 / 4| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      nlinarith
    · rw [Set.uIoc_of_le (by linarith)] at hu
      have hdist : (1 : ℝ) ≤ ‖((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ‖ := by
        have him : (((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ).im = -(9 / 8) := by
          simp
        calc
          (1 : ℝ) ≤ |(-(9 / 8) : ℝ)| := by norm_num
          _ = |(((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ).im| := by rw [him]
          _ ≤ ‖((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I) - ρ‖ := Complex.abs_im_le_norm _
      have him : |(((u : ℂ) + ((ρ.im - 9 / 8 : ℝ) : ℂ) * Complex.I).im - ρ.im)| ≤ 9 / 8 := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        norm_num
      have hb := hdslope_bound (by norm_num : (0 : ℝ) < 1) hdist (by simp; linarith [hu.1])
        (by simp; linarith [hu.2]) him
      simpa using hb
  have h11 :
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 11 * M := by
    linarith
  refine le_min ?_ ?_
  · exact (h11.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))).trans_eq (by ring)
  · exact (h11.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))).trans_eq (by ring)

private lemma interior_zero_integral_bound_secondDiff {x h σ T : ℝ} {ρ : ℂ}
    (hx : 250000 ≤ x) (hh0 : 0 ≤ h) (hh_le : h ≤ x / 4)
    (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hρ_re : ρ.re = 1 / 2) (hρ_im : |ρ.im| ≤ T - 2) :
    ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖ ≤
      min (76 * h ^ 2 / Real.sqrt x)
        (136000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hlog_gt := log_gt_of_ge_250k hx
  set δ : ℝ := (Real.log x)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by linarith)
  have hσ_val : σ = 1 / 2 + δ := hσ_eq
  have hσ_pos : 0 < σ := by linarith
  let g : ℝ → ℂ := fun t ↦
    secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) /
      (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
  have hden_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) - ρ ≠ 0 := by
    intro t h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, hρ_re,
      Complex.zero_re] at hre
    rw [hσ_val] at hre
    linarith
  have hT_nonneg : 0 ≤ T := by
    have := abs_nonneg ρ.im
    linarith
  have hind_eq :
      (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then g t else 0) =
        (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator g := by
    ext t
    have hmem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
      rw [Set.mem_Icc, abs_sub_comm, abs_le]
      constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    by_cases ht : |ρ.im - t| ≤ 9 / 8
    · simp [ht, hmem.mpr ht]
    · simp [ht, mt hmem.mp ht]
  have hinter :
      ∫ t : ℝ in (-T)..T, (if |ρ.im - t| ≤ 9 / 8 then g t else 0) =
        ∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8), g t := by
    rw [hind_eq, intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have him_bounds := abs_le.mp hρ_im
    have hinter_eq :
        Set.Ioc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) =
          Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) := by
      refine Set.inter_eq_right.mpr fun t ht ↦ ?_
      exact ⟨by linarith [ht.1, him_bounds.1], by linarith [ht.2, him_bounds.2]⟩
    rw [hinter_eq]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
  rw [hinter]
  let K := secondDiffKernel x h
  have hsplit : ∀ t : ℝ,
      g t = K ρ * (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹ +
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    dsimp [g]
    have hsub := sub_smul_dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)
    rw [smul_eq_mul] at hsub
    have hd : dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        (K ((σ : ℂ) + (t : ℂ) * Complex.I) - K ρ) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ) := by
      field_simp [hden_ne t]
      rw [mul_comm]
      exact hsub
    rw [hd]
    ring
  have hint_inv : IntervalIntegrable
      (fun t : ℝ ↦ K ρ * (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)
      MeasureTheory.volume (ρ.im - 9 / 8) (ρ.im + 9 / 8) := by
    refine (Continuous.const_mul ?_ _).intervalIntegrable _ _
    exact Continuous.inv₀
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
      hden_ne
  have hint_dslope : IntervalIntegrable
      (fun t : ℝ ↦ dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I))
      MeasureTheory.volume (ρ.im - 9 / 8) (ρ.im + 9 / 8) := by
    have hcont_re : ContinuousOn (dslope K ρ) {s : ℂ | 0 < s.re} := by
      have hnhds : {s : ℂ | 0 < s.re} ∈ nhds ρ :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (0 : ℝ) < ρ.re by linarith)
      exact ((Complex.differentiableOn_dslope hnhds).mpr
        (differentiableOn_secondDiffKernel hx_pos hh0)).continuousOn
    refine (hcont_re.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ↦ ?_).intervalIntegrable _ _
    simpa using hσ_pos
  rw [intervalIntegral.integral_congr fun t _ ↦ hsplit t,
    intervalIntegral.integral_add hint_inv hint_dslope,
    intervalIntegral.integral_const_mul]
  have hnorm_sum :
      ‖K ρ * (∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹) +
        ∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ +
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rw [← norm_mul]
    exact norm_add_le _ _
  have hinv_le :
      ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ ≤ Real.pi := by
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hρ_re]
    have hinv := integral_inv_vertical_symm_le hδ ρ.im
    have hcongr :
        (fun t : ℝ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹) =
          fun t : ℝ ↦ (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I -
            ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I))⁻¹ := by
      ext t
      rw [hσ_val, ← hρ_eq]
    rwa [hcongr]
  have hKρ : ‖K ρ‖ ≤ min (3 * h ^ 2 / Real.sqrt x)
      (1200 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) :=
    norm_secondDiffKernel_bound hx hh0 hh_le hσ_eq (by linarith) (by linarith)
  have hdslope_le := dslope_secondDiffKernel_rect_bound hx hh0 hh_le hσ_eq hρ_re
  have hpi_le : Real.pi ≤ 3.2 := Real.pi_lt_d2.le.trans (by norm_num)
  refine hnorm_sum.trans (le_min ?_ ?_)
  · have h1 : ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ ≤
        9.6 * (h ^ 2 / Real.sqrt x) := by
      have h1' := mul_le_mul (hKρ.trans (min_le_left _ _)) (hinv_le.trans hpi_le)
        (norm_nonneg _) (by positivity)
      calc
        ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
            (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖
          ≤ (3 * h ^ 2 / Real.sqrt x) * 3.2 := h1'
        _ = 9.6 * (h ^ 2 / Real.sqrt x) := by ring
    have h2 : ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        66 * (h ^ 2 / Real.sqrt x) := by
      have h2' := hdslope_le.trans (min_le_left _ _)
      linarith [show 66 * h ^ 2 / Real.sqrt x = 66 * (h ^ 2 / Real.sqrt x) by ring]
    have hnn : 0 ≤ h ^ 2 / Real.sqrt x := by positivity
    calc
      ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ +
        ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 75.6 * (h ^ 2 / Real.sqrt x) := by linarith
      _ ≤ 76 * (h ^ 2 / Real.sqrt x) := by linarith
      _ = 76 * h ^ 2 / Real.sqrt x := by ring
  · have h1 : ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ ≤
        3840 * (x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
      have h1' := mul_le_mul (hKρ.trans (min_le_right _ _)) (hinv_le.trans hpi_le)
        (norm_nonneg _) (by positivity)
      calc
        ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
            (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖
          ≤ (1200 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) * 3.2 := h1'
        _ = 3840 * (x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by ring
    have h2 : ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
        dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        132000 * (x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
      have h2' := hdslope_le.trans (min_le_right _ _)
      linarith [show 132000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 =
        132000 * (x * Real.sqrt x / (1 + |ρ.im|) ^ 2) by ring]
    have hnn : 0 ≤ x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := by positivity
    calc
      ‖K ρ‖ * ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹‖ +
        ‖∫ t : ℝ in (ρ.im - 9 / 8)..(ρ.im + 9 / 8),
          dslope K ρ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 135840 * (x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by linarith
      _ ≤ 136000 * (x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by linarith
      _ = 136000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := by ring

private lemma one_add_abs_ge_half_of_floor {k : ℤ} {γ : ℝ}
    (hk1 : (k : ℝ) ≤ γ) (hk2 : γ < (k : ℝ) + 1) :
    (1 + |(k : ℝ)|) / 2 ≤ 1 + |γ| := by
  rcases le_or_gt (0 : ℤ) k with hk | hk
  · have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [abs_of_nonneg hk_nonneg, abs_of_nonneg (by linarith)]
    linarith
  · have hk_neg : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hγ_neg : γ < 0 := by linarith
    rw [abs_of_nonpos (by linarith : (k : ℝ) ≤ 0), abs_of_neg hγ_neg]
    linarith

private lemma length_filter_filter_le {α : Type*} (L : List α) (P Q : α → Bool) :
    ((L.filter Q).filter P).length ≤ (L.filter P).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases hq : Q a <;> by_cases hp : P a <;>
      simp only [List.filter_cons, hq, hp, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
      omega

private lemma interior_zero_sum_bound_secondDiff {x h σ T C₀ : ℝ} {L : List ℂ}
    (hx : 250000 ≤ x) (hh1 : 1 ≤ h) (hh_le : h ≤ x / 4)
    (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (_hT : 4 ≤ T) (hC₀ : 0 < C₀)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 2)
    (hL_cnt : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|)) :
    ((L.filter (fun ρ ↦ |ρ.im| ≤ T - 2)).map (fun ρ ↦
      ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖)).sum ≤
      3300000 * C₀ * h * Real.sqrt x * Real.log x := by
  have hh0 : 0 ≤ h := by linarith
  have hx_pos : 0 < x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hX_ge4 : 4 ≤ x / h := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hX_le_x : x / h ≤ x := div_le_self hx_pos.le hh1
  set L_int := L.filter (fun ρ ↦ |ρ.im| ≤ T - 2)
  set N : ℕ := Nat.ceil T + 2
  set K : ℕ := Nat.ceil (x / h)
  have hK_ge : 4 ≤ K := by
    have : (3 : ℝ) < x / h := by linarith
    exact_mod_cast (Nat.lt_ceil.mpr this)
  have hK_pos : 0 < K := by omega
  have hlog_gt := log_gt_of_ge_250k hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hK_le_x1 : (K : ℝ) ≤ x + 1 := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / h)
    linarith
  have hlog6_lt : Real.log 6 < Real.log x := Real.log_lt_log (by norm_num) (by linarith)
  have hlog_K5 : Real.log (5 + (K : ℝ)) ≤ 2 * Real.log x := by
    have h1 : 5 + (K : ℝ) ≤ 6 * x := by linarith
    have h2 : Real.log (5 + (K : ℝ)) ≤ Real.log (6 * x) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2
    linarith
  let f : ℂ → ℝ := fun ρ ↦
    ‖∫ t : ℝ in (-T)..T,
      if |ρ.im - t| ≤ 9 / 8
      then secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
      else 0‖
  have hf_le : ∀ ρ ∈ L_int,
      f ρ ≤ min (76 * h ^ 2 / Real.sqrt x)
        (136000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2) := by
    intro ρ hρ
    have hmem := List.mem_filter.mp hρ
    exact interior_zero_integral_bound_secondDiff hx hh0 hh_le hσ_eq
      (hL_mem ρ hmem.1).1 (of_decide_eq_true hmem.2)
  let M_fin : ℕ := max N K
  have hbuckets :
      (L_int.map f).sum ≤
        ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
          ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum := by
    have hswap :
        ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
            ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum =
          (L_int.map (fun ρ ↦
            ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
              if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0)).sum := by
      have h1 : ∀ k : ℤ,
          ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum =
            (L_int.map (fun ρ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0)).sum :=
        fun k ↦ list_filter_map_sum L_int (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1) f
      simp_rw [h1]
      clear h1 hf_le
      induction L_int with
      | nil => simp
      | cons ρ L' ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    rw [hswap]
    clear hswap
    have hterm : ∀ ρ ∈ L_int,
        f ρ ≤ ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ),
          if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0 := by
      intro ρ hρ
      have hρ_im : |ρ.im| ≤ T - 2 := of_decide_eq_true (List.mem_filter.mp hρ).2
      let k₀ : ℤ := ⌊ρ.im⌋
      have hk₀_mem : k₀ ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) := by
        rw [Finset.mem_Icc]
        have hT_le_N : T ≤ (N : ℝ) := by
          have := Nat.le_ceil T
          dsimp [N]
          push_cast
          linarith
        have h1 : -(M_fin : ℝ) ≤ ρ.im := by
          have : (N : ℝ) ≤ (M_fin : ℝ) := by exact_mod_cast le_max_left N K
          linarith [(abs_le.mp hρ_im).1]
        have h2 : ρ.im ≤ (M_fin : ℝ) := by
          have : (N : ℝ) ≤ (M_fin : ℝ) := by exact_mod_cast le_max_left N K
          linarith [(abs_le.mp hρ_im).2]
        exact ⟨Int.le_floor.mpr (by exact_mod_cast h1),
          Int.cast_le.mp ((Int.floor_le ρ.im).trans h2)⟩
      have hk₀_cond : (k₀ : ℝ) ≤ ρ.im ∧ ρ.im < (k₀ : ℝ) + 1 :=
        ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
      have hsingle := Finset.single_le_sum
        (f := fun k : ℤ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then f ρ else 0)
        (fun k _ ↦ by split_ifs <;> positivity) hk₀_mem
      simpa [hk₀_cond] using hsingle
    clear hf_le
    revert hterm
    induction L_int with
    | nil => intro _; simp
    | cons ρ L' ih =>
      intro hterm
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hterm ρ (by simp)) (ih fun r hr ↦ hterm r (by simp [hr]))
  have hbucket_bound : ∀ k : ℤ,
      ((L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).map f).sum ≤
        C₀ * Real.log (5 + |(k : ℝ)|) *
          min (76 * h ^ 2 / Real.sqrt x)
            (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) := by
    intro k
    set Bk := L_int.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)
    let Mk : ℝ := min (76 * h ^ 2 / Real.sqrt x)
      (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2)
    have hMk_each : ∀ ρ ∈ Bk, f ρ ≤ Mk := by
      intro ρ hρ
      have hmem := List.mem_filter.mp hρ
      have hρ_int : ρ ∈ L_int := hmem.1
      have hk_cond : (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 := of_decide_eq_true hmem.2
      have h1 := hf_le ρ hρ_int
      have hden := one_add_abs_ge_half_of_floor hk_cond.1 hk_cond.2
      have hk_pos : 0 < 1 + |(k : ℝ)| := by positivity
      refine le_min ?_ ?_
      · exact h1.trans (min_le_left _ _)
      · have h12 := h1.trans (min_le_right _ _)
        have hsq : ((1 + |(k : ℝ)|) / 2) ^ 2 ≤ (1 + |ρ.im|) ^ 2 := by nlinarith
        calc
          f ρ ≤ 136000 * x * Real.sqrt x / (1 + |ρ.im|) ^ 2 := h12
          _ ≤ 136000 * x * Real.sqrt x / ((1 + |(k : ℝ)|) / 2) ^ 2 := by gcongr
          _ = 544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2 := by
              field_simp [hk_pos.ne']
              ring
    have hsum_le : (Bk.map f).sum ≤ (Bk.length : ℝ) * Mk := by
      have hMk_nn : 0 ≤ Mk := by dsimp [Mk]; exact le_min (by positivity) (by positivity)
      clear hL_cnt hbuckets
      revert hMk_each
      induction Bk with
      | nil => intro _; simp
      | cons ρ B' ih =>
        intro hMk_each
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        linarith [hMk_each ρ (by simp), ih (fun r hr ↦ hMk_each r (by simp [hr]))]
    have hlen_le : (Bk.length : ℝ) ≤ C₀ * Real.log (5 + |(k : ℝ)|) := by
      have hsub : Bk.length ≤ (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length := by
        dsimp [Bk, L_int]
        exact length_filter_filter_le L _ _
      exact (Nat.cast_le.mpr hsub).trans (hL_cnt k)
    have hMk_nn : 0 ≤ Mk := by dsimp [Mk]; exact le_min (by positivity) (by positivity)
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hlen_le hMk_nn)
  have hsum_buckets := hbuckets.trans (Finset.sum_le_sum fun k _ ↦ hbucket_bound k)
  let S_small : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hsub_small : S_small ⊆ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    have hKM : (K : ℤ) ≤ (M_fin : ℤ) := by exact_mod_cast le_max_right N K
    exact ⟨by omega, by omega⟩
  rw [← Finset.sum_sdiff hsub_small] at hsum_buckets
  set X : ℝ := x / h
  have hX_pos : 0 < X := by linarith
  have hxX : x / X = h := by
    dsimp [X]
    field_simp [hh0]
  have hx_div_sqrt : x / Real.sqrt x = Real.sqrt x := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    field_simp [hsqrt_pos.ne']
    linarith [hsq]
  have hsmall_bound :
      ∑ k ∈ S_small,
          C₀ * Real.log (5 + |(k : ℝ)|) *
            min (76 * h ^ 2 / Real.sqrt x)
              (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) ≤
        456 * C₀ * h * Real.sqrt x * Real.log x := by
    let M_s : ℝ := (2 * C₀ * Real.log x) * (76 * h ^ 2 / Real.sqrt x)
    have hM_s_nn : 0 ≤ M_s := by dsimp [M_s]; positivity
    have hterm_small : ∀ k ∈ S_small,
        C₀ * Real.log (5 + |(k : ℝ)|) *
            min (76 * h ^ 2 / Real.sqrt x)
              (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) ≤ M_s := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_abs : |(k : ℝ)| ≤ (K : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      have hlog_k : Real.log (5 + |(k : ℝ)|) ≤ 2 * Real.log x :=
        (Real.log_le_log (by positivity) (by linarith)).trans hlog_K5
      have hmin_k := min_le_left (76 * h ^ 2 / Real.sqrt x)
        (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2)
      calc
        C₀ * Real.log (5 + |(k : ℝ)|) *
            min (76 * h ^ 2 / Real.sqrt x)
              (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2)
          ≤ (C₀ * (2 * Real.log x)) * (76 * h ^ 2 / Real.sqrt x) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_k hC₀.le) hmin_k
                (le_min (by positivity) (by positivity)) (by positivity)
        _ = M_s := by dsimp [M_s]; ring
    have hsum1 := (Finset.sum_le_sum hterm_small).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard : (S_small.card : ℝ) = 2 * (K : ℝ) + 1 := by
      have hc : S_small.card = 2 * K + 1 := by
        dsimp [S_small]
        rw [Int.card_Icc]
        omega
      rw [hc]
      push_cast
      ring
    have hK_lt : (K : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_pos.le
    have hcard_le : (S_small.card : ℝ) ≤ 3 * X := by
      rw [hcard]
      linarith
    have hXh_eq : X * h = x := by
      dsimp [X]
      field_simp [hh0]
    calc
      ∑ k ∈ S_small, _ ≤ (S_small.card : ℝ) * M_s := hsum1
      _ ≤ (3 * X) * M_s := mul_le_mul_of_nonneg_right hcard_le hM_s_nn
      _ = 456 * C₀ * (X * h) * h / Real.sqrt x * Real.log x := by dsimp [M_s]; ring
      _ = 456 * C₀ * h * (x / Real.sqrt x) * Real.log x := by rw [hXh_eq]; ring
      _ = 456 * C₀ * h * Real.sqrt x * Real.log x := by rw [hx_div_sqrt]
  have hlarge_bound :
      ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
          C₀ * Real.log (5 + |(k : ℝ)|) *
            min (76 * h ^ 2 / Real.sqrt x)
              (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) ≤
        3264000 * C₀ * h * Real.sqrt x * Real.log x := by
    have hX_le_K : X ≤ (K : ℝ) := Nat.le_ceil X
    have hlog_5X : Real.log (5 + X) ≤ 2 * Real.log x := by
      have h1 : 5 + X ≤ 6 * x := by linarith
      have h2 : Real.log (5 + X) ≤ Real.log (6 * x) := Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by norm_num) hx_pos.ne'] at h2
      linarith
    have hterm_large : ∀ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
        C₀ * Real.log (5 + |(k : ℝ)|) *
            min (76 * h ^ 2 / Real.sqrt x)
              (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) ≤
          (544000 * C₀ * x * Real.sqrt x) *
            ((Real.log (5 + X) / |(k : ℝ)| ^ 2) +
              2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (-(3 / 2 : ℝ))) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
      have hk_gt : (K : ℝ) < |(k : ℝ)| := by
        have hnot : ¬ (-(K : ℤ) ≤ k ∧ k ≤ (K : ℤ)) := hk.2
        rcases le_or_gt 0 k with hk0 | hk0
        · have hk_gt_int : (K : ℤ) < k := by omega
          have h1 : (K : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt_int
          rwa [abs_of_nonneg (by exact_mod_cast hk0)]
        · have hk_lt_int : k < -(K : ℤ) := by omega
          have h1 : (k : ℝ) < -(K : ℝ) := by exact_mod_cast hk_lt_int
          rw [abs_of_neg (by exact_mod_cast hk0)]
          linarith
      have hk_pos : 0 < |(k : ℝ)| := by linarith
      have hX_lt_k : X < |(k : ℝ)| := lt_of_le_of_lt hX_le_K hk_gt
      have hratio : (5 + |(k : ℝ)|) / (5 + X) ≤ |(k : ℝ)| / X := by
        rw [div_le_div_iff₀ (by linarith) hX_pos]
        nlinarith
      have hlog_k :
          Real.log (5 + |(k : ℝ)|) ≤
            Real.log (5 + X) + 2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) := by
        have h1 : Real.log (5 + |(k : ℝ)|) =
            Real.log (5 + X) + Real.log ((5 + |(k : ℝ)|) / (5 + X)) := by
          rw [Real.log_div (by linarith) (by linarith)]
          ring
        have h2 : Real.log ((5 + |(k : ℝ)|) / (5 + X)) ≤ Real.log (|(k : ℝ)| / X) :=
          Real.log_le_log (by positivity) hratio
        have h3 : Real.log (|(k : ℝ)| / X) ≤ 2 * Real.sqrt (|(k : ℝ)| / X) := by
          have hs_pos : 0 < Real.sqrt (|(k : ℝ)| / X) := Real.sqrt_pos.mpr (div_pos hk_pos hX_pos)
          have hsq : Real.sqrt (|(k : ℝ)| / X) ^ 2 = |(k : ℝ)| / X :=
            Real.sq_sqrt (div_pos hk_pos hX_pos).le
          calc
            Real.log (|(k : ℝ)| / X) = Real.log (Real.sqrt (|(k : ℝ)| / X) ^ 2) := by rw [hsq]
            _ = 2 * Real.log (Real.sqrt (|(k : ℝ)| / X)) := by rw [Real.log_pow]; norm_num
            _ ≤ 2 * (Real.sqrt (|(k : ℝ)| / X) - 1) := by
                have := Real.log_le_sub_one_of_pos hs_pos
                linarith
            _ ≤ 2 * Real.sqrt (|(k : ℝ)| / X) := by linarith
        have h4 : Real.sqrt (|(k : ℝ)| / X) =
            X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_div hk_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            Real.rpow_neg hX_pos.le, div_eq_mul_inv, mul_comm]
        linarith
      have hmin_k := min_le_right (76 * h ^ 2 / Real.sqrt x)
        (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2)
      have hden_k : 544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2 ≤
          544000 * x * Real.sqrt x / |(k : ℝ)| ^ 2 := by
        have hsq : |(k : ℝ)| ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith
        gcongr
      have hdiv_rpow : |(k : ℝ)| ^ (1 / 2 : ℝ) / |(k : ℝ)| ^ 2 = |(k : ℝ)| ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast |(k : ℝ)| 2, ← Real.rpow_sub hk_pos]
        congr 1
        norm_num
      calc
        C₀ * Real.log (5 + |(k : ℝ)|) *
            min (76 * h ^ 2 / Real.sqrt x)
              (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2)
          ≤ (C₀ * (Real.log (5 + X) + 2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ))) *
              (544000 * x * Real.sqrt x / |(k : ℝ)| ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_k hC₀.le)
                (hmin_k.trans hden_k) (le_min (by positivity) (by positivity)) ?_
              exact mul_nonneg hC₀.le (add_nonneg (Real.log_nonneg (by linarith))
                (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hX_pos.le _))
                  (Real.rpow_nonneg (abs_nonneg _) _)))
        _ = (544000 * C₀ * x * Real.sqrt x) *
              (Real.log (5 + X) / |(k : ℝ)| ^ 2 +
                2 * X ^ (-(1 / 2 : ℝ)) * (|(k : ℝ)| ^ (1 / 2 : ℝ) / |(k : ℝ)| ^ 2)) := by ring
        _ = (544000 * C₀ * x * Real.sqrt x) *
              (Real.log (5 + X) / |(k : ℝ)| ^ 2 +
                2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (-(3 / 2 : ℝ))) := by rw [hdiv_rpow]
    have hIco_map :
        Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small ⊆
          (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
            (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hk
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases le_or_gt 0 k with hk0 | hk0
      · left
        refine ⟨k.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · right
        refine ⟨(-k).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    let g_tail : ℤ → ℝ := fun k ↦
      Real.log (5 + X) / |(k : ℝ)| ^ 2 +
        2 * X ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (-(3 / 2 : ℝ))
    have hg_nn : ∀ k : ℤ, 0 ≤ g_tail k := fun k ↦ by
      dsimp [g_tail]
      have h1 : 0 ≤ Real.log (5 + X) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ X ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hX_pos.le _
      have h3 : 0 ≤ |(k : ℝ)| ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      exact add_nonneg (div_nonneg h1 (sq_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) h2) h3)
    have hsum_tail_pos :
        ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)), g_tail k ≤
          Real.log (5 + X) * (1 / (K : ℝ)) +
            2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast h)]
      have hsplit_g :
          ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), g_tail (j : ℤ) =
            Real.log (5 + X) * ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (1 : ℝ) / (j : ℝ) ^ 2 +
              2 * X ^ (-(1 / 2 : ℝ)) *
                ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hcongr : ∀ j ∈ Finset.Ico (K + 1) (M_fin + 1),
            g_tail (j : ℤ) = Real.log (5 + X) * ((1 : ℝ) / (j : ℝ) ^ 2) +
              2 * X ^ (-(1 / 2 : ℝ)) * ((j : ℝ) ^ (-(3 / 2 : ℝ))) := by
          intro j _
          dsimp [g_tail]
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          rw [Int.cast_natCast, abs_of_nonneg hj0, div_eq_mul_inv, ← one_div]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      rw [hsplit_g]
      have hK_le_M : K ≤ M_fin := le_max_right N K
      have hs1 := sum_inv_sq_le hK_pos hK_le_M
      have hs2 := sum_rpow_neg_three_halves_le hK_pos hK_le_M
      have hlog5X_nn : 0 ≤ Real.log (5 + X) := Real.log_nonneg (by linarith)
      gcongr
    have hsum_tail_neg :
        ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k ≤
          Real.log (5 + X) * (1 / (K : ℝ)) +
            2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ by exact_mod_cast neg_inj.mp h)]
      have heq : ∀ j : ℕ, g_tail (-(j : ℤ)) = g_tail (j : ℤ) := by
        intro j
        dsimp [g_tail]
        simp [abs_neg]
      simp_rw [heq]
      have hsplit_g :
          ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), g_tail (j : ℤ) =
            Real.log (5 + X) * ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (1 : ℝ) / (j : ℝ) ^ 2 +
              2 * X ^ (-(1 / 2 : ℝ)) *
                ∑ j ∈ Finset.Ico (K + 1) (M_fin + 1), (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hcongr : ∀ j ∈ Finset.Ico (K + 1) (M_fin + 1),
            g_tail (j : ℤ) = Real.log (5 + X) * ((1 : ℝ) / (j : ℝ) ^ 2) +
              2 * X ^ (-(1 / 2 : ℝ)) * ((j : ℝ) ^ (-(3 / 2 : ℝ))) := by
          intro j _
          dsimp [g_tail]
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          rw [Int.cast_natCast, abs_of_nonneg hj0, div_eq_mul_inv, ← one_div]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      rw [hsplit_g]
      have hK_le_M : K ≤ M_fin := le_max_right N K
      have hs1 := sum_inv_sq_le hK_pos hK_le_M
      have hs2 := sum_rpow_neg_three_halves_le hK_pos hK_le_M
      have hlog5X_nn : 0 ≤ Real.log (5 + X) := Real.log_nonneg (by linarith)
      gcongr
    have hK_inv_le : (1 : ℝ) / (K : ℝ) ≤ 1 / X :=
      div_le_div_of_nonneg_left zero_le_one hX_pos hX_le_K
    have hK_half_le : (K : ℝ) ^ (-(1 / 2 : ℝ)) ≤ X ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg K), Real.rpow_neg hX_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hX_pos _) (Real.rpow_le_rpow hX_pos.le hX_le_K (by norm_num))
    have hXhalf_sq : X ^ (-(1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ)) = X⁻¹ := by
      rw [← Real.rpow_add hX_pos]
      norm_num
      exact Real.rpow_neg_one X
    have hg_sum :
        ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, g_tail k ≤
          (6 * Real.log x) / X := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hIco_map (fun k _ _ ↦ hg_nn k)
      have h2 :
          ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
              (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k ≤
            (∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)), g_tail k) +
              (∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k) := by
        have hui := Finset.sum_union_inter (f := g_tail)
          (s₁ := (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)))
          (s₂ := (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)))
        have hinter_nn : 0 ≤ ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∩
            (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k :=
          Finset.sum_nonneg fun k _ ↦ hg_nn k
        linarith
      have hlog5X_nn : 0 ≤ Real.log (5 + X) := Real.log_nonneg (by linarith)
      have hbound_one :
          Real.log (5 + X) * (1 / (K : ℝ)) +
              2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) ≤
            (3 * Real.log x) / X := by
        have ht1 : Real.log (5 + X) * (1 / (K : ℝ)) ≤ Real.log (5 + X) * (1 / X) :=
          mul_le_mul_of_nonneg_left hK_inv_le hlog5X_nn
        have ht2 : 2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ))) ≤
            2 * X ^ (-(1 / 2 : ℝ)) * (2 * X ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK_half_le (by norm_num))
            (by positivity)
        calc
          Real.log (5 + X) * (1 / (K : ℝ)) +
              2 * X ^ (-(1 / 2 : ℝ)) * (2 * (K : ℝ) ^ (-(1 / 2 : ℝ)))
            ≤ Real.log (5 + X) * (1 / X) +
                2 * X ^ (-(1 / 2 : ℝ)) * (2 * X ^ (-(1 / 2 : ℝ))) := add_le_add ht1 ht2
          _ = Real.log (5 + X) / X + 4 * (X ^ (-(1 / 2 : ℝ)) * X ^ (-(1 / 2 : ℝ))) := by ring
          _ = (Real.log (5 + X) + 4) / X := by rw [hXhalf_sq]; ring
          _ ≤ (3 * Real.log x) / X := div_le_div_of_nonneg_right (by linarith) hX_pos.le
      calc
        ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small, g_tail k
          ≤ ∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
              (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k := h1
        _ ≤ (∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ (j : ℤ)), g_tail k) +
              (∑ k ∈ (Finset.Ico (K + 1) (M_fin + 1)).image (fun j : ℕ ↦ -(j : ℤ)), g_tail k) := h2
        _ ≤ (3 * Real.log x) / X + (3 * Real.log x) / X :=
              add_le_add (hsum_tail_pos.trans hbound_one) (hsum_tail_neg.trans hbound_one)
        _ = (6 * Real.log x) / X := by ring
    have hsum_all := (Finset.sum_le_sum hterm_large).trans_eq
      (Finset.mul_sum _ g_tail _).symm
    have hcoef_nn : 0 ≤ 544000 * C₀ * x * Real.sqrt x := by positivity
    calc
      (Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small).sum
          (fun k ↦ C₀ * Real.log (5 + |(k : ℝ)|) *
            min (76 * h ^ 2 / Real.sqrt x)
              (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2))
        ≤ (544000 * C₀ * x * Real.sqrt x) * ((6 * Real.log x) / X) :=
            hsum_all.trans (mul_le_mul_of_nonneg_left hg_sum hcoef_nn)
      _ = 3264000 * C₀ * (x / X) * Real.sqrt x * Real.log x := by ring
      _ = 3264000 * C₀ * h * Real.sqrt x * Real.log x := by rw [hxX]
  calc
    (L_int.map f).sum
      ≤ ∑ k ∈ Finset.Icc (-(M_fin : ℤ)) (M_fin : ℤ) \ S_small,
          C₀ * Real.log (5 + |(k : ℝ)|) *
            min (76 * h ^ 2 / Real.sqrt x)
              (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) +
        ∑ k ∈ S_small,
          C₀ * Real.log (5 + |(k : ℝ)|) *
            min (76 * h ^ 2 / Real.sqrt x)
              (544000 * x * Real.sqrt x / (1 + |(k : ℝ)|) ^ 2) := hsum_buckets
    _ ≤ 3264000 * C₀ * h * Real.sqrt x * Real.log x +
        456 * C₀ * h * Real.sqrt x * Real.log x := add_le_add hlarge_bound hsmall_bound
    _ = 3264456 * (C₀ * h * Real.sqrt x * Real.log x) := by ring
    _ ≤ 3300000 * (C₀ * h * Real.sqrt x * Real.log x) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 3300000 * C₀ * h * Real.sqrt x * Real.log x := by ring

private lemma boundary_zero_sum_bound_secondDiff {x h σ T C₀ : ℝ} {L : List ℂ}
    (hx : 250000 ≤ x) (hh0 : 0 ≤ h) (hh_le : h ≤ x / 4)
    (hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹)
    (hT : 9 ≤ T) (hC₀ : 0 < C₀)
    (hL_mem : ∀ ρ ∈ L, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T + 2)
    (hL_cnt : ∀ k : ℤ,
      ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) ≤
        C₀ * Real.log (5 + |(k : ℝ)|)) :
    ((L.filter (fun ρ ↦ T - 2 < |ρ.im|)).map (fun ρ ↦
      ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖)).sum ≤
      ((2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))) *
        (576 * x * Real.sqrt x * Real.log x / T ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hlog_gt := log_gt_of_ge_250k hx
  have hlog_pos : 0 < Real.log x := by linarith
  set δ : ℝ := (Real.log x)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hlog_pos
  have hσ_pos : 0 < σ := by rw [hσ_eq]; linarith
  have hσ_re0 : 0 ≤ σ := hσ_pos.le
  set N : ℕ := Nat.ceil T + 2
  have hL_len : (L.length : ℝ) ≤
      (2 * (N : ℝ) + 1) * C₀ * Real.log (5 + (N : ℝ)) := by
    have hsum_len : L.length ≤
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length := by
      have hswap :
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length =
            (L.map (fun ρ ↦
              ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0)).sum := by
        have h1 : ∀ k : ℤ,
            (L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length =
              (L.map (fun ρ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0)).sum :=
          fun k ↦ length_filter_eq_sum_ite L (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)
        simp_rw [h1]
        clear h1 hL_mem hL_cnt
        induction L with
        | nil => simp
        | cons ρ L' ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      rw [hswap]
      clear hswap
      have hterm : ∀ ρ ∈ L,
          1 ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0 := by
        intro ρ hρ
        have hρ_im := (hL_mem ρ hρ).2
        let k₀ : ℤ := ⌊ρ.im⌋
        have hk₀_mem : k₀ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          rw [Finset.mem_Icc]
          have hT_le_N : T + 2 ≤ (N : ℝ) := by
            have := Nat.le_ceil T
            dsimp [N]
            push_cast
            linarith
          have h1 : -(N : ℝ) ≤ ρ.im := by linarith [(abs_le.mp hρ_im).1]
          have h2 : ρ.im ≤ (N : ℝ) := by linarith [(abs_le.mp hρ_im).2]
          exact ⟨Int.le_floor.mpr (by exact_mod_cast h1),
            Int.cast_le.mp ((Int.floor_le ρ.im).trans h2)⟩
        have hk₀_cond : (k₀ : ℝ) ≤ ρ.im ∧ ρ.im < (k₀ : ℝ) + 1 :=
          ⟨Int.floor_le ρ.im, Int.lt_floor_add_one ρ.im⟩
        have hsingle := Finset.single_le_sum
          (f := fun k : ℤ ↦ if (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1 then 1 else 0)
          (fun _ _ ↦ Nat.zero_le _) hk₀_mem
        simpa [hk₀_cond] using hsingle
      clear hL_mem hL_cnt
      revert hterm
      induction L with
      | nil => intro _; simp
      | cons ρ L' ih =>
        intro hterm
        simp only [List.map_cons, List.sum_cons, List.length_cons, add_comm _ 1]
        exact add_le_add (hterm ρ (by simp)) (ih fun r hr ↦ hterm r (by simp [hr]))
    have hcast : (L.length : ℝ) ≤
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), C₀ * Real.log (5 + |(k : ℝ)|) := by
      have h1 : (L.length : ℝ) ≤
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((L.filter (fun ρ ↦ (k : ℝ) ≤ ρ.im ∧ ρ.im < (k : ℝ) + 1)).length : ℝ) := by
        exact_mod_cast hsum_len
      exact h1.trans (Finset.sum_le_sum fun k _ ↦ hL_cnt k)
    have hterm_max : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        C₀ * Real.log (5 + |(k : ℝ)|) ≤ C₀ * Real.log (5 + (N : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_abs : |(k : ℝ)| ≤ (N : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hC₀.le
    have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    calc
      (L.length : ℝ)
        ≤ ∑ _k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), C₀ * Real.log (5 + (N : ℝ)) :=
            hcast.trans (Finset.sum_le_sum hterm_max)
      _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) * (C₀ * Real.log (5 + (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (N : ℝ) + 1) * C₀ * Real.log (5 + (N : ℝ)) := by
            rw [hcard]
            push_cast
            ring
  let M_b : ℝ := 576 * x * Real.sqrt x * Real.log x / T ^ 2
  have hM_nn : 0 ≤ M_b := by dsimp [M_b]; positivity
  have heach : ∀ ρ ∈ L.filter (fun ρ ↦ T - 2 < |ρ.im|),
      ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖ ≤ M_b := by
    intro ρ hρ
    have hmem := List.mem_filter.mp hρ
    have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hmem.1).1
    have hρ_gt : T - 2 < |ρ.im| := of_decide_eq_true hmem.2
    let g : ℝ → ℂ := fun t ↦
      secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
    have hden_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) - ρ ≠ 0 := by
      intro t h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, hρ_re,
        Complex.zero_re] at hre
      rw [hσ_eq] at hre
      linarith
    have hg_cont : Continuous g :=
      (continuous_secondDiffKernel_vertical hx_pos hh0 hσ_pos).div₀
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        hden_ne
    have hind_eq :
        (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then g t else 0) =
          (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator g := by
      ext t
      have hmem' : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
        rw [Set.mem_Icc, abs_sub_comm, abs_le]
        constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      by_cases ht : |ρ.im - t| ≤ 9 / 8
      · simp [ht, hmem'.mpr ht]
      · simp [ht, mt hmem'.mp ht]
    have hinter_int : IntervalIntegrable (fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then g t else 0)
        MeasureTheory.volume (-T) T := by
      rw [hind_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (hg_cont.integrableOn_Ioc).indicator measurableSet_Icc
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) (by linarith : -T ≤ T)
      (f := fun t : ℝ ↦ if |ρ.im - t| ≤ 9 / 8 then g t else 0)
    let C_pt : ℝ := 192 * x * Real.sqrt x * Real.log x / T ^ 2
    have hC_pt_nn : 0 ≤ C_pt := by dsimp [C_pt]; positivity
    have hpt_le : ∀ t : ℝ, ‖if |ρ.im - t| ≤ 9 / 8 then g t else 0‖ ≤
        (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator (fun _ ↦ C_pt) t := by
      intro t
      by_cases ht : |ρ.im - t| ≤ 9 / 8
      · have ht_mem : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) := by
          rw [Set.mem_Icc]
          have := abs_le.mp ht
          exact ⟨by linarith, by linarith⟩
        simp [ht, ht_mem]
        have ht_ge : T / 2 ≤ |t| := by
          have htri : |ρ.im| ≤ |t| + |ρ.im - t| := by
            simpa [sub_eq_add_neg] using abs_add_le t (ρ.im - t)
          linarith
        have ht_ne : t ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at ht_ge
          linarith
        have hK := norm_secondDiffKernel_div_im_sq hx hh0 hh_le hσ_eq
          (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ_re0)
          (by simp) (by simpa using ht_ne)
        have hKim : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
        rw [hKim] at hK
        have hden_ge : δ ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ := by
          have hre : (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ).re = δ := by
            simp [hρ_re, hσ_eq, δ]
          calc
            δ = |δ| := (abs_of_pos hδ).symm
            _ = |(((σ : ℂ) + (t : ℂ) * Complex.I) - ρ).re| := by rw [hre]
            _ ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖ := Complex.abs_re_le_norm _
        have htsq : (T / 2) ^ 2 ≤ t ^ 2 := by
          have : (T / 2) ^ 2 ≤ |t| ^ 2 := by gcongr
          simpa [sq_abs] using this
        dsimp [g, C_pt]
        rw [norm_div]
        calc
          ‖secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ /
              ‖((σ : ℂ) + (t : ℂ) * Complex.I) - ρ‖
            ≤ (48 * x * Real.sqrt x / t ^ 2) / δ := by gcongr
          _ = 48 * x * Real.sqrt x * Real.log x / t ^ 2 := by
              dsimp [δ]
              rw [div_inv_eq_mul]
              ring
          _ ≤ 48 * x * Real.sqrt x * Real.log x / (T / 2) ^ 2 := by gcongr
          _ = 192 * x * Real.sqrt x * Real.log x / T ^ 2 := by ring
      · have ht_nmem : t ∉ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) := by
          rw [Set.mem_Icc]
          intro h
          apply ht
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
        simp [ht, ht_nmem]
    have hint_ind : IntervalIntegrable
        ((Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator (fun _ ↦ C_pt))
        MeasureTheory.volume (-T) T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (continuous_const.integrableOn_Ioc).indicator measurableSet_Icc
    have hmono := intervalIntegral.integral_mono (by linarith : -T ≤ T) hinter_int.norm hint_ind hpt_le
    have hind_val :
        ∫ t : ℝ in (-T)..T,
            (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator (fun _ ↦ C_pt) t ≤
          C_pt * (9 / 4) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.setIntegral_indicator measurableSet_Icc,
        MeasureTheory.setIntegral_const, smul_eq_mul]
      have hmeas : MeasureTheory.volume.real
          (Set.Ioc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)) ≤ 9 / 4 := by
        have hsub : Set.Ioc (-T) T ∩ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ⊆
            Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) := Set.inter_subset_right
        have hm := MeasureTheory.measureReal_mono hsub
          (measure_Icc_lt_top (μ := MeasureTheory.volume)).ne
        rw [Real.volume_real_Icc] at hm
        have hlen : max ((ρ.im + 9 / 8) - (ρ.im - 9 / 8)) 0 = 9 / 4 := by norm_num
        linarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hmeas hC_pt_nn
    have h94 : C_pt * (9 / 4) ≤ M_b := by
      dsimp [C_pt, M_b]
      have hpos : 0 ≤ x * Real.sqrt x * Real.log x / T ^ 2 := by positivity
      calc
        192 * x * Real.sqrt x * Real.log x / T ^ 2 * (9 / 4)
          = 432 * (x * Real.sqrt x * Real.log x / T ^ 2) := by ring
        _ ≤ 576 * (x * Real.sqrt x * Real.log x / T ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = 576 * x * Real.sqrt x * Real.log x / T ^ 2 := by ring
    exact hnorm_le.trans (hmono.trans (hind_val.trans h94))
  set L_b := L.filter (fun ρ ↦ T - 2 < |ρ.im|)
  have hsum_b : (L_b.map (fun ρ ↦
      ‖∫ t : ℝ in (-T)..T,
        if |ρ.im - t| ≤ 9 / 8
        then secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) /
          (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
        else 0‖)).sum ≤ (L_b.length : ℝ) * M_b := by
    clear hL_len hL_mem hL_cnt
    revert heach
    induction L_b with
    | nil => intro _; simp
    | cons ρ B' ih =>
      intro heach
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      linarith [heach ρ (by simp), ih (fun r hr ↦ heach r (by simp [hr]))]
  have hlen_sub : (L_b.length : ℝ) ≤ (L.length : ℝ) := by
    exact_mod_cast List.Sublist.length_le (List.filter_sublist)
  exact hsum_b.trans (mul_le_mul_of_nonneg_right (hlen_sub.trans hL_len) hM_nn)

private lemma secondDiffPsiOne_le_mul_psi_sub (x : ℝ) {h : ℝ} (hh : 0 < h) :
    psiOne (x + 2 * h) - 2 * psiOne (x + h) + psiOne x ≤
      h * (Chebyshev.psi (x + 2 * h) - Chebyshev.psi x) := by
  have h1 := (div_le_iff₀ hh).mp (psiOne_backward_diff_le_psi (x + 2 * h) hh)
  have h2 := (le_div_iff₀ hh).mp (psi_le_psiOne_forward_diff x hh)
  rw [show x + 2 * h - h = x + h by ring] at h1
  linarith

private lemma three_mul_log_four_add_four_le_eighteen :
    3 * (Real.log 4 + 4) ≤ 18 := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **T39C.1 (Second-Difference `O(h √x log x)` Error Bound from Shifted `psiOne` & Zero Decomp)**:
Saves a full `log x` factor over `ZeroBridgeDischarge.lean`! -/
theorem exists_secondDiffPsiOne_bound_of_decomp
    (hShift : RiemannHypothesis → ∀ {x σ : ℝ}, 1 ≤ x → 1 / 2 < σ → σ ≤ 2 →
      Filter.Tendsto
        (fun T : ℝ ↦
          (1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ in (-T)..T,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((σ : ℂ) + (t : ℂ) * Complex.I))
        Filter.atTop
        (nhds (((psiOne x - (x - 1) ^ 2 / 2 : ℝ) : ℂ))))
    (hDecomp : RiemannHypothesis →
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
                C₁ * Real.log (5 + |t|))) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (_hRH : RiemannHypothesis) {x h : ℝ}, 250000 ≤ x → 1 ≤ h → h ≤ x / 4 →
        |(psiOne (x + 2 * h) - 2 * psiOne (x + h) + psiOne x) - h ^ 2| ≤
          B * h * Real.sqrt x * Real.log x := by
  by_cases hRH : RiemannHypothesis
  · obtain ⟨C₀, C₁, hC₀, hC₁, hL⟩ := hDecomp hRH
    set B : ℝ := 50 * C₁ + 550000 * C₀
    refine ⟨B, by positivity, fun hRH' {x h} hx hh1 hh_le ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hh0 : 0 ≤ h := by linarith
    have hh_pos : 0 < h := by linarith
    have hlog_gt := log_gt_of_ge_250k hx
    have hlog_pos : 0 < Real.log x := by linarith
    set σ : ℝ := 1 / 2 + (Real.log x)⁻¹
    have hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹ := rfl
    have hσ_pos : 0 < σ := by dsimp [σ]; positivity
    have hσ_lo : 1 / 2 < σ := by
      dsimp [σ]
      have : 0 < (Real.log x)⁻¹ := inv_pos.mpr hlog_pos
      linarith
    have hσ_hi : σ ≤ 2 := by
      dsimp [σ]
      have : (Real.log x)⁻¹ ≤ 1 / 4 := by
        rw [inv_eq_one_div, div_le_iff₀ hlog_pos]
        linarith
      linarith
    have hx1 : 1 ≤ x := by linarith
    have hxh1 : 1 ≤ x + h := by linarith
    have hx2h1 : 1 ≤ x + 2 * h := by linarith
    have hxh_pos : 0 < x + h := by linarith
    have hx2h_pos : 0 < x + 2 * h := by linarith
    have htend_2h := hShift hRH' hx2h1 hσ_lo hσ_hi
    have htend_h := hShift hRH' hxh1 hσ_lo hσ_hi
    have htend_x := hShift hRH' hx1 hσ_lo hσ_hi
    have htend_comb := (htend_2h.sub (htend_h.const_mul (2 : ℂ))).add htend_x
    have htend_norm := continuous_norm.continuousAt.tendsto.comp htend_comb
    have hid_real :
        (psiOne (x + 2 * h) - (x + 2 * h - 1) ^ 2 / 2) -
          2 * (psiOne (x + h) - (x + h - 1) ^ 2 / 2) +
          (psiOne x - (x - 1) ^ 2 / 2) =
        (psiOne (x + 2 * h) - 2 * psiOne (x + h) + psiOne x) - h ^ 2 := by ring
    have hlim_norm :
        ‖((psiOne (x + 2 * h) - (x + 2 * h - 1) ^ 2 / 2 : ℝ) : ℂ) -
            (2 : ℂ) * ((psiOne (x + h) - (x + h - 1) ^ 2 / 2 : ℝ) : ℂ) +
            ((psiOne x - (x - 1) ^ 2 / 2 : ℝ) : ℂ)‖ =
          |(psiOne (x + 2 * h) - 2 * psiOne (x + h) + psiOne x) - h ^ 2| := by
      have hcast :
          ((psiOne (x + 2 * h) - (x + 2 * h - 1) ^ 2 / 2 : ℝ) : ℂ) -
              (2 : ℂ) * ((psiOne (x + h) - (x + h - 1) ^ 2 / 2 : ℝ) : ℂ) +
              ((psiOne x - (x - 1) ^ 2 / 2 : ℝ) : ℂ) =
            ((((psiOne (x + 2 * h) - (x + 2 * h - 1) ^ 2 / 2) -
              2 * (psiOne (x + h) - (x + h - 1) ^ 2 / 2) +
              (psiOne x - (x - 1) ^ 2 / 2) : ℝ)) : ℂ) := by
        push_cast
        rfl
      rw [hcast, hid_real, Complex.norm_real, Real.norm_eq_abs]
    rw [hlim_norm] at htend_norm
    set X : ℝ := x / h
    let B_tail : ℝ → ℝ := fun T ↦
      (1 / (2 * Real.pi)) *
        (((2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))) *
          (576 * x * Real.sqrt x * Real.log x / T ^ 2))
    let M_main : ℝ := B * h * Real.sqrt x * Real.log x
    have htend_tail : Filter.Tendsto (fun T : ℝ ↦ M_main + B_tail T) Filter.atTop (nhds M_main) := by
      have hB_tend : Filter.Tendsto B_tail Filter.atTop (nhds 0) := by
        have hB_nonneg : ∀ᶠ T : ℝ in Filter.atTop, 0 ≤ B_tail T := by
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
          dsimp [B_tail]
          have hnat : (0 : ℝ) ≤ ((Nat.ceil T + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hlog_nn : 0 ≤ Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) :=
            Real.log_nonneg (by linarith)
          positivity
        have hsqrt_tend : Filter.Tendsto (fun T : ℝ ↦ 1 / Real.sqrt T) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_atTop.mpr fun R ↦ ⟨R ^ 2, fun T hT ↦ by
              by_cases hR : R ≤ 0
              · exact hR.trans (Real.sqrt_nonneg T)
              · push Not at hR
                exact Real.le_sqrt_of_sq_le hT⟩)
        set C_tail : ℝ := (1 / (2 * Real.pi)) * (16 * C₀ * (576 * x * Real.sqrt x * Real.log x))
        have h_upper : Filter.Tendsto (fun T : ℝ ↦ C_tail * (1 / Real.sqrt T)) Filter.atTop (nhds 0) := by
          simpa [mul_zero] using hsqrt_tend.const_mul C_tail
        refine squeeze_zero' hB_nonneg ?_ h_upper
        filter_upwards [Filter.eventually_ge_atTop (9 : ℝ)] with T hT
        have hceil_le : (Nat.ceil T : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
        have hN_le : ((Nat.ceil T + 2 : ℕ) : ℝ) ≤ 2 * T := by
          push_cast
          linarith
        have h2N1 : 2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1 ≤ 4 * T := by
          push_cast
          linarith
        have hlog_N : Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) ≤ 4 * Real.sqrt T := by
          have h1 : 5 + ((Nat.ceil T + 2 : ℕ) : ℝ) ≤ 4 * T := by
            push_cast
            linarith
          have h2 : Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) ≤ Real.log (4 * T) :=
            Real.log_le_log (by positivity) h1
          have hs_pos : 0 < Real.sqrt (4 * T) := Real.sqrt_pos.mpr (by linarith)
          have hsq : Real.sqrt (4 * T) ^ 2 = 4 * T := Real.sq_sqrt (by linarith)
          have h3 : Real.log (4 * T) ≤ 2 * Real.sqrt (4 * T) := by
            calc
              Real.log (4 * T) = Real.log (Real.sqrt (4 * T) ^ 2) := by rw [hsq]
              _ = 2 * Real.log (Real.sqrt (4 * T)) := by rw [Real.log_pow]; norm_num
              _ ≤ 2 * (Real.sqrt (4 * T) - 1) := by
                  have := Real.log_le_sub_one_of_pos hs_pos
                  linarith
              _ ≤ 2 * Real.sqrt (4 * T) := by linarith
          have h4 : Real.sqrt (4 * T) = 2 * Real.sqrt T := by
            have h4_eq : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [Real.sqrt_mul (by norm_num), h4_eq, Real.sqrt_sq (by norm_num)]
          linarith
        have hprod :
            (2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) ≤
              16 * C₀ * T * Real.sqrt T := by
          have hnat : (0 : ℝ) ≤ ((Nat.ceil T + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hlog_nn : 0 ≤ Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ)) :=
            Real.log_nonneg (by linarith)
          calc
            (2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))
              ≤ (4 * T) * C₀ * (4 * Real.sqrt T) := by gcongr
            _ = 16 * C₀ * T * Real.sqrt T := by ring
        have hdiv_sqrt : T * Real.sqrt T / T ^ 2 = 1 / Real.sqrt T := by
          have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
          have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (by linarith)
          field_simp [hsqrt_pos.ne']
          nlinarith [hsq]
        dsimp [B_tail, C_tail]
        have hpos_const : 0 ≤ (1 / (2 * Real.pi)) := by positivity
        have hpos_num : 0 ≤ 576 * x * Real.sqrt x * Real.log x / T ^ 2 := by positivity
        calc
          (1 / (2 * Real.pi)) *
              (((2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))) *
                (576 * x * Real.sqrt x * Real.log x / T ^ 2))
            ≤ (1 / (2 * Real.pi)) *
                ((16 * C₀ * T * Real.sqrt T) * (576 * x * Real.sqrt x * Real.log x / T ^ 2)) := by
                gcongr
          _ = (1 / (2 * Real.pi)) *
                (16 * C₀ * (576 * x * Real.sqrt x * Real.log x)) * (T * Real.sqrt T / T ^ 2) := by ring
          _ = (1 / (2 * Real.pi)) *
                (16 * C₀ * (576 * x * Real.sqrt x * Real.log x)) * (1 / Real.sqrt T) := by
                rw [hdiv_sqrt]
      simpa [add_zero] using tendsto_const_nhds.add hB_tend
    refine le_of_tendsto_of_tendsto htend_norm htend_tail ?_
    filter_upwards [Filter.eventually_ge_atTop (max 9 X)] with T hT_max
    have hT9 : 9 ≤ T := le_trans (le_max_left _ _) hT_max
    have hT_ge_X : X ≤ T := le_trans (le_max_right _ _) hT_max
    have hT2 : 2 ≤ T := by linarith
    have hT4 : 4 ≤ T := by linarith
    obtain ⟨L, hL_mem, hL_cnt, hL_err⟩ := hL T hT2
    have hint_2h : IntervalIntegrable
        (fun t : ℝ ↦ smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
          ((σ : ℂ) + (t : ℂ) * Complex.I))
        MeasureTheory.volume (-T) T :=
      (continuous_smoothedPerronIntegrand_vertical_of_rh hRH' hx2h_pos hσ_lo).intervalIntegrable _ _
    have hint_h : IntervalIntegrable
        (fun t : ℝ ↦ smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
          ((σ : ℂ) + (t : ℂ) * Complex.I))
        MeasureTheory.volume (-T) T :=
      (continuous_smoothedPerronIntegrand_vertical_of_rh hRH' hxh_pos hσ_lo).intervalIntegrable _ _
    have hint_x : IntervalIntegrable
        (fun t : ℝ ↦ smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
          ((σ : ℂ) + (t : ℂ) * Complex.I))
        MeasureTheory.volume (-T) T :=
      (continuous_smoothedPerronIntegrand_vertical_of_rh hRH' hx_pos hσ_lo).intervalIntegrable _ _
    have hdiff_int_eq :
        (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ in (-T)..T,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
                ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (2 : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ in (-T)..T,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                ((σ : ℂ) + (t : ℂ) * Complex.I))) +
          (1 / (2 * Real.pi) : ℂ) *
            (∫ t : ℝ in (-T)..T,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t : ℝ in (-T)..T,
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) := by
      have hint_comb :
          (∫ t : ℝ in (-T)..T,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
                ((σ : ℂ) + (t : ℂ) * Complex.I)) -
            (2 : ℂ) * (∫ t : ℝ in (-T)..T,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
                ((σ : ℂ) + (t : ℂ) * Complex.I)) +
            (∫ t : ℝ in (-T)..T,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((σ : ℂ) + (t : ℂ) * Complex.I)) =
            ∫ t : ℝ in (-T)..T,
              (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
                secondDiffKernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← intervalIntegral.integral_const_mul (2 : ℂ),
          ← intervalIntegral.integral_sub hint_2h (hint_h.const_mul (2 : ℂ)),
          ← intervalIntegral.integral_add (hint_2h.sub (hint_h.const_mul (2 : ℂ))) hint_x]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        unfold smoothedPerronIntegrand secondDiffKernel
        ring
      rw [← hint_comb]
      ring
    dsimp only [Function.comp_apply]
    rw [hdiff_int_eq, norm_mul]
    have hnorm_pi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      have hcast : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm_pi]
    let K := secondDiffKernel x h
    let E : ℝ → ℂ := fun t ↦
      -logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I) +
        ((L.filter (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)).map
          (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)).sum
    let zterm : ℂ → ℝ → ℂ := fun ρ t ↦
      if |ρ.im - t| ≤ 9 / 8
      then K ((σ : ℂ) + (t : ℂ) * Complex.I) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)
      else 0
    have hzterm_int : ∀ ρ ∈ L, IntervalIntegrable (zterm ρ) MeasureTheory.volume (-T) T := by
      intro ρ hρ
      have hρ_re : ρ.re = 1 / 2 := (hL_mem ρ hρ).1
      have hden_ne : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * Complex.I) - ρ ≠ 0 := by
        intro t h0
        have hre := congr_arg Complex.re h0
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, hρ_re,
          Complex.zero_re] at hre
        linarith
      have hg_cont : Continuous (fun t : ℝ ↦
          K ((σ : ℂ) + (t : ℂ) * Complex.I) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)) :=
        (continuous_secondDiffKernel_vertical hx_pos hh0 hσ_pos).div₀
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
          hden_ne
      have hind_eq :
          zterm ρ = (Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8)).indicator
            (fun t : ℝ ↦ K ((σ : ℂ) + (t : ℂ) * Complex.I) / (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)) := by
        ext t
        have hmem' : t ∈ Set.Icc (ρ.im - 9 / 8) (ρ.im + 9 / 8) ↔ |ρ.im - t| ≤ 9 / 8 := by
          rw [Set.mem_Icc, abs_sub_comm, abs_le]
          constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
        dsimp [zterm]
        by_cases ht : |ρ.im - t| ≤ 9 / 8
        · simp [ht, hmem'.mpr ht]
        · simp [ht, mt hmem'.mp ht]
      rw [hind_eq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact (hg_cont.integrableOn_Ioc).indicator measurableSet_Icc
    have hsum_int : IntervalIntegrable (fun t : ℝ ↦ (L.map (fun ρ ↦ zterm ρ t)).sum)
        MeasureTheory.volume (-T) T := intervalIntegrable_list_map L zterm (-T) T hzterm_int
    have hmain_int : IntervalIntegrable
        (fun t : ℝ ↦ (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
          K ((σ : ℂ) + (t : ℂ) * Complex.I))
        MeasureTheory.volume (-T) T := by
      have heq : (fun t : ℝ ↦ (-logDeriv (entireL (1 : DirichletCharacter ℂ 1))
            ((σ : ℂ) + (t : ℂ) * Complex.I)) * K ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ ↦
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + 2 * h)
              ((σ : ℂ) + (t : ℂ) * Complex.I) -
            (2 : ℂ) * smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) (x + h)
              ((σ : ℂ) + (t : ℂ) * Complex.I) +
            smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
              ((σ : ℂ) + (t : ℂ) * Complex.I) := by
        ext t
        unfold smoothedPerronIntegrand
        dsimp [K, secondDiffKernel]
        ring
      rw [heq]
      exact (hint_2h.sub (hint_h.const_mul (2 : ℂ))).add hint_x
    have hmul_sum_eq : ∀ t : ℝ,
        ((L.map (fun ρ ↦ if |ρ.im - t| ≤ 9 / 8 then (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹ else 0)).sum) *
            K ((σ : ℂ) + (t : ℂ) * Complex.I) =
          (L.map (fun ρ ↦ zterm ρ t)).sum := by
      intro t
      clear hL_mem hL_cnt hL_err hmain_int hsum_int hzterm_int E
      induction L with
      | nil => simp
      | cons ρ L' ih =>
        simp only [List.map_cons, List.sum_cons, add_mul]
        rw [ih]
        congr 1
        dsimp [zterm]
        split_ifs <;> ring
    have hE_int : IntervalIntegrable
        (fun t : ℝ ↦ E t * K ((σ : ℂ) + (t : ℂ) * Complex.I)) MeasureTheory.volume (-T) T := by
      have heq : (fun t : ℝ ↦ E t * K ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ ↦
            (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
              K ((σ : ℂ) + (t : ℂ) * Complex.I) +
            (L.map (fun ρ ↦ zterm ρ t)).sum := by
        ext t
        dsimp [E]
        rw [add_mul]
        congr 1
        rw [list_filter_map_sum L (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)
          (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹), hmul_sum_eq t]
      rw [heq]
      exact hmain_int.add hsum_int
    have hsplit_main :
        (∫ t : ℝ in (-T)..T,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            K ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t : ℝ in (-T)..T, E t * K ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ in (-T)..T, (L.map (fun ρ ↦ zterm ρ t)).sum) := by
      rw [← intervalIntegral.integral_sub hE_int hsum_int]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hf := list_filter_map_sum L (fun ρ ↦ |ρ.im - t| ≤ 9 / 8)
        (fun ρ ↦ (((σ : ℂ) + (t : ℂ) * Complex.I) - ρ)⁻¹)
      dsimp [E]
      rw [add_mul, hf, hmul_sum_eq t, add_sub_cancel_right]
    have hnorm_split :
        ‖∫ t : ℝ in (-T)..T,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ‖∫ t : ℝ in (-T)..T, E t * K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
        (L.map (fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖)).sum := by
      rw [hsplit_main, intervalIntegral_list_map L zterm (-T) T hzterm_int]
      have h1 := norm_sub_le
        (∫ t : ℝ in (-T)..T, E t * K ((σ : ℂ) + (t : ℂ) * Complex.I))
        ((L.map (fun ρ ↦ ∫ t : ℝ in (-T)..T, zterm ρ t)).sum)
      exact h1.trans (add_le_add le_rfl (norm_list_map_sum_le L _))
    have hp1 := part1_integral_bound_secondDiff hx hh1 hh_le hσ_eq hT_ge_X hC₁ hE_int
      (fun t ht1 ht2 ↦ hL_err σ t hσ_lo hσ_hi ht1 ht2)
    have hp2_split :
        (L.map (fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖)).sum ≤
          ((L.filter (fun ρ ↦ |ρ.im| ≤ T - 2)).map (fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖)).sum +
          ((L.filter (fun ρ ↦ T - 2 < |ρ.im|)).map (fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖)).sum := by
      let g_z : ℂ → ℝ := fun ρ ↦ ‖∫ t : ℝ in (-T)..T, zterm ρ t‖
      have h1 := list_filter_map_sum L (fun ρ ↦ |ρ.im| ≤ T - 2) g_z
      have h2 := list_filter_map_sum L (fun ρ ↦ T - 2 < |ρ.im|) g_z
      change (L.map g_z).sum ≤ _
      rw [h1, h2]
      clear h1 h2 hL_mem hL_cnt hL_err hmain_int hE_int hsum_int hzterm_int hsplit_main hnorm_split hp1
        hmul_sum_eq E
      induction L with
      | nil => simp
      | cons ρ L' ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases hcond : |ρ.im| ≤ T - 2
        · have hnot : ¬ T - 2 < |ρ.im| := not_lt.mpr hcond
          simp only [hcond, ↓reduceIte, hnot]
          linarith
        · have hgt : T - 2 < |ρ.im| := lt_of_not_ge hcond
          simp only [hcond, ↓reduceIte, hgt]
          linarith
    have hp2_int := interior_zero_sum_bound_secondDiff hx hh1 hh_le hσ_eq hT4 hC₀ hL_mem hL_cnt
    have hp2_bdry := boundary_zero_sum_bound_secondDiff hx hh0 hh_le hσ_eq hT9 hC₀ hL_mem hL_cnt
    have hpi_gt : 6 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hinv_pi : 1 / (2 * Real.pi) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) hpi_gt
    have htotal_main :
        (1 / (2 * Real.pi)) *
          (300 * C₁ * h * Real.sqrt x * Real.log x +
            3300000 * C₀ * h * Real.sqrt x * Real.log x) ≤ M_main := by
      have hnn : 0 ≤ 300 * C₁ * h * Real.sqrt x * Real.log x +
          3300000 * C₀ * h * Real.sqrt x * Real.log x := by positivity
      calc
        (1 / (2 * Real.pi)) *
            (300 * C₁ * h * Real.sqrt x * Real.log x +
              3300000 * C₀ * h * Real.sqrt x * Real.log x)
          ≤ (1 / 6) *
              (300 * C₁ * h * Real.sqrt x * Real.log x +
                3300000 * C₀ * h * Real.sqrt x * Real.log x) :=
              mul_le_mul_of_nonneg_right hinv_pi hnn
        _ = (50 * C₁ + 550000 * C₀) * h * Real.sqrt x * Real.log x := by ring
        _ = M_main := rfl
    have hpi_nn : 0 ≤ 1 / (2 * Real.pi) := by positivity
    have hsum_inner :
        ‖∫ t : ℝ in (-T)..T,
          (-logDeriv (entireL (1 : DirichletCharacter ℂ 1)) ((σ : ℂ) + (t : ℂ) * Complex.I)) *
            K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (300 * C₁ * h * Real.sqrt x * Real.log x +
            3300000 * C₀ * h * Real.sqrt x * Real.log x) +
          ((2 * ((Nat.ceil T + 2 : ℕ) : ℝ) + 1) * C₀ * Real.log (5 + ((Nat.ceil T + 2 : ℕ) : ℝ))) *
            (576 * x * Real.sqrt x * Real.log x / T ^ 2) := by
      linarith [hnorm_split, hp1, hp2_split, hp2_int, hp2_bdry]
    have hmul := mul_le_mul_of_nonneg_left hsum_inner hpi_nn
    rw [mul_add] at hmul
    dsimp [B_tail]
    linarith [htotal_main]
  · exact ⟨0, le_rfl, fun h ↦ absurd h hRH⟩

/-- **T39C.2 (Discharge of `CramerGapBridge` from Second-Difference Bound)**:
Combines `exists_secondDiffPsiOne_bound_of_decomp`, the monotone unsmoothing bound
`psiOne (x + 2*h) - 2*psiOne (x + h) + psiOne x ≤ h * (ψ(x + 2*h) - ψ x)`, and `psi_sub_theta_le_explicit`
at `h = (B + 37) * √p_n * log p_n` to prove `∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, CramerGapBridge c N₀`! -/
theorem exists_cramerGapBridge_of_decomp
    (hShift : RiemannHypothesis → ∀ {x σ : ℝ}, 1 ≤ x → 1 / 2 < σ → σ ≤ 2 →
      Filter.Tendsto
        (fun T : ℝ ↦
          (1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ in (-T)..T,
              smoothedPerronIntegrand (1 : DirichletCharacter ℂ 1) x
                ((σ : ℂ) + (t : ℂ) * Complex.I))
        Filter.atTop
        (nhds (((psiOne x - (x - 1) ^ 2 / 2 : ℝ) : ℂ))))
    (hDecomp : RiemannHypothesis →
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
                C₁ * Real.log (5 + |t|))) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, CramerGapBridge c N₀ := by
  obtain ⟨B, hB_nn, hB⟩ := exists_secondDiffPsiOne_bound_of_decomp hShift hDecomp
  set K : ℝ := B + 37
  have hK_pos : 0 < K := by dsimp [K]; linarith
  set c : ℝ := 2 * K
  have hc_pos : 0 < c := by dsimp [c]; linarith
  set N₀ : ℕ := max 250000 (Nat.ceil ((16 * (K + 1)) ^ 4))
  refine ⟨c, hc_pos, N₀, fun hRH n hn ↦ ?_⟩
  set p : ℝ := (nthPrime n : ℝ)
  have hn_ge_p : (n : ℝ) ≤ p := by
    dsimp [p]
    exact_mod_cast Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n)
  have hp_250k : 250000 ≤ p := by
    have h1 : 250000 ≤ N₀ := le_max_left _ _
    have h2 : (250000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.trans hn
    linarith
  have hp_pos : 0 < p := by linarith
  have hlog_gt : 4.8 < Real.log p := log_gt_of_ge_250k hp_250k
  have hlog_pos : 0 < Real.log p := by linarith
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ge500 : 500 ≤ Real.sqrt p := by
    have h500 : (500 : ℝ) ^ 2 ≤ p := by linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 500)] using Real.sqrt_le_sqrt h500
  have hceil_le : (16 * (K + 1)) ^ 4 ≤ p := by
    have h1 : Nat.ceil ((16 * (K + 1)) ^ 4) ≤ N₀ := le_max_right _ _
    have h2 : (Nat.ceil ((16 * (K + 1)) ^ 4) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.trans hn
    exact (Nat.le_ceil _).trans (h2.trans hn_ge_p)
  set q4 : ℝ := Real.sqrt (Real.sqrt p)
  have hq4_pos : 0 < q4 := Real.sqrt_pos.mpr hsqrt_pos
  have hq4_sq : q4 ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg p)
  have hq4_pow4 : q4 ^ 4 = p := by
    calc
      q4 ^ 4 = (q4 ^ 2) ^ 2 := by ring
      _ = (Real.sqrt p) ^ 2 := by rw [hq4_sq]
      _ = p := Real.sq_sqrt hp_pos.le
  have h16_le_q4 : 16 * (K + 1) ≤ q4 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq4_pos.le ?_
    simpa [hq4_pow4] using hceil_le
  have hlog_p_lt : Real.log p < 4 * q4 := by
    have hlog_p_eq : Real.log p = 4 * Real.log q4 := by
      rw [← hq4_pow4, Real.log_pow]
      norm_num
    have hlog_q4_lt : Real.log q4 < q4 :=
      (Real.log_le_sub_one_of_pos hq4_pos).trans_lt (by linarith)
    linarith
  set h : ℝ := K * Real.sqrt p * Real.log p
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hK_ge37 : 37 ≤ K := by dsimp [K]; linarith
  have hh_ge1 : 1 ≤ h := by
    dsimp [h]
    have h1 : 1 ≤ K * Real.sqrt p := by nlinarith
    nlinarith
  have hh_le : h ≤ p / 4 := by
    have h1 : K * Real.log p < K * (4 * q4) := mul_lt_mul_of_pos_left hlog_p_lt hK_pos
    have h2 : K * (4 * q4) ≤ (1 / 4) * (q4 * q4) := by
      calc
        K * (4 * q4) = (4 * K) * q4 := by ring
        _ ≤ ((1 / 4 : ℝ) * q4) * q4 := mul_le_mul_of_nonneg_right (by linarith) hq4_pos.le
        _ = (1 / 4) * (q4 * q4) := by ring
    have h3 : K * Real.log p < Real.sqrt p / 4 := by
      linarith [hq4_sq]
    have h4 : h < Real.sqrt p * (Real.sqrt p / 4) := by
      calc
        h = Real.sqrt p * (K * Real.log p) := by dsimp [h]; ring
        _ < Real.sqrt p * (Real.sqrt p / 4) := mul_lt_mul_of_pos_left h3 hsqrt_pos
    rw [← mul_div_assoc, Real.mul_self_sqrt hp_pos.le] at h4
    exact h4.le
  have h2nd := hB hRH hp_250k hh_ge1 hh_le
  have h2nd_lower : h ^ 2 - B * h * Real.sqrt p * Real.log p ≤
      psiOne (p + 2 * h) - 2 * psiOne (p + h) + psiOne p := by
    linarith [(abs_le.mp h2nd).1]
  have hunsmooth := secondDiffPsiOne_le_mul_psi_sub p hh_pos
  have hmul_le : h * (37 * Real.sqrt p * Real.log p) ≤
      h * (Chebyshev.psi (p + 2 * h) - Chebyshev.psi p) := by
    have hid : h ^ 2 - B * h * Real.sqrt p * Real.log p =
        h * (37 * Real.sqrt p * Real.log p) := by
      dsimp [h, K]
      ring
    linarith
  have hpsi_diff : 37 * Real.sqrt p * Real.log p ≤ Chebyshev.psi (p + 2 * h) - Chebyshev.psi p :=
    le_of_mul_le_mul_left hmul_le hh_pos
  have htheta_le : Chebyshev.theta p ≤ Chebyshev.psi p := Chebyshev.theta_le_psi p
  have hpsi_sub_theta : Chebyshev.psi (p + 2 * h) - Chebyshev.theta (p + 2 * h) ≤
      3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) :=
    psi_sub_theta_le_explicit (p + 2 * h)
  have hsqrt_p2h : Real.sqrt (p + 2 * h) ≤ 2 * Real.sqrt p := by
    have hle4p : p + 2 * h ≤ 2 ^ 2 * p := by linarith
    have hsq4p : Real.sqrt (2 ^ 2 * p) = 2 * Real.sqrt p := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt hle4p).trans_eq hsq4p
  have hcost_lt : 3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) <
      37 * Real.sqrt p * Real.log p := by
    have h1 : 3 * (Real.log 4 + 4) * Real.sqrt (p + 2 * h) ≤
        18 * Real.sqrt (p + 2 * h) :=
      mul_le_mul_of_nonneg_right three_mul_log_four_add_four_le_eighteen (Real.sqrt_nonneg _)
    have h2 : 18 * Real.sqrt (p + 2 * h) ≤ 36 * Real.sqrt p := by linarith
    have h3 : 36 * Real.sqrt p < 37 * Real.sqrt p * Real.log p := by nlinarith
    linarith
  have htheta : Chebyshev.theta p < Chebyshev.theta (p + 2 * h) := by linarith
  obtain ⟨q, hq_prime, hq_mem⟩ := Chebyshev.exists_prime_of_theta_lt htheta
  have hq_gt : nthPrime n < q := Nat.cast_lt.mp hq_mem.1
  have hsucc_le : nthPrime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq_prime).mpr hq_gt
  have hsucc_le_p2h : (nthPrime (n + 1) : ℝ) ≤ p + 2 * h :=
    (Nat.cast_le.mpr hsucc_le).trans hq_mem.2
  have hgap_cast : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - p := by
    unfold primeGap
    rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  calc
    (primeGap n : ℝ) ≤ 2 * h := by linarith
    _ = c * Real.sqrt p * Real.log p := by dsimp [c, h]; ring

/-- **T39C.3 (All-`n` `O(log p_n)` Andrica Root-Gap Bound from `CramerGapBridge`)**:
Combines `andricaDiff_lt_of_rh_cramer_gap` (`n ≥ N₀`), `andricaAt_of_nthPrime_lt_1000000` (`p_n < 10^6`),
and Bertrand (`10^6 ≤ p_n < p_{N₀}`) to prove `∀ n : ℕ, andricaDiff n ≤ max 1 (C * log p_n)`. -/
theorem exists_all_n_andricaDiff_le_log_of_cramerGap {c : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (hRH : RiemannHypothesis) (hCram : CramerGapBridge c N₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      andricaDiff n ≤ max 1 (C * Real.log (nthPrime n : ℝ)) := by
  set C : ℝ := max (c / 2) (Real.sqrt (nthPrime N₀ : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  rcases le_or_gt N₀ n with hn_ge | hn_lt
  · have hlt := andricaDiff_lt_log_of_riemannHypothesis hRH hCram hn_ge
    have hlog_nn : 0 ≤ Real.log (nthPrime n : ℝ) := by
      refine Real.log_nonneg ?_
      exact_mod_cast le_trans (by norm_num) (two_le_nthPrime n)
    have hc2_le : c / 2 ≤ C := le_max_left _ _
    have hmul : (c / 2) * Real.log (nthPrime n : ℝ) ≤ C * Real.log (nthPrime n : ℝ) :=
      mul_le_mul_of_nonneg_right hc2_le hlog_nn
    exact (hlt.le.trans hmul).trans (le_max_right _ _)
  · rcases lt_or_ge (nthPrime n) 1000000 with hp_lt | hp_ge
    · exact (andricaAt_of_nthPrime_lt_1000000 hp_lt).le.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      set p : ℝ := (nthPrime n : ℝ)
      have hp_1m : (1000000 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast hp_ge
      have hber := andricaDiff_lt_sqrt_two_sub_one_mul n
      have hsqrt2_lt : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hsqrt_p_nn : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
      have hdiff_le_sqrt : andricaDiff n ≤ Real.sqrt p := by
        have h1 : (Real.sqrt 2 - 1) * Real.sqrt p ≤ 1 * Real.sqrt p :=
          mul_le_mul_of_nonneg_right (by linarith) hsqrt_p_nn
        linarith
      have hp_le_N0 : p ≤ (nthPrime N₀ : ℝ) := by
        dsimp [p]
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hn_lt.le
      have hsqrt_le_C : Real.sqrt p ≤ C :=
        (Real.sqrt_le_sqrt hp_le_N0).trans (le_max_right _ _)
      have hlog_ge_one : 1 ≤ Real.log p := by
        have hexp1 : Real.exp 1 ≤ p := (Real.exp_one_lt_d9.le).trans (by linarith)
        simpa using Real.log_le_log (Real.exp_pos 1) hexp1
      calc
        andricaDiff n ≤ C := hdiff_le_sqrt.trans hsqrt_le_C
        _ = C * 1 := by ring
        _ ≤ C * Real.log p := mul_le_mul_of_nonneg_left hlog_ge_one hC_pos.le


/-- **T39C.4 (Zero-Bridge Second-Difference `O(h √x log x)` Bound Under `RiemannHypothesis` Alone)**:
Instantiates `exists_secondDiffPsiOne_bound_of_decomp` with `tendsto_intervalIntegral_smoothedPerron_of_rh`
and `exists_criticalLine_zero_decomp_of_rh` (`Andrica/RHZeroDecomp.lean`). -/
theorem exists_secondDiffPsiOne_bound_of_rh :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (_hRH : RiemannHypothesis) {x h : ℝ}, 250000 ≤ x → 1 ≤ h → h ≤ x / 4 →
        |(psiOne (x + 2 * h) - 2 * psiOne (x + h) + psiOne x) - h ^ 2| ≤
          B * h * Real.sqrt x * Real.log x :=
  exists_secondDiffPsiOne_bound_of_decomp
    (fun hRH _ _ hx hσ1 hσ2 ↦ tendsto_intervalIntegral_smoothedPerron_of_rh hRH hx hσ1 hσ2)
    exists_criticalLine_zero_decomp_of_rh

/-- **T39C.5 (Unconditional Discharge of `CramerGapBridge`)**:
Eliminates the `CramerGapBridge` hypothesis from `Andrica/RH.lean` outright (`RiemannHypothesis` is
already an internal hypothesis inside `CramerGapBridge c N₀`)! -/
theorem exists_cramerGapBridge :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, CramerGapBridge c N₀ :=
  exists_cramerGapBridge_of_decomp
    (fun hRH _ _ hx hσ1 hσ2 ↦ tendsto_intervalIntegral_smoothedPerron_of_rh hRH hx hσ1 hσ2)
    exists_criticalLine_zero_decomp_of_rh

/-- **T39C.6 (Zero-Bridge Asymptotic `O(log p_n)` Andrica Root-Gap Bound Under Solved GRH)**:
Under `[Fact DirichletLNonvanishingRightOfHalf]`, `andricaDiff n < (c / 2) * log p_n` for all `n ≥ N₀`
with **zero** unproved bridge hypotheses! -/
theorem exists_eventually_andricaDiff_lt_log_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      andricaDiff n < (c / 2) * Real.log (nthPrime n : ℝ) := by
  obtain ⟨c, hc, N₀, hCram⟩ := exists_cramerGapBridge
  exact ⟨c, hc, N₀, fun n hn ↦ andricaDiff_lt_log_of_grh hCram hn⟩

/-- **T39C.7 (Zero-Bridge All-`n` `O(log p_n)` Andrica Bound Under `RiemannHypothesis` Alone)**:
Upgrades all-`n` logarithmic Andrica bounds from `O(log² p_n)` (`ZeroBridgeDischarge.lean`) to
`O(log p_n)` (`∀ n : ℕ, andricaDiff n ≤ max 1 (C * log p_n)`) with zero unproved bridges! -/
theorem exists_all_n_andricaDiff_le_log_of_rh (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      andricaDiff n ≤ max 1 (C * Real.log (nthPrime n : ℝ)) := by
  obtain ⟨c, hc, N₀, hCram⟩ := exists_cramerGapBridge
  exact exists_all_n_andricaDiff_le_log_of_cramerGap hc hRH hCram

/-- **T39C.8 (Zero-Bridge All-`n` `O(log p_n)` Andrica Bound Under Solved GRH)**:
Under `[Fact DirichletLNonvanishingRightOfHalf]`, `∀ n : ℕ, andricaDiff n ≤ max 1 (C * log p_n)`
with **zero** unproved analytic bridges! -/
theorem exists_all_n_andricaDiff_le_log_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      andricaDiff n ≤ max 1 (C * Real.log (nthPrime n : ℝ)) :=
  exists_all_n_andricaDiff_le_log_of_rh riemannHypothesis

end Andrica
