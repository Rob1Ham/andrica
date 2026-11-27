import Andrica.GRHAnalytic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Track F — GRH Perron Contour Shift, `LSeries ↔ logDeriv(entireL)` & Optimal `e√x` Line Scaling (`T22`, `F05`)

Formalizes the complex-analytic Perron contour machinery directly on top of
`[Fact DirichletLNonvanishingRightOfHalf]` (`Andrica/GRHLean.lean` & `Andrica/GRHAnalytic.lean`):
1. `LSeries_twist_vonMangoldt_eq_entireL`: Connects the twisted von Mangoldt Dirichlet series
   `∑ χ(n) Λ(n) n^{-s}` (`1 < s.re`) to `(if χ = 1 then 1 / (s - 1) else 0) - logDeriv (entireL χ) s`.
2. `LSeries_vonMangoldt_eq_integral_psi`: Connects `1 / (s - 1) - logDeriv (entireL 1) s` (`N = 1`)
   to the Mellin–Abel integral `s * ∫_{t > 1} ψ(t) t^{-(s+1)} dt`.
3. `perron_vertical_shift_of_grh`: Proves via Cauchy–Goursat on `[σ₁, σ₂] ×ℂ [-T, T]` that under
   solved GRH, shifting Perron's vertical contour from `σ₂ > 1` down to any `σ₁ > 1 / 2` encounters
   **zero nontrivial-zero residues**, leaving only the shifted `σ₁`-vertical integral and `±T` caps.
4. `rpow_half_add_inv_log` & `norm_perronIntegrand_at_opt_shift`: Evaluates the exact optimal Perron
   shift `σ₁ = 1 / 2 + 1 / log x` (`x > 1`), proving `x^{σ₁} = e * √x` and bounding the integrand modulus.
-/

namespace Andrica

set_option linter.concreteInstances false

open Classical in
/-- **T22a**: On `1 < s.re`, the Dirichlet `L`-series of `χ * Λ` equals
`(if χ = 1 then 1 / (s - 1) else 0) - logDeriv (entireL χ) s` (matching `PolarLandau.lean` in `grh-lean`). -/
theorem LSeries_twist_vonMangoldt_eq_entireL {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      (if χ = 1 then 1 / (s - 1) else 0) - logDeriv (entireL χ) s := by
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [show (fun (n : ℕ) ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) =
      (fun (n : ℕ) ↦ χ n) * (fun (n : ℕ) ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) from rfl]
  rw [hL, ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    ← DirichletCharacter.LFunction_eq_LSeries χ hs]
  unfold entireL
  split_ifs with hχ
  · subst hχ
    have hs1 : s ≠ 1 := by
      intro h
      subst h
      simp at hs
    have hL0 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hs1) hs.le
    rw [logDeriv_apply, DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hs1]
    change -deriv (DirichletCharacter.LFunction 1) s / DirichletCharacter.LFunction 1 s =
      1 / (s - 1) - ((s - 1) * deriv (DirichletCharacter.LFunction 1) s +
        DirichletCharacter.LFunction 1 s) / (DirichletCharacter.LFunctionTrivChar₁ N s)
    dsimp [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne hs1]
    field_simp [sub_ne_zero_of_ne hs1, hL0]
    ring
  · rw [logDeriv_apply]
    ring

/-- **T22b**: Mellin–Abel integral identity relating `entireL (1 : DirichletCharacter ℂ 1)` directly
to `Chebyshev.psi` on `1 < s.re`. -/
theorem LSeries_vonMangoldt_eq_integral_psi {s : ℂ} (hs : 1 < s.re) :
    1 / (s - 1) - logDeriv (entireL (1 : DirichletCharacter ℂ 1)) s =
      s * ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have h1 := LSeries_twist_vonMangoldt_eq_entireL (1 : DirichletCharacter ℂ 1) hs
  simp only [↓reduceIte] at h1
  rw [← h1]
  have hcongr : LSeries (fun n ↦ (1 : DirichletCharacter ℂ 1) n *
      (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      LSeries (fun n ↦ ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s := by
    refine LSeries_congr (fun {n} _ ↦ ?_) s
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one, one_mul]
  rw [hcongr]
  have hpsi_sum : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k =
      Chebyshev.psi (m : ℝ) := by
    intro m
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    rfl
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
    filter_upwards with n
    rw [hpsi_sum n, Real.rpow_one, Real.norm_of_nonneg (Chebyshev.psi_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  rw [LSeries_eq_mul_integral_of_nonneg (fun n ↦ ArithmeticFunction.vonMangoldt n) zero_le_one hs hO
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 1
  rw [← Complex.ofReal_sum]
  rfl

/-- Pole-cleared Perron contour integrand `(-logDeriv (entireL χ) s) * (x ^ s / s)`. -/
noncomputable def perronIntegrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ℝ) (s : ℂ) : ℂ :=
  (-logDeriv (entireL χ) s) * ((x : ℂ) ^ s / s)

/-- **T22c**: Under solved GRH, `perronIntegrand χ x` (`x > 0`) is complex-differentiable on the
entire open half-plane `{s : ℂ | 1 / 2 < s.re}` (even across `s = 1`!). -/
theorem differentiableOn_perronIntegrand_rightOfHalf [Fact DirichletLNonvanishingRightOfHalf]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (perronIntegrand χ x) {s : ℂ | 1 / 2 < s.re} := by
  have h1 : DifferentiableOn ℂ (fun s ↦ -logDeriv (entireL χ) s) {s : ℂ | 1 / 2 < s.re} :=
    (analyticOnNhd_logDeriv_entireL_rightOfHalf χ).differentiableOn.neg
  have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ (x : ℂ) ^ s / s) {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hs_ne : s ≠ 0 := by
      intro h0
      rw [h0] at hs
      change 1 / 2 < (0 : ℂ).re at hs
      rw [Complex.zero_re] at hs
      linarith
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    exact ((differentiableAt_id.const_cpow (Or.inl hx_ne)).div differentiableAt_id
      hs_ne).differentiableWithinAt
  exact h1.mul h2

/-- **T22d (Residue-Free GRH Perron Contour Shift Theorem)**: Under solved GRH, shifting Perron's
vertical line integral from `Re s = σ₂` down to `Re s = σ₁` (`1 / 2 < σ₁ ≤ σ₂`, `0 ≤ T`) produces
**zero** interior zero-residue contributions: the `σ₂` vertical integral equals the `σ₁` vertical
integral plus the top/bottom horizontal truncation segments at `±T`. -/
theorem perron_vertical_shift_of_grh [Fact DirichletLNonvanishingRightOfHalf]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x σ₁ σ₂ T : ℝ}
    (hx : 0 < x) (hσ₁ : 1 / 2 < σ₁) (hσ : σ₁ ≤ σ₂) (hT : 0 ≤ T) :
    Complex.I • (∫ y : ℝ in (-T)..T, perronIntegrand χ x ((σ₂ : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I • (∫ y : ℝ in (-T)..T, perronIntegrand χ x ((σ₁ : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ u : ℝ in σ₁..σ₂, perronIntegrand χ x ((u : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ u : ℝ in σ₁..σ₂, perronIntegrand χ x ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) := by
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
    (perronIntegrand χ x) z w ((differentiableOn_perronIntegrand_rightOfHalf χ hx).mono hsub)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect
  simp only [smul_eq_mul] at hrect ⊢
  linear_combination hrect

/-- **T22e (Optimal Perron Shift Scaling)**: At `σ₁ = 1 / 2 + (log x)⁻¹` (`x > 1`),
`x ^ σ₁ = exp 1 * √x`. -/
theorem rpow_half_add_inv_log {x : ℝ} (hx : 1 < x) :
    x ^ ((1 / 2 : ℝ) + (Real.log x)⁻¹) = Real.exp 1 * Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.rpow_add hx_pos, Real.sqrt_eq_rpow, mul_comm, Real.rpow_def_of_pos hx_pos,
    mul_inv_cancel₀ hlog_ne]

/-- **T22f**: Exact modulus of `perronIntegrand` along the optimal GRH shifted line
`σ₁ = 1 / 2 + (log x)⁻¹` (`x > 1`). -/
theorem norm_perronIntegrand_at_opt_shift {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {x : ℝ} (hx : 1 < x) (t : ℝ) :
    let σ : ℝ := (1 / 2 : ℝ) + (Real.log x)⁻¹
    ‖perronIntegrand χ x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      ‖logDeriv (entireL χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (Real.exp 1 * Real.sqrt x) /
        ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
  intro σ
  unfold perronIntegrand
  rw [norm_mul, norm_neg, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  rw [hre, rpow_half_add_inv_log hx]
  ring

end Andrica
