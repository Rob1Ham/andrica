import Andrica.PerronContour
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.DiffContOnCl

/-!
# Task T29 — Complex Cauchy Sphere/Disc Bounds on `entireL` & `logDeriv` (`Milestone 3`)

Formalizes explicit Cauchy disc/sphere derivative estimates (`Mathlib.Analysis.Complex.Liouville`)
for `entireL χ` and `logDeriv (entireL χ)` inside the GRH zero-free half-plane `{s : ℂ | 1 / 2 < s.re}`,
and composes them directly with `norm_perronIntegrand_at_opt_shift` (`Andrica/PerronContour.lean`):
1. `norm_deriv_entireL_le` & `norm_iteratedDeriv_entireL_le`: Cauchy sphere bounds for `entireL χ`.
2. `norm_logDeriv_entireL_le_of_sphere_and_lower`: Bounds `‖logDeriv (entireL χ) s‖ ≤ M / (R * m)`
   from sphere upper bound `M` on `entireL χ` and lower bound `0 < m ≤ ‖entireL χ s‖`.
3. `norm_deriv_logDeriv_entireL_le_on_rightOfHalf`: Bounds `‖deriv (logDeriv (entireL χ)) s‖ ≤ B / R`
   on any disc `Metric.closedBall s R ⊆ {z : ℂ | 1 / 2 < z.re}` under `[Fact DirichletLNonvanishingRightOfHalf]`.
4. `norm_perronIntegrand_le_of_cauchy_disc`: At the optimal shift `σ = 1 / 2 + (log x)⁻¹` (`x > 1`)
   with zero-free radius `R = (2 * log x)⁻¹`, derives the explicit `√x * log x / ‖σ + t * I‖` bound!
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T29a**: Cauchy sphere derivative bound for the entire function `entireL χ`. -/
theorem norm_deriv_entireL_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ Metric.sphere s R, ‖entireL χ z‖ ≤ M) :
    ‖deriv (entireL χ) s‖ ≤ M / R := by
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (differentiable_entireL χ).diffContOnCl hM

/-- **T29b**: Higher-order Cauchy sphere bound for `iteratedDeriv k (entireL χ)`. -/
theorem norm_iteratedDeriv_entireL_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (k : ℕ) {s : ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ Metric.sphere s R, ‖entireL χ z‖ ≤ M) :
    ‖iteratedDeriv k (entireL χ) s‖ ≤ k.factorial * M / R ^ k := by
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
    (differentiable_entireL χ).diffContOnCl hM

/-- **T29c**: Cauchy modulus bound on `logDeriv (entireL χ) s` from a sphere upper bound `M`
and center lower bound `0 < m ≤ ‖entireL χ s‖`. -/
theorem norm_logDeriv_entireL_le_of_sphere_and_lower {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} {R M m : ℝ}
    (hR : 0 < R) (hm : 0 < m) (hM0 : 0 ≤ M)
    (hlow : m ≤ ‖entireL χ s‖)
    (hhigh : ∀ z ∈ Metric.sphere s R, ‖entireL χ z‖ ≤ M) :
    ‖logDeriv (entireL χ) s‖ ≤ M / (R * m) := by
  rw [logDeriv_apply, norm_div]
  have hderiv : ‖deriv (entireL χ) s‖ ≤ M / R := norm_deriv_entireL_le χ hR hhigh
  calc ‖deriv (entireL χ) s‖ / ‖entireL χ s‖
      ≤ (M / R) / ‖entireL χ s‖ := div_le_div_of_nonneg_right hderiv (norm_nonneg _)
    _ ≤ (M / R) / m := div_le_div_of_nonneg_left (div_nonneg hM0 hR.le) hm hlow
    _ = M / (R * m) := div_div M R m

/-- **T29d**: Under solved GRH, on any disc `Metric.closedBall s R` strictly right of `Re z = 1 / 2`
(`1 / 2 + R < s.re`), a bound `B` on `logDeriv (entireL χ)` on the boundary sphere yields
`‖deriv (logDeriv (entireL χ)) s‖ ≤ B / R`. -/
theorem norm_deriv_logDeriv_entireL_le_on_rightOfHalf
    [Fact DirichletLNonvanishingRightOfHalf] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} {R B : ℝ}
    (hR : 0 < R) (hs : 1 / 2 + R < s.re)
    (hB : ∀ z ∈ Metric.sphere s R, ‖logDeriv (entireL χ) z‖ ≤ B) :
    ‖deriv (logDeriv (entireL χ)) s‖ ≤ B / R := by
  have hsub : Metric.closedBall s R ⊆ {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre : |z.re - s.re| ≤ R := by
      have h1 := Complex.abs_re_le_norm (z - s)
      rw [Complex.sub_re] at h1
      exact h1.trans hz
    have hlow_re : -R ≤ z.re - s.re := (abs_le.mp hre).1
    change 1 / 2 < z.re
    linarith
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    ((analyticOnNhd_logDeriv_entireL_rightOfHalf χ).differentiableOn.diffContOnCl_ball hsub) hB

/-- **T29e (Optimal-Shift Cauchy-to-Perron Integrand Bound)**: Along the optimal Perron line
`σ = 1 / 2 + (log x)⁻¹` (`x > 1`) with disc radius `R = (2 * log x)⁻¹` (strictly inside `Re z > 1 / 2`!),
sphere bound `M` and center lower bound `m` on `entireL χ` yield the explicit `√x * log x / ‖σ + t * I‖`
majorant on `perronIntegrand`! -/
theorem norm_perronIntegrand_le_of_cauchy_disc {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {x M m : ℝ} (hx : 1 < x) (hm : 0 < m) (hM0 : 0 ≤ M) (t : ℝ)
    (hlow : m ≤ ‖entireL χ ((((1 / 2 : ℝ) + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
    (hhigh : ∀ z ∈ Metric.sphere
        ((((1 / 2 : ℝ) + (Real.log x)⁻¹ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        ((2 * Real.log x)⁻¹),
      ‖entireL χ z‖ ≤ M) :
    let σ : ℝ := (1 / 2 : ℝ) + (Real.log x)⁻¹
    (∀ z ∈ Metric.closedBall ((σ : ℂ) + (t : ℂ) * Complex.I) ((2 * Real.log x)⁻¹),
        1 / 2 < z.re) ∧
      ‖perronIntegrand χ x ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (2 * M / m) * Real.exp 1 * Real.sqrt x * Real.log x /
          ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
  intro σ
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hR : 0 < (2 * Real.log x)⁻¹ := inv_pos.mpr (by positivity)
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre : |z.re - σ| ≤ (2 * Real.log x)⁻¹ := by
      have h1 := Complex.abs_re_le_norm (z - ((σ : ℂ) + (t : ℂ) * Complex.I))
      have h2 : (z - ((σ : ℂ) + (t : ℂ) * Complex.I)).re = z.re - σ := by simp
      rw [h2] at h1
      exact h1.trans hz
    have hlow_re : -(2 * Real.log x)⁻¹ ≤ z.re - σ := (abs_le.mp hre).1
    have hdiff : (Real.log x)⁻¹ - (2 * Real.log x)⁻¹ = (2 * Real.log x)⁻¹ := by
      field_simp [hlog_pos.ne']
      ring
    have hσ_eq : σ = 1 / 2 + (Real.log x)⁻¹ := rfl
    change 1 / 2 < z.re
    linarith
  · rw [norm_perronIntegrand_at_opt_shift χ hx t]
    have hlogDeriv : ‖logDeriv (entireL χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M / ((2 * Real.log x)⁻¹ * m) :=
      norm_logDeriv_entireL_le_of_sphere_and_lower χ hR hm hM0 hlow hhigh
    have hlogDeriv' : ‖logDeriv (entireL χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (2 * M / m) * Real.log x := by
      refine hlogDeriv.trans_eq ?_
      field_simp [hlog_pos.ne', hm.ne']
    have hfac_nonneg : 0 ≤ Real.exp 1 * Real.sqrt x := by positivity
    have hnum : ‖logDeriv (entireL χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (Real.exp 1 * Real.sqrt x) ≤
        ((2 * M / m) * Real.log x) * (Real.exp 1 * Real.sqrt x) :=
      mul_le_mul_of_nonneg_right hlogDeriv' hfac_nonneg
    have hdiv : ‖logDeriv (entireL χ) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (Real.exp 1 * Real.sqrt x) /
          ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤
        ((2 * M / m) * Real.log x) * (Real.exp 1 * Real.sqrt x) /
          ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    refine hdiv.trans_eq ?_
    ring

end Andrica
