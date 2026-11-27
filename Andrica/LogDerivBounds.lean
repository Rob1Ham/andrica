import Andrica.PerronContour
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Track F — Complex Cauchy Sphere/Disc Bounds on `entireL` & `logDeriv` (`T29`, `Milestone 3`)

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

/-! ### Wave 8 (`T33`) — Borel–Carathéodory Disc Bounds & GRH `logDeriv (entireL χ)` Reduction -/

/-- **T33a (Translated Borel–Carathéodory Disc Inequality)**: If `f` is holomorphic on
`Metric.ball c R` (`0 < R`) and `Re (f w - f c) ≤ A` (`0 ≤ A`) on `Metric.ball c R`, then for all
`z ∈ Metric.ball c R`, `‖f z - f c‖ ≤ 2 * A * ‖z - c‖ / (R - ‖z - c‖)`. -/
theorem norm_sub_le_borelCaratheodory {f : ℂ → ℂ} {c z : ℂ} {R A : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hre : ∀ w ∈ Metric.ball c R, (f w - f c).re ≤ A)
    (hz : z ∈ Metric.ball c R) :
    ‖f z - f c‖ ≤ 2 * A * ‖z - c‖ / (R - ‖z - c‖) := by
  let g : ℂ → ℂ := fun w ↦ f (c + w) - f c
  have hg : DifferentiableOn ℂ g (Metric.ball 0 R) := by
    refine (hf.comp (differentiable_const c |>.add differentiable_id).differentiableOn ?_).sub
      (differentiableOn_const (f c))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  have hw0 : z - c ∈ Metric.ball 0 R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hbound : ∀ {M : ℝ}, 0 < M → A ≤ M →
      ‖f z - f c‖ ≤ 2 * M * ‖z - c‖ / (R - ‖z - c‖) := by
    intro M hM hAM
    have hmaps : Set.MapsTo g (Metric.ball 0 R) {w : ℂ | w.re ≤ M} := by
      intro w hw
      have hcw : c + w ∈ Metric.ball c R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      exact (hre (c + w) hcw).trans hAM
    simpa [g] using Complex.borelCaratheodory_zero hM hg hmaps hR hw0 hg0
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · simp only [mul_zero, zero_mul, zero_div]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    have hRzc : 0 < R - ‖z - c‖ := sub_pos.mpr (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    let δ : ℝ := ε * (R - ‖z - c‖) / (2 * (‖z - c‖ + 1))
    have hδ : 0 < δ := by positivity
    have hle := hbound hδ hδ.le
    have hlt : 2 * δ * ‖z - c‖ / (R - ‖z - c‖) < ε := by
      have hne1 : R - ‖z - c‖ ≠ 0 := hRzc.ne'
      have hne2 : ‖z - c‖ + 1 ≠ 0 := by positivity
      calc 2 * δ * ‖z - c‖ / (R - ‖z - c‖)
          = ε * (‖z - c‖ / (‖z - c‖ + 1)) := by dsimp [δ]; field_simp [hne1, hne2]
        _ < ε * 1 := by
          gcongr
          rw [div_lt_one (by positivity)]
          linarith
        _ = ε := mul_one ε
    exact hle.trans_lt hlt
  · exact hbound hA_pos le_rfl

/-- **T33b (Borel–Carathéodory Derivative Inequality on Inner Discs)**: Under the hypotheses of
`norm_sub_le_borelCaratheodory`, for any `0 ≤ r < R` and `z ∈ Metric.closedBall c r`,
`‖deriv f z‖ ≤ 4 * A * (R + r) / (R - r) ^ 2`. -/
theorem norm_deriv_le_borelCaratheodory {f : ℂ → ℂ} {c z : ℂ} {r R A : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hre : ∀ w ∈ Metric.ball c R, (f w - f c).re ≤ A)
    (hz : z ∈ Metric.closedBall c r) :
    ‖deriv f z‖ ≤ 4 * A * (R + r) / (R - r) ^ 2 := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  let ρ : ℝ := (R - r) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hsub : Metric.closedBall z ρ ⊆ Metric.ball c R := by
    intro w hw
    rw [Metric.mem_closedBall] at hw hz
    rw [Metric.mem_ball]
    calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
      _ ≤ ρ + r := add_le_add hw hz
      _ = (R + r) / 2 := by dsimp [ρ]; ring
      _ < R := by linarith
  have hd : DiffContOnCl ℂ (fun w ↦ f w - f c) (Metric.ball z ρ) :=
    (hf.sub (differentiableOn_const (f c))).diffContOnCl_ball hsub
  have hsphere : ∀ w ∈ Metric.sphere z ρ, ‖f w - f c‖ ≤ 2 * A * (R + r) / (R - r) := by
    intro w hw
    have hw_cl : w ∈ Metric.closedBall z ρ := Metric.sphere_subset_closedBall hw
    have hw_ball : w ∈ Metric.ball c R := hsub hw_cl
    have hwc : ‖w - c‖ ≤ (R + r) / 2 := by
      rw [Metric.mem_sphere] at hw
      rw [Metric.mem_closedBall] at hz
      rw [← dist_eq_norm]
      calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
        _ ≤ ρ + r := add_le_add hw.le hz
        _ = (R + r) / 2 := by dsimp [ρ]; ring
    have hRhalf : 0 < R - (R + r) / 2 := by linarith
    calc ‖f w - f c‖ ≤ 2 * A * ‖w - c‖ / (R - ‖w - c‖) :=
          norm_sub_le_borelCaratheodory hR hA hf hre hw_ball
      _ ≤ 2 * A * ((R + r) / 2) / (R - (R + r) / 2) := by gcongr
      _ = 2 * A * (R + r) / (R - r) := by
          have hRr : R - r ≠ 0 := sub_ne_zero.mpr hrR.ne'
          have hRhalf_eq : R - (R + r) / 2 = (R - r) / 2 := by ring
          rw [hRhalf_eq]
          field_simp [hRr]
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd hsphere
  rw [deriv_sub_const] at hderiv
  refine hderiv.trans_eq ?_
  have hRr : R - r ≠ 0 := sub_ne_zero.mpr hrR.ne'
  dsimp [ρ]
  field_simp [hRr]
  ring

/-- **T33c (Holomorphic Logarithm on Zero-Free Balls)**: Any non-vanishing holomorphic function `f`
on `Metric.ball c R` (`0 < R`) admits a holomorphic logarithm `g` with `g c = 0`,
`exp (g w) = f w / f c`, and `deriv g w = logDeriv f w` on `Metric.ball c R`. -/
theorem exists_holomorphic_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball c R))
    (hne : ∀ w ∈ Metric.ball c R, f w ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball c R) ∧ g c = 0 ∧
      (∀ w ∈ Metric.ball c R, Complex.exp (g w) = f w / f c) ∧
      (∀ w ∈ Metric.ball c R, deriv g w = logDeriv f w) := by
  have hlog_eq : logDeriv f = fun w ↦ deriv f w / f w := funext (logDeriv_apply f)
  have hlog_diff : DifferentiableOn ℂ (logDeriv f) (Metric.ball c R) := by
    rw [hlog_eq]
    exact (hf.deriv Metric.isOpen_ball).div hf hne
  obtain ⟨g, hgc, hg⟩ := hlog_diff.isExactOn_ball.with_val_at c 0
  refine ⟨g, fun w hw ↦ (hg w hw).differentiableAt.differentiableWithinAt, hgc, ?_,
    fun w hw ↦ (hg w hw).deriv⟩
  let φ : ℂ → ℂ := fun w ↦ f w * Complex.exp (-g w)
  have hφ_deriv : ∀ w ∈ Metric.ball c R, HasDerivAt φ 0 w := by
    intro w hw
    have hf_at : HasDerivAt f (deriv f w) w :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hexp_at : HasDerivAt (fun x ↦ Complex.exp (-g x))
        (Complex.exp (-g w) * (-logDeriv f w)) w :=
      (hg w hw).neg.cexp
    have hmul := hf_at.mul hexp_at
    convert hmul using 1
    rw [logDeriv_apply]
    field_simp [hne w hw]
    ring
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball c R) :=
    fun w hw ↦ (hφ_deriv w hw).differentiableAt.differentiableWithinAt
  have hφ_zero : Set.EqOn (deriv φ) 0 (Metric.ball c R) :=
    fun w hw ↦ (hφ_deriv w hw).deriv
  have hc_ball : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hfc_ne : f c ≠ 0 := hne c hc_ball
  intro w hw
  have hconst : φ w = φ c :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
      hφ_diff hφ_zero hw hc_ball
  have hφc : φ c = f c := by simp [φ, hgc]
  rw [hφc] at hconst
  have hmul_exp : f w = f c * Complex.exp (g w) := by
    calc f w = (f w * Complex.exp (-g w)) * Complex.exp (g w) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = f c * Complex.exp (g w) := by rw [← hconst]
  rw [eq_div_iff hfc_ne, mul_comm]
  exact hmul_exp.symm

/-- **T33d (Landau–Borel–Carathéodory GRH `logDeriv (entireL χ)` Reduction)**: Under solved GRH
(`[Fact DirichletLNonvanishingRightOfHalf]`), on any disc `Metric.ball c R` with `1 / 2 + R ≤ c.re`
(`0 ≤ r < R`), an upper bound `‖entireL χ w‖ ≤ M` on `Metric.ball c R` alone yields
`‖logDeriv (entireL χ) z‖ ≤ 4 * (R + r) / (R - r) ^ 2 * log (M / ‖entireL χ c‖)` for all
`z ∈ Metric.closedBall c r`! -/
theorem norm_logDeriv_entireL_le_of_grh_upper
    [Fact DirichletLNonvanishingRightOfHalf] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {c z : ℂ} {r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hc : 1 / 2 + R ≤ c.re)
    (hM : ∀ w ∈ Metric.ball c R, ‖entireL χ w‖ ≤ M)
    (hz : z ∈ Metric.closedBall c r) :
    ‖logDeriv (entireL χ) z‖ ≤
      4 * (R + r) / (R - r) ^ 2 * Real.log (M / ‖entireL χ c‖) := by
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hc_ball : c ∈ Metric.ball c R := Metric.mem_ball_self hR
  have hhalf : ∀ w ∈ Metric.ball c R, 1 / 2 < w.re := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre : |w.re - c.re| < R := by
      have h1 := Complex.abs_re_le_norm (w - c)
      rw [Complex.sub_re] at h1
      exact h1.trans_lt hw
    linarith [(abs_lt.mp hre).1]
  have hne : ∀ w ∈ Metric.ball c R, entireL χ w ≠ 0 :=
    fun w hw ↦ entireL_ne_zero_of_half_lt_re χ (hhalf w hw)
  have hf : DifferentiableOn ℂ (entireL χ) (Metric.ball c R) :=
    (differentiable_entireL χ).differentiableOn
  obtain ⟨g, hg_diff, hgc, hg_exp, hg_deriv⟩ := exists_holomorphic_log_on_ball hR hf hne
  have hc_pos : 0 < ‖entireL χ c‖ := norm_pos_iff.mpr (hne c hc_ball)
  have hM_ge : ‖entireL χ c‖ ≤ M := hM c hc_ball
  have hratio_ge : 1 ≤ M / ‖entireL χ c‖ := (one_le_div hc_pos).mpr hM_ge
  have hratio_pos : 0 < M / ‖entireL χ c‖ := zero_lt_one.trans_le hratio_ge
  have hA : 0 ≤ Real.log (M / ‖entireL χ c‖) := Real.log_nonneg hratio_ge
  have hre : ∀ w ∈ Metric.ball c R, (g w - g c).re ≤ Real.log (M / ‖entireL χ c‖) := by
    intro w hw
    rw [hgc, sub_zero, Real.le_log_iff_exp_le hratio_pos, ← Complex.norm_exp, hg_exp w hw,
      norm_div]
    exact div_le_div_of_nonneg_right (hM w hw) hc_pos.le
  have hz_ball : z ∈ Metric.ball c R := Metric.closedBall_subset_ball hrR hz
  have hbound := norm_deriv_le_borelCaratheodory hr hrR hA hg_diff hre hz
  rw [hg_deriv z hz_ball] at hbound
  refine hbound.trans_eq ?_
  ring

end Andrica
