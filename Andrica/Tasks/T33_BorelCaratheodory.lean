import Andrica.LogDerivBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Task T33 — Borel–Carathéodory Disc Inequality & GRH `logDeriv (entireL χ)` Reduction

Isolated Neon proof task for `Andrica/LogDerivBounds.lean` (Stage I, Wave 8).
Keep all public `theorem` names and signatures below byte-for-byte unchanged.
-/

namespace Andrica

set_option linter.concreteInstances false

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
