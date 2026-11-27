import Andrica.GRHLean
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complex-Analytic `entireL`, `logDeriv` Holomorphicity & Critical-Line Zero Modulus (`T18`)

Formalizes the analytic consequences of solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`)
corresponding to `EntireLFunction.lean` / `Tauberian.lean` in `lsernau/grh-lean`:
1. `entireL χ` (`LFunctionTrivChar₁ N` for `χ = 1`, `LFunction χ` for `χ ≠ 1`) is entire on `ℂ`
   and non-vanishing on the entire open half-plane `{s : ℂ | 1 / 2 < s.re}` (including `s = 1`).
2. `logDeriv (entireL χ)` is complex-analytic (`AnalyticOnNhd ℂ`) on `{s : ℂ | 1 / 2 < s.re}`.
3. Every nontrivial zero `ρ` of `riemannZeta` or `DirichletCharacter.LFunction χ` satisfies
   `‖(x : ℂ) ^ ρ‖ = Real.sqrt x` for all `x > 0`.
-/

namespace Andrica

set_option linter.concreteInstances false

open Classical in
/-- Pole-cleared entire Dirichlet `L`-function (matching `entireL` in `lsernau/grh-lean`):
equals `(s - 1) * L(s, 1)` (continuously extended at `s = 1`) when `χ = 1`, and `L(s, χ)` when `χ ≠ 1`. -/
noncomputable def entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else DirichletCharacter.LFunction χ

/-- **T18a**: `entireL χ` is complex-differentiable on all of `ℂ` for every character `χ`. -/
theorem differentiable_entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (entireL χ) := by
  unfold entireL
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ N
  · exact DirichletCharacter.differentiable_LFunction hχ

/-- **T18b**: `entireL χ` is complex-analytic (`AnalyticOnNhd ℂ`) on every set `U ⊆ ℂ`. -/
theorem analyticOnNhd_entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (U : Set ℂ) :
    AnalyticOnNhd ℂ (entireL χ) U :=
  fun s _ ↦ (differentiable_entireL χ).analyticAt s

/-- **T18c**: Under solved GRH, `entireL χ` has zero roots in the half-plane `1 / 2 < s.re`
(including at `s = 1` for principal characters). -/
theorem entireL_ne_zero_of_half_lt_re [hGRH : Fact DirichletLNonvanishingRightOfHalf]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    entireL χ s ≠ 0 := by
  unfold entireL
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · dsimp [DirichletCharacter.LFunctionTrivChar₁]
      rw [Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero_of_ne hs1) (hGRH.out N 1 s hs (Or.inr hs1))
  · exact hGRH.out N χ s hs (Or.inl hχ)

/-- **T18d**: Under solved GRH, the logarithmic derivative `logDeriv (entireL χ)` is holomorphic
(`AnalyticOnNhd ℂ`) on the entire half-plane `{s : ℂ | 1 / 2 < s.re}`. -/
theorem analyticOnNhd_logDeriv_entireL_rightOfHalf [Fact DirichletLNonvanishingRightOfHalf]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    AnalyticOnNhd ℂ (logDeriv (entireL χ)) {s : ℂ | 1 / 2 < s.re} := by
  have hlog : logDeriv (entireL χ) = fun s ↦ deriv (entireL χ) s / entireL χ s := by
    ext s
    exact logDeriv_apply (entireL χ) s
  rw [hlog]
  exact (analyticOnNhd_entireL χ _).deriv.div (analyticOnNhd_entireL χ _)
    fun s hs ↦ entireL_ne_zero_of_half_lt_re χ hs

/-- **T18e**: Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`), every nontrivial zero
`ρ` of `riemannZeta` contributes exact square-root modulus `‖(x : ℂ) ^ ρ‖ = Real.sqrt x` (`x > 0`). -/
theorem norm_cpow_zetaZero_eq_sqrt [Fact DirichletLNonvanishingRightOfHalf]
    {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (htriv : ¬∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) (h1 : ρ ≠ 1) :
    ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx ρ, riemannHypothesis ρ hz htriv h1,
    Real.sqrt_eq_rpow]

/-- **T18f**: Under solved GRH (`[Fact DirichletLNonvanishingRightOfHalf]`), every critical-strip
zero `ρ` (`0 < ρ.re < 1`) of `DirichletCharacter.LFunction χ` satisfies `‖(x : ℂ) ^ ρ‖ = Real.sqrt x`. -/
theorem norm_cpow_LFunctionZero_eq_sqrt [Fact DirichletLNonvanishingRightOfHalf]
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : DirichletCharacter.LFunction χ ρ = 0) :
    ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx ρ, LFunction_eq_zero_re N χ ρ h0 h1 hz,
    Real.sqrt_eq_rpow]

end Andrica
