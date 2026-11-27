# Standalone `VonKoch` Formalization (`RiemannHypothesis → ψ(x) - x = O(√x log² x)`)

Self-contained, **Mathlib-only** Lean 4 (`v4.36.0`) formalization of **Helge von Koch's (1901) Prime Error Theorem** (*Sur la distribution des nombres premiers*, Acta Math. 24, 159–182), extracted from the `Andrica` research workspace with **zero `Andrica.*` imports** and **zero custom axioms or bridges**.

Every theorem is stated directly in terms of Mathlib's native `RiemannHypothesis`, `Chebyshev.psi`, `Chebyshev.theta`, and `Asymptotics.IsBigO` (`=O[Filter.atTop]`).

## Headline Verified Theorems (`VonKoch/PrimeError.lean`)

```lean
theorem VonKoch.exists_abs_psi_sub_self_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2

theorem VonKoch.isBigO_psi_sub_id (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[Filter.atTop]
      (fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2)

theorem VonKoch.exists_abs_theta_sub_self_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2

theorem VonKoch.isBigO_theta_sub_id (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[Filter.atTop]
      (fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2)
```

## Module Breakdown & Mathlib Upstreaming Map

| File | Contents | Target Mathlib PR Destination |
| :--- | :--- | :--- |
| `BorelCaratheodoryLog.lean` | Translated Borel–Carathéodory disc/derivative bounds (`norm_sub_le_borelCaratheodory`, `norm_deriv_le_borelCaratheodory`) & holomorphic logarithms on zero-free balls (`exists_holomorphic_log_on_ball`) | `Mathlib/Analysis/Complex/BorelCaratheodory.lean`, `Mathlib/Analysis/Complex/HasPrimitives.lean` |
| `CesaroPerron.lean` | Cesàro-smoothed `psiOne`, monotone unsmoothing sandwich (`psi_le_psiOne_forward_diff`, `psiOne_backward_diff_le_psi`), vertical `O(\|t\|^{-2})` integrability, Mellin–Cesàro kernel inversion, and exact `Re s = 2` representation of `ψ₁(x) - x² / 2` | `Mathlib/NumberTheory/Chebyshev.lean`, `Mathlib/NumberTheory/LSeries/Perron.lean` |
| `ZetaZeroDecomposition.lean` | Stirling-free Euler–Maclaurin continuation `‖(s - 1)ζ(s)‖ ≤ 33(‖s‖ + 1)²` (`Re s ≥ 1/16`), Möbius `Re s = 2` lower bound, RH contour shift to `1/2 < σ ≤ 2`, and Jensen + `dslope` + Borel–Carathéodory critical-line `logDeriv` decomposition | `Mathlib/NumberTheory/LSeries/RiemannZeta.lean`, `Mathlib/NumberTheory/LSeries/RiemannZetaZeros.lean` |
| `PrimeError.lean` | Odd symmetry cancellation on `∫ (δ + iu)⁻¹ du`, Cauchy–Goursat `dslope` rectangle deformation on `[1/4, σ] ×ℂ [γ - 9/8, γ + 9/8]`, vertical bucket summation, and von Koch's `O(√x log² x)` bounds for `ψ` and `θ` (`∀ x ≥ 2` and `=O[atTop]`) | `Mathlib/NumberTheory/PrimeCounting/VonKoch.lean` (or `PrimeNumberTheoremAnd`) |
| `VerifyAxioms.lean` | `#print axioms` verification confirming dependence solely on `[propext, Classical.choice, Quot.sound]` | CI / PR verification script |

## Standalone Verification

Run directly against the workspace's Mathlib cache (writes `.olean` artifacts locally to `VonKoch/.build/` without touching `.lake/build`):

```bash
bash VonKoch/check.sh
```

*(Once any parallel `lake` jobs finish, you can also expose `VonKoch` as a top-level Lake target by adding `[[lean_lib]] name = "VonKoch"` to the root `lakefile.toml`.)*
