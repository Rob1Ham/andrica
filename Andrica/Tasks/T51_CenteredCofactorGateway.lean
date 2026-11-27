import Andrica.DirichletHyperbola
import Andrica.ZeroBridgeDischarge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Task `T51` — Stage II Prong 3 γ-Free Symmetric Hyperbola Cancellation & Centered Cofactor Gateway

Isolated Neon proof task (`Andrica/Tasks/T51_CenteredCofactorGateway.lean`).
Applies our exact symmetric Dirichlet hyperbola identity `sum_log_Ioc_eq_dirichlet_hyperbola_psi`
(`Andrica/DirichletHyperbola.lean`) on the long interval `[1, D ^ 2]` (`p = 1`, `U = D ^ 2`) together
with `exists_perronPsiLogSqBound` (`Andrica/ZeroBridgeDischarge.lean`) to prove the **Euler-constant-free
Mertens + Harmonic identity**:
  `|(∑_{k=2}^D Λ(k)/k) + (∑_{d=2}^D 1/d) - (2 * log D - 1)| ≤ C_M * (log D)^2 / √D`,
and substitutes it into `andricaAt_of_symmetric_hyperbola_psi_bound` (`T45c`) so BOTH `H * log p_n` and
Euler's constant `γ` cancel algebraically without ever defining `γ`, reducing `AndricaAt n` (`n ≥ N₀`)
to the **centered cofactor fluctuation bound**:
  `∑_{d=2}^D ((ψ(U/d) - ψ(max D (p_n/d))) - H / d) ≤ (2 / 5) * H`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

set_option linter.concreteInstances false

/-- **T51.1**: Integral comparison bounds on `∑ m ∈ Finset.Ioc 1 M, Real.log m` (`2 ≤ M`):
`M * log M - M + 1 ≤ ∑ m ∈ Ioc 1 M, log m ≤ M * log M - M + 1 + log M`. -/
theorem sum_Ioc_one_log_bounds {M : ℕ} (hM : 2 ≤ M) :
    (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 ≤
        (∑ m ∈ Finset.Ioc 1 M, Real.log (m : ℝ)) ∧
      (∑ m ∈ Finset.Ioc 1 M, Real.log (m : ℝ)) ≤
        (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) + 1 + Real.log (M : ℝ) := by
  sorry

/-- **T51.2 (γ-Free Mertens + Harmonic Cancellation via Symmetric Hyperbola on `[1, D^2]`)**:
Given `|Chebyshev.psi x - x| ≤ A * √x * (log x)^2` for `x ≥ 2`, evaluating
`sum_log_Ioc_eq_dirichlet_hyperbola_psi` at `p = 1, U = D ^ 2` (`D ≥ 4`) and dividing by `D ^ 2`
proves `|(∑_{k=2}^D Λ(k)/k) + (∑_{d=2}^D 1/d) - (2 * log D - 1)| ≤ C_M * (log D)^2 / √D` without
ever defining Euler's constant `γ`! -/
theorem mertens_add_harmonic_of_psi_bound {A : ℝ} (hA : 0 ≤ A)
    (hPsi : ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ A * Real.sqrt x * (Real.log x) ^ 2) :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ D : ℕ, 4 ≤ D →
        |(∑ k ∈ Finset.Icc 2 D, ArithmeticFunction.vonMangoldt k / (k : ℝ)) +
            (∑ d ∈ Finset.Icc 2 D, (1 : ℝ) / (d : ℝ)) -
            (2 * Real.log (D : ℝ) - 1)| ≤
          C_M * (Real.log (D : ℝ)) ^ 2 / Real.sqrt (D : ℝ) := by
  sorry

/-- **T51.3 (Endgame Gateway 3F — Centered Cofactor Fluctuation Gateway Under `RiemannHypothesis`)**:
Substitutes `mertens_add_harmonic_of_psi_bound` + `exists_perronPsiLogSqBound` into
`andricaAt_of_symmetric_hyperbola_psi_bound` (`T45c`): all `H * log p_n` and `γ` main terms cancel,
leaving a full `(2 / 5) * H ≈ (4 / 5) * √p_n` positive margin for the centered cofactor sum! -/
theorem exists_centered_cofactor_gateway_of_rh (hRH : RiemannHypothesis) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (2 / 5 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  sorry

/-- **T51.4**: Direct specialization of `exists_centered_cofactor_gateway_of_rh` under solved GRH
(`[Fact DirichletLNonvanishingRightOfHalf]`). -/
theorem exists_centered_cofactor_gateway_of_solvedGRH
    [Fact DirichletLNonvanishingRightOfHalf] :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ d ∈ Finset.Icc 2 (Nat.sqrt (counterexampleUpper n)),
        ((Chebyshev.psi ((counterexampleUpper n / d : ℕ) : ℝ) -
            Chebyshev.psi ((max (Nat.sqrt (counterexampleUpper n)) (nthPrime n / d) : ℕ) : ℝ)) -
          (andricaSpan n : ℝ) / (d : ℝ))) ≤
        (2 / 5 : ℝ) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  sorry

end Andrica
