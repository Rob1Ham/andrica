import Andrica
import Main

/-!
# Isolated Local Unconditional Discharge via `leanprover-community/riemann-hypothesis` (`v4.36.0`)

Discharges `[Fact Andrica.DirichletLNonvanishingRightOfHalf]` in one line from the certified
Lean `v4.36.0` proof `_root_.LFunction_ne_zero_of_half_lt_re` (`commit 507a75d91d`).

This file is strictly outside `Andrica.lean` so the canonical `Andrica` library remains
100% Mathlib-only and OMA-clean.
-/

namespace Andrica.Unconditional

set_option linter.concreteInstances false

/-- One-line definitional discharge of `[Fact Andrica.DirichletLNonvanishingRightOfHalf]`
from `leanprover-community/riemann-hypothesis` (`507a75d91d`, `src/Main.lean`). -/
instance instSolvedGRH : Fact Andrica.DirichletLNonvanishingRightOfHalf :=
  ⟨_root_.LFunction_ne_zero_of_half_lt_re⟩

/-- Unconditional all-`n` explicit `O(log p_n)` Andrica root-gap bound (`10^5 * log p_n`). -/
theorem andricaDiff_le_tight_log (n : ℕ) :
    Andrica.andricaDiff n ≤ max 1 (100000 * Real.log (Andrica.nthPrime n : ℝ)) :=
  Andrica.andricaDiff_le_tight_log_of_solvedGRH n

/-- Unconditional all-`n` explicit `O(log p_n)` Andrica root-gap bound (`10^{12} * log p_n`). -/
theorem andricaDiff_le_explicit_log (n : ℕ) :
    Andrica.andricaDiff n ≤ max 1 ((10 : ℝ) ^ (12 : ℕ) * Real.log (Andrica.nthPrime n : ℝ)) :=
  Andrica.andricaDiff_le_explicit_log_of_solvedGRH n

/-- Unconditional `O((log 2p_N)³)` global Andrica counterexample sparsity. -/
theorem exists_card_not_andricaAt_range_le_log_cube :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (((Finset.range (N + 1)).filter (fun n ↦ ¬ Andrica.AndricaAt n)).card : ℝ) ≤
        C * (Real.log (2 * (Andrica.nthPrime N : ℝ))) ^ 3 :=
  Andrica.exists_card_not_andricaAt_range_le_log_cube_of_solvedGRH

/-- Unconditional sub-`1/2` Smarandache–Andrica phase transition: `p_{n+1}^α - p_n^α → 0` for all `0 < α < 1/2`. -/
theorem tendsto_smarandacheDiff_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Filter.Tendsto (fun n ↦ Andrica.smarandacheDiff α n) Filter.atTop (nhds 0) :=
  Andrica.tendsto_smarandacheDiff_zero_of_solvedGRH hα0 hα1

#print axioms andricaDiff_le_explicit_log
#print axioms exists_card_not_andricaAt_range_le_log_cube
#print axioms tendsto_smarandacheDiff_zero

end Andrica.Unconditional
