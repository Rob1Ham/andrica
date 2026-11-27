import Andrica.Defs

/-!
# Task T01 (Track A): Pure `ℕ` Gap-Square Equivalence

**Assigned File**: `Andrica/Tasks/T01_GapSqEquiv.lean`
**KB Reference**: `research/mathlib_kb/03_sqrt_primality_sieves.md`

Target: Prove `andricaAt_iff_gap_sq_task` with zero `sorry`s, keeping its signature identical to
`Andrica.andricaAt_iff_gap_sq` in `Andrica/Defs.lean`.

Mathematical sketch:
1. `AndricaAt n` is `√p_{n+1} - √p_n < 1`, i.e., `√p_{n+1} < √p_n + 1`.
2. Since `0 < √p_n + 1`, `Real.sqrt_lt'` gives `p_{n+1} < (√p_n + 1)^2 = p_n + 2*√p_n + 1`.
3. Since `1 ≤ primeGap n = p_{n+1} - p_n` (`one_le_primeGap n`), rearranging gives
   `(primeGap n - 1 : ℝ) < 2 * √p_n`.
4. Squaring both nonnegative sides (`Real.lt_sqrt` / `sq_lt_sq` / `Real.sq_sqrt`) and casting back
   to `ℕ` (`norm_cast`) yields `(primeGap n - 1)^2 < 4 * nthPrime n`.
-/

namespace Andrica.Tasks.T01

open Andrica

theorem andricaAt_iff_gap_sq_task (n : ℕ) :
    AndricaAt n ↔ (primeGap n - 1) ^ 2 < 4 * nthPrime n := by
  have h1 : ((primeGap n - 1 : ℕ) : ℝ) = (nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ) - 1 := by
    rw [Nat.cast_sub (one_le_primeGap n), primeGap, Nat.cast_sub (nthPrime_lt_succ n).le]
    simp
  have hsq : (1 + Real.sqrt (nthPrime n : ℝ)) ^ 2 =
      1 + 2 * Real.sqrt (nthPrime n : ℝ) + (nthPrime n : ℝ) := by
    rw [add_sq, one_pow, mul_one, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h_andrica : AndricaAt n ↔ ((primeGap n - 1 : ℕ) : ℝ) / 2 < Real.sqrt (nthPrime n : ℝ) := by
    rw [AndricaAt, andricaDiff, sub_lt_iff_lt_add,
      Real.sqrt_lt' (by positivity), hsq]
    constructor <;> intro h <;> linarith
  rw [h_andrica, Real.lt_sqrt (by positivity)]
  have h_real : (((primeGap n - 1 : ℕ) : ℝ) / 2) ^ 2 < (nthPrime n : ℝ) ↔
      (((primeGap n - 1) ^ 2 : ℕ) : ℝ) < ((4 * nthPrime n : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith
  exact h_real.trans Nat.cast_lt

end Andrica.Tasks.T01
