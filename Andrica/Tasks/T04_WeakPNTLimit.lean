import Andrica.Defs
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Task T04 (Track C): Unconditional Weak-PNT Asymptotic Root-Gap Limit

**Assigned File**: `Andrica/Tasks/T04_WeakPNTLimit.lean`
**KB References**:
- `research/mathlib_kb/02_bertrand_chebyshev_pnt.md` (`Nat.isEquivalent_nth_prime_succ`)
- `research/mathlib_kb/03_sqrt_primality_sieves.md` (`Real.continuous_sqrt`, `Real.sqrt_div`)

Target: Prove `tendsto_andricaDiff_div_sqrt_atTop_task` with zero `sorry`s.

Mathematical sketch:
1. `Nat.isEquivalent_nth_prime_succ` gives `(nthPrime (n + 1) : ℝ) ~[atTop] (nthPrime n : ℝ)`.
2. Since `0 < (nthPrime n : ℝ)` for all `n`, `Asymptotics.isEquivalent_iff_tendsto_one` gives
   `Tendsto (fun n ↦ (nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ)) atTop (nhds 1)`.
3. Compose with continuous `Real.sqrt` (`Real.continuous_sqrt.continuousAt`) at `1` (where `√1 = 1`),
   and rewrite `√(a / b) = √a / √b` (`Real.sqrt_div`) and `(√a - √b) / √b = √a / √b - 1`
   to conclude convergence to `1 - 1 = 0`.
-/

namespace Andrica.Tasks.T04

open Andrica

theorem tendsto_andricaDiff_div_sqrt_atTop_task :
    Filter.Tendsto (fun n : ℕ ↦ andricaDiff n / Real.sqrt (nthPrime n : ℝ))
      Filter.atTop (nhds 0) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (nthPrime n : ℝ) := fun n ↦
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_nthPrime n))
  have hne : ∀ᶠ n : ℕ in Filter.atTop, (nthPrime n : ℝ) ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦ (hpos n).ne'
  have hratio : Filter.Tendsto (fun n : ℕ ↦ (nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ))
      Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_nth_prime_succ
  have hsqrt : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt ((nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ)) - 1)
      Filter.atTop (nhds (Real.sqrt 1 - 1)) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hratio).sub_const 1
  rw [Real.sqrt_one, sub_self] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  have hsqrt_ne : Real.sqrt (nthPrime n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (hpos n)).ne'
  rw [Real.sqrt_div (Nat.cast_nonneg _), andricaDiff, sub_div, div_self hsqrt_ne]

end Andrica.Tasks.T04
