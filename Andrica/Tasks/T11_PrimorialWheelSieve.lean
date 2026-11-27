import Andrica.Defs
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Totient

/-!
# Task T11 (Track E): Primorial Totient Identity & Short-Interval Wheel Sieve Bounds

**Assigned File**: `Andrica/Tasks/T11_PrimorialWheelSieve.lean`
**KB Reference**: `research/mathlib_kb/06_oppermann_rpow_primorial.md`

Note: `primorial`, `primorial_pos`, `primorial_ne_zero`, `primeFactors_primorial`, and
`primorial_eq_prod_primesLE` live in the **root** namespace!

Prove all 3 unconditional quantitative theorems below with zero `sorry`s:
1. `totient_primorial_task`:
   Rewrite `Nat.totient_eq_div_primeFactors_mul (primorial m)`, substitute
   `primeFactors_primorial m`, `← primorial_eq_prod_primesLE m`, and `Nat.div_self (primorial_pos m)`.
2. `primeCounting_add_le_primorial_wheel_task`:
   Apply `Nat.primeCounting_add_le (primorial_ne_zero m) hk n` and rewrite `totient_primorial_task m`.
3. `primeCounting_add_le_wheel30_task`:
   Apply `Nat.primeCounting_add_le (a := 30) (by decide) hk n` and evaluate `Nat.totient 30 = 8`
   (check via `decide`!).
-/

namespace Andrica.Tasks.T11

open Andrica

/-- Exact product formula for Euler's totient of the primorial `m# = ∏_{p ≤ m} p`. -/
theorem totient_primorial_task (m : ℕ) :
    Nat.totient (primorial m) = ∏ p ∈ Nat.primesLE m, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul (primorial m), primeFactors_primorial m,
    ← primorial_eq_prod_primesLE m, Nat.div_self (primorial_pos m), one_mul]

/-- **General Primorial Wheel Sieve Bound**: For any `m` and `k ≥ primorial m`, the number of
primes in the short interval `(k, k + n]` is bounded above by
`(∏_{p ≤ m} (p - 1)) * (n / m# + 1)`. -/
theorem primeCounting_add_le_primorial_wheel_task {m k : ℕ}
    (hk : primorial m ≤ k) (n : ℕ) :
    Nat.primeCounting (k + n) ≤
      Nat.primeCounting k + (∏ p ∈ Nat.primesLE m, (p - 1)) * (n / primorial m + 1) := by
  simpa [totient_primorial_task m] using Nat.primeCounting_add_le (primorial_ne_zero m) hk n

/-- **Explicit 30-Wheel Short-Interval Bound**: Above `30`, any interval `(k, k + n]` contains
at most `8 * (n / 30 + 1)` primes (asymptotic density `≤ 4/15`). -/
theorem primeCounting_add_le_wheel30_task {k : ℕ} (hk : 30 ≤ k) (n : ℕ) :
    Nat.primeCounting (k + n) ≤ Nat.primeCounting k + 8 * (n / 30 + 1) := by
  have htot : Nat.totient 30 = 8 := by decide
  simpa [htot] using Nat.primeCounting_add_le (a := 30) (by decide) hk n

end Andrica.Tasks.T11
