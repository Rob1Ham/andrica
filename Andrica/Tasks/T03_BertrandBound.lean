import Andrica.Defs
import Mathlib.NumberTheory.Bertrand

/-!
# Task T03 (Track C): Unconditional Bertrand Root-Gap Bound

**Assigned File**: `Andrica/Tasks/T03_BertrandBound.lean`
**KB References**:
- `research/mathlib_kb/02_bertrand_chebyshev_pnt.md` (`Nat.exists_prime_lt_and_le_two_mul`)
- `research/mathlib_kb/01_primes_nth_counting.md` (`Nat.nth_add_one_le_iff`)
- `research/mathlib_kb/03_sqrt_primality_sieves.md` (`Real.sqrt_mul`, `Real.sqrt_lt_sqrt`)

Target: Prove `andricaDiff_lt_sqrt_two_sub_one_mul_task` with zero `sorry`s.

Mathematical sketch:
1. `two_le_nthPrime n` gives `nthPrime n ≠ 0` and `1 < nthPrime n`.
2. `Nat.exists_prime_lt_and_le_two_mul (nthPrime n) _ ` gives a prime `p` with
   `nthPrime n < p` and `p ≤ 2 * nthPrime n`.
3. In fact `p < 2 * nthPrime n` because `2 * nthPrime n` is not prime (since `nthPrime n ≥ 2`,
   `Nat.Prime.eq_two_or_odd` or `not_prime_mul`).
4. `Nat.nth_add_one_le_iff` gives `nthPrime (n + 1) ≤ p < 2 * nthPrime n`.
5. Apply `Real.sqrt_lt_sqrt` and `Real.sqrt_mul zero_le_two` to get
   `√(nthPrime (n + 1)) < √2 * √(nthPrime n)`, and subtract `√(nthPrime n)`.
-/

namespace Andrica.Tasks.T03

open Andrica

theorem andricaDiff_lt_sqrt_two_sub_one_mul_task (n : ℕ) :
    andricaDiff n < (Real.sqrt 2 - 1) * Real.sqrt (nthPrime n : ℝ) := by
  have h2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hne0 : nthPrime n ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime n) hne0
  have hnot : ¬ Nat.Prime (2 * nthPrime n) := Nat.not_prime_mul (by decide) (by omega)
  have hlt2 : p < 2 * nthPrime n := lt_of_le_of_ne hle (fun heq => hnot (heq ▸ hp))
  have hsucc_le : nthPrime (n + 1) ≤ p :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hlt
  have hsucc_lt : nthPrime (n + 1) < 2 * nthPrime n := lt_of_le_of_lt hsucc_le hlt2
  have hreal_lt : (nthPrime (n + 1) : ℝ) < 2 * (nthPrime n : ℝ) := by
    exact_mod_cast hsucc_lt
  have hsqrt_lt : Real.sqrt (nthPrime (n + 1) : ℝ) < Real.sqrt 2 * Real.sqrt (nthPrime n : ℝ) := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hreal_lt
  unfold andricaDiff
  rw [sub_one_mul]
  exact sub_lt_sub_right hsqrt_lt _

end Andrica.Tasks.T03
