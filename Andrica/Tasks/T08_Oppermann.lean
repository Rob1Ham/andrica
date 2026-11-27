import Andrica.Equivalences
import Andrica.Ladder
import Andrica.Verified
import Mathlib.Data.Nat.Sqrt

/-!
# Task T08 (Track D): Oppermann's Conjecture Implies Andrica's Conjecture

**Assigned File**: `Andrica/Tasks/T08_Oppermann.lean`
**KB Reference**: `research/mathlib_kb/06_oppermann_rpow_primorial.md`

CRITICAL PROOF STRATEGY (see `06_oppermann_rpow_primorial.md`):
1. For `nthPrime n < 5`, apply `andricaAt_of_nthPrime_lt_100000 (by omega)`.
2. For `5 ≤ nthPrime n`, set `m := Nat.sqrt (nthPrime n)`.
   - `2 ≤ m` via `Nat.le_sqrt'` (`2 ^ 2 = 4 ≤ nthPrime n`).
   - `m ^ 2 ≤ nthPrime n` (`Nat.sqrt_le'`) and `nthPrime n < (m + 1) ^ 2` (`Nat.lt_succ_sqrt'`).
   - Since `nthPrime n` is prime (`nthPrime_prime n`) and `2 ≤ m`, `nthPrime n ≠ m ^ 2` (`sq` + `Nat.not_prime_mul`)
     and `nthPrime n ≠ m * (m + 1)` (`Nat.not_prime_mul`).
3. Split on `nthPrime n < m * (m + 1)` vs `m * (m + 1) < nthPrime n`:
   - Branch 1 (`nthPrime n < m * (m + 1)`): `(hOpp m hm).2` gives prime `q` with
     `m * (m + 1) < q ∧ q < (m + 1) ^ 2`. Using discrete `ℕ` bounds `m ^ 2 + 1 ≤ nthPrime n` and
     `q ≤ (m + 1) ^ 2 - 1`, show `(q - nthPrime n - 1) ^ 2 < 4 * nthPrime n` (`nlinarith` / `omega`)
     and apply `andricaAt_of_prime_ladder_step hq le_rfl (by omega) _`.
   - Branch 2 (`m * (m + 1) < nthPrime n`): `(hOpp (m + 1) (by omega)).1` gives prime `q` with
     `(m + 1) ^ 2 < q ∧ q < (m + 1) * (m + 2)`. DO NOT use continuous real relaxation (which is false)!
     Use discrete `ℕ` bounds `m * (m + 1) + 1 ≤ nthPrime n` and `q + 1 ≤ (m + 1) * (m + 2)`:
     then `q - nthPrime n - 1 ≤ 2 * m - 1`, so `(q - nthPrime n - 1) ^ 2 ≤ (2 * m - 1) ^ 2 < 4 * (m * (m + 1) + 1) ≤ 4 * nthPrime n`,
     and apply `andricaAt_of_prime_ladder_step hq le_rfl (by omega) _`.
-/

namespace Andrica.Tasks.T08

open Andrica

/-- **Oppermann's Conjecture** (1882): For every integer `m ≥ 2`, there is at least one prime in
`(m^2, m(m+1))` and at least one prime in `(m(m+1), (m+1)^2)`. -/
def OppermannConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∃ p : ℕ, Nat.Prime p ∧ m ^ 2 < p ∧ p < m * (m + 1)) ∧
    (∃ q : ℕ, Nat.Prime q ∧ m * (m + 1) < q ∧ q < (m + 1) ^ 2)

theorem andrica_of_oppermann_task (hOpp : OppermannConjecture) : AndricaConjecture := by
  intro n
  by_cases hlt : nthPrime n < 5
  · exact andricaAt_of_nthPrime_lt_100000 (by omega)
  · have h5 : 5 ≤ nthPrime n := by omega
    set m := Nat.sqrt (nthPrime n)
    have hm : 2 ≤ m := Nat.le_sqrt'.mpr (by omega)
    have hmsq : m ^ 2 ≤ nthPrime n := Nat.sqrt_le' (nthPrime n)
    have hmsucc : nthPrime n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' (nthPrime n)
    have hp : Nat.Prime (nthPrime n) := nthPrime_prime n
    have hne_sq : nthPrime n ≠ m ^ 2 := by
      intro h
      rw [h, sq] at hp
      exact Nat.not_prime_mul (by omega) (by omega) hp
    have hne_mul : nthPrime n ≠ m * (m + 1) := by
      intro h
      rw [h] at hp
      exact Nat.not_prime_mul (by omega) (by omega) hp
    rcases lt_or_gt_of_ne hne_mul with hlt_mul | hgt_mul
    · obtain ⟨q, hq, hq1, hq2⟩ := (hOpp m hm).2
      have hsq1 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      have hsub : q - nthPrime n - 1 ≤ 2 * m - 2 := by omega
      have hstep : (q - nthPrime n - 1) ^ 2 < 4 * nthPrime n := by
        have h1 : (q - nthPrime n - 1) ^ 2 ≤ (2 * m - 2) ^ 2 := Nat.pow_le_pow_left hsub 2
        have h2m : 2 ≤ 2 * m := by omega
        have h2 : (2 * m - 2) ^ 2 < 4 * (m ^ 2 + 1) := by
          zify [h2m]
          nlinarith
        omega
      exact andricaAt_of_prime_ladder_step hq le_rfl (by omega) hstep
    · obtain ⟨q, hq, hq1, hq2⟩ := (hOpp (m + 1) (by omega)).1
      have hmul1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * m + 2 := by ring
      have hsub : q - nthPrime n - 1 ≤ 2 * m - 1 := by omega
      have hstep : (q - nthPrime n - 1) ^ 2 < 4 * nthPrime n := by
        have h1 : (q - nthPrime n - 1) ^ 2 ≤ (2 * m - 1) ^ 2 := Nat.pow_le_pow_left hsub 2
        have h2m : 1 ≤ 2 * m := by omega
        have h2 : (2 * m - 1) ^ 2 < 4 * (m * (m + 1) + 1) := by
          zify [h2m]
          nlinarith
        omega
      exact andricaAt_of_prime_ladder_step hq le_rfl (by omega) hstep

end Andrica.Tasks.T08
