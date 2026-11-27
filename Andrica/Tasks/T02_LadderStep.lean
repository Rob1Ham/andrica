import Andrica.Defs

/-!
# Task T02 (Track B): Sparse Prime Ladder Step

**Assigned File**: `Andrica/Tasks/T02_LadderStep.lean`
**KB References**:
- `research/mathlib_kb/01_primes_nth_counting.md` (`Nat.nth_add_one_le_iff`)
- `research/mathlib_kb/03_sqrt_primality_sieves.md` (`Real.sqrt_le_sqrt`, `Real.sqrt_lt'`)

Target: Prove `andricaAt_of_prime_ladder_step_task` with zero `sorry`s (self-contained, do not
depend on the open `sorry` `Andrica.andricaAt_iff_gap_sq` in `Defs.lean`—prove the local real
inequality `√r - √q < 1` directly from `(r - q - 1)^2 < 4 * q` and `q < r`!).

Mathematical sketch:
1. From `hr : Nat.Prime r` and `hnr : nthPrime n < r`, `Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hr`
   gives `nthPrime (n + 1) ≤ r`.
2. By monotonicity of `Real.sqrt` (`Real.sqrt_le_sqrt`) on `nthPrime (n + 1) ≤ r` and `q ≤ nthPrime n`,
   we have `andricaDiff n ≤ √r - √q`.
3. From `hqn` and `hnr` we have `q < r`, so `1 ≤ r - q`, and `(r - q - 1)^2 < 4 * q` implies
   `r < (√q + 1)^2`, hence `√r < √q + 1`, i.e., `√r - √q < 1`.
-/

namespace Andrica.Tasks.T02

open Andrica

theorem andricaAt_of_prime_ladder_step_task {q r n : ℕ}
    (hr : Nat.Prime r) (hqn : q ≤ nthPrime n) (hnr : nthPrime n < r)
    (hstep : (r - q - 1) ^ 2 < 4 * q) :
    AndricaAt n := by
  have hsucc : nthPrime (n + 1) ≤ r :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hr).mpr hnr
  have hqr : q < r := lt_of_le_of_lt hqn hnr
  have hsub1 : 1 ≤ r - q := Nat.sub_pos_of_lt hqr
  have hstepR : ((r : ℝ) - (q : ℝ) - 1) ^ 2 < 4 * (q : ℝ) := by
    have hcast : ((r - q - 1 : ℕ) : ℝ) ^ 2 < (4 * q : ℕ) := by
      exact_mod_cast hstep
    rw [Nat.cast_sub hsub1, Nat.cast_sub hqr.le] at hcast
    push_cast at hcast ⊢
    exact hcast
  have hlin : (r : ℝ) - (q : ℝ) - 1 < 2 * Real.sqrt (q : ℝ) := by
    by_contra! hle
    have hsq : (2 * Real.sqrt (q : ℝ)) ^ 2 ≤ ((r : ℝ) - (q : ℝ) - 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    have h4q : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      norm_num
    linarith
  have hsqrt_r : Real.sqrt (r : ℝ) < Real.sqrt (q : ℝ) + 1 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have hqsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
    nlinarith
  have h1 : Real.sqrt (nthPrime (n + 1) : ℝ) ≤ Real.sqrt (r : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hsucc)
  have h2 : Real.sqrt (q : ℝ) ≤ Real.sqrt (nthPrime n : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hqn)
  unfold AndricaAt andricaDiff
  linarith

end Andrica.Tasks.T02
