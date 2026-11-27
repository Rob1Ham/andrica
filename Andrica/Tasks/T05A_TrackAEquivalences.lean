import Andrica.Equivalences
import Andrica.Ladder

/-!
# Task T05A (Track A): Conjugate Root-Difference Bounds & Prime-Interval Witness Criteria

**Assigned File**: `Andrica/Tasks/T05A_TrackAEquivalences.lean`
**KB References**:
- `research/mathlib_kb/01_primes_nth_counting.md` (`Nat.nth_add_one_le_iff`)
- `research/mathlib_kb/03_sqrt_primality_sieves.md` (`Real.sq_sqrt`, `Real.sqrt_lt'`, `Real.sqrt_lt_sqrt`)

Prove all 5 theorems below with zero `sorry`s, keeping their signatures unchanged.
-/

namespace Andrica.Tasks.T05A

open Andrica

/-- Exact conjugate rationalization:
`√p_{n+1} - √p_n = (p_{n+1} - p_n) / (√p_{n+1} + √p_n)`. -/
theorem andricaDiff_eq_primeGap_div_task (n : ℕ) :
    andricaDiff n =
      (primeGap n : ℝ) /
        (Real.sqrt (nthPrime (n + 1) : ℝ) + Real.sqrt (nthPrime n : ℝ)) := by
  have hp : (0 : ℝ) < nthPrime n := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime n)
  have hpos : 0 < Real.sqrt (nthPrime (n + 1) : ℝ) + Real.sqrt (nthPrime n : ℝ) := by positivity
  rw [eq_div_iff hpos.ne']
  unfold andricaDiff primeGap
  rw [Nat.cast_sub (nthPrime_lt_succ n).le]
  calc
    (Real.sqrt (nthPrime (n + 1) : ℝ) - Real.sqrt (nthPrime n : ℝ)) *
        (Real.sqrt (nthPrime (n + 1) : ℝ) + Real.sqrt (nthPrime n : ℝ))
      = Real.sqrt (nthPrime (n + 1) : ℝ) ^ 2 - Real.sqrt (nthPrime n : ℝ) ^ 2 := by ring
    _ = (nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ) := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Strict upper bound via conjugate rationalization:
`√p_{n+1} - √p_n < (p_{n+1} - p_n) / (2 * √p_n)`. -/
theorem andricaDiff_lt_primeGap_div_two_sqrt_task (n : ℕ) :
    andricaDiff n < (primeGap n : ℝ) / (2 * Real.sqrt (nthPrime n : ℝ)) := by
  rw [andricaDiff_eq_primeGap_div_task]
  have hgap : (0 : ℝ) < primeGap n := by exact_mod_cast one_le_primeGap n
  have hp : (0 : ℝ) < nthPrime n := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime n)
  have hden_pos : 0 < 2 * Real.sqrt (nthPrime n : ℝ) := by positivity
  have hsqrt_lt : Real.sqrt (nthPrime n : ℝ) < Real.sqrt (nthPrime (n + 1) : ℝ) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (nthPrime_lt_succ n))
  have hden_lt :
      2 * Real.sqrt (nthPrime n : ℝ) <
        Real.sqrt (nthPrime (n + 1) : ℝ) + Real.sqrt (nthPrime n : ℝ) := by linarith
  exact div_lt_div_of_pos_left hgap hden_pos hden_lt

/-- Strict lower bound via conjugate rationalization:
`(p_{n+1} - p_n) / (2 * √p_{n+1}) < √p_{n+1} - √p_n`. -/
theorem primeGap_div_two_sqrt_succ_lt_andricaDiff_task (n : ℕ) :
    (primeGap n : ℝ) / (2 * Real.sqrt (nthPrime (n + 1) : ℝ)) < andricaDiff n := by
  rw [andricaDiff_eq_primeGap_div_task]
  have hgap : (0 : ℝ) < primeGap n := by exact_mod_cast one_le_primeGap n
  have hp : (0 : ℝ) < nthPrime n := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime n)
  have hden_pos : 0 < Real.sqrt (nthPrime (n + 1) : ℝ) + Real.sqrt (nthPrime n : ℝ) := by positivity
  have hsqrt_lt : Real.sqrt (nthPrime n : ℝ) < Real.sqrt (nthPrime (n + 1) : ℝ) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (nthPrime_lt_succ n))
  have hden_lt :
      Real.sqrt (nthPrime (n + 1) : ℝ) + Real.sqrt (nthPrime n : ℝ) <
        2 * Real.sqrt (nthPrime (n + 1) : ℝ) := by linarith
  exact div_lt_div_of_pos_left hgap hden_pos hden_lt

/-- Prime-witness characterization in pure `ℕ` arithmetic: `AndricaAt n` holds iff there exists
some prime `q > p_n` satisfying `(q - p_n - 1)^2 < 4 * p_n`. -/
theorem andricaAt_iff_exists_prime_gap_sq_task (n : ℕ) :
    AndricaAt n ↔
      ∃ q : ℕ, Nat.Prime q ∧ nthPrime n < q ∧ (q - nthPrime n - 1) ^ 2 < 4 * nthPrime n := by
  constructor
  · intro h
    refine ⟨nthPrime (n + 1), nthPrime_prime (n + 1), nthPrime_lt_succ n, ?_⟩
    exact (andricaAt_iff_gap_sq n).mp h
  · rintro ⟨q, hq, hlt, hstep⟩
    exact andricaAt_of_prime_ladder_step hq le_rfl hlt hstep

/-- Prime-witness characterization in real-interval form: `AndricaAt n` holds iff there exists
some prime `q > p_n` with `(q : ℝ) < (√p_n + 1)^2`. -/
theorem andricaAt_iff_exists_prime_lt_sq_task (n : ℕ) :
    AndricaAt n ↔
      ∃ q : ℕ, Nat.Prime q ∧ nthPrime n < q ∧ (q : ℝ) < (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 := by
  constructor
  · intro h
    refine ⟨nthPrime (n + 1), nthPrime_prime (n + 1), nthPrime_lt_succ n, ?_⟩
    have hlt : Real.sqrt (nthPrime (n + 1) : ℝ) < Real.sqrt (nthPrime n : ℝ) + 1 := by
      unfold AndricaAt andricaDiff at h
      linarith
    exact (Real.sqrt_lt' (by positivity)).mp hlt
  · rintro ⟨q, hq, hlt, hqsq⟩
    have hle : nthPrime (n + 1) ≤ q :=
      (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq).mpr hlt
    have hsucc_sq : (nthPrime (n + 1) : ℝ) < (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 := by
      have hleR : (nthPrime (n + 1) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hsqrt : Real.sqrt (nthPrime (n + 1) : ℝ) < Real.sqrt (nthPrime n : ℝ) + 1 :=
      (Real.sqrt_lt' (by positivity)).mpr hsucc_sq
    unfold AndricaAt andricaDiff
    linarith

end Andrica.Tasks.T05A
