import Andrica.Defs
import Andrica.Ladder

/-!
# Track A — Algebraic & Order Equivalences for Andrica's Conjecture

Contains:
- `andricaAt_iff_gap_sq`: pure-`ℕ` polynomial equivalence `(primeGap n - 1)^2 < 4 * nthPrime n`.
- `andricaDiff_eq_primeGap_div`: exact conjugate rationalization identity.
- `andricaDiff_lt_primeGap_div_two_sqrt` & `primeGap_div_two_sqrt_succ_lt_andricaDiff`: strict two-sided conjugate bounds.
- `andricaAt_iff_exists_prime_gap_sq` & `andricaAt_iff_exists_prime_lt_sq`: prime-interval witness equivalences.
-/

namespace Andrica

/-- **T01 (Track A)**: Pure natural-number equivalence avoiding irrational square roots:
`√p_{n+1} - √p_n < 1 ↔ (p_{n+1} - p_n - 1)^2 < 4 * p_n`. -/
theorem andricaAt_iff_gap_sq (n : ℕ) :
    AndricaAt n ↔ (primeGap n - 1) ^ 2 < 4 * nthPrime n := by
  have h1 : ((primeGap n - 1 : ℕ) : ℝ) = (nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ) - 1 := by
    rw [Nat.cast_sub (one_le_primeGap n), primeGap, Nat.cast_sub (nthPrime_lt_succ n).le]
    simp
  have hsq : (1 + Real.sqrt (nthPrime n : ℝ)) ^ 2 =
      1 + 2 * Real.sqrt (nthPrime n : ℝ) + (nthPrime n : ℝ) := by
    rw [add_sq, one_pow, mul_one, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h_andrica : AndricaAt n ↔ ((primeGap n - 1 : ℕ) : ℝ) / 2 < Real.sqrt (nthPrime n : ℝ) := by
    rw [AndricaAt, andricaDiff, sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity), hsq]
    constructor <;> intro h <;> linarith
  rw [h_andrica, Real.lt_sqrt (by positivity)]
  have h_real : (((primeGap n - 1 : ℕ) : ℝ) / 2) ^ 2 < (nthPrime n : ℝ) ↔
      (((primeGap n - 1) ^ 2 : ℕ) : ℝ) < ((4 * nthPrime n : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith
  exact h_real.trans Nat.cast_lt

/-- Exact conjugate rationalization:
`√p_{n+1} - √p_n = (p_{n+1} - p_n) / (√p_{n+1} + √p_n)`. -/
theorem andricaDiff_eq_primeGap_div (n : ℕ) :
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
theorem andricaDiff_lt_primeGap_div_two_sqrt (n : ℕ) :
    andricaDiff n < (primeGap n : ℝ) / (2 * Real.sqrt (nthPrime n : ℝ)) := by
  rw [andricaDiff_eq_primeGap_div]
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
theorem primeGap_div_two_sqrt_succ_lt_andricaDiff (n : ℕ) :
    (primeGap n : ℝ) / (2 * Real.sqrt (nthPrime (n + 1) : ℝ)) < andricaDiff n := by
  rw [andricaDiff_eq_primeGap_div]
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
theorem andricaAt_iff_exists_prime_gap_sq (n : ℕ) :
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
theorem andricaAt_iff_exists_prime_lt_sq (n : ℕ) :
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

end Andrica
