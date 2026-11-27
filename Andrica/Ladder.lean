import Andrica.Defs

/-!
# Track B — Sublinear $O(\sqrt{B})$ Sparse Prime Ladder Infrastructure
-/

namespace Andrica

/-- **T02 (Track B)**: Sparse Prime Ladder Step. If `q < r` are any numbers with `r` prime
satisfying the polynomial gap bound `(r - q - 1)^2 < 4 * q`, then `AndricaAt n` holds for every
prime index `n` in the interval `q ≤ nthPrime n < r`. -/
theorem andricaAt_of_prime_ladder_step {q r n : ℕ}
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

/-- Chaining combinator for descending sparse prime ladders (Tochiori-style): extends a proof of
`AndricaAt n` below `q` to all `nthPrime n < r` using a single prime rung `r`. -/
theorem andricaAt_below_step {q r n : ℕ}
    (hr : Nat.Prime r) (hstep : (r - q - 1) ^ 2 < 4 * q)
    (hprev : nthPrime n < q → AndricaAt n) (hnr : nthPrime n < r) :
    AndricaAt n := by
  rcases lt_or_ge (nthPrime n) q with hlt | hge
  · exact hprev hlt
  · exact andricaAt_of_prime_ladder_step hr hge hnr hstep

end Andrica
