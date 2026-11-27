import Andrica.Density
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Track E — Quantitative Unconditional Sieve, Chebyshev & Generalized Exponent Theorems

Contains 7 unconditional theorems discovered via Mathlib v4.36 reconnaissance:
1. `totient_primorial`: Exact product identity `φ(m#) = ∏_{p ≤ m} (p - 1)`.
2. `primeCounting_add_le_primorial_wheel`: General $m\#$-wheel upper bound on short-interval prime counts.
3. `primeCounting_add_le_wheel30`: Explicit 30-wheel bound `π(k + n) - π(k) ≤ 8 * (n / 30 + 1)`.
4. `exception_density_le_log_div_sqrt`: Effective non-asymptotic upper bound on Andrica exception density.
5. `chebyshev_nthPrime_lower`: Effective Chebyshev lower bound on `n + 1` in terms of `nthPrime n`.
6. `chebyshev_nthPrime_upper`: Effective Chebyshev upper bound on `n + 1` in terms of `nthPrime n`.
7. `tendsto_smarandache_andrica_ratio_zero`: Generalized Smarandache–Andrica relative limit for all `α : ℝ`.
-/

namespace Andrica

/-! ### 1. Primorial Totient & Short-Interval Wheel Sieve Bounds (`T11`) -/

/-- Exact product formula for Euler's totient of the primorial `m# = ∏_{p ≤ m} p`. -/
theorem totient_primorial (m : ℕ) :
    Nat.totient (primorial m) = ∏ p ∈ Nat.primesLE m, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul (primorial m), primeFactors_primorial m,
    ← primorial_eq_prod_primesLE m, Nat.div_self (primorial_pos m), one_mul]

/-- **T11a (Track E — General Primorial Wheel Sieve Bound)**: For any `m` and `k ≥ primorial m`,
the number of primes in the short interval `(k, k + n]` is bounded above by
`(∏_{p ≤ m} (p - 1)) * (n / m# + 1)`. -/
theorem primeCounting_add_le_primorial_wheel {m k : ℕ}
    (hk : primorial m ≤ k) (n : ℕ) :
    Nat.primeCounting (k + n) ≤
      Nat.primeCounting k + (∏ p ∈ Nat.primesLE m, (p - 1)) * (n / primorial m + 1) := by
  simpa [totient_primorial m] using Nat.primeCounting_add_le (primorial_ne_zero m) hk n

/-- **T11b (Track E — Explicit 30-Wheel Short-Interval Bound)**: Above `30`, any interval `(k, k + n]`
contains at most `8 * (n / 30 + 1)` primes (asymptotic density `≤ 4/15`). -/
theorem primeCounting_add_le_wheel30 {k : ℕ} (hk : 30 ≤ k) (n : ℕ) :
    Nat.primeCounting (k + n) ≤ Nat.primeCounting k + 8 * (n / 30 + 1) := by
  have htot : Nat.totient 30 = 8 := by decide
  simpa [htot] using Nat.primeCounting_add_le (a := 30) (by decide) hk n

/-! ### 2. Effective Non-Asymptotic Chebyshev Bounds & Generalized Exponents (`T12`) -/

open Classical in
/-- **T12a (Track E — Effective Non-Asymptotic Exception-Density Bound)**: For every `ε > 0` and
every `N ≥ 2`, the fraction of indices `k < N` with `andricaDiff k ≥ ε` satisfies
`# {k < N | ε ≤ andricaDiff k} / (N + 1) ≤ log p_N / (ε * log 2 * √p_N)`. -/
theorem exception_density_le_log_div_sqrt {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.filter (fun k ↦ ε ≤ andricaDiff k) (Finset.range N)).card : ℝ) / ((N : ℝ) + 1) ≤
      Real.log (nthPrime N : ℝ) / (ε * Real.log 2 * Real.sqrt (nthPrime N : ℝ)) := by
  have h1 :=
    div_le_div_of_nonneg_right (card_andricaDiff_ge_le hε N) (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
  rw [div_right_comm] at h1
  have h2 := div_le_div_of_nonneg_right (sqrt_nthPrime_div_succ_le hN) hε.le
  refine h1.trans (h2.trans_eq ?_)
  rw [div_div]
  congr 1
  ring

/-- **T12b (Track E — Effective Chebyshev Lower Bound on Index)**: For `n ≥ 2`,
`p_n * log 2 / log p_n ≤ n + 1`. -/
theorem chebyshev_nthPrime_lower {n : ℕ} (hn : 2 ≤ n) :
    (nthPrime n : ℝ) * Real.log 2 / Real.log (nthPrime n : ℝ) ≤ (n : ℝ) + 1 := by
  have hp5 : 5 ≤ nthPrime n := by
    calc
      5 = nthPrime 2 := Nat.nth_prime_two_eq_five.symm
      _ ≤ nthPrime n := Nat.nth_monotone Nat.infinite_setOfPred_prime hn
  have hpi : Nat.primeCounting (nthPrime n) = n + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  have h := Chebyshev.pi_ge_of_four_le (by omega : 4 ≤ nthPrime n)
  rw [hpi] at h
  push_cast at h
  exact h

/-- **T12c (Track E — Effective Chebyshev Upper Bound on Index)**: For all `n`,
`n + 1 ≤ log 4 * p_n / log √p_n + √p_n`. -/
theorem chebyshev_nthPrime_upper (n : ℕ) :
    (n : ℝ) + 1 ≤
      Real.log 4 * (nthPrime n : ℝ) / Real.log (Real.sqrt (nthPrime n : ℝ)) +
        Real.sqrt (nthPrime n : ℝ) := by
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hx : (1 : ℝ) < (nthPrime n : ℝ) := by exact_mod_cast (by omega : 1 < nthPrime n)
  have h := Chebyshev.pi_le_log4_mul_div hx
  have hpi : Nat.primeCounting (nthPrime n) = n + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  rw [Nat.floor_natCast, hpi] at h
  push_cast at h
  exact h

/-- **T12d (Generalized Smarandache–Andrica Exponent Limit)**: For every real exponent `α : ℝ`,
`(p_{n+1}^α - p_n^α) / p_n^α → 0` as `n → ∞`. -/
theorem tendsto_smarandache_andrica_ratio_zero (α : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((nthPrime (n + 1) : ℝ) ^ α - (nthPrime n : ℝ) ^ α) / (nthPrime n : ℝ) ^ α)
      Filter.atTop (nhds 0) := by
  have hp_pos : ∀ n : ℕ, (0 : ℝ) < (nthPrime n : ℝ) := fun n ↦ by
    exact_mod_cast Nat.lt_of_lt_of_le (by omega : 0 < 2) (two_le_nthPrime n)
  have h_equiv :
      Filter.Tendsto (fun n : ℕ ↦ (nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ))
        Filter.atTop (nhds 1) := by
    have hz : ∀ᶠ n : ℕ in Filter.atTop, (nthPrime n : ℝ) ≠ 0 :=
      Filter.Eventually.of_forall fun n ↦ (hp_pos n).ne'
    exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp Nat.isEquivalent_nth_prime_succ
  have h_rpow :
      Filter.Tendsto (fun n : ℕ ↦ ((nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ)) ^ α)
        Filter.atTop (nhds 1) := by
    have hcont := (Real.continuousAt_rpow_const (1 : ℝ) α (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at hcont
    exact hcont.comp h_equiv
  have h_sub :
      Filter.Tendsto (fun n : ℕ ↦ ((nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ)) ^ α - 1)
        Filter.atTop (nhds 0) := by
    simpa using h_rpow.sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine h_sub.congr (fun n ↦ ?_)
  have hpow_ne : (nthPrime n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (hp_pos n) α).ne'
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) α, sub_div, div_self hpow_ne]

end Andrica
