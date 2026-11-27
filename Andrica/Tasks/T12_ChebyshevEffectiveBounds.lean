import Andrica.Density
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Task T12 (Track E): Effective Non-Asymptotic Exception Density, Chebyshev `nthPrime` Sandwich & Generalized Exponents

**Assigned File**: `Andrica/Tasks/T12_ChebyshevEffectiveBounds.lean`
**KB References**:
- `research/mathlib_kb/05_finset_asymptotics_chebyshev.md`
- `research/mathlib_kb/06_oppermann_rpow_primorial.md`
- `Andrica/Density.lean` (`card_andricaDiff_ge_le`, `sqrt_nthPrime_div_succ_le`)

Prove all 4 unconditional theorems below with zero `sorry`s:
1. `exception_density_le_log_div_sqrt_task`:
   Divide `card_andricaDiff_ge_le hε N` by `((N : ℝ) + 1) > 0`, rewrite `(√p_N / ε) / (N + 1) = (√p_N / (N + 1)) / ε`,
   apply `div_le_div_of_nonneg_right (sqrt_nthPrime_div_succ_le hN) hε.le`, and simplify division (`div_div` + `ring_nf` / `mul_assoc`).
2. `chebyshev_nthPrime_lower_task`:
   For `2 ≤ n`, `4 ≤ 5 = nthPrime 2 ≤ nthPrime n`, and `Nat.primeCounting (nthPrime n) = n + 1`
   (`Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n`); apply `Chebyshev.pi_ge_of_four_le`.
3. `chebyshev_nthPrime_upper_task`:
   Let `x := (nthPrime n : ℝ)`. Since `2 ≤ nthPrime n`, `1 < x` and `⌊x⌋₊ = nthPrime n` (`Nat.floor_natCast`).
   Apply `Chebyshev.pi_le_log4_mul_div` at `x` with `Nat.primeCounting (nthPrime n) = n + 1`.
4. `tendsto_smarandache_andrica_ratio_zero_task`:
   Generalize `T04` to arbitrary real exponent `α : ℝ`!
   From `Nat.isEquivalent_nth_prime_succ` and `Asymptotics.isEquivalent_iff_tendsto_one`,
   `(nthPrime (n + 1) : ℝ) / (nthPrime n : ℝ) → 1`. Compose with `(Real.continuousAt_rpow_const (1 : ℝ) α (Or.inl one_ne_zero)).tendsto`
   (`1 ^ α = 1` via `Real.one_rpow`), subtract `1`, and rewrite `(a / b) ^ α - 1 = (a ^ α - b ^ α) / b ^ α`
   using `Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) α`, `sub_div`, and `div_self` (`(Real.rpow_pos_of_pos _ α).ne'`).
-/

namespace Andrica.Tasks.T12

open Andrica

open Classical in
/-- **Effective Non-Asymptotic Exception-Density Bound**: For every `ε > 0` and every `N ≥ 2`,
the fraction of indices `k < N` with `andricaDiff k ≥ ε` satisfies the explicit upper bound
`# {k < N | ε ≤ andricaDiff k} / (N + 1) ≤ log p_N / (ε * log 2 * √p_N)`. -/
theorem exception_density_le_log_div_sqrt_task {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 2 ≤ N) :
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

/-- **Effective Chebyshev Lower Bound on Index (`n + 1` vs `p_n`)**: For `n ≥ 2`,
`p_n * log 2 / log p_n ≤ n + 1`. -/
theorem chebyshev_nthPrime_lower_task {n : ℕ} (hn : 2 ≤ n) :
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

/-- **Effective Chebyshev Upper Bound on Index (`n + 1` vs `p_n`)**: For all `n`,
`n + 1 ≤ log 4 * p_n / log √p_n + √p_n`. -/
theorem chebyshev_nthPrime_upper_task (n : ℕ) :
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

/-- **Generalized Smarandache–Andrica Exponent Limit**: For every real exponent `α : ℝ`,
`(p_{n+1}^α - p_n^α) / p_n^α → 0` as `n → ∞`. -/
theorem tendsto_smarandache_andrica_ratio_zero_task (α : ℝ) :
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

end Andrica.Tasks.T12
