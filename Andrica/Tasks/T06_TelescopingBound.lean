import Andrica.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Task T06 (Track C): Telescoping Root Sum & Markov Exception Count Bounds

**Assigned File**: `Andrica/Tasks/T06_TelescopingBound.lean`
**KB Reference**: `research/mathlib_kb/05_finset_asymptotics_chebyshev.md`

Prove all 3 theorems below with zero `sorry`s, keeping their signatures unchanged.
- Use `Finset.sum_range_sub` (`∑ i ∈ range N, (f (i + 1) - f i) = f N - f 0`) and
  `Nat.nth_prime_zero_eq_two` (`nthPrime 0 = 2`).
- Use `Finset.card_nsmul_le_sum` (`#s • ε ≤ ∑ k ∈ s, andricaDiff k`), `nsmul_eq_mul`, and
  `Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)` with `andricaDiff_pos`
  and `Real.sqrt_nonneg 2`.
-/

namespace Andrica.Tasks.T06

open Andrica

theorem sum_andricaDiff_range_task (N : ℕ) :
    (∑ k ∈ Finset.range N, andricaDiff k) =
      Real.sqrt (nthPrime N : ℝ) - Real.sqrt 2 := by
  unfold andricaDiff
  rw [Finset.sum_range_sub (fun k ↦ Real.sqrt (nthPrime k : ℝ)) N]
  simp [nthPrime, Nat.nth_prime_zero_eq_two]

open Classical in
theorem card_andricaDiff_ge_le_task {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ((Finset.filter (fun k ↦ ε ≤ andricaDiff k) (Finset.range N)).card : ℝ) ≤
      Real.sqrt (nthPrime N : ℝ) / ε := by
  set s := Finset.filter (fun k ↦ ε ≤ andricaDiff k) (Finset.range N)
  have h1 : (s.card : ℝ) * ε ≤ ∑ k ∈ s, andricaDiff k := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum s andricaDiff ε (fun k hk ↦ (Finset.mem_filter.mp hk).2)
  have h2 : ∑ k ∈ s, andricaDiff k ≤ ∑ k ∈ Finset.range N, andricaDiff k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ ↦ (andricaDiff_pos k).le)
  have h3 : ∑ k ∈ Finset.range N, andricaDiff k ≤ Real.sqrt (nthPrime N : ℝ) := by
    rw [sum_andricaDiff_range_task]
    linarith [Real.sqrt_nonneg 2]
  exact (le_div_iff₀ hε).mpr (h1.trans (h2.trans h3))

open Classical in
theorem card_not_andricaAt_le_sqrt_task (N : ℕ) :
    ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
      Real.sqrt (nthPrime N : ℝ) := by
  have hcongr :
      Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N) =
        Finset.filter (fun k ↦ 1 ≤ andricaDiff k) (Finset.range N) := by
    refine Finset.filter_congr (fun k _ ↦ ?_)
    unfold AndricaAt
    exact not_lt
  rw [hcongr]
  simpa using card_andricaDiff_ge_le_task zero_lt_one N

end Andrica.Tasks.T06
