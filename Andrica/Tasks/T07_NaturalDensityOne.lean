import Andrica.Defs
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Task T07 (Track C & E): Effective Chebyshev Ratio Bound & Natural Density 1 Combinator

**Assigned File**: `Andrica/Tasks/T07_NaturalDensityOne.lean`
**KB References**:
- `research/mathlib_kb/01_primes_nth_counting.md` (`Nat.count_nth_succ_of_infinite`)
- `research/mathlib_kb/05_finset_asymptotics_chebyshev.md` (`Chebyshev.pi_ge_of_four_le`, `isLittleO_log_rpow_atTop`)

Prove all 3 theorems below with zero `sorry`s, keeping their signatures unchanged.

Key hints:
1. For `N ≥ 2`, `nthPrime N ≥ nthPrime 2 = 5 ≥ 4` (`Nat.nth_prime_two_eq_five` + `Nat.nth_monotone`).
   Also `Nat.primeCounting (nthPrime N) = Nat.count Nat.Prime (nthPrime N + 1) = N + 1` via
   `Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N`.
   Apply `Chebyshev.pi_ge_of_four_le` at `nthPrime N`, note `0 < Real.log (nthPrime N : ℝ)` and
   `0 < Real.log 2`, and rearrange (`div_le_div_iff₀` / `field_simp` / `nlinarith` with
   `Real.sq_sqrt`) to obtain `sqrt_nthPrime_div_succ_le_task`.
2. For `tendsto_sqrt_nthPrime_div_atTop_task`:
   - `isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)` gives `(fun x ↦ log x / x^(1/2)) → 0`
     via `Asymptotics.IsLittleO.tendsto_div_nhds_zero`, and `Real.sqrt_eq_rpow` rewrites `x^(1/2)` to `√x`.
   - Compose along `x = (nthPrime N : ℝ) → atTop` (since `N + 2 ≤ nthPrime N`), squeeze
     `0 ≤ √p_N / (N + 1) ≤ log p_N / (log 2 * √p_N)` (`tendsto_of_tendsto_of_tendsto_of_le_of_le'`),
     and multiply by `((N : ℝ) + 1) / (N : ℝ) → 1` (since `1 + 1 / N → 1`) to get `√p_N / N → 0`!
3. For `tendsto_density_of_card_compl_le_task`:
   - Notice `Finset.filter P (Finset.range N)` and `Finset.filter (fun k ↦ ¬ P k) (Finset.range N)`
     partition `Finset.range N` (`Finset.filter_card_add_filter_neg_card_eq_card`), so for `N ≥ 1`,
     `(#(filter P (range N)) : ℝ) / N = 1 - (#(filter (¬ P ·) (range N)) : ℝ) / N`.
   - Squeeze `0 ≤ (#(filter (¬ P ·) (range N)) : ℝ) / N ≤ (√p_N / N) / ε → 0`!
-/

namespace Andrica.Tasks.T07

open Andrica

/-- **Effective Chebyshev Root-to-Index Bound**: For every `N ≥ 2`,
`√p_N / (N + 1) ≤ log p_N / (log 2 * √p_N)`. -/
theorem sqrt_nthPrime_div_succ_le_task {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt (nthPrime N : ℝ) / ((N : ℝ) + 1) ≤
      Real.log (nthPrime N : ℝ) / (Real.log 2 * Real.sqrt (nthPrime N : ℝ)) := by
  have hp5 : 5 ≤ nthPrime N := by
    calc
      5 = nthPrime 2 := Nat.nth_prime_two_eq_five.symm
      _ ≤ nthPrime N := Nat.nth_monotone Nat.infinite_setOfPred_prime hN
  have hp4 : 4 ≤ nthPrime N := by omega
  have hp1 : (1 : ℝ) < (nthPrime N : ℝ) := by exact_mod_cast (by omega : 1 < nthPrime N)
  have hp0 : (0 : ℝ) ≤ (nthPrime N : ℝ) := Nat.cast_nonneg _
  have hpi : Nat.primeCounting (nthPrime N) = N + 1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N
  have hcheb : (nthPrime N : ℝ) * Real.log 2 / Real.log (nthPrime N : ℝ) ≤ (N : ℝ) + 1 := by
    have h := Chebyshev.pi_ge_of_four_le hp4
    rw [hpi] at h
    push_cast at h
    exact h
  have hlogp : 0 < Real.log (nthPrime N : ℝ) := Real.log_pos hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (nthPrime N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hmul : (nthPrime N : ℝ) * Real.log 2 ≤ ((N : ℝ) + 1) * Real.log (nthPrime N : ℝ) :=
    (div_le_iff₀ hlogp).mp hcheb
  have hsq : Real.sqrt (nthPrime N : ℝ) * Real.sqrt (nthPrime N : ℝ) = (nthPrime N : ℝ) :=
    Real.mul_self_sqrt hp0
  rw [div_le_div_iff₀ hN1 (mul_pos hlog2 hsqrt_pos)]
  nlinarith

/-- Asymptotic root-to-index limit: `√p_N / N → 0` as `N → ∞`. -/
theorem tendsto_sqrt_nthPrime_div_atTop_task :
    Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (nthPrime N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have h_log_sqrt : Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).tendsto_div_nhds_zero
    simpa [Real.sqrt_eq_rpow] using h
  have h_nth_atTop : Filter.Tendsto (fun N : ℕ ↦ (nthPrime N : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast Nat.le_trans (Nat.le_add_right n 2) (Nat.add_two_le_nth_prime n)
  have h_upper :
      Filter.Tendsto
        (fun N : ℕ ↦ Real.log (nthPrime N : ℝ) / (Real.log 2 * Real.sqrt (nthPrime N : ℝ)))
        Filter.atTop (nhds 0) := by
    have h_comp := (h_log_sqrt.comp h_nth_atTop).div_const (Real.log 2)
    rw [zero_div] at h_comp
    refine h_comp.congr (fun N ↦ ?_)
    dsimp [Function.comp]
    rw [div_div, mul_comm (Real.sqrt (nthPrime N : ℝ)) (Real.log 2)]
  have h_succ :
      Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (nthPrime N : ℝ) / ((N : ℝ) + 1))
        Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ by positivity) ?_ h_upper
    exact (Filter.eventually_ge_atTop 2).mono fun N hN ↦ sqrt_nthPrime_div_succ_le_task hN
  have h_ratio :
      Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + (N : ℝ)⁻¹) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h1.congr' ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have h_prod := h_succ.mul h_ratio
  rw [zero_mul] at h_prod
  refine h_prod.congr' ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

open Classical in
/-- General Natural-Density-1 deduction from a `√p_N / ε` complement count bound. -/
theorem tendsto_density_of_card_compl_le_task (P : ℕ → Prop) {ε : ℝ} (hε : 0 < ε)
    (hcard : ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ P k) (Finset.range N)).card : ℝ) ≤
        Real.sqrt (nthPrime N : ℝ) / ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((Finset.filter P (Finset.range N)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have _ : 0 < ε := hε
  have h_compl_zero :
      Filter.Tendsto
        (fun N : ℕ ↦ ((Finset.filter (fun k ↦ ¬ P k) (Finset.range N)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
    have h_bound :
        Filter.Tendsto (fun N : ℕ ↦ (Real.sqrt (nthPrime N : ℝ) / (N : ℝ)) / ε)
          Filter.atTop (nhds 0) := by
      simpa using tendsto_sqrt_nthPrime_div_atTop_task.div_const ε
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) h_bound
    have h := div_le_div_of_nonneg_right (hcard N) (Nat.cast_nonneg N)
    rwa [div_right_comm] at h
  have h_one_sub :
      Filter.Tendsto
        (fun N : ℕ ↦ 1 - ((Finset.filter (fun k ↦ ¬ P k) (Finset.range N)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h_compl_zero
  refine h_one_sub.congr' ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range N) P
  rw [Finset.card_range] at hsplit
  have hsplitR :
      ((Finset.filter P (Finset.range N)).card : ℝ) +
        ((Finset.filter (fun k ↦ ¬ P k) (Finset.range N)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hsplit
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  linarith

end Andrica.Tasks.T07
