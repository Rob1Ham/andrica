import Andrica.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Track C — Telescoping Exception Bounds & Natural Density 1 Theorem

Establishes unconditionally:
1. `sum_andricaDiff_range`: Exact telescoping sum `∑ k < N, (√p_{k+1} - √p_k) = √p_N - √2`.
2. `card_andricaDiff_ge_le` & `card_not_andricaAt_le_sqrt`: At most `√p_N / ε` (resp. `√p_N`)
   prime indices below `N` violate `andricaDiff k < ε` (resp. `AndricaAt k`).
3. `sqrt_nthPrime_div_succ_le`: Effective Chebyshev upper bound `√p_N / (N + 1) ≤ log p_N / (log 2 * √p_N)`
   for all `N ≥ 2`.
4. `tendsto_density_andricaDiff_lt_one` & `tendsto_density_andricaAt_one`: **Natural Density 1 Theorem**
   showing that for every `ε > 0`, the proportion of prime indices `k < N` satisfying `andricaDiff k < ε`
   (and in particular `AndricaAt k`) converges to `1` as `N → ∞`.
-/

namespace Andrica

/-- Exact telescoping identity for `andricaDiff` over `Finset.range N`. -/
theorem sum_andricaDiff_range (N : ℕ) :
    (∑ k ∈ Finset.range N, andricaDiff k) =
      Real.sqrt (nthPrime N : ℝ) - Real.sqrt 2 := by
  unfold andricaDiff
  rw [Finset.sum_range_sub (fun k ↦ Real.sqrt (nthPrime k : ℝ)) N]
  simp [nthPrime, Nat.nth_prime_zero_eq_two]

open Classical in
/-- **T06a (Track C)**: Unconditional Markov-telescoping upper bound on `ε`-large root gaps:
`# {k < N | ε ≤ √p_{k+1} - √p_k} ≤ √p_N / ε`. -/
theorem card_andricaDiff_ge_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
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
    rw [sum_andricaDiff_range]
    linarith [Real.sqrt_nonneg 2]
  exact (le_div_iff₀ hε).mpr (h1.trans (h2.trans h3))

open Classical in
/-- **T06 (Track C)**: At most `√p_N` prime indices `k < N` can violate `AndricaAt k`. -/
theorem card_not_andricaAt_le_sqrt (N : ℕ) :
    ((Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N)).card : ℝ) ≤
      Real.sqrt (nthPrime N : ℝ) := by
  have hcongr :
      Finset.filter (fun k ↦ ¬ AndricaAt k) (Finset.range N) =
        Finset.filter (fun k ↦ 1 ≤ andricaDiff k) (Finset.range N) := by
    refine Finset.filter_congr (fun k _ ↦ ?_)
    unfold AndricaAt
    exact not_lt
  rw [hcongr]
  simpa using card_andricaDiff_ge_le zero_lt_one N

/-- **Effective Chebyshev Root-to-Index Bound**: For every `N ≥ 2`,
`√p_N / (N + 1) ≤ log p_N / (log 2 * √p_N)`. -/
theorem sqrt_nthPrime_div_succ_le {N : ℕ} (hN : 2 ≤ N) :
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
theorem tendsto_sqrt_nthPrime_div_atTop :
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
    exact (Filter.eventually_ge_atTop 2).mono fun N hN ↦ sqrt_nthPrime_div_succ_le hN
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
theorem tendsto_density_of_card_compl_le (P : ℕ → Prop) {ε : ℝ} (hε : 0 < ε)
    (hcard : ∀ N : ℕ,
      ((Finset.filter (fun k ↦ ¬ P k) (Finset.range N)).card : ℝ) ≤
        Real.sqrt (nthPrime N : ℝ) / ε) :
    Filter.Tendsto
      (fun N : ℕ ↦ ((Finset.filter P (Finset.range N)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  have h_compl_zero :
      Filter.Tendsto
        (fun N : ℕ ↦ ((Finset.filter (fun k ↦ ¬ P k) (Finset.range N)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
    have h_bound :
        Filter.Tendsto (fun N : ℕ ↦ (Real.sqrt (nthPrime N : ℝ) / (N : ℝ)) / ε)
          Filter.atTop (nhds 0) := by
      simpa using tendsto_sqrt_nthPrime_div_atTop.div_const ε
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

open Classical in
/-- **T07a (Track C — Arbitrary-`ε` Natural Density 1 Theorem)**: For every `ε > 0`, the proportion
of prime indices `k < N` satisfying `√p_{k+1} - √p_k < ε` converges to `1` as `N → ∞`. -/
theorem tendsto_density_andricaDiff_lt_one {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((Finset.filter (fun k ↦ andricaDiff k < ε) (Finset.range N)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_density_of_card_compl_le (fun k ↦ andricaDiff k < ε) hε (fun N ↦ ?_)
  have hcongr :
      Finset.filter (fun k ↦ ¬ andricaDiff k < ε) (Finset.range N) =
        Finset.filter (fun k ↦ ε ≤ andricaDiff k) (Finset.range N) :=
    Finset.filter_congr (fun _ _ ↦ not_lt)
  rw [hcongr]
  exact card_andricaDiff_ge_le hε N

open Classical in
/-- **T07 (Track C — Natural Density 1 Andrica Theorem)**: The proportion of prime indices `k < N`
for which Andrica's conjecture `AndricaAt k` holds converges to `1` as `N → ∞`. -/
theorem tendsto_density_andricaAt_one :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((Finset.filter (fun k ↦ AndricaAt k) (Finset.range N)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) := by
  refine tendsto_density_of_card_compl_le AndricaAt zero_lt_one (fun N ↦ ?_)
  simpa using card_not_andricaAt_le_sqrt N

end Andrica
