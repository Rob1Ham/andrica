import Andrica.RH
import Andrica.Verified

/-!
# Task `E_01` — License-Clean External Proof Interface Bridges (`cramer-rh` & `erdos-233`)

Isolated Neon proof task (`Andrica/Tasks/E_01_ExternalProofBridges.lean`).
Pure type-level adapters (zero external/GPL code copied) bridging the exact headline theorem
signatures of two Lean v4.36.0 external formalizations into `Andrica.*`:
1. `senamakel/cramer-rh` (`Cramer.primeInShortInterval_cms_of_RH`):
   `RiemannHypothesis → ∀ {x : ℝ}, 5 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + (22 / 25) * Real.sqrt x * Real.log x`
   → `CramerGapBridge (22 / 25) 2`
   → `∀ n, 2 ≤ n → andricaDiff n < (11 / 25) * Real.log (nthPrime n)`
   → `∀ n : ℕ, andricaDiff n ≤ max 1 ((11 / 25) * Real.log (nthPrime n))` (all `n`, using `Verified10M` for `n < 2`).
2. `senamakel/erdos-233` (`Erdos233.Erdos233UpperBoundStatement`):
   Any second-moment gap bound `∀ N, ∑ n ∈ Finset.range N, (primeGap n : ℝ)^2 ≤ C * N * (Real.log (2 * N))^4`
   (or shell bound on `X ≤ nthPrime k < 2 * X`)
   → explicit Andrica exception count via `Andrica.card_not_andricaAt_le_of_second_moment` (`RH.lean`, RH-free!).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **E_01.1 (Bridge from `cramer-rh` Short-Interval `22/25` Theorem to `CramerGapBridge (22/25) 2`)**:
Any proof of `∀ x ≥ 5, ∃ p.Prime, x < p ≤ x + (22/25) √x log x` under `RiemannHypothesis`
immediately populates `Andrica.CramerGapBridge (22 / 25) 2`. -/
theorem cramerGapBridge_twentyTwo_twentyFifths_of_shortInterval
    (hcms : RiemannHypothesis → ∀ {x : ℝ}, 5 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
        (p : ℝ) ≤ x + (22 / 25 : ℝ) * Real.sqrt x * Real.log x) :
    CramerGapBridge (22 / 25) 2 := by
  intro hRH n hn
  have h5_le_p2 : 5 ≤ nthPrime 2 := by
    have hp2 : nthPrime 2 = 5 := Nat.nth_prime_two_eq_five
    omega
  have hp2_le_pn : nthPrime 2 ≤ nthPrime n :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hn
  have hp5_real : (5 : ℝ) ≤ (nthPrime n : ℝ) := by
    exact_mod_cast le_trans h5_le_p2 hp2_le_pn
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := hcms hRH hp5_real
  have hlt_nat : nthPrime n < p := Nat.cast_lt.mp hp_gt
  have hsucc_le : nthPrime (n + 1) ≤ p :=
    (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp_prime).mpr hlt_nat
  have hgap_real : (primeGap n : ℝ) ≤ (p : ℝ) - (nthPrime n : ℝ) := by
    unfold primeGap
    have hle_pn : nthPrime n ≤ nthPrime (n + 1) := (nthPrime_lt_succ n).le
    calc
      ((nthPrime (n + 1) - nthPrime n : ℕ) : ℝ)
          = (nthPrime (n + 1) : ℝ) - (nthPrime n : ℝ) := by
              rw [Nat.cast_sub hle_pn]
      _ ≤ (p : ℝ) - (nthPrime n : ℝ) :=
              sub_le_sub_right (Nat.cast_le.mpr hsucc_le) _
  linarith

/-- **E_01.2 (All-`n` Explicit `11/25 * log p_n` Andrica Root-Gap Bound from `cramer-rh` Interface)**:
Combines `E_01.1` (`n ≥ 2`, `p_n ≥ 5`) with `Verified10M` (`n < 2`, `p_n ∈ {2, 3}`) to yield
`andricaDiff n ≤ max 1 ((11 / 25) * Real.log (nthPrime n))` for every `n : ℕ`. -/
theorem andricaDiff_le_max_one_eleven_twentyFifths_log_of_cms
    (hRH : RiemannHypothesis)
    (hcms : RiemannHypothesis → ∀ {x : ℝ}, 5 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧
        (p : ℝ) ≤ x + (22 / 25 : ℝ) * Real.sqrt x * Real.log x)
    (n : ℕ) :
    andricaDiff n ≤ max 1 ((11 / 25 : ℝ) * Real.log (nthPrime n : ℝ)) := by
  by_cases hn : 2 ≤ n
  · have hbridge := cramerGapBridge_twentyTwo_twentyFifths_of_shortInterval hcms
    have hlt := andricaDiff_lt_log_of_riemannHypothesis hRH hbridge hn
    have hconst : ((22 / 25 : ℝ) / 2) * Real.log (nthPrime n : ℝ) =
        (11 / 25 : ℝ) * Real.log (nthPrime n : ℝ) := by ring
    rw [hconst] at hlt
    exact hlt.le.trans (le_max_right _ _)
  · have hn_lt : n < 2 := Nat.lt_of_not_ge hn
    have hlt3 : nthPrime n < 100000 := by
      have hle1 : nthPrime n ≤ nthPrime 1 :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
      have hp1 : nthPrime 1 = 3 := Nat.nth_prime_one_eq_three
      omega
    exact (andricaAt_of_nthPrime_lt_100000 hlt3).le.trans (le_max_left _ _)

open Classical in
/-- **E_01.3 (RH-Free Adapter from Index-Form `erdos-233` Second-Moment Bound to Dyadic-Shell Exceptions)**:
Given any index-form gap-square bound `∑ k ∈ Finset.range N, (primeGap k : ℝ)^2 ≤ M`,
every dyadic shell `X ≤ nthPrime k` inside `Finset.range N` has at most `M / (4 * X)` Andrica exceptions. -/
theorem card_not_andricaAt_shell_le_of_range_second_moment
    {N : ℕ} {X M : ℝ} (hX : 0 < X)
    (hmom : (∑ k ∈ Finset.range N, (primeGap k : ℝ) ^ 2) ≤ M) :
    (((Finset.range N).filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ ¬ AndricaAt k)).card : ℝ) ≤
      M / (4 * X) := by
  let s := (Finset.range N).filter (fun k ↦ X ≤ (nthPrime k : ℝ))
  have hfilter :
      (Finset.range N).filter (fun k ↦ X ≤ (nthPrime k : ℝ) ∧ ¬ AndricaAt k) =
        s.filter (fun k ↦ ¬ AndricaAt k) := by
    ext k
    simp [s, Finset.mem_filter, and_assoc]
  rw [hfilter]
  have hsX : ∀ k ∈ s, X ≤ (nthPrime k : ℝ) := fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hmom_s : (∑ k ∈ s, (primeGap k : ℝ) ^ 2) ≤ M :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ sq_nonneg _)).trans hmom
  exact card_not_andricaAt_le_of_second_moment s hX hsX hmom_s

end Andrica
