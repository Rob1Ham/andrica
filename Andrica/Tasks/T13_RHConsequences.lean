import Andrica.Equivalences
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Task T13 (Track F): Post-`grh-lean` (`RiemannHypothesis`) Consequences for Andrica's Conjecture

Context (`lsernau/grh-lean`, Nov 2026):
`lsernau/grh-lean` proves Mathlib's `RiemannHypothesis : Prop` (`Mathlib.NumberTheory.LSeries.RiemannZeta`)
on Lean v4.35.0 using only `[propext, Classical.choice, Quot.sound]`.

Crucial Mathematical Fact:
Under RH / GRH, naive triangle-inequality bounds on critical-line zero sums do not by themselves close
`primeGap n < 2 * √p_n + 1` because taking absolute values across zeros introduces an extra `log p_n` factor
(Cramér 1920 / Carneiro–Milinovich–Soundararajan 2019: `primeGap n ≤ (22/25) * √p_n * log p_n`).
At the same time, RH yields TWO foundational stepping-stone upgrades for Andrica,
formalized below with exact `RiemannHypothesis`-ready interfaces:

1. **Logarithmic Root-Gap Bound (`andricaDiff_lt_of_rh_cramer_gap_task`)**:
   Plugging `primeGap n ≤ c * √p_n * log p_n` into `andricaDiff_lt_primeGap_div_two_sqrt` cancels
   `√p_n` completely, collapsing the upper bound on `√p_{n+1} - √p_n` from polynomial `O(p_n^ε)`
   to logarithmic `(c / 2) * log p_n` (e.g. `(11 / 25) * log p_n` for CMS `c = 22 / 25`)!
2. **Polylogarithmic Dyadic Exception Bound (`card_not_andricaAt_le_of_second_moment_task`)**:
   If `¬ AndricaAt k` holds for `X ≤ nthPrime k`, then `(primeGap k : ℝ) > 2 * √p_k ≥ 2 * √X`
   (by `andricaDiff_lt_primeGap_div_two_sqrt`), so `(primeGap k : ℝ) ^ 2 ≥ 4 * X`.
   Combined with Selberg's 1943 RH second-moment bound `∑_{k ∈ s} g_k^2 ≤ B`, Markov's inequality
   bounds the number of Andrica counterexamples in `s` by `B / (4 * X)` (giving `(C / 4) * (log (2X))^3`
   instead of elementary `O(√X)`!).
-/

namespace Andrica.Tasks.T13

open Andrica

/-- Analytic bridge predicate: `RiemannHypothesis` implies Cramér/CMS prime-gap bound with constant `c`
above `N₀` (`c = 22 / 25` by Carneiro–Milinovich–Soundararajan 2019). -/
def CramerGapBridge (c : ℝ) (N₀ : ℕ) : Prop :=
  RiemannHypothesis → ∀ n : ℕ, N₀ ≤ n →
    (primeGap n : ℝ) ≤ c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)

/-- **RH Logarithmic Root-Gap Collapse**: Whenever `primeGap n ≤ c * √p_n * log p_n`, the `√p_n`
factor cancels against `andricaDiff_lt_primeGap_div_two_sqrt`, yielding
`√p_{n+1} - √p_n < (c / 2) * log p_n`. -/
theorem andricaDiff_lt_of_rh_cramer_gap_task {c : ℝ} {n : ℕ}
    (hgap : (primeGap n : ℝ) ≤ c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)) :
    andricaDiff n < (c / 2) * Real.log (nthPrime n : ℝ) := by
  have hp : (0 : ℝ) < (nthPrime n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime n)
  have hsqrt_pos : 0 < Real.sqrt (nthPrime n : ℝ) := Real.sqrt_pos.mpr hp
  have hden_nonneg : 0 ≤ 2 * Real.sqrt (nthPrime n : ℝ) := by positivity
  have hdiv : (primeGap n : ℝ) / (2 * Real.sqrt (nthPrime n : ℝ)) ≤
      (c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)) /
        (2 * Real.sqrt (nthPrime n : ℝ)) :=
    div_le_div_of_nonneg_right hgap hden_nonneg
  have hsimp :
      (c * Real.sqrt (nthPrime n : ℝ) * Real.log (nthPrime n : ℝ)) /
          (2 * Real.sqrt (nthPrime n : ℝ)) =
        (c / 2) * Real.log (nthPrime n : ℝ) := by
    have hne : Real.sqrt (nthPrime n : ℝ) ≠ 0 := hsqrt_pos.ne'
    field_simp [hne]
  rw [hsimp] at hdiv
  exact lt_of_lt_of_le (andricaDiff_lt_primeGap_div_two_sqrt n) hdiv

/-- Composing `RiemannHypothesis` (proved in `lsernau/grh-lean`) with `CramerGapBridge` yields
logarithmic growth `andricaDiff n < (c / 2) * log p_n` for all `n ≥ N₀`. -/
theorem andricaDiff_lt_log_of_riemannHypothesis_task {c : ℝ} {N₀ : ℕ}
    (hRH : RiemannHypothesis) (hbridge : CramerGapBridge c N₀) {n : ℕ} (hn : N₀ ≤ n) :
    andricaDiff n < (c / 2) * Real.log (nthPrime n : ℝ) :=
  andricaDiff_lt_of_rh_cramer_gap_task (hbridge hRH n hn)

/-- Lower bound on `primeGap k ^ 2` at any hypothetical Andrica counterexample:
if `¬ AndricaAt k` and `X ≤ nthPrime k` (`0 ≤ X`), then `4 * X ≤ (primeGap k : ℝ) ^ 2`. -/
theorem four_mul_le_primeGap_sq_of_not_andricaAt_task {k : ℕ} {X : ℝ}
    (hX0 : 0 ≤ X) (hXk : X ≤ (nthPrime k : ℝ)) (hnot : ¬ AndricaAt k) :
    4 * X ≤ (primeGap k : ℝ) ^ 2 := by
  have hge : 1 ≤ andricaDiff k := by
    unfold AndricaAt at hnot
    exact not_lt.mp hnot
  have hlt : 1 < (primeGap k : ℝ) / (2 * Real.sqrt (nthPrime k : ℝ)) :=
    lt_of_le_of_lt hge (andricaDiff_lt_primeGap_div_two_sqrt k)
  have hp : (0 : ℝ) < (nthPrime k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two (two_le_nthPrime k)
  have hden_pos : 0 < 2 * Real.sqrt (nthPrime k : ℝ) := by positivity
  have h2sqrt : 2 * Real.sqrt (nthPrime k : ℝ) < (primeGap k : ℝ) := by
    simpa using (lt_div_iff₀ hden_pos).mp hlt
  have hXsqrt : 2 * Real.sqrt X ≤ (primeGap k : ℝ) := by
    have hle : Real.sqrt X ≤ Real.sqrt (nthPrime k : ℝ) := Real.sqrt_le_sqrt hXk
    linarith
  have hsqrtX_nonneg : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  nlinarith [Real.sq_sqrt hX0]

open Classical in
/-- **Selberg Second-Moment Counterexample Sparsity**: On any finite index set `s` with
`∀ k ∈ s, X ≤ nthPrime k` (`0 < X`) and second-moment bound `∑ k ∈ s, (primeGap k : ℝ)^2 ≤ M`,
at most `M / (4 * X)` indices in `s` can violate `AndricaAt` (under Selberg's RH bound
`M = C * X * (log (2X))^3`, `X` cancels to yield `(C / 4) * (log (2X))^3` polylogarithmic sparsity!). -/
theorem card_not_andricaAt_le_of_second_moment_task (s : Finset ℕ) {X M : ℝ}
    (hX : 0 < X) (hsX : ∀ k ∈ s, X ≤ (nthPrime k : ℝ))
    (hmom : (∑ k ∈ s, (primeGap k : ℝ) ^ 2) ≤ M) :
    ((Finset.filter (fun k ↦ ¬ AndricaAt k) s).card : ℝ) ≤ M / (4 * X) := by
  set t := Finset.filter (fun k ↦ ¬ AndricaAt k) s
  have h1 : (t.card : ℝ) * (4 * X) ≤ ∑ k ∈ t, (primeGap k : ℝ) ^ 2 := by
    simpa [nsmul_eq_mul] using
      Finset.card_nsmul_le_sum t (fun k ↦ (primeGap k : ℝ) ^ 2) (4 * X)
        (fun k hk ↦
          four_mul_le_primeGap_sq_of_not_andricaAt_task hX.le
            (hsX k (Finset.mem_filter.mp hk).1)
            (Finset.mem_filter.mp hk).2)
  have h2 : ∑ k ∈ t, (primeGap k : ℝ) ^ 2 ≤ ∑ k ∈ s, (primeGap k : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  exact (le_div_iff₀ (by positivity)).mpr (h1.trans (h2.trans hmom))

end Andrica.Tasks.T13
