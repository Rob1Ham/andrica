import Andrica.Equivalences
import Andrica.Verified
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Task T10 (Track D): Sub-1/2 Power-Gap Bound + Finite Sparse Ladder Implies Andrica

**Assigned File**: `Andrica/Tasks/T10_PowerGapBridge.lean`
**KB Reference**: `research/mathlib_kb/06_oppermann_rpow_primorial.md`

Key hints (`06_oppermann_rpow_primorial.md`):
1. Let `p := (nthPrime n : ℝ)`. From `two_le_nthPrime n`, `2 ≤ p`, so `0 < p` and `0 ≤ p`.
2. Let `δ := (1 / 2 : ℝ) - θ`, so `0 < δ` (`linarith`).
3. Apply `(Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) (by linarith : 0 < δ)).mp hthresh`
   to deduce `C / 2 < p ^ ((1 / 2 : ℝ) - θ)`.
4. Rewrite `Real.rpow_sub (by positivity : 0 < p) (1 / 2) θ` and `← Real.sqrt_eq_rpow p` to get
   `C / 2 < Real.sqrt p / p ^ θ`. Since `0 < p ^ θ` (`Real.rpow_pos_of_pos`), multiply out (`lt_div_iff₀`)
   to get `C * p ^ θ < 2 * Real.sqrt p`, hence `(primeGap n : ℝ) < 2 * Real.sqrt p`.
5. Since `1 ≤ primeGap n` (`one_le_primeGap n`), `((primeGap n - 1 : ℕ) : ℝ) = (primeGap n : ℝ) - 1 < 2 * Real.sqrt p`.
   Square both nonnegative sides (`nlinarith` with `Real.sq_sqrt (Nat.cast_nonneg _)`) to get
   `(((primeGap n - 1) ^ 2 : ℕ) : ℝ) < ((4 * nthPrime n : ℕ) : ℝ)`, cast to `ℕ` (`Nat.cast_lt.mp`),
   and conclude `AndricaAt n` via `(andricaAt_iff_gap_sq n).mpr`!
-/

namespace Andrica.Tasks.T10

open Andrica

/-- Above the explicit threshold `(C / 2) ^ (1 / (1/2 - θ))`, any sub-`1/2` power bound
`primeGap n ≤ C * p_n^θ` implies `AndricaAt n`. -/
theorem andricaAt_of_power_gap_above_threshold_task {C θ : ℝ} {n : ℕ}
    (hC : 0 < C) (hθ0 : 0 ≤ θ) (hθhalf : θ < 1 / 2)
    (hgap : (primeGap n : ℝ) ≤ C * (nthPrime n : ℝ) ^ θ)
    (hthresh : (C / 2) ^ (((1 / 2 : ℝ) - θ)⁻¹) < (nthPrime n : ℝ)) :
    AndricaAt n := by
  have hp2 : (2 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast two_le_nthPrime n
  have hp : (0 : ℝ) < (nthPrime n : ℝ) := by linarith
  have hδ : (0 : ℝ) < (1 / 2 : ℝ) - θ := by linarith
  have h1 : C / 2 < (nthPrime n : ℝ) ^ ((1 / 2 : ℝ) - θ) :=
    (Real.rpow_inv_lt_iff_of_pos (by positivity) hp.le hδ).mp hthresh
  rw [Real.rpow_sub hp (1 / 2) θ, ← Real.sqrt_eq_rpow] at h1
  have hpow_pos : 0 < (nthPrime n : ℝ) ^ θ := Real.rpow_pos_of_pos hp θ
  have h2 : C / 2 * (nthPrime n : ℝ) ^ θ < Real.sqrt (nthPrime n : ℝ) :=
    (lt_div_iff₀ hpow_pos).mp h1
  have hgap_lt : (primeGap n : ℝ) < 2 * Real.sqrt (nthPrime n : ℝ) := by linarith
  have hden_pos : 0 < 2 * Real.sqrt (nthPrime n : ℝ) := by positivity
  have hdiv_lt : (primeGap n : ℝ) / (2 * Real.sqrt (nthPrime n : ℝ)) < 1 :=
    (div_lt_one hden_pos).mpr hgap_lt
  exact lt_trans (andricaDiff_lt_primeGap_div_two_sqrt n) hdiv_lt

/-- Combining any sub-`1/2` power-gap bound above `B` with a finite certificate below `B` yields
the full `AndricaConjecture`. -/
theorem andrica_of_power_gap_and_ladder_task {C θ : ℝ} {B : ℕ}
    (hC : 0 < C) (hθ0 : 0 ≤ θ) (hθhalf : θ < 1 / 2)
    (hgap : ∀ n : ℕ, (primeGap n : ℝ) ≤ C * (nthPrime n : ℝ) ^ θ)
    (hB : (C / 2) ^ (((1 / 2 : ℝ) - θ)⁻¹) < (B : ℝ))
    (hladder : ∀ n : ℕ, nthPrime n < B → AndricaAt n) :
    AndricaConjecture := by
  intro n
  rcases lt_or_ge (nthPrime n) B with hlt | hge
  · exact hladder n hlt
  · have hBle : (B : ℝ) ≤ (nthPrime n : ℝ) := Nat.cast_le.mpr hge
    exact andricaAt_of_power_gap_above_threshold_task hC hθ0 hθhalf (hgap n) (lt_of_lt_of_le hB hBle)

/-- Concrete specialization using our kernel-proved `100,000` sparse prime ladder. -/
theorem andrica_of_power_gap_100k_task {C θ : ℝ}
    (hC : 0 < C) (hθ0 : 0 ≤ θ) (hθhalf : θ < 1 / 2)
    (hgap : ∀ n : ℕ, (primeGap n : ℝ) ≤ C * (nthPrime n : ℝ) ^ θ)
    (hB : (C / 2) ^ (((1 / 2 : ℝ) - θ)⁻¹) < 100000) :
    AndricaConjecture :=
  andrica_of_power_gap_and_ladder_task (B := 100000) hC hθ0 hθhalf hgap (by norm_num; exact hB)
    (fun _ hn => andricaAt_of_nthPrime_lt_100000 hn)

end Andrica.Tasks.T10
