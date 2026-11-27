import Andrica.Equivalences
import Andrica.Verified
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Task T09 (Track D): Explicit Chebyshev `θ` Short-Interval Error Bridges to Andrica

**Assigned File**: `Andrica/Tasks/T09_ChebyshevThetaBridge.lean`
**KB References**:
- `research/mathlib_kb/02_bertrand_chebyshev_pnt.md` (`Chebyshev.exists_prime_of_theta_lt`)
- `Andrica/Equivalences.lean` (`andricaAt_iff_exists_prime_lt_sq`)
- `Andrica/Verified.lean` (`andricaAt_of_nthPrime_lt_100000`)

Prove all 3 theorems below with zero `sorry`s, keeping their signatures unchanged:
1. `andricaAt_of_theta_lt_task`: Apply `Chebyshev.exists_prime_of_theta_lt hθ` to obtain a prime `q`
   with `(nthPrime n : ℝ) < (q : ℝ)` and `(q : ℝ) ≤ p_n + 2 * √p_n < (√p_n + 1)^2` (`add_sq`, `Real.sq_sqrt`),
   then conclude via `(andricaAt_iff_exists_prime_lt_sq n).mpr`.
2. `andricaAt_of_abs_theta_sub_le_task`: Use `abs_le.mp h1` and `abs_le.mp h2` + `linarith` to deduce
   `Chebyshev.theta (nthPrime n : ℝ) < Chebyshev.theta ((nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ))`,
   then apply `andricaAt_of_theta_lt_task`.
3. `andrica_of_theta_error_half_sqrt_100k_task`: Split on `nthPrime n < 100000`
   (`andricaAt_of_nthPrime_lt_100000`) vs `100000 ≤ nthPrime n`. In the large case, let `p = (nthPrime n : ℝ)`.
   Note `100000 ≤ p` and `100000 ≤ p + 2 * √p`. Also `p + 2 * √p < p + 2 * √p + 1 = (√p + 1)^2`, so
   `√(p + 2 * √p) < √p + 1` (`Real.sqrt_lt'`). Since `1 < √p` (indeed `p ≥ 100000 > 1`),
   `√p / 2 + √(p + 2 * √p) / 2 < √p + 1 / 2 < 2 * √p`, and apply `andricaAt_of_abs_theta_sub_le_task`!
-/

namespace Andrica.Tasks.T09

open Andrica

/-- Strict increase of Chebyshev's `θ` across `(p_n, p_n + 2√p_n]` implies `AndricaAt n`. -/
theorem andricaAt_of_theta_lt_task {n : ℕ}
    (hθ : Chebyshev.theta (nthPrime n : ℝ) <
      Chebyshev.theta ((nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ))) :
    AndricaAt n := by
  obtain ⟨q, hq, hgt, hle⟩ := Chebyshev.exists_prime_of_theta_lt hθ
  have hlt_q : nthPrime n < q := Nat.cast_lt.mp hgt
  have hsq : (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 =
      (nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ) + 1 := by
    rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hq_sq : (q : ℝ) < (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 := by linarith
  exact (andricaAt_iff_exists_prime_lt_sq n).mpr ⟨q, hq, hlt_q, hq_sq⟩

/-- Pointwise Chebyshev error bound `|θ x - x| ≤ E x` implies `AndricaAt n` whenever
`E(p_n) + E(p_n + 2√p_n) < 2√p_n`. -/
theorem andricaAt_of_abs_theta_sub_le_task {n : ℕ} {E : ℝ → ℝ}
    (h1 : |Chebyshev.theta (nthPrime n : ℝ) - (nthPrime n : ℝ)| ≤ E (nthPrime n : ℝ))
    (h2 : |Chebyshev.theta ((nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ)) -
            ((nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ))| ≤
          E ((nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ)))
    (hsum : E (nthPrime n : ℝ) + E ((nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ)) <
      2 * Real.sqrt (nthPrime n : ℝ)) :
    AndricaAt n := by
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hθ : Chebyshev.theta (nthPrime n : ℝ) <
      Chebyshev.theta ((nthPrime n : ℝ) + 2 * Real.sqrt (nthPrime n : ℝ)) := by
    linarith
  exact andricaAt_of_theta_lt_task hθ

/-- Combining our kernel-verified `100,000` sparse prime ladder with the explicit Chebyshev error
hypothesis `∀ x ≥ 100000, |θ x - x| ≤ √x / 2` yields the full `AndricaConjecture`. -/
theorem andrica_of_theta_error_half_sqrt_100k_task
    (herr : ∀ x : ℝ, 100000 ≤ x → |Chebyshev.theta x - x| ≤ Real.sqrt x / 2) :
    AndricaConjecture := by
  intro n
  rcases lt_or_ge (nthPrime n) 100000 with hlt | hge
  · exact andricaAt_of_nthPrime_lt_100000 hlt
  · set p : ℝ := (nthPrime n : ℝ)
    have hp_ge : (100000 : ℝ) ≤ p := by simpa [p] using (Nat.cast_le (α := ℝ)).mpr hge
    have hsqrt_nonneg : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
    have hp2_ge : (100000 : ℝ) ≤ p + 2 * Real.sqrt p := by linarith
    refine andricaAt_of_abs_theta_sub_le_task (E := fun x ↦ Real.sqrt x / 2)
      (herr p hp_ge) (herr (p + 2 * Real.sqrt p) hp2_ge) ?_
    have hsq : (Real.sqrt p + 1) ^ 2 = p + 2 * Real.sqrt p + 1 := by
      rw [add_sq, Real.sq_sqrt (by linarith)]
      ring
    have hsqrt_lt : Real.sqrt (p + 2 * Real.sqrt p) < Real.sqrt p + 1 :=
      (Real.sqrt_lt' (by positivity)).mpr (by linarith)
    have h1_lt_sqrt : 1 < Real.sqrt p :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    linarith

end Andrica.Tasks.T09
