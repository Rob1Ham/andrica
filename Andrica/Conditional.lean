import Andrica.Equivalences
import Andrica.Ladder
import Andrica.Verified
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Track D — Endgame Reduction Gateways to Full `AndricaConjecture`

Establishes exact sufficient target theorems each of which immediately closes `AndricaConjecture`
(`∀ n, AndricaAt n`):
1. **Oppermann's Interval Property** (`andrica_of_oppermann`, via discrete `ℕ` square-interval bounds + `100k` ladder).
2. **Short-Interval Chebyshev `θ` Growth Bridges** (`andricaAt_of_theta_lt`,
   `andricaAt_of_abs_theta_sub_le`, and `andrica_of_theta_error_half_sqrt_100k`).
   *Note*: Global pointwise `|θ x - x| ≤ C * √x` (`T09`) is refuted by Littlewood's 1914
   `Ω±(√x log log log x)` theorem; Endgame attacks on `AndricaConjecture` should target the
   **differenced short-interval criterion** (`andricaAt_of_theta_lt` and the exact `↔` equivalence
   in `Andrica.ZeroCancellation`), where slow Littlewood waves cancel across `(p_n, p_n + 2√p_n + 1]`.
3. **Sub-`1/2` Power-Gap Bounds + Finite Sparse Ladder** (`andricaAt_of_power_gap_above_threshold`,
   `andrica_of_power_gap_and_ladder`, and `andrica_of_power_gap_100k`): breaking the `1/2` prime-gap
   exponent to any effective `θ < 1 / 2` above a sparse-ladder threshold `B` closes `AndricaConjecture`.
-/

namespace Andrica

/-! ### 1. Oppermann's Conjecture Reduction (`T08`) -/

/-- **Oppermann's Conjecture** (1882): For every integer `m ≥ 2`, there is at least one prime in
`(m^2, m(m+1))` and at least one prime in `(m(m+1), (m+1)^2)`. -/
def OppermannConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∃ p : ℕ, Nat.Prime p ∧ m ^ 2 < p ∧ p < m * (m + 1)) ∧
    (∃ q : ℕ, Nat.Prime q ∧ m * (m + 1) < q ∧ q < (m + 1) ^ 2)

/-- **T08 (Track D)**: Oppermann's conjecture implies `AndricaConjecture`. -/
theorem andrica_of_oppermann (hOpp : OppermannConjecture) : AndricaConjecture := by
  intro n
  by_cases hlt : nthPrime n < 5
  · exact andricaAt_of_nthPrime_lt_100000 (by omega)
  · have h5 : 5 ≤ nthPrime n := by omega
    set m := Nat.sqrt (nthPrime n)
    have hm : 2 ≤ m := Nat.le_sqrt'.mpr (by omega)
    have hmsq : m ^ 2 ≤ nthPrime n := Nat.sqrt_le' (nthPrime n)
    have hmsucc : nthPrime n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' (nthPrime n)
    have hp : Nat.Prime (nthPrime n) := nthPrime_prime n
    have hne_sq : nthPrime n ≠ m ^ 2 := by
      intro h
      rw [h, sq] at hp
      exact Nat.not_prime_mul (by omega) (by omega) hp
    have hne_mul : nthPrime n ≠ m * (m + 1) := by
      intro h
      rw [h] at hp
      exact Nat.not_prime_mul (by omega) (by omega) hp
    rcases lt_or_gt_of_ne hne_mul with hlt_mul | hgt_mul
    · obtain ⟨q, hq, hq1, hq2⟩ := (hOpp m hm).2
      have hsq1 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      have hsub : q - nthPrime n - 1 ≤ 2 * m - 2 := by omega
      have hstep : (q - nthPrime n - 1) ^ 2 < 4 * nthPrime n := by
        have h1 : (q - nthPrime n - 1) ^ 2 ≤ (2 * m - 2) ^ 2 := Nat.pow_le_pow_left hsub 2
        have h2m : 2 ≤ 2 * m := by omega
        have h2 : (2 * m - 2) ^ 2 < 4 * (m ^ 2 + 1) := by
          zify [h2m]
          nlinarith
        omega
      exact andricaAt_of_prime_ladder_step hq le_rfl (by omega) hstep
    · obtain ⟨q, hq, hq1, hq2⟩ := (hOpp (m + 1) (by omega)).1
      have hmul1 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * m + 2 := by ring
      have hsub : q - nthPrime n - 1 ≤ 2 * m - 1 := by omega
      have hstep : (q - nthPrime n - 1) ^ 2 < 4 * nthPrime n := by
        have h1 : (q - nthPrime n - 1) ^ 2 ≤ (2 * m - 1) ^ 2 := Nat.pow_le_pow_left hsub 2
        have h2m : 1 ≤ 2 * m := by omega
        have h2 : (2 * m - 1) ^ 2 < 4 * (m * (m + 1) + 1) := by
          zify [h2m]
          nlinarith
        omega
      exact andricaAt_of_prime_ladder_step hq le_rfl (by omega) hstep

/-! ### 2. Explicit Chebyshev `θ` Short-Interval Error Bridges (`T09`) -/

/-- Strict increase of Chebyshev's `θ` across `(p_n, p_n + 2√p_n]` implies `AndricaAt n`. -/
theorem andricaAt_of_theta_lt {n : ℕ}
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
theorem andricaAt_of_abs_theta_sub_le {n : ℕ} {E : ℝ → ℝ}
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
  exact andricaAt_of_theta_lt hθ

/-- **T09 (Track D)**: Combining our kernel-verified `100,000` sparse prime ladder with the explicit
Chebyshev error hypothesis `∀ x ≥ 100000, |θ x - x| ≤ √x / 2` yields `AndricaConjecture`. -/
theorem andrica_of_theta_error_half_sqrt_100k
    (herr : ∀ x : ℝ, 100000 ≤ x → |Chebyshev.theta x - x| ≤ Real.sqrt x / 2) :
    AndricaConjecture := by
  intro n
  rcases lt_or_ge (nthPrime n) 100000 with hlt | hge
  · exact andricaAt_of_nthPrime_lt_100000 hlt
  · set p : ℝ := (nthPrime n : ℝ)
    have hp_ge : (100000 : ℝ) ≤ p := by simpa [p] using (Nat.cast_le (α := ℝ)).mpr hge
    have hsqrt_nonneg : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
    have hp2_ge : (100000 : ℝ) ≤ p + 2 * Real.sqrt p := by linarith
    refine andricaAt_of_abs_theta_sub_le (E := fun x ↦ Real.sqrt x / 2)
      (herr p hp_ge) (herr (p + 2 * Real.sqrt p) hp2_ge) ?_
    have hsq : (Real.sqrt p + 1) ^ 2 = p + 2 * Real.sqrt p + 1 := by
      rw [add_sq, Real.sq_sqrt (by linarith)]
      ring
    have hsqrt_lt : Real.sqrt (p + 2 * Real.sqrt p) < Real.sqrt p + 1 :=
      (Real.sqrt_lt' (by positivity)).mpr (by linarith)
    have h1_lt_sqrt : 1 < Real.sqrt p :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    linarith

/-! ### 3. Sub-`1/2` Power-Gap + Finite Sparse Ladder Bridges (`T10`, Golfed: no `0 ≤ θ` needed) -/

/-- Above the explicit threshold `(C / 2) ^ (1 / (1/2 - θ))`, any sub-`1/2` power bound
`primeGap n ≤ C * p_n^θ` (`θ < 1 / 2`) implies `AndricaAt n`. -/
theorem andricaAt_of_power_gap_above_threshold {C θ : ℝ} {n : ℕ}
    (hC : 0 < C) (hθhalf : θ < 1 / 2)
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

/-- **T10 (Track D)**: Combining any sub-`1/2` power-gap bound above `B` with a finite certificate
below `B` yields the full `AndricaConjecture`. -/
theorem andrica_of_power_gap_and_ladder {C θ : ℝ} {B : ℕ}
    (hC : 0 < C) (hθhalf : θ < 1 / 2)
    (hgap : ∀ n : ℕ, (primeGap n : ℝ) ≤ C * (nthPrime n : ℝ) ^ θ)
    (hB : (C / 2) ^ (((1 / 2 : ℝ) - θ)⁻¹) < (B : ℝ))
    (hladder : ∀ n : ℕ, nthPrime n < B → AndricaAt n) :
    AndricaConjecture := by
  intro n
  rcases lt_or_ge (nthPrime n) B with hlt | hge
  · exact hladder n hlt
  · have hBle : (B : ℝ) ≤ (nthPrime n : ℝ) := Nat.cast_le.mpr hge
    exact andricaAt_of_power_gap_above_threshold hC hθhalf (hgap n) (lt_of_lt_of_le hB hBle)

/-- Concrete specialization using our kernel-proved `100,000` sparse prime ladder. -/
theorem andrica_of_power_gap_100k {C θ : ℝ}
    (hC : 0 < C) (hθhalf : θ < 1 / 2)
    (hgap : ∀ n : ℕ, (primeGap n : ℝ) ≤ C * (nthPrime n : ℝ) ^ θ)
    (hB : (C / 2) ^ (((1 / 2 : ℝ) - θ)⁻¹) < 100000) :
    AndricaConjecture :=
  andrica_of_power_gap_and_ladder (B := 100000) hC hθhalf hgap (by norm_num; exact hB)
    (fun _ hn => andricaAt_of_nthPrime_lt_100000 hn)

end Andrica
