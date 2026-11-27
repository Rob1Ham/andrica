import Andrica.QuarterRoughnessTrichotomy
import Andrica.UniqueCubeAndSmoothDivisorSix

/-!
# Task `T86` — Quarter-Rough Quartic Linnik Indicator `(4 - τ)(8 - τ)` & Semiprime/3-Prime Annihilation (`Gateway 3Q`)

Isolated Neon proof task (`Andrica/Tasks/T86_RoughCoreQuarticGateway.lean`).
Read `Andrica/QuarterRoughnessTrichotomy.lean` (`sqrt_succ_sq_mem_and_unique_sq`,
`primeFactorsList_length_le_three_of_sqrt_lt_minFac`), `Andrica/UniqueCubeAndSmoothDivisorSix.lean`
(`card_cube_mem_counterexampleInterval_le_one`), and `Andrica/SquarefreeShortInterval.lean` first!

Exploits the archimedean ceiling `m < (s + 2) ^ 2` via `T65.3` (`Ω(m) ≤ 3` whenever
`Nat.sqrt (s + 1) < m.minFac`) to construct the **quarter-rough quartic divisor polynomial**
`Q(m) = (4 - τ(m)) * (8 - τ(m))` (`0 / 664,579` violations; fails on `J_CRT` where `Ω(m)` can be `≥ 4`!):
1. `roughQuartic_eq_twelve_of_prime`: On every prime `q`, `(4 - τ(q)) * (8 - τ(q)) = 12`.
2. `roughQuartic_nonpos_of_composite`: On **every composite `m ∈ counterexampleInterval n`** with
   `Nat.sqrt (s + 1) < m.minFac`, `m ≠ (s + 1) ^ 2`, and `¬ (∃ k, m = k ^ 3)`, we have `Ω(m) ∈ {2, 3}`
   and `τ(m) ∈ {4, 6, 8}`, hence **`(4 - τ(m)) * (8 - τ(m)) ≤ 0`** (`= 0` on ALL semiprimes AND ALL
   squarefree `3`-almost-primes, and `= -4` on `p₁^2 * p₂`!)!
3. `andricaAt_of_roughQuartic_sum_pos` (**Endgame Gateway 3Q**): Positivity of ANY nonnegatively-weighted
   sum of `(4 - τ(m)) * (8 - τ(m))` over the `⌊√(s+1)⌋`-rough non-square non-cube core implies `AndricaAt n`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T86.1 (Quartic Divisor Indicator on Primes)**:
Every prime `q` has `q.divisors.card = 2`, so `(4 - τ(q)) * (8 - τ(q)) = 12`. -/
theorem roughQuartic_eq_twelve_of_prime {q : ℕ} (hq : q.Prime) :
    (4 - (q.divisors.card : ℤ)) * (8 - (q.divisors.card : ℤ)) = 12 := by
  have hcard : q.divisors.card = 2 := by
    rw [hq.divisors, Finset.card_pair hq.ne_one.symm]
  rw [hcard]
  norm_num

/-- **T86.2 (Exact Nonpositivity of `(4 - τ(m)) * (8 - τ(m))` on All Quarter-Rough Non-Square Non-Cube Composites)**:
For every `n : ℕ` and composite `m ∈ counterexampleInterval n` with `Nat.sqrt (s + 1) < m.minFac`,
`m ≠ (s + 1) ^ 2`, and `¬ (∃ k : ℕ, m = k ^ 3)`, we have `(4 - τ(m)) * (8 - τ(m)) ≤ 0`. -/
theorem roughQuartic_nonpos_of_composite {n m : ℕ}
    (hm : m ∈ counterexampleInterval n) (hnp : ¬ m.Prime)
    (hmin : Nat.sqrt (Nat.sqrt (nthPrime n) + 1) < m.minFac)
    (hne_sq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)
    (hne_cube : ¬ ∃ k : ℕ, m = k ^ 3) :
    (4 - (m.divisors.card : ℤ)) * (8 - (m.divisors.card : ℤ)) ≤ 0 := by
  have hmI := hm
  rw [counterexampleInterval, Finset.mem_Ioc] at hmI
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hlen_le : m.primeFactorsList.length ≤ 3 :=
    primeFactorsList_length_le_three_of_sqrt_lt_minFac hm hmin
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  have card_prime : ∀ {q : ℕ}, q.Prime → q.divisors.card = 2 := by
    intro q hq
    rw [hq.divisors, Finset.card_pair hq.ne_one.symm]
  have card_prime_sq_mul : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b →
      (a ^ 2 * b).divisors.card = 6 := by
    intro a b ha hb hab
    have hcop : (a ^ 2).Coprime b := ((Nat.coprime_primes ha hb).mpr hab).pow_left 2
    rw [hcop.card_divisors_mul, Nat.divisors_prime_pow ha 2, Finset.card_map, Finset.card_range,
      card_prime hb]
  match hL : m.primeFactorsList with
  | [] =>
    rw [hL, List.prod_nil] at hprod
    exact absurd hprod.symm hm1
  | [q] =>
    have hq_mem : q ∈ m.primeFactorsList := by simp [hL]
    have hqP : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    rw [hL, List.prod_singleton] at hprod
    exact absurd (hprod ▸ hqP) hnp
  | [q₁, q₂] =>
    have hq1_mem : q₁ ∈ m.primeFactorsList := by simp [hL]
    have hq2_mem : q₂ ∈ m.primeFactorsList := by simp [hL]
    have hq1P : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq1_mem
    have hq2P : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq2_mem
    have hm_eq : m = q₁ * q₂ := by simpa [hL] using hprod.symm
    by_cases h12 : q₁ = q₂
    · have hsq : IsSquare m := ⟨q₁, by rw [hm_eq, h12]⟩
      exact absurd ((sqrt_succ_sq_mem_and_unique_sq n).2 m hm hsq) hne_sq
    · have hcop : q₁.Coprime q₂ := (Nat.coprime_primes hq1P hq2P).mpr h12
      have hcard : m.divisors.card = 4 := by
        rw [hm_eq, hcop.card_divisors_mul, card_prime hq1P, card_prime hq2P]
      rw [hcard]
      norm_num
  | [q₁, q₂, q₃] =>
    have hq1_mem : q₁ ∈ m.primeFactorsList := by simp [hL]
    have hq2_mem : q₂ ∈ m.primeFactorsList := by simp [hL]
    have hq3_mem : q₃ ∈ m.primeFactorsList := by simp [hL]
    have hq1P : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq1_mem
    have hq2P : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq2_mem
    have hq3P : q₃.Prime := Nat.prime_of_mem_primeFactorsList hq3_mem
    have hm_eq : m = q₁ * (q₂ * q₃) := by
      simpa [hL, List.prod_cons, List.prod_nil, mul_one] using hprod.symm
    by_cases h12 : q₁ = q₂
    · by_cases h23 : q₂ = q₃
      · exfalso
        apply hne_cube
        refine ⟨q₁, ?_⟩
        rw [hm_eq, ← h23, ← h12]
        ring
      · have hm_eq' : m = q₁ ^ 2 * q₃ := by rw [hm_eq, h12]; ring
        have hcard : m.divisors.card = 6 := by
          rw [hm_eq']
          exact card_prime_sq_mul hq1P hq3P (h12 ▸ h23)
        rw [hcard]
        norm_num
    · by_cases h13 : q₁ = q₃
      · have hm_eq' : m = q₁ ^ 2 * q₂ := by rw [hm_eq, h13]; ring
        have hcard : m.divisors.card = 6 := by
          rw [hm_eq']
          exact card_prime_sq_mul hq1P hq2P h12
        rw [hcard]
        norm_num
      · by_cases h23 : q₂ = q₃
        · have hm_eq' : m = q₂ ^ 2 * q₁ := by rw [hm_eq, h23]; ring
          have hcard : m.divisors.card = 6 := by
            rw [hm_eq']
            exact card_prime_sq_mul hq2P hq1P (Ne.symm h12)
          rw [hcard]
          norm_num
        · have hcop12 : q₁.Coprime q₂ := (Nat.coprime_primes hq1P hq2P).mpr h12
          have hcop13 : q₁.Coprime q₃ := (Nat.coprime_primes hq1P hq3P).mpr h13
          have hcop23 : q₂.Coprime q₃ := (Nat.coprime_primes hq2P hq3P).mpr h23
          have hcop1_23 : q₁.Coprime (q₂ * q₃) := hcop12.mul_right hcop13
          have hcard : m.divisors.card = 8 := by
            rw [hm_eq, hcop1_23.card_divisors_mul, hcop23.card_divisors_mul,
              card_prime hq1P, card_prime hq2P, card_prime hq3P]
          rw [hcard]
          norm_num
  | _ :: _ :: _ :: _ :: _ =>
    rw [hL] at hlen_le
    simp at hlen_le
    omega

open Classical in
/-- **T86.3 (Endgame Gateway 3Q — Quarter-Rough Semiprime & 3-Prime Annihilating Gateway)**:
For every `n : ℕ` and any nonnegative weight `w : ℕ → ℝ` (`∀ m, 0 ≤ w m`), if the weighted sum of
`(4 - τ(m)) * (8 - τ(m))` over `m ∈ counterexampleInterval n` with `Nat.sqrt (s + 1) < m.minFac`,
`m ≠ (s + 1) ^ 2`, and `¬ IsCube m` is strictly positive, then `AndricaAt n` holds! -/
theorem andricaAt_of_roughQuartic_sum_pos {n : ℕ} (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m)
    (hpos :
      0 < ∑ m ∈ (counterexampleInterval n).filter
            (fun m ↦ Nat.sqrt (Nat.sqrt (nthPrime n) + 1) < m.minFac ∧
              m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 ∧
              m ≠ (Nat.sqrt (nthPrime n)) ^ 3 ∧
              ∀ k ∈ Finset.Icc 1 (Nat.sqrt (nthPrime n) + 1), m ≠ k ^ 3),
          (((4 - (m.divisors.card : ℤ)) * (8 - (m.divisors.card : ℤ)) : ℤ) : ℝ) * w m) :
    AndricaAt n := by
  by_contra hnot
  refine not_le_of_gt hpos (Finset.sum_nonpos fun m hm ↦ ?_)
  simp only [Finset.mem_filter] at hm
  rcases hm with ⟨hmI, hmin, hne_sq, _, hne_Icc⟩
  have hnp : ¬ m.Prime := not_prime_of_mem_counterexampleInterval hnot hmI
  have hne_cube : ¬ ∃ k : ℕ, m = k ^ 3 := by
    rintro ⟨k, rfl⟩
    have hmI' := hmI
    rw [counterexampleInterval, Finset.mem_Ioc] at hmI'
    have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
    have hU_lt : counterexampleUpper n < (Nat.sqrt (nthPrime n) + 2) ^ 2 :=
      counterexampleUpper_lt_sqrt_add_two_sq n
    have hk1 : 1 ≤ k := by
      by_contra hlt
      have hk0 : k = 0 := by omega
      rw [hk0] at hmI'
      omega
    have hk_le : k ≤ Nat.sqrt (nthPrime n) + 1 := by
      by_contra hgt
      have hs2_le : Nat.sqrt (nthPrime n) + 2 ≤ k := by omega
      have hpow_le : (Nat.sqrt (nthPrime n) + 2) ^ 3 ≤ k ^ 3 :=
        Nat.pow_le_pow_left hs2_le 3
      have hsq_le_cube : (Nat.sqrt (nthPrime n) + 2) ^ 2 ≤ (Nat.sqrt (nthPrime n) + 2) ^ 3 := by
        nlinarith
      omega
    exact hne_Icc k (Finset.mem_Icc.mpr ⟨hk1, hk_le⟩) rfl
  have hq_int : (4 - (m.divisors.card : ℤ)) * (8 - (m.divisors.card : ℤ)) ≤ 0 :=
    roughQuartic_nonpos_of_composite hmI hnp hmin hne_sq hne_cube
  have hq_real :
      (((4 - (m.divisors.card : ℤ)) * (8 - (m.divisors.card : ℤ)) : ℤ) : ℝ) ≤ 0 :=
    Int.cast_nonpos.mpr hq_int
  exact mul_nonpos_of_nonpos_of_nonneg hq_real (hw m)

end Andrica
