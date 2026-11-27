import Andrica.SmoothOmegaStructure
import Andrica.MaximalSmoothDivisor

/-!
# Task `T65` — Quarter-Power Roughness Trichotomy (`Ω ≤ 3`) & Unique Interior Square Anatomy

Isolated Neon proof task (`Andrica/Tasks/T65_QuarterRoughnessTrichotomy.lean`).
Read `Andrica/ExactBuchstabEquiv.lean`, `Andrica/SmoothOmegaStructure.lean`, and
`Andrica/MaximalSmoothDivisor.lean` first!

Establishes for **every `n : ℕ`** (`n = 0, 1, 2, ...`, zero cutoff):
1. `sqrt_succ_sq_mem_and_unique_sq`: `(Nat.sqrt (nthPrime n) + 1) ^ 2` lies inside
   `counterexampleInterval n` and is the **unique** perfect square in `counterexampleInterval n`.
2. `four_le_card_divisors_of_not_andricaAt`: Under `¬ AndricaAt n`, every
   `m ∈ counterexampleInterval n` other than `(Nat.sqrt (nthPrime n) + 1) ^ 2` has at least `4`
   positive divisors (`4 ≤ m.divisors.card`).
3. `primeFactorsList_length_le_three_of_sqrt_lt_minFac`: Every `m ∈ counterexampleInterval n`
   with `Nat.sqrt (Nat.sqrt (nthPrime n) + 1) < m.minFac` has `m.primeFactorsList.length ≤ 3`
   (`Ω(m) ≤ 3`, eliminating all `Ω ≥ 4` composites!).
4. `prime_cofactor_quotient_of_sqrt_lt_minFac`: Every composite `m ∈ counterexampleInterval n`
   with `Nat.sqrt (Nat.sqrt (nthPrime n) + 1) < m.minFac` and prime divisor `q > Nat.sqrt (nthPrime n) + 1`
   is a **pure semiprime** (`(m / q).Prime`, `Ω(m) = 2`)!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T65.1 (Unique Interior Square in `counterexampleInterval n`)**:
For every `n : ℕ`, `(Nat.sqrt (nthPrime n) + 1) ^ 2` belongs to `counterexampleInterval n` and is
the unique square in `counterexampleInterval n`. -/
theorem sqrt_succ_sq_mem_and_unique_sq (n : ℕ) :
    (Nat.sqrt (nthPrime n) + 1) ^ 2 ∈ counterexampleInterval n ∧
      ∀ m ∈ counterexampleInterval n, IsSquare m → m = (Nat.sqrt (nthPrime n) + 1) ^ 2 := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hsq_le : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_lt : p < (s + 1) ^ 2 := Nat.lt_succ_sqrt' p
  have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  constructor
  · rw [counterexampleInterval, Finset.mem_Ioc]
    refine ⟨hp_lt, ?_⟩
    have hs_real : (s : ℝ) ≤ Real.sqrt (p : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast hsq_le
    have hsq_real : (((s + 1) ^ 2 : ℕ) : ℝ) ≤ (Real.sqrt (p : ℝ) + 1) ^ 2 := by
      push_cast
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      nlinarith
    exact Nat.le_floor hsq_real
  · intro m hm hsq
    rw [counterexampleInterval, Finset.mem_Ioc] at hm
    obtain ⟨k, rfl⟩ := (isSquare_iff_exists_sq m).mp hsq
    have hk_gt : s < k := by nlinarith
    have hk_lt : k < s + 2 := by nlinarith
    have hk_eq : k = s + 1 := by omega
    rw [hk_eq]

/-- **T65.2 (`τ(m) ≥ 4` on Non-Square Counterexample Elements)**:
Under `¬ AndricaAt n`, every `m ∈ counterexampleInterval n` with
`m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2` satisfies `4 ≤ m.divisors.card`. -/
theorem four_le_card_divisors_of_not_andricaAt {n m : ℕ}
    (hnot : ¬ AndricaAt n) (hm : m ∈ counterexampleInterval n)
    (hne : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    4 ≤ m.divisors.card := by
  have hm_np : ¬ m.Prime := not_prime_of_mem_counterexampleInterval hnot hm
  have hm_nsq : ¬ IsSquare m := fun hsq ↦
    hne ((sqrt_succ_sq_mem_and_unique_sq n).2 m hm hsq)
  have hmI := hm
  rw [counterexampleInterval, Finset.mem_Ioc] at hmI
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  set q := m.minFac
  have hqP : q.Prime := Nat.minFac_prime hm1
  have hqm : q ∣ m := Nat.minFac_dvd m
  set c := m / q
  have hmul : q * c = m := Nat.mul_div_cancel' hqm
  have hq2 : 2 ≤ q := hqP.two_le
  have hc_ne0 : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hm0 hmul.symm
  have hc_ne1 : c ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hmul
    exact hm_np (hmul ▸ hqP)
  have hc2 : 2 ≤ c := by
    rcases hc_eq : c with _ | _ | k
    · exact absurd hc_eq hc_ne0
    · exact absurd hc_eq hc_ne1
    · exact Nat.le_add_left 2 k
  have hq_lt_m : q < m := by nlinarith
  have hc_lt_m : c < m := by nlinarith
  have hqc_ne : q ≠ c := by
    intro hqc
    apply hm_nsq
    rw [← hmul, hqc]
    exact IsSquare.mul_self c
  have hsub : ({1, q, c, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr hm0
    · exact Nat.mem_divisors.mpr ⟨hqm, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨⟨q, by rw [mul_comm, hmul]⟩, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩
  have hcard4 : ({1, q, c, m} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact hcard4 ▸ Finset.card_le_card hsub

/-- **T65.3 (Quarter-Power Roughness `Ω(m) ≤ 3` Bound)**:
For every `n : ℕ` and `m ∈ counterexampleInterval n`, if
`Nat.sqrt (Nat.sqrt (nthPrime n) + 1) < m.minFac`, then `m.primeFactorsList.length ≤ 3`. -/
theorem primeFactorsList_length_le_three_of_sqrt_lt_minFac {n m : ℕ}
    (hm : m ∈ counterexampleInterval n)
    (hmin : Nat.sqrt (Nat.sqrt (nthPrime n) + 1) < m.minFac) :
    m.primeFactorsList.length ≤ 3 := by
  classical
  set s := Nat.sqrt (nthPrime n)
  set r := m.minFac
  have hr2_gt : s + 1 < r ^ 2 := Nat.sqrt_lt'.mp hmin
  have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  have hmI := hm
  rw [counterexampleInterval, Finset.mem_Ioc] at hmI
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  have hm_lt_r4 : m < r ^ 4 := by
    have hs2_le : s + 2 ≤ r ^ 2 := by omega
    have hpow : (s + 2) ^ 2 ≤ r ^ 4 := by nlinarith
    omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  by_contra hlt
  match hL : m.primeFactorsList with
  | [] | [_] | [_, _] | [_, _, _] => simp [hL] at hlt
  | q₁ :: q₂ :: q₃ :: q₄ :: rest =>
    have hq1_mem : q₁ ∈ m.primeFactorsList := by simp [hL]
    have hq2_mem : q₂ ∈ m.primeFactorsList := by simp [hL]
    have hq3_mem : q₃ ∈ m.primeFactorsList := by simp [hL]
    have hq4_mem : q₄ ∈ m.primeFactorsList := by simp [hL]
    have h1 : r ≤ q₁ := Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactorsList hq1_mem).two_le (hprod ▸ List.dvd_prod hq1_mem)
    have h2 : r ≤ q₂ := Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactorsList hq2_mem).two_le (hprod ▸ List.dvd_prod hq2_mem)
    have h3 : r ≤ q₃ := Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactorsList hq3_mem).two_le (hprod ▸ List.dvd_prod hq3_mem)
    have h4 : r ≤ q₄ := Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactorsList hq4_mem).two_le (hprod ▸ List.dvd_prod hq4_mem)
    have hrest : 1 ≤ rest.prod := by
      refine List.one_le_prod fun t ht ↦ ?_
      have ht_mem : t ∈ m.primeFactorsList := by simp [hL, ht]
      exact (Nat.prime_of_mem_primeFactorsList ht_mem).pos
    rw [hL, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons] at hprod
    have hle_mul : r * (r * (r * (r * 1))) ≤ q₁ * (q₂ * (q₃ * (q₄ * rest.prod))) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 (Nat.mul_le_mul h4 hrest)))
    rw [hprod] at hle_mul
    have hr4_le : r ^ 4 ≤ m := by simpa [pow_succ, mul_assoc] using hle_mul
    omega

/-- **T65.4 (Pure Semiprime Cofactors Above Quarter-Power Roughness)**:
For every `n : ℕ` and composite `m ∈ counterexampleInterval n` with
`Nat.sqrt (Nat.sqrt (nthPrime n) + 1) < m.minFac`, if `q` is a prime divisor of `m` with
`Nat.sqrt (nthPrime n) + 1 < q`, then the cofactor `m / q` is prime! -/
theorem prime_cofactor_quotient_of_sqrt_lt_minFac {n m q : ℕ}
    (hm : m ∈ counterexampleInterval n) (hm_np : ¬ m.Prime)
    (hmin : Nat.sqrt (Nat.sqrt (nthPrime n) + 1) < m.minFac)
    (hq : q.Prime) (hsq : Nat.sqrt (nthPrime n) + 1 < q) (hqm : q ∣ m) :
    (m / q).Prime := by
  set s := Nat.sqrt (nthPrime n)
  set d := m / q
  have hmI := hm
  rw [counterexampleInterval, Finset.mem_Ioc] at hmI
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  have hmul : q * d = m := Nat.mul_div_cancel' hqm
  have hd_ne0 : d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hm0 hmul.symm
  have hd_ne1 : d ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hmul
    exact hm_np (hmul ▸ hq)
  have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  have hd_le : d ≤ s + 1 := by nlinarith
  by_contra hd_np
  set p₀ := d.minFac
  have hp0P : p₀.Prime := Nat.minFac_prime hd_ne1
  have hp0d : p₀ ∣ d := Nat.minFac_dvd d
  have hp0m : p₀ ∣ m := dvd_trans hp0d ⟨q, by rw [mul_comm, hmul]⟩
  have hmin_le : m.minFac ≤ p₀ := Nat.minFac_le_of_dvd hp0P.two_le hp0m
  have hp0_sq_gt : s + 1 < p₀ ^ 2 := Nat.sqrt_lt'.mp (lt_of_lt_of_le hmin hmin_le)
  set e := d / p₀
  have hmul_d : p₀ * e = d := Nat.mul_div_cancel' hp0d
  have he_ne0 : e ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul_d
    exact hd_ne0 hmul_d.symm
  have he_ne1 : e ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hmul_d
    exact hd_np (hmul_d ▸ hp0P)
  have he2 : 2 ≤ e := by
    rcases he_eq : e with _ | _ | k
    · exact absurd he_eq he_ne0
    · exact absurd he_eq he_ne1
    · exact Nat.le_add_left 2 k
  have hp0_le_e : p₀ ≤ e := Nat.minFac_le_of_dvd he2 ⟨p₀, by rw [mul_comm, hmul_d]⟩
  have hp0_sq_le : p₀ ^ 2 ≤ d := by nlinarith
  omega

end Andrica
