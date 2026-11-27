import Andrica.MaximalSmoothDivisor
import Andrica.UpperOctaveMultiplicity
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Task `T77` — Empty Forbidden Smooth-Part Zone `(s + 1, p_n]` & Exact `maxSmoothDiv` Prime-Quotient Dichotomy

Isolated Neon proof task (`Andrica/Tasks/T77_SmoothPartForbiddenGap.lean`).
Read `Andrica/ExactBuchstabEquiv.lean` (`T49.1`–`T49.2`) and `Andrica/MaximalSmoothDivisor.lean` (`T55`) first!

Isolates the exact `p_n < (s + 1) ^ 2` smooth-part invariants violated by the `s₀ = 42` CRT witness `x_CRT`:
1. `smoothPart_le_or_eq_self`: For **every `n : ℕ`** and **every `m ∈ counterexampleInterval n`**,
   `smoothPart n m ≤ ⌊√p_n⌋ + 1 ∨ smoothPart n m = m` — the entire interval `(⌊√p_n⌋ + 1, p_n]` is an
   **empty forbidden zone** for the `(⌊√p_n⌋ + 1)`-smooth part of `m`!
2. `not_mem_andricaSmoothSet_iff_prime_div_maxSmoothDiv`: For **every `n : ℕ`** and
   `m ∈ counterexampleInterval n`, `m ∉ andricaSmoothSet n` holds **if and only if**
   `m / maxSmoothDiv n m` is prime and `⌊√p_n⌋ + 1 < m / maxSmoothDiv n m`!
3. `not_prime_div_maxSmoothDiv_of_mem_smooth`: For **every `n : ℕ`** and
   `m ∈ andricaSmoothSet n \ {s * (s + 1), (s + 1) ^ 2}`, `m / maxSmoothDiv n m` is **never** prime!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- The `(Nat.sqrt (nthPrime n) + 1)`-smooth part `∏_{q ≤ s + 1} q ^ v_q(m)` of `m`. -/
noncomputable def smoothPart (n m : ℕ) : ℕ :=
  ∏ q ∈ Nat.primesLE (Nat.sqrt (nthPrime n) + 1), q ^ (m.factorization q)

/-- **T77.1 (Empty Forbidden Smooth-Part Zone `(s + 1, p_n]`)**:
For every `n : ℕ` and `m ∈ counterexampleInterval n`, either `smoothPart n m ≤ Nat.sqrt (nthPrime n) + 1`
or `smoothPart n m = m`. -/
theorem smoothPart_le_or_eq_self {n m : ℕ} (hm : m ∈ counterexampleInterval n) :
    smoothPart n m ≤ Nat.sqrt (nthPrime n) + 1 ∨ smoothPart n m = m := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hmI := Finset.mem_Ioc.mp hm
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  have hprod_self : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) = m := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors (fun q e ↦ q ^ e)]
    exact Nat.prod_factorization_pow_eq_self hm0
  set A := m.primeFactors.filter (· ≤ s + 1)
  set C := ∏ q ∈ m.primeFactors.filter (fun q ↦ ¬ q ≤ s + 1), q ^ (m.factorization q)
  have hA_eq : ∏ q ∈ A, q ^ (m.factorization q) = smoothPart n m := by
    unfold smoothPart
    refine Finset.prod_subset ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq
      exact Nat.mem_primesLE.mpr ⟨hq.2, Nat.prime_of_mem_primeFactors hq.1⟩
    · intro q hq hqn
      rw [Nat.mem_primesLE] at hq
      rw [Finset.mem_filter, not_and] at hqn
      have hq_not_mem : q ∉ m.primeFactors := fun hmem ↦ hqn hmem hq.1
      have hfac0 : m.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hq_not_mem
      rw [hfac0, pow_zero]
  have hm_eq : smoothPart n m * C = m := by
    have hsplit : (∏ q ∈ A, q ^ (m.factorization q)) * C = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) :=
      Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ≤ s + 1)
        (fun q ↦ q ^ (m.factorization q))
    rw [hA_eq, hprod_self] at hsplit
    exact hsplit
  by_cases hC1 : C = 1
  · right
    rw [hC1, mul_one] at hm_eq
    exact hm_eq
  · left
    set r := C.minFac
    have hrP : r.Prime := Nat.minFac_prime hC1
    have hrC : r ∣ C := Nat.minFac_dvd C
    obtain ⟨q, hq, hr_dvd_pow⟩ :=
      (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hrP) (fun q ↦ q ^ (m.factorization q))).mp hrC
    rw [Finset.mem_filter] at hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq.1
    have hr_dvd_q : r ∣ q := hrP.dvd_of_dvd_pow hr_dvd_pow
    have hr_eq_q : r = q := (Nat.prime_dvd_prime_iff_eq hrP hqP).mp hr_dvd_q
    have hsr : s + 1 < r := by
      rw [hr_eq_q]
      omega
    have hC_ne0 : C ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hm_eq
      exact hm0 hm_eq.symm
    have hr_le_C : r ≤ C := Nat.le_of_dvd (Nat.pos_of_ne_zero hC_ne0) hrC
    have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
    have hm_lt : m < (s + 2) ^ 2 := lt_of_le_of_lt hmI.2 hU_lt
    nlinarith

/-- **T77.2 (Exact `maxSmoothDiv` Prime-Quotient Dichotomy on `counterexampleInterval n`)**:
For every `n : ℕ` and `m ∈ counterexampleInterval n`, `m ∉ andricaSmoothSet n` if and only if
`m / maxSmoothDiv n m` is a prime strictly greater than `Nat.sqrt (nthPrime n) + 1`. -/
theorem not_mem_andricaSmoothSet_iff_prime_div_maxSmoothDiv {n m : ℕ}
    (hm : m ∈ counterexampleInterval n) :
    m ∉ andricaSmoothSet n ↔
      (m / maxSmoothDiv n m).Prime ∧ Nat.sqrt (nthPrime n) + 1 < m / maxSmoothDiv n m := by
  classical
  set s := Nat.sqrt (nthPrime n)
  have hmI := Finset.mem_Ioc.mp hm
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  obtain ⟨hd_dvd, hd_pos, hd_le, hd_max⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
  set d := maxSmoothDiv n m
  set c := m / d
  have hmul : d * c = m := Nat.mul_div_cancel' hd_dvd
  constructor
  · intro hns
    obtain ⟨q, ⟨hqP, hsq, hqm⟩, _⟩ := existsUnique_large_prime_dvd_of_not_smooth hm hns
    set d₀ := m / q
    have hmul₀ : d₀ * q = m := Nat.div_mul_cancel hqm
    have hd₀_dvd : d₀ ∣ m := ⟨q, hmul₀.symm⟩
    have hd₀_ne0 : d₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul₀
      omega
    have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
    have hm_lt : m < (s + 2) ^ 2 := lt_of_le_of_lt hmI.2 hU_lt
    have hd₀_le : d₀ ≤ s + 1 := by nlinarith
    have hd₀_le_d : d₀ ≤ d := hd_max d₀ hd₀_dvd hd₀_le
    have hq_ndvd_d : ¬ q ∣ d := by
      intro hqd
      have hq_le_d : q ≤ d := Nat.le_of_dvd hd_pos hqd
      omega
    have hcop : Nat.Coprime d q := (hqP.coprime_iff_not_dvd.mpr hq_ndvd_d).symm
    have hd_dvd_d₀ : d ∣ d₀ := hcop.dvd_of_dvd_mul_right (hmul₀ ▸ hd_dvd)
    have hd_le_d₀ : d ≤ d₀ := Nat.le_of_dvd (Nat.pos_of_ne_zero hd₀_ne0) hd_dvd_d₀
    have hd_eq : d = d₀ := le_antisymm hd_le_d₀ hd₀_le_d
    have hc_eq_q : c = q := by
      apply Nat.mul_left_cancel hd_pos
      rw [hmul, hd_eq, hmul₀]
    rw [hc_eq_q]
    exact ⟨hqP, hsq⟩
  · rintro ⟨hcP, hsc⟩ hmem
    rw [andricaSmoothSet, Finset.mem_filter] at hmem
    have hc_dvd : c ∣ m := ⟨d, by rw [← hmul, mul_comm]⟩
    have hc_le : c ≤ s + 1 := hmem.2 c hcP hc_dvd
    omega

/-- **T77.3 (Non-Primality of `m / maxSmoothDiv n m` on `andricaSmoothSet n \ {s(s+1), (s+1)^2}`)**:
For every `n : ℕ` and `m ∈ andricaSmoothSet n`, outside `{s * (s + 1), (s + 1) ^ 2}` the quotient
`m / maxSmoothDiv n m` is never prime. -/
theorem not_prime_div_maxSmoothDiv_of_mem_smooth {n m : ℕ}
    (hm : m ∈ andricaSmoothSet n)
    (hne1 : m ≠ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1))
    (hne2 : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    ¬ (m / maxSmoothDiv n m).Prime := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  set d := maxSmoothDiv n m
  set c := m / d
  obtain ⟨_, hd_le, _, hminFac_le, _⟩ := gt_sqrt_succ_lt_maxSmoothDiv_mul_minFac hm
  have hd_le' : d ≤ s + 1 := hd_le
  have hminFac_le' : c.minFac ≤ s + 1 := hminFac_le
  have hmI : m ∈ counterexampleInterval n := (Finset.mem_filter.mp hm).1
  have hpm : p < m := (Finset.mem_Ioc.mp hmI).1
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  obtain ⟨hd_dvd, _, _, hd_max⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
  have hmul : d * c = m := Nat.mul_div_cancel' hd_dvd
  have hc_dvd : c ∣ m := ⟨d, by rw [← hmul, mul_comm]⟩
  intro hcP
  have hc_le_s1 : c ≤ s + 1 := by
    rw [← hcP.minFac_eq]
    exact hminFac_le'
  have hc_le_d : c ≤ d := hd_max c hc_dvd hc_le_s1
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hm_gt : s ^ 2 < d * c := by omega
  rcases le_or_gt d s with hd_le_s | hs_lt_d
  · have hmul_le : d * c ≤ s ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hd_le_s (le_trans hc_le_d hd_le_s)
    omega
  · have hd_eq : d = s + 1 := by omega
    rcases lt_trichotomy c s with hc_lt_s | hc_eq_s | hs_lt_c
    · have h1 : (s + 1) * (c + 1) ≤ (s + 1) * s := Nat.mul_le_mul_left (s + 1) hc_lt_s
      rw [hd_eq] at hm_gt
      nlinarith
    · apply hne1
      rw [← hmul, hd_eq, hc_eq_s, mul_comm]
    · have hc_eq : c = s + 1 := by omega
      apply hne2
      rw [← hmul, hd_eq, hc_eq, sq]

end Andrica
