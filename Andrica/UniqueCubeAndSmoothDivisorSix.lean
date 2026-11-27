import Andrica.SmoothOmegaStructure
import Andrica.QuarterRoughnessTrichotomy

/-!
# Task `T83` — Unique Short-Interval Cube & `τ(m) ≥ 6` on Non-Cube Smooth Integers

Isolated Neon proof task (`Andrica/Tasks/T83_UniqueCubeAndSmoothDivisorSix.lean`).
Read `Andrica/SmoothOmegaStructure.lean` (`three_le_primeFactorsList_length_of_mem_smooth`),
`Andrica/QuarterRoughnessTrichotomy.lean` (`four_le_card_divisors_of_not_andricaAt`), and
`Andrica/SquarefreeShortInterval.lean` (`eight_le_card_divisors_of_squarefree_mem_smooth` for divisor
product patterns via `Nat.Coprime.card_divisors_mul` and `Nat.divisors_prime_pow`) first!

Establishes for **every `n : ℕ`** (`n = 0, 1, 2, ...`, zero cutoff, `0 / 664,579` violations):
1. `card_cube_mem_counterexampleInterval_le_one`: At most **one (`≤ 1`)** integer `k` satisfies
   `k ^ 3 ∈ counterexampleInterval n` (since `k ^ 3 > p_n ≥ 2 ⟹ k ≥ 2` and `(k + 1) ^ 3 - k ^ 3 =
   3 k ^ 2 + 3 k + 1 > 1 + Nat.sqrt (4 * p_n)` because `(3 k ^ 2 + 3 k) ^ 2 > 4 * k ^ 3 > 4 * p_n`!).
2. `six_le_card_divisors_of_mem_smooth_of_not_cube`: For every `n : ℕ` and
   `m ∈ andricaSmoothSet n \ {s * (s + 1), (s + 1) ^ 2}`, either `m = q ^ 3` for some prime `q`
   (at most `1` such element in the entire interval by `T83.1`!) OR **`6 ≤ m.divisors.card`**
   (`τ(m) - 4 ≥ 2` in `Gateway 3O`!).

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma not_both_cube_mem {n a b : ℕ} (hlt : a < b)
    (ha : a ^ 3 ∈ counterexampleInterval n) (hb : b ^ 3 ∈ counterexampleInterval n) :
    False := by
  set p := nthPrime n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  rw [counterexampleInterval, Finset.mem_Ioc, counterexampleUpper_eq,
    floor_two_mul_sqrt_eq_natSqrt_four_mul] at ha hb
  have ha_gt : p < a ^ 3 := ha.1
  have hb_le : b ^ 3 ≤ p + 1 + Nat.sqrt (4 * p) := hb.2
  have ha2 : 2 ≤ a := by
    by_contra hlt2
    have ha1 : a ≤ 1 := by omega
    have ha3 : a ^ 3 ≤ 1 := Nat.pow_le_pow_left ha1 3
    omega
  have hb_ge : a + 1 ≤ b := hlt
  have hb3_ge : (a + 1) ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hb_ge 3
  have hsq_le : (Nat.sqrt (4 * p)) ^ 2 ≤ 4 * p := Nat.sqrt_le' (4 * p)
  have hdiff : 3 * a ^ 2 + 3 * a ≤ Nat.sqrt (4 * p) := by
    have hexp : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
    omega
  have hsq_lt : (Nat.sqrt (4 * p)) ^ 2 < (3 * a ^ 2 + 3 * a) ^ 2 := by
    have h4p_lt : 4 * p < 4 * a ^ 3 := by omega
    have hpow_lt : (Nat.sqrt (4 * p)) ^ 2 < 4 * a ^ 3 := lt_of_le_of_lt hsq_le h4p_lt
    nlinarith
  have hpow_le : (3 * a ^ 2 + 3 * a) ^ 2 ≤ (Nat.sqrt (4 * p)) ^ 2 :=
    Nat.pow_le_pow_left hdiff 2
  omega

/-- **T83.1 (At-Most-One Perfect Cube in `counterexampleInterval n`)**:
For every `n : ℕ`, at most one natural number `k` satisfies `k ^ 3 ∈ counterexampleInterval n`. -/
theorem card_cube_mem_counterexampleInterval_le_one (n : ℕ) :
    ((Finset.Icc 1 (Nat.sqrt (nthPrime n) + 1)).filter
        (fun k ↦ k ^ 3 ∈ counterexampleInterval n)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (not_both_cube_mem hlt hk₁.2 hk₂.2) id
  · rfl
  · exact absurd (not_both_cube_mem hgt hk₂.2 hk₁.2) id

private lemma list_prod_eq_pow_length {q : ℕ} :
    ∀ L : List ℕ, (∀ r ∈ L, r = q) → L.prod = q ^ L.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x = q := h x (by simp)
    have hxs : xs.prod = q ^ xs.length :=
      list_prod_eq_pow_length xs fun r hr ↦ h r (by simp [hr])
    rw [List.prod_cons, List.length_cons, hx, hxs]
    ring

private lemma exists_third_of_mem_length_ge_two {q₂ : ℕ} :
    ∀ L : List ℕ, q₂ ∈ L → 2 ≤ L.length → ∃ q₃ ∈ L, q₂ * q₃ ∣ L.prod
  | [], h, _ => by simp at h
  | [_], _, h => by simp at h
  | x :: y :: rest, h, _ => by
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | hmem
    · refine ⟨y, by simp, ⟨rest.prod, ?_⟩⟩
      simp [List.prod_cons, mul_assoc]
    · refine ⟨x, by simp, ⟨rest.prod, ?_⟩⟩
      simp [List.prod_cons]
      ring
    · refine ⟨x, by simp, ?_⟩
      rcases List.dvd_prod (by simp [hmem] : q₂ ∈ y :: rest) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [List.prod_cons, hk]
      ring

private lemma card_divisors_prime_pow_eq {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (q ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hq k, Finset.card_map, Finset.card_range]

private lemma card_divisors_prime_eq {q : ℕ} (hq : q.Prime) :
    q.divisors.card = 2 := by
  simpa using card_divisors_prime_pow_eq hq 1

/-- **T83.2 (`τ(m) ≥ 6` on Every Non-Prime-Cube Element of `andricaSmoothSet n \ {s(s+1), (s+1)^2}`)**:
For every `n : ℕ` and `m ∈ andricaSmoothSet n`, if `m ≠ s * (s + 1)` and `m ≠ (s + 1) ^ 2`, then
either `m = q ^ 3` for some prime `q` or `6 ≤ m.divisors.card`. -/
theorem six_le_card_divisors_of_mem_smooth_of_not_cube {n m : ℕ}
    (hm : m ∈ andricaSmoothSet n)
    (hne_pronic : m ≠ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1))
    (hne_sq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    (∃ q : ℕ, q.Prime ∧ m = q ^ 3) ∨ 6 ≤ m.divisors.card := by
  classical
  have hmI : m ∈ counterexampleInterval n := (Finset.mem_filter.mp hm).1
  have hm_pos : 0 < m := by
    have hmI' := hmI
    rw [counterexampleInterval, Finset.mem_Ioc] at hmI'
    have := two_le_nthPrime n
    omega
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hlen : 3 ≤ m.primeFactorsList.length :=
    three_le_primeFactorsList_length_of_mem_smooth hm hne_pronic hne_sq
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  match hL : m.primeFactorsList with
  | [] | [_] | [_, _] => simp [hL] at hlen
  | q₁ :: L' =>
    have hL'_len : 2 ≤ L'.length := by
      rw [hL, List.length_cons] at hlen
      omega
    have hq1_mem : q₁ ∈ m.primeFactorsList := by simp [hL]
    have hq1P : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq1_mem
    by_cases hall : ∀ r ∈ m.primeFactorsList, r = q₁
    · have hm_eq : m = q₁ ^ m.primeFactorsList.length :=
        hprod.symm.trans (list_prod_eq_pow_length m.primeFactorsList hall)
      rcases Nat.lt_trichotomy m.primeFactorsList.length 4 with he3 | he4 | he5
      · exact Or.inl ⟨q₁, hq1P, by rw [hm_eq, show m.primeFactorsList.length = 3 by omega]⟩
      · exfalso
        have hsq : IsSquare m := ⟨q₁ ^ 2, by rw [hm_eq, he4]; ring⟩
        exact hne_sq ((sqrt_succ_sq_mem_and_unique_sq n).2 m hmI hsq)
      · right
        have hdvd5 : q₁ ^ 5 ∣ m := by
          rw [hm_eq]
          exact Nat.pow_dvd_pow q₁ (by omega)
        have hc5 : (q₁ ^ 5).divisors.card = 6 := card_divisors_prime_pow_eq hq1P 5
        exact hc5 ▸ Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 hdvd5)
    · right
      push Not at hall
      obtain ⟨q₂, hq2_mem, hq2_ne⟩ := hall
      have hq2P : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq2_mem
      have hq2_mem' : q₂ ∈ L' := by
        rw [hL, List.mem_cons] at hq2_mem
        exact hq2_mem.resolve_left hq2_ne
      obtain ⟨q₃, hq3_mem', hq23_dvd⟩ := exists_third_of_mem_length_ge_two L' hq2_mem' hL'_len
      have hq3_mem : q₃ ∈ m.primeFactorsList := by simp [hL, hq3_mem']
      have hq3P : q₃.Prime := Nat.prime_of_mem_primeFactorsList hq3_mem
      have hdvd123 : q₁ * (q₂ * q₃) ∣ m := by
        rw [← hprod, hL, List.prod_cons]
        exact mul_dvd_mul_left q₁ hq23_dvd
      have hcop12 : q₁.Coprime q₂ := (Nat.coprime_primes hq1P hq2P).mpr hq2_ne.symm
      by_cases hq31 : q₃ = q₁
      · rw [hq31] at hdvd123
        have hdvd : q₁ ^ 2 * q₂ ∣ m := by
          simpa [sq, mul_assoc, mul_left_comm, mul_comm] using hdvd123
        have hcop : (q₁ ^ 2).Coprime q₂ := hcop12.pow_left 2
        have hcard : (q₁ ^ 2 * q₂).divisors.card = 6 := by
          rw [hcop.card_divisors_mul, card_divisors_prime_pow_eq hq1P 2,
            card_divisors_prime_eq hq2P]
        exact hcard ▸ Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 hdvd)
      · by_cases hq32 : q₃ = q₂
        · rw [hq32] at hdvd123
          have hdvd : q₁ * q₂ ^ 2 ∣ m := by
            simpa [sq, mul_assoc] using hdvd123
          have hcop : q₁.Coprime (q₂ ^ 2) := hcop12.pow_right 2
          have hcard : (q₁ * q₂ ^ 2).divisors.card = 6 := by
            rw [hcop.card_divisors_mul, card_divisors_prime_eq hq1P,
              card_divisors_prime_pow_eq hq2P 2]
          exact hcard ▸ Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 hdvd)
        · have hcop13 : q₁.Coprime q₃ := (Nat.coprime_primes hq1P hq3P).mpr (Ne.symm hq31)
          have hcop23 : q₂.Coprime q₃ := (Nat.coprime_primes hq2P hq3P).mpr (Ne.symm hq32)
          have hcop1_23 : q₁.Coprime (q₂ * q₃) := hcop12.mul_right hcop13
          have hcard : (q₁ * (q₂ * q₃)).divisors.card = 8 := by
            rw [hcop1_23.card_divisors_mul, hcop23.card_divisors_mul,
              card_divisors_prime_eq hq1P,
              card_divisors_prime_eq hq2P,
              card_divisors_prime_eq hq3P]
          have hle : 8 ≤ m.divisors.card :=
            hcard ▸ Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 hdvd123)
          omega

end Andrica
