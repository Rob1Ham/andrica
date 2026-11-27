import Andrica.QuarterRoughnessTrichotomy
import Andrica.MultiplicativeSidonCoprimeEquiv

/-!
# Task `T79` — Strict Non-Squareness of `counterexampleUpper n` & Exact Symmetric Divisor-Sum Identity

Isolated Neon proof task (`Andrica/Tasks/T79_SymmetricDivisorSumIdentity.lean`).
Read `Andrica/QuarterRoughnessTrichotomy.lean` (`sqrt_succ_sq_mem_and_unique_sq`) and
`Andrica/MultiplicativeSidonCoprimeEquiv.lean` (`pronic_mem_counterexampleInterval_iff`) first!

Establishes two crisp all-`n` / all-`n ≥ 1` (`0`-violation across all `664,579` primes `≤ 10^7`) theorems:
1. `not_isSquare_counterexampleUpper`: For **every `n : ℕ`**, `(s + 1) ^ 2 < counterexampleUpper n < (s + 2) ^ 2`,
   so `¬ IsSquare (counterexampleUpper n)`!
2. `sum_card_divisors_counterexampleInterval_eq`: For **every `n ≥ 1`**, the short-interval divisor sum
   `∑ m ∈ counterexampleInterval n, m.divisors.card` equals
   `2 * ∑_{d=1}^{s+1} (U_n / d - p_n / d) - (if p_n < s * (s + 1) then 3 else 1)`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

private lemma card_filter_dvd_counterexampleInterval {n d : ℕ} (hd : 0 < d) :
    ((counterexampleInterval n).filter (fun m ↦ d ∣ m)).card =
      counterexampleUpper n / d - nthPrime n / d := by
  symm
  rw [← Nat.card_Ioc (nthPrime n / d) (counterexampleUpper n / d)]
  refine Finset.card_bij (fun k _ ↦ d * k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ioc] at hk
    have hpm : nthPrime n < d * k := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd).mp hk.1
    have hmU : d * k ≤ counterexampleUpper n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hk.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpm, hmU⟩, dvd_mul_right d k⟩
  · intro k₁ _ k₂ _ heq
    exact Nat.mul_left_cancel hd heq
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hdvd⟩
    rw [counterexampleInterval, Finset.mem_Ioc] at hmI
    refine ⟨m / d, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
    · refine (Nat.div_lt_iff_lt_mul hd).mpr ?_
      rw [mul_comm, Nat.mul_div_cancel' hdvd]
      exact hmI.1
    · refine (Nat.le_div_iff_mul_le hd).mpr ?_
      rw [mul_comm, Nat.mul_div_cancel' hdvd]
      exact hmI.2

private lemma sum_Icc_one_succ (k : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.Icc 1 (k + 1), f x) = f (k + 1) + ∑ x ∈ Finset.Icc 1 k, f x := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : k + 1 ∉ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot]

/-- **T79.1 (Strict Non-Squareness of Right Endpoint `counterexampleUpper n`)**:
For every `n : ℕ`, `counterexampleUpper n` is never a perfect square (`(s + 1)^2 < U_n < (s + 2)^2`). -/
theorem not_isSquare_counterexampleUpper (n : ℕ) :
    ¬ IsSquare (counterexampleUpper n) := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  have hp_prime : p.Prime := nthPrime_prime n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hp_ne_sq : p ≠ s ^ 2 := by
    intro heq
    rcases Nat.lt_trichotomy s 1 with hs0 | hs1 | hs2
    · have : s = 0 := by omega
      rw [this] at heq
      omega
    · rw [hs1] at heq
      omega
    · have hnp : ¬ (s * s).Prime := Nat.not_prime_mul (by omega) (by omega)
      rw [sq] at heq
      exact hnp (heq ▸ hp_prime)
  have hs_sq_lt : s ^ 2 + 1 ≤ p := by omega
  have hU_eq : U = p + 1 + Nat.sqrt (4 * p) := by
    rw [show U = counterexampleUpper n from rfl, counterexampleUpper_eq,
      floor_two_mul_sqrt_eq_natSqrt_four_mul]
  have h2s_le : 2 * s ≤ Nat.sqrt (4 * p) := Nat.le_sqrt.mpr (by nlinarith)
  have hU_gt : (s + 1) ^ 2 < U := by nlinarith
  have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  intro hsq
  obtain ⟨k, hk⟩ := (isSquare_iff_exists_sq U).mp hsq
  rw [hk] at hU_gt hU_lt
  have hk_gt : s + 1 < k := by nlinarith
  have hk_lt : k < s + 2 := by nlinarith
  omega

/-- **T79.2 (Exact Symmetric Hyperbola Identity for `∑_{m ∈ I_n} τ(m)`)**:
For every `n ≥ 1`, `∑ m ∈ counterexampleInterval n, m.divisors.card` equals twice the `[1, s + 1]`
divisor-multiplicity sum minus `3` when `p_n < s * (s + 1)` and minus `1` otherwise. -/
theorem sum_card_divisors_counterexampleInterval_eq {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ counterexampleInterval n, m.divisors.card) =
      2 * (∑ d ∈ Finset.Icc 1 (Nat.sqrt (nthPrime n) + 1),
            (counterexampleUpper n / d - nthPrime n / d)) -
        (if nthPrime n < Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1) then 3 else 1) := by
  set p := nthPrime n
  set s := Nat.sqrt p
  set U := counterexampleUpper n
  set I := counterexampleInterval n
  set S := Finset.Icc 1 (s + 1)
  have hp0_lt : nthPrime 0 < p :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  have hp0_ge2 : 2 ≤ nthPrime 0 := two_le_nthPrime 0
  have hp3 : 3 ≤ p := by omega
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hU_lt : U < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  let D₁ : ℕ → Finset ℕ := fun m ↦ m.divisors.filter (· ≤ s + 1)
  let D₂ : ℕ → Finset ℕ := fun m ↦ m.divisors.filter (fun d ↦ m / d ≤ s + 1)
  have hper_m : ∀ m ∈ I, m.divisors.card + (D₁ m ∩ D₂ m).card = 2 * (D₁ m).card := by
    intro m hm
    have hmI := Finset.mem_Ioc.mp hm
    have hm0 : m ≠ 0 := by omega
    have hm_lt : m < (s + 2) ^ 2 := by omega
    have hunion : D₁ m ∪ D₂ m = m.divisors := by
      apply Finset.Subset.antisymm
      · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · intro d hd
        have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
        have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
        by_cases hd_le : d ≤ s + 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, hd_le⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, ?_⟩)
          by_contra hq
          have h1 : s + 2 ≤ d := by omega
          have h2 : s + 2 ≤ m / d := by omega
          have h3 : (s + 2) ^ 2 ≤ d * (m / d) := by nlinarith
          omega
    have hcard_eq : (D₂ m).card = (D₁ m).card := by
      refine Finset.card_bij (fun d _ ↦ m / d) ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_div, hq_le⟩
        have hdvd : d ∣ m := (Nat.mem_divisors.mp hd_div).1
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0⟩, hq_le⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        have hd1_dvd : d₁ ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
        have hd2_dvd : d₂ ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
        have hmul1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd1_dvd
        have hmul2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd2_dvd
        have hq_pos : 0 < m / d₁ := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hmul1
          exact hm0 hmul1.symm
        have hmul_eq : d₁ * (m / d₁) = d₂ * (m / d₁) := by
          calc
            d₁ * (m / d₁) = m := hmul1
            _ = d₂ * (m / d₂) := hmul2.symm
            _ = d₂ * (m / d₁) := by rw [heq]
        exact Nat.mul_right_cancel hq_pos hmul_eq
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hc_div, hc_le⟩
        have hcdvd : c ∣ m := (Nat.mem_divisors.mp hc_div).1
        have hc0 : c ≠ 0 := by
          intro h0
          rw [h0] at hcdvd
          exact hm0 (zero_dvd_iff.mp hcdvd)
        have hmul_c : (m / c) * c = m := Nat.div_mul_cancel hcdvd
        have hq_pos : 0 < m / c := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, zero_mul] at hmul_c
          exact hm0 hmul_c.symm
        have hdiv_div : m / (m / c) = c := by
          calc
            m / (m / c) = ((m / c) * c) / (m / c) := by rw [hmul_c]
            _ = c := Nat.mul_div_right c hq_pos
        refine ⟨m / c, Finset.mem_filter.mpr ⟨?_, ?_⟩, hdiv_div⟩
        · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hcdvd, hm0⟩
        · rw [hdiv_div]
          exact hc_le
    have hcard_union := Finset.card_union_add_card_inter (D₁ m) (D₂ m)
    rw [hunion, hcard_eq] at hcard_union
    omega
  have hsum_split :
      (∑ m ∈ I, m.divisors.card) + (∑ m ∈ I, (D₁ m ∩ D₂ m).card) =
        2 * ∑ m ∈ I, (D₁ m).card := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm ↦ hper_m m hm
  have hsum_D1 :
      (∑ m ∈ I, (D₁ m).card) = ∑ d ∈ S, (U / d - p / d) := by
    have hD1_eq : ∀ m ∈ I, (D₁ m).card = ∑ d ∈ S, if d ∣ m then 1 else 0 := by
      intro m hm
      have hmI := Finset.mem_Ioc.mp hm
      have hm0 : m ≠ 0 := by omega
      have hfilt : D₁ m = S.filter (fun d ↦ d ∣ m) := by
        ext d
        simp only [D₁, S, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hd_le⟩
          have hd0 : d ≠ 0 := by
            intro h0
            rw [h0] at hdvd
            exact hm0 (zero_dvd_iff.mp hdvd)
          exact ⟨⟨by omega, hd_le⟩, hdvd⟩
        · rintro ⟨⟨_, hd_le⟩, hdvd⟩
          exact ⟨⟨hdvd, hm0⟩, hd_le⟩
      rw [hfilt, Finset.card_filter]
    calc
      (∑ m ∈ I, (D₁ m).card)
          = ∑ m ∈ I, ∑ d ∈ S, (if d ∣ m then 1 else 0) :=
        Finset.sum_congr rfl hD1_eq
      _ = ∑ d ∈ S, ∑ m ∈ I, (if d ∣ m then 1 else 0) := Finset.sum_comm
      _ = ∑ d ∈ S, (I.filter (fun m ↦ d ∣ m)).card := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.card_filter]
      _ = ∑ d ∈ S, (U / d - p / d) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_pos : 0 < d := by
          have := (Finset.mem_Icc.mp hd).1
          omega
        exact card_filter_dvd_counterexampleInterval hd_pos
  have hsum_inter :
      (∑ m ∈ I, (D₁ m ∩ D₂ m).card) =
        if p < s * (s + 1) then 3 else 1 := by
    have hinter_eq : ∀ m ∈ I,
        (D₁ m ∩ D₂ m).card = ∑ d ∈ S, if d ∣ m ∧ m / d ≤ s + 1 then 1 else 0 := by
      intro m hm
      have hmI := Finset.mem_Ioc.mp hm
      have hm0 : m ≠ 0 := by omega
      have hfilt : D₁ m ∩ D₂ m = S.filter (fun d ↦ d ∣ m ∧ m / d ≤ s + 1) := by
        ext d
        simp only [D₁, D₂, S, Finset.mem_inter, Finset.mem_filter, Nat.mem_divisors,
          Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hdvd, _⟩, hd_le⟩, ⟨_, hq_le⟩⟩
          have hd0 : d ≠ 0 := by
            intro h0
            rw [h0] at hdvd
            exact hm0 (zero_dvd_iff.mp hdvd)
          exact ⟨⟨by omega, hd_le⟩, hdvd, hq_le⟩
        · rintro ⟨⟨_, hd_le⟩, hdvd, hq_le⟩
          exact ⟨⟨⟨hdvd, hm0⟩, hd_le⟩, ⟨⟨hdvd, hm0⟩, hq_le⟩⟩
      rw [hfilt, Finset.card_filter]
    have hswap :
        (∑ m ∈ I, (D₁ m ∩ D₂ m).card) =
          ∑ d ∈ S, ∑ c ∈ S, (if d * c ∈ I then 1 else 0) := by
      calc
        (∑ m ∈ I, (D₁ m ∩ D₂ m).card)
            = ∑ m ∈ I, ∑ d ∈ S, (if d ∣ m ∧ m / d ≤ s + 1 then 1 else 0) :=
          Finset.sum_congr rfl hinter_eq
        _ = ∑ d ∈ S, ∑ m ∈ I, (if d ∣ m ∧ m / d ≤ s + 1 then 1 else 0) := Finset.sum_comm
        _ = ∑ d ∈ S, ∑ c ∈ S, (if d * c ∈ I then 1 else 0) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : 0 < d := by omega
          rw [← Finset.card_filter, ← Finset.card_filter]
          refine Finset.card_bij (fun m _ ↦ m / d) ?_ ?_ ?_
          · intro m hm
            rcases Finset.mem_filter.mp hm with ⟨hmI, hdvd, hq_le⟩
            have hmI' := Finset.mem_Ioc.mp hmI
            have hm0 : m ≠ 0 := by omega
            have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
            have hq_ne0 : m / d ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hmul
              exact hm0 hmul.symm
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hq_ne0, hq_le⟩, by simpa [hmul] using hmI⟩
          · intro m₁ hm₁ m₂ hm₂ heq
            have hd1' : d ∣ m₁ := (Finset.mem_filter.mp hm₁).2.1
            have hd2' : d ∣ m₂ := (Finset.mem_filter.mp hm₂).2.1
            calc
              m₁ = d * (m₁ / d) := (Nat.mul_div_cancel' hd1').symm
              _ = d * (m₂ / d) := by rw [heq]
              _ = m₂ := Nat.mul_div_cancel' hd2'
          · intro c hc
            rcases Finset.mem_filter.mp hc with ⟨hcS, hdcI⟩
            have hc_le : c ≤ s + 1 := (Finset.mem_Icc.mp hcS).2
            refine ⟨d * c, Finset.mem_filter.mpr ⟨hdcI, dvd_mul_right d c, ?_⟩,
              Nat.mul_div_right c hd_pos⟩
            rw [Nat.mul_div_right c hd_pos]
            exact hc_le
    rw [hswap]
    have hS_decomp :
        ∀ f : ℕ → ℕ, (∑ x ∈ S, f x) = f (s + 1) + f s + ∑ x ∈ Finset.Icc 1 (s - 1), f x := by
      intro f
      have hs_eq : s - 1 + 1 = s := Nat.sub_add_cancel hs1
      change (∑ x ∈ Finset.Icc 1 (s + 1), f x) = _
      rw [sum_Icc_one_succ s f, ← hs_eq, sum_Icc_one_succ (s - 1) f, hs_eq]
      ring
    have hnot_mem_of_le_p : ∀ m : ℕ, m ≤ p → m ∉ I := by
      intro m hm hmem
      have := (Finset.mem_Ioc.mp hmem).1
      omega
    have hrow_small : ∀ d ∈ Finset.Icc 1 (s - 1),
        (∑ c ∈ S, if d * c ∈ I then 1 else 0) = 0 := by
      intro d hd
      have hd_le : d ≤ s - 1 := (Finset.mem_Icc.mp hd).2
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc_le : c ≤ s + 1 := (Finset.mem_Icc.mp hc).2
      have hmul_le : d * c ≤ p := by
        have h1 : d * c ≤ (s - 1) * (s + 1) := Nat.mul_le_mul hd_le hc_le
        have h2 : (s - 1) * (s + 1) ≤ s ^ 2 := by
          zify [hs1]
          nlinarith
        omega
      simp [hnot_mem_of_le_p (d * c) hmul_le]
    have hrow_s : (∑ c ∈ S, if s * c ∈ I then 1 else 0) = if s * (s + 1) ∈ I then 1 else 0 := by
      rw [hS_decomp]
      have hss : s * s ≤ p := by simpa [sq] using hs_sq
      have hss_not : s * s ∉ I := hnot_mem_of_le_p (s * s) hss
      have htail : (∑ c ∈ Finset.Icc 1 (s - 1), if s * c ∈ I then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc_le : c ≤ s - 1 := (Finset.mem_Icc.mp hc).2
        have hmul_le : s * c ≤ p := by
          have : s * c ≤ s * s := Nat.mul_le_mul_left s (by omega)
          nlinarith
        simp [hnot_mem_of_le_p (s * c) hmul_le]
      simp [hss_not, htail]
    have hrow_s1 :
        (∑ c ∈ S, if (s + 1) * c ∈ I then 1 else 0) =
          (if (s + 1) * (s + 1) ∈ I then 1 else 0) + (if (s + 1) * s ∈ I then 1 else 0) := by
      rw [hS_decomp]
      have htail : (∑ c ∈ Finset.Icc 1 (s - 1), if (s + 1) * c ∈ I then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc_le : c ≤ s - 1 := (Finset.mem_Icc.mp hc).2
        have hmul_le : (s + 1) * c ≤ p := by
          have h1 : (s + 1) * c ≤ (s + 1) * (s - 1) := Nat.mul_le_mul_left (s + 1) hc_le
          have h2 : (s + 1) * (s - 1) ≤ s ^ 2 := by
            zify [hs1]
            nlinarith
          omega
        simp [hnot_mem_of_le_p ((s + 1) * c) hmul_le]
      rw [htail, add_zero]
    rw [hS_decomp (fun d ↦ ∑ c ∈ S, if d * c ∈ I then 1 else 0)]
    have htail_outer :
        (∑ d ∈ Finset.Icc 1 (s - 1), ∑ c ∈ S, if d * c ∈ I then 1 else 0) = 0 :=
      Finset.sum_eq_zero hrow_small
    rw [htail_outer, add_zero, hrow_s1, hrow_s]
    have hsq_mem : (s + 1) * (s + 1) ∈ I := by
      simpa [sq] using (sqrt_succ_sq_mem_and_unique_sq n).1
    have hpronic_iff : s * (s + 1) ∈ I ↔ p < s * (s + 1) :=
      (pronic_mem_counterexampleInterval_iff hn).1
    have hcomm_mem : ((s + 1) * s ∈ I) ↔ (s * (s + 1) ∈ I) := by
      rw [mul_comm]
    by_cases hlt : p < s * (s + 1)
    · have hmem : s * (s + 1) ∈ I := hpronic_iff.mpr hlt
      have hmem' : (s + 1) * s ∈ I := hcomm_mem.mpr hmem
      simp [hlt, hsq_mem, hmem, hmem']
    · have hnotmem : s * (s + 1) ∉ I := mt hpronic_iff.mp hlt
      have hnotmem' : (s + 1) * s ∉ I := mt hcomm_mem.mp hnotmem
      simp [hlt, hsq_mem, hnotmem, hnotmem']
  rw [hsum_D1, hsum_inter] at hsum_split
  exact Nat.eq_sub_of_add_eq hsum_split

end Andrica
