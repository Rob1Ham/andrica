import Andrica.MaximalSmoothDivisor
import Andrica.QuarterRoughnessTrichotomy
import Andrica.MultiplicativeSidonCoprimeEquiv

/-!
# Task `T80` — Archimedean Cubic `maxSmoothDiv` Ceiling (`p_n < d^3`) & Hyperbolic Divisor-Reflection Duality

Isolated Neon proof task (`Andrica/Tasks/T80_SmoothDivisorCubicAndDuality.lean`).
Read `Andrica/MaximalSmoothDivisor.lean` (`maxSmoothDiv_dvd_and_le`, `gt_sqrt_succ_lt_maxSmoothDiv_mul_minFac`),
`Andrica/ExactBuchstabEquiv.lean` (`counterexampleUpper_lt_sqrt_add_two_sq`), and
`Andrica/QuarterRoughnessTrichotomy.lean` first!

Establishes two crisp all-`n` (`n = 0, 1, 2, ...`, zero cutoff, `0 / 664,579` violations) archimedean
theorems distinguishing true `counterexampleInterval n` from Level-0/Level-1 CRT intervals:
1. `maxSmoothDiv_cubic_and_minFac_bounds`: For **every `n : ℕ`** and **every `m ∈ andricaSmoothSet n`**,
   `nthPrime n < (maxSmoothDiv n m) ^ 3` (eliminating **100%** of `maxSmoothDiv n m ≤ p_n ^ (1/3)` from
   `andricaSmoothSet n`!) and `m ≤ (maxSmoothDiv n m) ^ 2 * (m / maxSmoothDiv n m).minFac`.
2. `card_divisors_eq_two_mul_le_sqrt_succ`: For **every `n : ℕ`** and
   `m ∈ counterexampleInterval n \ {s * (s + 1), (s + 1) ^ 2}`,
   `m.divisors.card = 2 * (m.divisors.filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).card`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T80.1 (Archimedean Cubic `maxSmoothDiv` Ceiling on `andricaSmoothSet n`)**:
For every `n : ℕ` and `m ∈ andricaSmoothSet n`, let `d := maxSmoothDiv n m` and `r := (m / d).minFac`.
Then `r ≤ d`, `m / (d * r) ≤ d`, `m ≤ d ^ 2 * r`, `m ≤ d ^ 3`, and `nthPrime n < d ^ 3`. -/
theorem maxSmoothDiv_cubic_and_minFac_bounds {n m : ℕ} (hm : m ∈ andricaSmoothSet n) :
    (m / maxSmoothDiv n m).minFac ≤ maxSmoothDiv n m ∧
      m / (maxSmoothDiv n m * (m / maxSmoothDiv n m).minFac) ≤ maxSmoothDiv n m ∧
      m ≤ (maxSmoothDiv n m) ^ 2 * (m / maxSmoothDiv n m).minFac ∧
      m ≤ (maxSmoothDiv n m) ^ 3 ∧
      nthPrime n < (maxSmoothDiv n m) ^ 3 := by
  classical
  set p := nthPrime n
  set s := Nat.sqrt p
  set d := maxSmoothDiv n m
  set c := m / d
  set r := c.minFac
  have hmI : m ∈ counterexampleInterval n := (Finset.mem_filter.mp hm).1
  have hmI' := Finset.mem_Ioc.mp hmI
  have hpm : p < m := hmI'.1
  have hmU : m ≤ counterexampleUpper n := hmI'.2
  have hm0 : m ≠ 0 := by omega
  have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  obtain ⟨hd_dvd, _, _, hd_max⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
  obtain ⟨_, _, _, hr_le, hdr_gt⟩ := gt_sqrt_succ_lt_maxSmoothDiv_mul_minFac hm
  have hmul_dc : d * c = m := Nat.mul_div_cancel' hd_dvd
  have hrc : r ∣ c := Nat.minFac_dvd c
  have hrm : r ∣ m := dvd_trans hrc (hmul_dc ▸ dvd_mul_left c d)
  have hr_le_d : r ≤ d := hd_max r hrm hr_le
  have hdr_dvd_m : d * r ∣ m := hmul_dc ▸ mul_dvd_mul_left d hrc
  set u := m / (d * r)
  have hmul_dru : (d * r) * u = m := Nat.mul_div_cancel' hdr_dvd_m
  have hu_le_s1 : u ≤ s + 1 := by
    by_contra hu_gt
    have h1 : s + 2 ≤ d * r := hdr_gt
    have h2 : s + 2 ≤ u := by omega
    have h3 : (s + 2) ^ 2 ≤ (d * r) * u := by nlinarith
    omega
  have hu_dvd_m : u ∣ m := Nat.div_dvd_of_dvd hdr_dvd_m
  have hu_le_d : u ≤ d := hd_max u hu_dvd_m hu_le_s1
  have hm_le_d2r : m ≤ d ^ 2 * r := by
    have h1 : (d * r) * u ≤ (d * r) * d := Nat.mul_le_mul_left (d * r) hu_le_d
    calc
      m = (d * r) * u := hmul_dru.symm
      _ ≤ (d * r) * d := h1
      _ = d ^ 2 * r := by ring
  have hm_le_d3 : m ≤ d ^ 3 := by
    have h1 : d ^ 2 * r ≤ d ^ 2 * d := Nat.mul_le_mul_left (d ^ 2) hr_le_d
    calc
      m ≤ d ^ 2 * r := hm_le_d2r
      _ ≤ d ^ 2 * d := h1
      _ = d ^ 3 := by ring
  have hp_lt_d3 : p < d ^ 3 := lt_of_lt_of_le hpm hm_le_d3
  exact ⟨hr_le_d, hu_le_d, hm_le_d2r, hm_le_d3, hp_lt_d3⟩

/-- **T80.2 (Pointwise Hyperbolic Divisor-Reflection Duality on `counterexampleInterval n`)**:
For every `n : ℕ` and `m ∈ counterexampleInterval n`, if `m ≠ s * (s + 1)` and `m ≠ (s + 1) ^ 2`,
then `m.divisors.card = 2 * (m.divisors.filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).card`. -/
theorem card_divisors_eq_two_mul_le_sqrt_succ {n m : ℕ}
    (hm : m ∈ counterexampleInterval n)
    (hne_pronic : m ≠ Nat.sqrt (nthPrime n) * (Nat.sqrt (nthPrime n) + 1))
    (hne_sq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    m.divisors.card =
      2 * (m.divisors.filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).card := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hmI := Finset.mem_Ioc.mp hm
  have hpm : p < m := hmI.1
  have hmU : m ≤ counterexampleUpper n := hmI.2
  have hm0 : m ≠ 0 := by omega
  have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  have hm_lt : m < (s + 2) ^ 2 := by omega
  have hs_sq : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hs_sq_lt_m : s ^ 2 < m := by omega
  let D₁ : Finset ℕ := m.divisors.filter (fun d ↦ d ≤ s + 1)
  let D₂ : Finset ℕ := m.divisors.filter (fun d ↦ m / d ≤ s + 1)
  have hunion : D₁ ∪ D₂ = m.divisors := by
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
  have hcard_eq : D₂.card = D₁.card := by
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
  have hinter_empty : D₁ ∩ D₂ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    rcases Finset.mem_inter.mp hd with ⟨hd1, hd2⟩
    have hd_div := (Finset.mem_filter.mp hd1).1
    have hd_le : d ≤ s + 1 := (Finset.mem_filter.mp hd1).2
    have hc_le : m / d ≤ s + 1 := (Finset.mem_filter.mp hd2).2
    have hdvd : d ∣ m := (Nat.mem_divisors.mp hd_div).1
    have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    set c := m / d
    rcases le_or_gt d s with hd_le_s | hs_lt_d
    · rcases le_or_gt c s with hc_le_s | hs_lt_c
      · have hmul_le : d * c ≤ s ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul hd_le_s hc_le_s
        omega
      · have hc_eq : c = s + 1 := by omega
        rcases eq_or_lt_of_le hd_le_s with hd_eq_s | hd_lt_s
        · apply hne_pronic
          rw [← hmul, hd_eq_s, hc_eq]
        · have h1 : (d + 1) * (s + 1) ≤ s * (s + 1) :=
            Nat.mul_le_mul_right (s + 1) hd_lt_s
          rw [hc_eq] at hmul
          nlinarith
    · have hd_eq : d = s + 1 := by omega
      rcases lt_trichotomy c s with hc_lt_s | hc_eq_s | hs_lt_c
      · have h1 : (s + 1) * (c + 1) ≤ (s + 1) * s :=
          Nat.mul_le_mul_left (s + 1) hc_lt_s
        rw [hd_eq] at hmul
        nlinarith
      · apply hne_pronic
        rw [← hmul, hd_eq, hc_eq_s, mul_comm]
      · have hc_eq : c = s + 1 := by omega
        apply hne_sq
        rw [← hmul, hd_eq, hc_eq, sq]
  have hcard_union := Finset.card_union_add_card_inter D₁ D₂
  rw [hunion, hcard_eq, hinter_empty, Finset.card_empty] at hcard_union
  change m.divisors.card = 2 * D₁.card
  omega

end Andrica
