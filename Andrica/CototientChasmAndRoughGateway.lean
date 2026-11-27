import Andrica.CubeRootRoughDivisorAnnihilation
import Mathlib.Data.Nat.Totient

/-!
# Euler Cototient `m - φ(m) ≥ 2s + 1` Chasm & Rough Cototient Gateway (`T144`)

Establishes the unconditional `√p_n`-scale separation of Euler's cototient `m - Nat.totient m`
between primes (`= 1`) and non-square composites (`≥ 2 * ⌊√p_n⌋ + 1`) across `counterexampleInterval n`:
1. `sub_totient_eq_one_iff_prime`:
   For every `2 ≤ m`, `m - Nat.totient m = 1 ↔ m.Prime`.
2. `two_mul_sqrt_add_one_le_sub_totient_of_composite`:
   For every `n : ℕ` with `11 ≤ nthPrime n` and every composite `m ∈ counterexampleInterval n`
   other than `(Nat.sqrt (nthPrime n) + 1) ^ 2`, `2 * Nat.sqrt (nthPrime n) + 1 ≤ m - Nat.totient m`
   (`0` exceptions across all `p_n ≥ 11`).
3. `andricaAt_of_rough_cototient_weight_pos`:
   **Rough Cototient Endgame Gateway**: For any roughness threshold `d : ℕ` (`11 ≤ nthPrime n`),
   the weight `W_tot(m) = (2 * s + 1 : ℤ) + φ(m) - m` equals `+2 * s > 0` on every prime and is
   `≤ 0` on every composite in `counterexampleInterval n \ {(s + 1)^2}`; hence strict positivity of
   its sum over `{m ∈ counterexampleInterval n : d ≤ m.minFac ∧ m ≠ (s + 1)^2}` implies `AndricaAt n`.
-/

namespace Andrica

private lemma totient_prime_mul_le {q : ℕ} (hq : q.Prime) :
    ∀ r : ℕ, (q * r).totient ≤ (q - 1) * r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    by_cases hqr : q ∣ r
    · obtain ⟨t, rfl⟩ := hqr
      have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun h ↦ hr0 (by simp [h]))
      have hq2 : 2 ≤ q := hq.two_le
      have ht_lt : t < q * t := by nlinarith only [ht_pos, hq2]
      have hdiv : q ∣ q * t := dvd_mul_right q t
      calc
        (q * (q * t)).totient = q * (q * t).totient := Nat.totient_mul_of_dvd hdiv
        _ ≤ q * ((q - 1) * t) := Nat.mul_le_mul_left q (ih t ht_lt)
        _ = (q - 1) * (q * t) := by ring
    · calc
        (q * r).totient = (q - 1) * r.totient := Nat.totient_mul_of_prime_of_not_dvd hq hqr
        _ ≤ (q - 1) * r := Nat.mul_le_mul_left (q - 1) (Nat.totient_le r)

private lemma poly_b2_gt_eight_cube {s : ℕ} (hs8 : 8 ≤ s) :
    (2 * s) ^ 3 < (s ^ 2 + 2) ^ 2 := by
  have hsZ : (8 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs8
  have hZ : (2 * (s : ℤ)) ^ 3 < ((s : ℤ) ^ 2 + 2) ^ 2 := by
    have hdiff :
        ((s : ℤ) ^ 2 + 2) ^ 2 - (2 * (s : ℤ)) ^ 3 =
          (s : ℤ) ^ 3 * ((s : ℤ) - 8) + 4 * (s : ℤ) ^ 2 + 4 := by ring
    have h1 : 0 ≤ (s : ℤ) ^ 3 * ((s : ℤ) - 8) := mul_nonneg (by positivity) (by linarith only [hsZ])
    have h2 : 0 ≤ 4 * (s : ℤ) ^ 2 := by positivity
    linarith only [hdiff, h1, h2]
  exact_mod_cast hZ

private lemma poly_b1_gt_sub_two_cube {s : ℕ} (hs3 : 3 ≤ s) :
    (2 * s - 2) ^ 3 < (s ^ 2 + 2) ^ 2 := by
  have h2s : 2 ≤ 2 * s := by omega
  have hZ : (2 * (s : ℤ) - 2) ^ 3 < ((s : ℤ) ^ 2 + 2) ^ 2 := by
    have hdiff :
        ((s : ℤ) ^ 2 + 2) ^ 2 - (2 * (s : ℤ) - 2) ^ 3 =
          ((s : ℤ) * ((s : ℤ) - 4)) ^ 2 + 12 * ((s : ℤ) - 1) ^ 2 := by ring
    have h1 : 0 ≤ ((s : ℤ) * ((s : ℤ) - 4)) ^ 2 := sq_nonneg _
    have h2 : 0 < 12 * ((s : ℤ) - 1) ^ 2 := by
      have hsZ : (3 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs3
      have hsub : (2 : ℤ) ≤ (s : ℤ) - 1 := by linarith only [hsZ]
      nlinarith only [hsub]
    linarith only [hdiff, h1, h2]
  zify [h2s]
  exact hZ

private lemma cototient_case_b2 {n p s m q k r t : ℕ}
    (hp_def : p = nthPrime n) (hs_def : s = Nat.sqrt p)
    (hs3 : 3 ≤ s) (hmI : p < m) (hm_ge : s ^ 2 + 2 ≤ m)
    (hq2 : 2 ≤ q) (hqk : q * k = m) (hr : k = q * r) (ht : r = q * t) (ht1 : 1 ≤ t)
    (hm_tot : m.totient ≤ q * ((q - 1) * r)) :
    2 * s + 1 ≤ m - m.totient := by
  have hid : q * ((q - 1) * r) + k = m := by
    have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    calc
      q * ((q - 1) * r) + k = q * ((q - 1) * r) + q * r := by rw [hr]
      _ = (q - 1 + 1) * (q * r) := by ring
      _ = q * (q * r) := by rw [hq1]
      _ = m := by rw [← hr, hqk]
  have hk_le_cot : k ≤ m - m.totient := by omega
  suffices hk_ge : 2 * s + 1 ≤ k by omega
  by_contra hk_lt
  have hk_le : k ≤ 2 * s := by omega
  have hk_eq : k = q * q * t := by rw [hr, ht]; ring
  have hq2_le_k : q ^ 2 ≤ k := by
    rw [sq, hk_eq]
    exact le_mul_of_one_le_right (Nat.zero_le _) ht1
  by_cases hs8 : 8 ≤ s
  · have h1 : (s ^ 2 + 2) ^ 2 ≤ (q * k) ^ 2 := Nat.pow_le_pow_left (hqk.symm ▸ hm_ge) 2
    have h2 : (q * k) ^ 2 ≤ k ^ 3 := by
      calc
        (q * k) ^ 2 = q ^ 2 * k ^ 2 := by ring
        _ ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hq2_le_k
        _ = k ^ 3 := by ring
    have h3 : k ^ 3 ≤ (2 * s) ^ 3 := Nat.pow_le_pow_left hk_le 3
    have h4 := poly_b2_gt_eight_cube hs8
    omega
  · have hq2_14 : q ^ 2 ≤ 14 := by omega
    have hq_le3 : q ≤ 3 := by
      by_contra hgt3
      have hge4 : 4 ≤ q := by omega
      have : 16 ≤ q ^ 2 := by nlinarith only [hge4]
      omega
    rcases (by omega : q = 2 ∨ q = 3) with rfl | rfl
    · have hk_4t : k = 4 * t := by omega
      have hm_8t : m = 8 * t := by omega
      by_cases hs4 : 4 ≤ s
      · have hs7 : s ≤ 7 := by omega
        nlinarith only [hm_ge, hm_8t, hk_4t, hk_le, hs4, hs7]
      · have hs_eq3 : s = 3 := by omega
        rw [hs_eq3] at hm_ge hk_le
        omega
    · have hk_9t : k = 9 * t := by omega
      have hm_27t : m = 27 * t := by omega
      by_cases ht2 : 2 ≤ t
      · omega
      · have ht_eq1 : t = 1 := by omega
        have hm_27 : m = 27 := by omega
        have hp_le26 : p ≤ 26 := by omega
        have hp_prime : p.Prime := hp_def ▸ nthPrime_prime n
        have hp_ne24 : p ≠ 24 := fun h ↦ (by decide : ¬ Nat.Prime 24) (h ▸ hp_prime)
        have hp_ne25 : p ≠ 25 := fun h ↦ (by decide : ¬ Nat.Prime 25) (h ▸ hp_prime)
        have hp_ne26 : p ≠ 26 := fun h ↦ (by decide : ¬ Nat.Prime 26) (h ▸ hp_prime)
        have hp_le23 : p ≤ 23 := by omega
        have hs_lt5 : s < 5 := by
          rw [hs_def]
          exact Nat.sqrt_lt'.mpr (by omega : p < 5 ^ 2)
        omega

private lemma cototient_case_b1 {s m q k r : ℕ}
    (hs3 : 3 ≤ s) (hm_ge : s ^ 2 + 2 ≤ m) (hq2 : 2 ≤ q) (hr2 : 2 ≤ r)
    (hq_le_r : q ≤ r) (hqk : q * k = m) (hr : k = q * r)
    (hm_tot : m.totient ≤ q * ((q - 1) * (r - 1))) :
    2 * s + 1 ≤ m - m.totient := by
  have hid : q * ((q - 1) * (r - 1)) + k + q * (q - 1) = m := by
    have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
    calc
      q * ((q - 1) * (r - 1)) + k + q * (q - 1)
          = q * ((q - 1) * (r - 1 + 1) + r) := by rw [hr]; ring
      _ = q * ((q - 1 + 1) * r) := by rw [hr1]; ring
      _ = q * (q * r) := by rw [hq1]
      _ = m := by rw [← hr, hqk]
  have hqq1 : 2 ≤ q * (q - 1) := by
    have hqm1 : 1 ≤ q - 1 := by omega
    nlinarith only [hq2, hqm1]
  have hcot_ge : k + 2 ≤ m - m.totient := by omega
  suffices hk_ge : 2 * s - 1 ≤ k by omega
  by_contra hk_lt
  have hk_le : k ≤ 2 * s - 2 := by omega
  have hq2_le_k : q ^ 2 ≤ k := by
    rw [sq, hr]
    exact Nat.mul_le_mul_left q hq_le_r
  have h1 : (s ^ 2 + 2) ^ 2 ≤ (q * k) ^ 2 := Nat.pow_le_pow_left (hqk.symm ▸ hm_ge) 2
  have h2 : (q * k) ^ 2 ≤ k ^ 3 := by
    calc
      (q * k) ^ 2 = q ^ 2 * k ^ 2 := by ring
      _ ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hq2_le_k
      _ = k ^ 3 := by ring
  have h3 : k ^ 3 ≤ (2 * s - 2) ^ 3 := Nat.pow_le_pow_left hk_le 3
  have h4 := poly_b1_gt_sub_two_cube hs3
  omega

private lemma cototient_case_a {s m q k : ℕ}
    (hs3 : 3 ≤ s) (hm_ge : s ^ 2 + 2 ≤ m) (hq2 : 2 ≤ q) (hk2 : 2 ≤ k)
    (hq_eq : q = m.minFac) (hqk : q * k = m)
    (hm_tot : m.totient ≤ (q - 1) * (k - 1)) :
    2 * s + 1 ≤ m - m.totient := by
  have hid : (q - 1) * (k - 1) + (q + k - 1) = m := by
    have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    have hsum : q + k - 1 = (q - 1) + (k - 1) + 1 := by omega
    calc
      (q - 1) * (k - 1) + (q + k - 1)
          = (q - 1) * (k - 1) + ((q - 1) + (k - 1) + 1) := by rw [hsum]
      _ = (q - 1 + 1) * (k - 1 + 1) := by ring
      _ = q * k := by rw [hq1, hk1]
      _ = m := hqk
  have hcot_ge : q + k - 1 ≤ m - m.totient := by omega
  suffices hsum_ge : 2 * s + 2 ≤ q + k by omega
  by_contra hlt_sum
  by_cases hle_2s : q + k ≤ 2 * s
  · have h4m : 4 * m ≤ (q + k) ^ 2 := by
      rw [← hqk]
      have hZ : 4 * ((q : ℤ) * (k : ℤ)) ≤ ((q : ℤ) + (k : ℤ)) ^ 2 := by
        have hsq0 : 0 ≤ ((k : ℤ) - (q : ℤ)) ^ 2 := sq_nonneg _
        have hidZ : ((q : ℤ) + (k : ℤ)) ^ 2 - 4 * ((q : ℤ) * (k : ℤ)) = ((k : ℤ) - (q : ℤ)) ^ 2 := by ring
        linarith only [hidZ, hsq0]
      exact_mod_cast hZ
    have hsq : (q + k) ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left hle_2s 2
    have h4s2 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    omega
  · have hsum_eq : q + k = 2 * s + 1 := by omega
    have h2_dvd_m : 2 ∣ m := by
      rw [← hqk]
      rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact dvd_mul_of_dvd_left ⟨t, by omega⟩ k
      · refine dvd_mul_of_dvd_right ⟨s - t, ?_⟩ q
        omega
    have hq_le2 : q ≤ 2 := by
      rw [hq_eq]
      exact Nat.minFac_le_of_dvd (by decide) h2_dvd_m
    have hq_eq2 : q = 2 := by omega
    have hk_eq : k = 2 * s - 1 := by omega
    have hm_eq : m = 4 * s - 2 := by rw [← hqk, hq_eq2, hk_eq]; omega
    have hcontr : 4 * s - 2 < s ^ 2 + 2 := by
      have hsZ : (3 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs3
      have hZ : 4 * (s : ℤ) - 2 < (s : ℤ) ^ 2 + 2 := by
        have hsub : (1 : ℤ) ≤ (s : ℤ) - 2 := by linarith only [hsZ]
        have hsq1 : (1 : ℤ) ≤ ((s : ℤ) - 2) ^ 2 := by nlinarith only [hsub]
        have hexp : ((s : ℤ) ^ 2 + 2) - (4 * (s : ℤ) - 2) = ((s : ℤ) - 2) ^ 2 := by ring
        linarith only [hsq1, hexp]
      zify [show 2 ≤ 4 * s by omega]
      exact hZ
    omega

/-- **T144.1 (Exact Cototient Characterization of Primes)**:
For `2 ≤ m`, `m - Nat.totient m = 1 ↔ m.Prime`. -/
theorem sub_totient_eq_one_iff_prime {m : ℕ} (hm : 2 ≤ m) :
    m - Nat.totient m = 1 ↔ m.Prime := by
  have hle : m.totient ≤ m := Nat.totient_le m
  have hpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have heq : m - m.totient = 1 ↔ m.totient = m - 1 := by omega
  exact heq.trans (Nat.totient_eq_iff_prime (by omega))

/-- **T144.2 (Unconditional `2s + 1` Cototient Lower Bound on All Non-Square Composites Above `p_n ≥ 11`)**:
Whenever `11 ≤ nthPrime n`, `m ∈ counterexampleInterval n`, `¬ m.Prime`, and
`m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2`, we have `2 * Nat.sqrt (nthPrime n) + 1 ≤ m - m.totient`. -/
theorem two_mul_sqrt_add_one_le_sub_totient_of_composite {n m : ℕ}
    (hp11 : 11 ≤ nthPrime n) (hm : m ∈ counterexampleInterval n)
    (hnp : ¬ m.Prime) (hnsq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    2 * Nat.sqrt (nthPrime n) + 1 ≤ m - Nat.totient m := by
  let p := nthPrime n
  let s := Nat.sqrt p
  have hs3 : 3 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hs2_le_p : s ^ 2 ≤ p := Nat.sqrt_le' p
  have hs2_ne_p : s ^ 2 ≠ p := by
    intro heq
    have hnot : ¬ (s ^ 2).Prime := by
      rw [sq]
      exact Nat.not_prime_mul (by omega) (by omega)
    exact hnot (heq ▸ nthPrime_prime n)
  have hmI := Finset.mem_Ioc.mp hm
  have hm_ge : s ^ 2 + 2 ≤ m := by omega
  have hm_ne1 : m ≠ 1 := by omega
  let q := m.minFac
  let k := m / q
  have hq : q.Prime := Nat.minFac_prime hm_ne1
  have hq2 : 2 ≤ q := hq.two_le
  have hqk_eq : q * k = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hq_sq_le : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hq_le_k : q ≤ k := by
    by_contra hgt
    have hk_lt_q : k < q := by omega
    have hqk_lt : q * k < q ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left hk_lt_q (by omega)
    omega
  have hq_ne_k : q ≠ k := by
    intro heq
    apply hnsq
    refine (sqrt_succ_sq_mem_and_unique_sq n).2 m hm ?_
    exact ⟨k, by rw [← hqk_eq, heq]⟩
  have hq_lt_k : q + 1 ≤ k := by omega
  by_cases hqk : q ∣ k
  · obtain ⟨r, hr⟩ := hqk
    have hr_ge2 : 2 ≤ r := by
      by_cases hr0 : r = 0
      · rw [hr0, mul_zero] at hr; omega
      · by_cases hr1 : r = 1
        · rw [hr1, mul_one] at hr; omega
        · omega
    have hq_le_r : q ≤ r := by
      have hr_ne1 : r ≠ 1 := by omega
      have hrp : r.minFac.Prime := Nat.minFac_prime hr_ne1
      have hdvd_m : r.minFac ∣ m := by
        refine dvd_trans (Nat.minFac_dvd r) ⟨q * q, ?_⟩
        rw [← hqk_eq, hr]
        ring
      exact le_trans (Nat.minFac_le_of_dvd hrp.two_le hdvd_m) (Nat.minFac_le (by omega))
    by_cases hqr : q ∣ r
    · obtain ⟨t, ht⟩ := hqr
      have ht1 : 1 ≤ t := by
        by_contra ht0
        have h0 : t = 0 := by omega
        rw [h0, mul_zero] at ht
        omega
      have hm_tot : m.totient ≤ q * ((q - 1) * r) := by
        have h1 : m.totient = q * k.totient := by
          rw [← hqk_eq]
          exact Nat.totient_mul_of_dvd ⟨r, hr⟩
        rw [h1, hr]
        exact Nat.mul_le_mul_left q (totient_prime_mul_le hq r)
      exact cototient_case_b2 rfl rfl hs3 hmI.1 hm_ge hq2 hqk_eq hr ht ht1 hm_tot
    · have hm_tot : m.totient ≤ q * ((q - 1) * (r - 1)) := by
        have h1 : m.totient = q * ((q - 1) * r.totient) := by
          calc
            m.totient = (q * k).totient := by rw [hqk_eq]
            _ = q * k.totient := Nat.totient_mul_of_dvd ⟨r, hr⟩
            _ = q * ((q - 1) * r.totient) := by
                rw [hr, Nat.totient_mul_of_prime_of_not_dvd hq hqr]
        have hr_tot : r.totient ≤ r - 1 :=
          (Nat.lt_iff_le_pred (by omega)).mp (Nat.totient_lt r (by omega))
        rw [h1]
        exact Nat.mul_le_mul_left q (Nat.mul_le_mul_left (q - 1) hr_tot)
      exact cototient_case_b1 hs3 hm_ge hq2 hr_ge2 hq_le_r hqk_eq hr hm_tot
  · have hm_tot : m.totient ≤ (q - 1) * (k - 1) := by
      have h1 : m.totient = (q - 1) * k.totient := by
        rw [← hqk_eq]
        exact Nat.totient_mul_of_prime_of_not_dvd hq hqk
      have hk_tot : k.totient ≤ k - 1 :=
        (Nat.lt_iff_le_pred (by omega)).mp (Nat.totient_lt k (by omega))
      rw [h1]
      exact Nat.mul_le_mul_left (q - 1) hk_tot
    exact cototient_case_a hs3 hm_ge hq2 (by omega) rfl hqk_eq hm_tot

/-- **T144.3 (Rough Cototient Endgame Gateway)**:
For any `n, d : ℕ` with `11 ≤ nthPrime n`, every prime in `counterexampleInterval n` gives
`(2 * s + 1 : ℤ) + φ(m) - m = +2 * s > 0`, while every non-square composite gives `≤ 0`.
Hence positivity of the `d`-rough non-square cototient weight sum forces `AndricaAt n`. -/
theorem andricaAt_of_rough_cototient_weight_pos {n d : ℕ} (hp11 : 11 ≤ nthPrime n)
    (hpos : 0 < ∑ m ∈ (counterexampleInterval n).filter
        (fun m ↦ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2),
        ((2 * (Nat.sqrt (nthPrime n) : ℤ) + 1) + (m.totient : ℤ) - (m : ℤ))) :
    AndricaAt n := by
  by_contra hnot
  have hnonpos :
      ∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2),
          ((2 * (Nat.sqrt (nthPrime n) : ℤ) + 1) + (m.totient : ℤ) - (m : ℤ)) ≤ 0 := by
    refine Finset.sum_nonpos fun m hm ↦ ?_
    rcases Finset.mem_filter.mp hm with ⟨hmI, _, hnsq⟩
    have hnp : ¬ m.Prime := not_prime_of_mem_counterexampleInterval hnot hmI
    have hcot := two_mul_sqrt_add_one_le_sub_totient_of_composite hp11 hmI hnp hnsq
    have hle : m.totient ≤ m := Nat.totient_le m
    zify [hle] at hcot
    linarith only [hcot]
  linarith only [hpos, hnonpos]

end Andrica
