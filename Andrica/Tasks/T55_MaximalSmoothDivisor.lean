import Andrica.SmoothOmegaStructure
import Mathlib.NumberTheory.Divisors

/-!
# Task `T55` — Maximal `≤ (⌊√p_n⌋ + 1)` Divisor `maxSmoothDiv` & Bilinear Smooth-Band Gateway (`Gateway 3H`)

Isolated Neon proof task (`Andrica/Tasks/T55_MaximalSmoothDivisor.lean`).
Read `research/mathlib_kb/17_wave14_cubic_sparsity_maxsmoothdiv_2m.md`,
`Andrica/ExactBuchstabEquiv.lean`, and `Andrica/SmoothOmegaStructure.lean` first!

Establishes for **every `n : ℕ`** (`n = 0, 1, 2, ...`, zero cutoff) the exact divisor-extraction anatomy
of `maxSmoothDiv n m` (the largest divisor `d ∣ m` with `d ≤ Nat.sqrt (nthPrime n) + 1`):
1. `maxSmoothDiv_dvd_and_le`: Basic divisibility, range `1 ≤ d ≤ s + 1`, and maximality for `m ≠ 0`.
2. `maxSmoothDiv_eq_one_iff_prime`: On `m ∈ counterexampleInterval n`, `maxSmoothDiv n m = 1 ↔ m.Prime`!
3. `andricaAt_iff_exists_maxSmoothDiv_eq_one`: `AndricaAt n ↔ ∃ m ∈ counterexampleInterval n, maxSmoothDiv n m = 1`.
4. `gt_sqrt_succ_lt_maxSmoothDiv_mul_minFac`: For every `m ∈ andricaSmoothSet n`, letting
   `d = maxSmoothDiv n m` and `c = m / d`, we have `2 ≤ d`, `d ≤ s + 1`, `1 < c`,
   `c.minFac ≤ s + 1`, and **`s + 1 < d * c.minFac`** (blocking any further smooth prime extraction!).
5. `andricaAt_of_bilinear_maxSmoothDiv_add_cofactor_lt` (**Endgame Gateway 3H**): Exact bilinear
   half-scale `(s + 1) / 2` smooth-divisor decomposition + semiprime cofactor gateway for `AndricaAt n`!

Do NOT edit any other file. Keep every `def` and `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

open Classical

/-- The largest divisor `d ∣ m` satisfying `d ≤ Nat.sqrt (nthPrime n) + 1` (or `0` when `m = 0`). -/
noncomputable def maxSmoothDiv (n m : ℕ) : ℕ :=
  if hm : m = 0 then 0
  else
    ((Nat.divisors m).filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)).max'
      ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm, by omega⟩⟩

/-- **T55.1 (Divisibility, Range & Maximality of `maxSmoothDiv`)**:
For every `n : ℕ` and nonzero `m : ℕ`, `maxSmoothDiv n m` divides `m`, lies in `[1, ⌊√p_n⌋ + 1]`,
and dominates every divisor `d ∣ m` with `d ≤ ⌊√p_n⌋ + 1`. -/
theorem maxSmoothDiv_dvd_and_le {n m : ℕ} (hm : m ≠ 0) :
    maxSmoothDiv n m ∣ m ∧
      1 ≤ maxSmoothDiv n m ∧
      maxSmoothDiv n m ≤ Nat.sqrt (nthPrime n) + 1 ∧
      ∀ d : ℕ, d ∣ m → d ≤ Nat.sqrt (nthPrime n) + 1 → d ≤ maxSmoothDiv n m := by
  unfold maxSmoothDiv
  split_ifs with h0
  · exact absurd h0 hm
  · set S := (Nat.divisors m).filter (fun d ↦ d ≤ Nat.sqrt (nthPrime n) + 1)
    have h1 : 1 ∈ S := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm, by omega⟩
    have hmem := Finset.max'_mem S ⟨1, h1⟩
    have hmem' := Finset.mem_filter.mp hmem
    refine ⟨Nat.dvd_of_mem_divisors hmem'.1, Finset.le_max' S 1 h1, hmem'.2, ?_⟩
    intro d hd_dvd hd_le
    exact Finset.le_max' S d (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hm⟩, hd_le⟩)

/-- **T55.2 (Exact Primality Characterization on `counterexampleInterval n`)**:
For every `n : ℕ` and `m ∈ counterexampleInterval n`, `maxSmoothDiv n m = 1` holds if and only if
`m` is prime! -/
theorem maxSmoothDiv_eq_one_iff_prime {n m : ℕ} (hm : m ∈ counterexampleInterval n) :
    maxSmoothDiv n m = 1 ↔ m.Prime := by
  set p := nthPrime n
  set s := Nat.sqrt p
  rw [counterexampleInterval, Finset.mem_Ioc] at hm
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hpm : p < m := hm.1
  have hmU : m ≤ counterexampleUpper n := hm.2
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hU_lt : counterexampleUpper n < (s + 2) ^ 2 := counterexampleUpper_lt_sqrt_add_two_sq n
  have hs_succ_le : s + 1 ≤ p := by
    rcases le_or_gt s 1 with hs1 | hs2
    · omega
    · have hsq : s ^ 2 ≤ p := Nat.sqrt_le' p
      nlinarith
  obtain ⟨hd_dvd, _, hd_le, hd_max⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
  have hd_le' : maxSmoothDiv n m ≤ s + 1 := hd_le
  constructor
  · intro hmax1
    by_contra hnp
    set q := m.minFac
    have hqP : q.Prime := Nat.minFac_prime hm1
    have hqm : q ∣ m := Nat.minFac_dvd m
    set c := m / q
    have hmul : q * c = m := Nat.mul_div_cancel' hqm
    have hc_ne_zero : c ≠ 0 := by
      intro hc0
      rw [hc0, mul_zero] at hmul
      omega
    have hc_ne_one : c ≠ 1 := by
      intro hc1
      rw [hc1, mul_one] at hmul
      exact hnp (hmul ▸ hqP)
    have hc2 : 2 ≤ c := by
      rcases hc_eq : c with _ | _ | k
      · exact absurd hc_eq hc_ne_zero
      · exact absurd hc_eq hc_ne_one
      · exact Nat.le_add_left 2 k
    have hqc : q ≤ c := Nat.minFac_le_of_dvd hc2 (hmul ▸ dvd_mul_left c q)
    have hqq : q * q ≤ m := le_trans (Nat.mul_le_mul_left q hqc) hmul.le
    have hq_le : q ≤ s + 1 := by nlinarith
    have hq_le_max : q ≤ maxSmoothDiv n m := hd_max q hqm hq_le
    have hq2 : 2 ≤ q := hqP.two_le
    omega
  · intro hmP
    have hd_lt : maxSmoothDiv n m < m := by omega
    rcases hmP.eq_one_or_self_of_dvd _ hd_dvd with h1 | hself
    · exact h1
    · omega

/-- **T55.3 (All-`n` `maxSmoothDiv = 1` Equivalence for `AndricaAt n`)**:
For every `n : ℕ`, `AndricaAt n` holds if and only if some `m ∈ counterexampleInterval n` has
`maxSmoothDiv n m = 1`. -/
theorem andricaAt_iff_exists_maxSmoothDiv_eq_one (n : ℕ) :
    AndricaAt n ↔ ∃ m ∈ counterexampleInterval n, maxSmoothDiv n m = 1 := by
  rw [andricaAt_iff_exists_prime_lt_sq]
  constructor
  · rintro ⟨q, hq, hgt, hlt_sq⟩
    have hmI : q ∈ counterexampleInterval n := by
      rw [counterexampleInterval, Finset.mem_Ioc]
      exact ⟨hgt, Nat.le_floor hlt_sq.le⟩
    exact ⟨q, hmI, (maxSmoothDiv_eq_one_iff_prime hmI).mpr hq⟩
  · rintro ⟨m, hmI, hm1⟩
    have hmP : m.Prime := (maxSmoothDiv_eq_one_iff_prime hmI).mp hm1
    rw [counterexampleInterval, Finset.mem_Ioc] at hmI
    have hle : (m : ℝ) ≤ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
      (Nat.le_floor_iff (by positivity)).mp hmI.2
    have hne : (m : ℝ) ≠ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
      natCast_ne_sqrt_prime_add_one_sq (nthPrime_prime n) m
    exact ⟨m, hmP, hmI.1, hle.lt_of_ne hne⟩

/-- **T55.4 (Maximality Barrier `s + 1 < maxSmoothDiv n m * (m / maxSmoothDiv n m).minFac` on `andricaSmoothSet n`)**:
For every `n : ℕ` and `m ∈ andricaSmoothSet n`, letting `d = maxSmoothDiv n m` and `c = m / d`,
we have `2 ≤ d ≤ s + 1`, `1 < c`, `c.minFac ≤ s + 1`, and `s + 1 < d * c.minFac`! -/
theorem gt_sqrt_succ_lt_maxSmoothDiv_mul_minFac {n m : ℕ} (hm : m ∈ andricaSmoothSet n) :
    2 ≤ maxSmoothDiv n m ∧
      maxSmoothDiv n m ≤ Nat.sqrt (nthPrime n) + 1 ∧
      1 < m / maxSmoothDiv n m ∧
      (m / maxSmoothDiv n m).minFac ≤ Nat.sqrt (nthPrime n) + 1 ∧
      Nat.sqrt (nthPrime n) + 1 < maxSmoothDiv n m * (m / maxSmoothDiv n m).minFac := by
  set p := nthPrime n
  set s := Nat.sqrt p
  have hmI : m ∈ counterexampleInterval n := (Finset.mem_filter.mp hm).1
  have hsmooth : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ s + 1 := (Finset.mem_filter.mp hm).2
  have hmI' := Finset.mem_Ioc.mp hmI
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hpm : p < m := hmI'.1
  have hm0 : m ≠ 0 := by omega
  have hs_succ_le : s + 1 ≤ p := by
    rcases le_or_gt s 1 with hs1 | hs2
    · omega
    · have hsq : s ^ 2 ≤ p := Nat.sqrt_le' p
      nlinarith
  have hm_np : ¬ m.Prime := by
    intro hmP
    have hle := hsmooth m hmP dvd_rfl
    omega
  obtain ⟨hd_dvd, _, hd_le, hd_max⟩ := maxSmoothDiv_dvd_and_le (n := n) hm0
  set d := maxSmoothDiv n m
  have hd_le' : d ≤ s + 1 := hd_le
  have hd_ne_one : d ≠ 1 := by
    intro hd1
    exact hm_np ((maxSmoothDiv_eq_one_iff_prime hmI).mp hd1)
  have hd2 : 2 ≤ d := by omega
  set c := m / d
  have hmul : d * c = m := Nat.mul_div_cancel' hd_dvd
  have hc_ne_zero : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  have hc_ne_one : c ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hmul
    omega
  have hc_gt1 : 1 < c := by
    rcases hc_eq : c with _ | _ | k
    · exact absurd hc_eq hc_ne_zero
    · exact absurd hc_eq hc_ne_one
    · exact Nat.succ_lt_succ (Nat.succ_pos k)
  set r := c.minFac
  have hrP : r.Prime := Nat.minFac_prime hc_ne_one
  have hrc : r ∣ c := Nat.minFac_dvd c
  have hrd_dvd : d * r ∣ m := hmul ▸ mul_dvd_mul_left d hrc
  have hrm : r ∣ m := dvd_trans hrc (hmul ▸ dvd_mul_left c d)
  have hr_le : r ≤ s + 1 := hsmooth r hrP hrm
  have hdr_gt : s + 1 < d * r := by
    by_contra hle
    push Not at hle
    have hdr_le_d : d * r ≤ d := hd_max (d * r) hrd_dvd hle
    have hr2 : 2 ≤ r := hrP.two_le
    nlinarith
  exact ⟨hd2, hd_le, hc_gt1, hr_le, hdr_gt⟩

/-- **T55.5 (Endgame Gateway 3H — Bilinear `maxSmoothDiv` Band + Cofactor Deficit Implies `AndricaAt n`)**:
Splits `andricaSmoothSet n` into the dominant half-scale band `(s + 1) / 2 < maxSmoothDiv n m ≤ s + 1`
plus the residual band `maxSmoothDiv n m ≤ (s + 1) / 2` (where `d * c.minFac > s + 1` forces `c.minFac ≥ 3`),
and combines with `andricaAt_iff_smooth_add_cofactor_lt_andricaSpan`. -/
theorem andricaAt_of_bilinear_maxSmoothDiv_add_cofactor_lt (n : ℕ)
    (hlt :
      ((andricaSmoothSet n).filter (fun m ↦ (Nat.sqrt (nthPrime n) + 1) / 2 < maxSmoothDiv n m)).card +
        ((andricaSmoothSet n).filter (fun m ↦ maxSmoothDiv n m ≤ (Nat.sqrt (nthPrime n) + 1) / 2)).card +
        (∑ d ∈ Finset.Icc 2 (Nat.sqrt (nthPrime n) + 1),
          (Nat.primeCounting (counterexampleUpper n / d) -
            Nat.primeCounting (max (Nat.sqrt (nthPrime n) + 1) (nthPrime n / d)))) <
        andricaSpan n) :
    AndricaAt n := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := andricaSmoothSet n) (fun m ↦ (Nat.sqrt (nthPrime n) + 1) / 2 < maxSmoothDiv n m)
  simp only [not_lt] at hsplit
  rw [hsplit] at hlt
  exact (andricaAt_iff_smooth_add_cofactor_lt_andricaSpan n).mpr hlt

end Andrica
