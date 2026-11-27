import Andrica.BalancedSemiprimeRoughnessPartition
import Andrica.SemiprimeAnnihilatingDivisorEquiv
import Andrica.SquareIndexCounterexampleSeparation

/-!
# Task `T138` — Cube-Root Rough Composite `(4 - τ)` Annihilation & Gateway `3O'`

Isolated Neon proof task (`Andrica/Tasks/T138_CubeRootRoughDivisorAnnihilation.lean`).
Read `research/mathlib_kb/INDEX.md`, `research/mathlib_kb/04_discovered_patterns.md`,
`Andrica/BalancedSemiprimeRoughnessPartition.lean` (`primeFactorsList_length_le_two_of_cube_gt`),
`Andrica/QuarterRoughnessTrichotomy.lean` (`sqrt_succ_sq_mem_and_unique_sq`),
`Andrica/SquareIndexCounterexampleSeparation.lean` (`succ_sqrt_sq_lt_counterexampleUpper`), and
`Andrica/SemiprimeAnnihilatingDivisorEquiv.lean` (`two_mul_primeCounting_jump_eq_four_sub_divisors`) first!

Upgrades **Endgame Gateway `3O`** (`T82`) by proving that above cube-root roughness (`counterexampleUpper n < d ^ 3`),
**100% of `d`-rough non-square composites `m ∈ counterexampleInterval n` have `m.divisors.card = 4`** (`4 - τ(m) = 0`
identically!), collapsing `Gateway 3O`'s compensator domain from `s + 1` + composite cofactors down to
`{m ∈ counterexampleInterval n : m.minFac < d}` ONLY:
1. `card_divisors_eq_four_of_cube_gt_of_not_prime_of_ne_sq`:
   Every non-prime `m ∈ counterexampleInterval n` with `2 ≤ d`, `U_n < d ^ 3`, `d ≤ m.minFac`, and
   `m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2` satisfies `m.divisors.card = 4`.
2. `sum_four_sub_divisors_cube_rough_eq`:
   Exact all-`n` identity `∑_{m ∈ I_n, d ≤ m.minFac} (4 - τ(m)) = 2 * π(I_n) + {0, 1}` (hint: use
   `succ_sqrt_sq_lt_counterexampleUpper n` + `Nat.minFac_sq_le_self` to show that when `2 ≤ d` and `U_n < d ^ 3`,
   `d ≤ ((s + 1) ^ 2).minFac ↔ (s + 1).Prime ∧ d ≤ s + 1`, and for prime `q = s + 1`, `(q ^ 2).divisors.card = 3`).
3. `andricaAt_iff_cube_rough_divisor_excess_gt`:
   **Endgame Gateway `3O'` (`↔` for all `n : ℕ`)**.

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T138.1 (Pointwise Cube-Root Rough Composite `(4 - τ)` Annihilation)**:
Whenever `m ∈ counterexampleInterval n`, `2 ≤ d`, `counterexampleUpper n < d ^ 3`, `d ≤ m.minFac`,
`¬ m.Prime`, and `m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2`, `m` is a product of two distinct primes and
therefore satisfies `m.divisors.card = 4`. -/
theorem card_divisors_eq_four_of_cube_gt_of_not_prime_of_ne_sq {n m d : ℕ}
    (hm : m ∈ counterexampleInterval n)
    (hd : 2 ≤ d) (hcube : counterexampleUpper n < d ^ 3) (hrough : d ≤ m.minFac)
    (hnp : ¬ m.Prime) (hnsq : m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2) :
    m.divisors.card = 4 := by
  have _ := hd
  have hlen : m.primeFactorsList.length ≤ 2 :=
    primeFactorsList_length_le_two_of_cube_gt hm hcube hrough
  have hmI := hm
  rw [counterexampleInterval, Finset.mem_Ioc] at hmI
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hm0 : m ≠ 0 := by omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  match hL : m.primeFactorsList with
  | [] =>
    rw [hL, List.prod_nil] at hprod
    omega
  | [q] =>
    have hq_mem : q ∈ m.primeFactorsList := by simp [hL]
    have hqP : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
    rw [hL, List.prod_singleton] at hprod
    exact False.elim (hnp (hprod ▸ hqP))
  | [q₁, q₂] =>
    have hq1_mem : q₁ ∈ m.primeFactorsList := by simp [hL]
    have hq2_mem : q₂ ∈ m.primeFactorsList := by simp [hL]
    have hq1P : q₁.Prime := Nat.prime_of_mem_primeFactorsList hq1_mem
    have hq2P : q₂.Prime := Nat.prime_of_mem_primeFactorsList hq2_mem
    have hmul : q₁ * q₂ = m := by
      rw [hL] at hprod
      simpa using hprod
    have hne : q₁ ≠ q₂ := by
      intro heq
      apply hnsq
      refine (sqrt_succ_sq_mem_and_unique_sq n).2 m hm ?_
      rw [← hmul, heq]
      exact IsSquare.mul_self q₂
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1P hq2P).mpr hne
    rw [← hmul, Nat.Coprime.card_divisors_mul hcop,
      hq1P.divisors, hq2P.divisors,
      Finset.card_pair hq1P.ne_one.symm, Finset.card_pair hq2P.ne_one.symm]
  | _ :: _ :: _ :: _ =>
    simp [hL] at hlen

/-- **T138.2 (Exact Cube-Root Roughness `(4 - τ)` Prime-Counting Identity)**:
For `2 ≤ d ≤ nthPrime n` with `counterexampleUpper n < d ^ 3`, summing `4 - τ(m)` over `d`-rough
elements of `counterexampleInterval n` gives `2 * π(I_n)` plus `{0, 1}` from `(s + 1) ^ 2`. -/
theorem sum_four_sub_divisors_cube_rough_eq {n d : ℕ}
    (hd : 2 ≤ d) (hd_le : d ≤ nthPrime n) (hcube : counterexampleUpper n < d ^ 3) :
    (∑ m ∈ (counterexampleInterval n).filter (fun m ↦ d ≤ m.minFac),
        ((4 : ℤ) - (m.divisors.card : ℤ))) =
      2 * (((counterexampleInterval n).filter Nat.Prime).card : ℤ) +
        if (Nat.sqrt (nthPrime n) + 1).Prime ∧ d ≤ Nat.sqrt (nthPrime n) + 1 then 1 else 0 := by
  classical
  set I := counterexampleInterval n
  set R := I.filter (fun m ↦ d ≤ m.minFac)
  set s := Nat.sqrt (nthPrime n)
  set m₀ := (s + 1) ^ 2
  have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
  have hs1 : 1 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hsplit :
      (∑ m ∈ R, ((4 : ℤ) - (m.divisors.card : ℤ))) =
        (∑ m ∈ R.filter Nat.Prime, ((4 : ℤ) - (m.divisors.card : ℤ))) +
          ∑ m ∈ R.filter (fun m ↦ ¬ m.Prime), ((4 : ℤ) - (m.divisors.card : ℤ)) :=
    (Finset.sum_filter_add_sum_filter_not R Nat.Prime _).symm
  have hprimes_eq : R.filter Nat.Prime = I.filter Nat.Prime := by
    ext m
    simp only [R, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hmI, _⟩, hmP⟩
      exact ⟨hmI, hmP⟩
    · rintro ⟨hmI, hmP⟩
      have hmI' := Finset.mem_Ioc.mp hmI
      have hmin : m.minFac = m := hmP.minFac_eq
      exact ⟨⟨hmI, by omega⟩, hmP⟩
  have hprimes_sum :
      (∑ m ∈ R.filter Nat.Prime, ((4 : ℤ) - (m.divisors.card : ℤ))) =
        2 * ((I.filter Nat.Prime).card : ℤ) := by
    have hterm : ∀ m ∈ R.filter Nat.Prime, ((4 : ℤ) - (m.divisors.card : ℤ)) = 2 := by
      intro m hm
      have hmP : m.Prime := (Finset.mem_filter.mp hm).2
      rw [hmP.divisors, Finset.card_pair hmP.ne_one.symm]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hprimes_eq]
    ring
  have hm0_mem : m₀ ∈ I := (sqrt_succ_sq_mem_and_unique_sq n).1
  have hm0_np : ¬ m₀.Prime := by
    change ¬ ((s + 1) ^ 2).Prime
    rw [sq]
    exact Nat.not_prime_mul (by omega) (by omega)
  have hm0_minFac : m₀.minFac = (s + 1).minFac := by
    have hm0_ne1 : m₀ ≠ 1 := by
      change (s + 1) ^ 2 ≠ 1
      nlinarith
    have hs_ne1 : s + 1 ≠ 1 := by omega
    have hr1 : m₀.minFac.Prime := Nat.minFac_prime hm0_ne1
    have hr2 : (s + 1).minFac.Prime := Nat.minFac_prime hs_ne1
    have hdvd1 : m₀.minFac ∣ s + 1 := hr1.dvd_of_dvd_pow (Nat.minFac_dvd m₀)
    have hdvd2 : (s + 1).minFac ∣ m₀ := dvd_trans (Nat.minFac_dvd (s + 1)) (dvd_pow_self _ (by norm_num))
    exact le_antisymm (Nat.minFac_le_of_dvd hr2.two_le hdvd2) (Nat.minFac_le_of_dvd hr1.two_le hdvd1)
  have hrough_m0_iff : d ≤ m₀.minFac ↔ (s + 1).Prime ∧ d ≤ s + 1 := by
    constructor
    · intro hle
      rw [hm0_minFac] at hle
      have hmin_le : (s + 1).minFac ≤ s + 1 := Nat.minFac_le (by omega)
      refine ⟨?_, le_trans hle hmin_le⟩
      by_contra hnp_s
      have hsq_le : (s + 1).minFac ^ 2 ≤ s + 1 := Nat.minFac_sq_le_self (by omega) hnp_s
      set r := (s + 1).minFac
      have hr4_le : r ^ 4 ≤ m₀ := by
        change r ^ 4 ≤ (s + 1) ^ 2
        nlinarith
      have hm0_lt_U : m₀ < counterexampleUpper n := succ_sqrt_sq_lt_counterexampleUpper n
      have hd3_le : d ^ 3 ≤ r ^ 4 := by
        have h1 : d ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hle 3
        have hr1 : 1 ≤ r := by omega
        have h2 : r ^ 3 ≤ r ^ 4 := Nat.pow_le_pow_right hr1 (by norm_num)
        omega
      omega
    · rintro ⟨hsP, hd_s⟩
      rw [hm0_minFac, hsP.minFac_eq]
      exact hd_s
  have hcomp_sum :
      (∑ m ∈ R.filter (fun m ↦ ¬ m.Prime), ((4 : ℤ) - (m.divisors.card : ℤ))) =
        if (s + 1).Prime ∧ d ≤ s + 1 then 1 else 0 := by
    split_ifs with hcond
    · have hm0_in : m₀ ∈ R.filter (fun m ↦ ¬ m.Prime) := by
        simp only [R, Finset.mem_filter]
        exact ⟨⟨hm0_mem, hrough_m0_iff.mpr hcond⟩, hm0_np⟩
      have hsingle :
          (∑ m ∈ R.filter (fun m ↦ ¬ m.Prime), ((4 : ℤ) - (m.divisors.card : ℤ))) =
            ((4 : ℤ) - (m₀.divisors.card : ℤ)) := by
        refine Finset.sum_eq_single m₀ ?_ (fun habs ↦ False.elim (habs hm0_in))
        intro m hm hne
        simp only [R, Finset.mem_filter] at hm
        have hcard4 : m.divisors.card = 4 :=
          card_divisors_eq_four_of_cube_gt_of_not_prime_of_ne_sq hm.1.1 hd hcube hm.1.2 hm.2 hne
        rw [hcard4]
        norm_num
      have hm0_card : m₀.divisors.card = 3 := by
        change ((s + 1) ^ 2).divisors.card = 3
        rw [Nat.divisors_prime_pow hcond.1 2, Finset.card_map, Finset.card_range]
      rw [hsingle, hm0_card]
      norm_num
    · refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [R, Finset.mem_filter] at hm
      have hne : m ≠ m₀ := by
        intro heq
        subst heq
        exact hcond (hrough_m0_iff.mp hm.1.2)
      have hcard4 : m.divisors.card = 4 :=
        card_divisors_eq_four_of_cube_gt_of_not_prime_of_ne_sq hm.1.1 hd hcube hm.1.2 hm.2 hne
      rw [hcard4]
      norm_num
  rw [hsplit, hprimes_sum, hcomp_sum]

/-- **T138.3 (Endgame Gateway `3O'` — Cube-Root Smooth-MinFac Compensator Equivalence `↔`)**:
Collapses `Gateway 3O` (`T82`) to `m.minFac < d` (`d ≈ U_n^{1/3}`) with zero composite-cofactor sum. -/
theorem andricaAt_iff_cube_rough_divisor_excess_gt {n d : ℕ}
    (hd : 2 ≤ d) (hd_le : d ≤ nthPrime n) (hcube : counterexampleUpper n < d ^ 3) :
    AndricaAt n ↔
      (1 : ℤ) < (∑ m ∈ counterexampleInterval n, ((4 : ℤ) - (m.divisors.card : ℤ))) +
        (∑ m ∈ (counterexampleInterval n).filter (fun m ↦ m.minFac < d),
          ((m.divisors.card : ℤ) - 4)) := by
  classical
  set I := counterexampleInterval n
  have hsplit :
      (∑ m ∈ I, ((4 : ℤ) - (m.divisors.card : ℤ))) =
        (∑ m ∈ I.filter (fun m ↦ m.minFac < d), ((4 : ℤ) - (m.divisors.card : ℤ))) +
          ∑ m ∈ I.filter (fun m ↦ ¬ m.minFac < d), ((4 : ℤ) - (m.divisors.card : ℤ)) :=
    (Finset.sum_filter_add_sum_filter_not I (fun m ↦ m.minFac < d) _).symm
  have hcancel :
      (∑ m ∈ I.filter (fun m ↦ m.minFac < d), ((4 : ℤ) - (m.divisors.card : ℤ))) +
          (∑ m ∈ I.filter (fun m ↦ m.minFac < d), ((m.divisors.card : ℤ) - 4)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ ↦ by ring
  have hrough_eq : I.filter (fun m ↦ ¬ m.minFac < d) = I.filter (fun m ↦ d ≤ m.minFac) := by
    ext m
    simp only [Finset.mem_filter, not_lt]
  have hrhs :
      (∑ m ∈ I, ((4 : ℤ) - (m.divisors.card : ℤ))) +
          (∑ m ∈ I.filter (fun m ↦ m.minFac < d), ((m.divisors.card : ℤ) - 4)) =
        ∑ m ∈ I.filter (fun m ↦ d ≤ m.minFac), ((4 : ℤ) - (m.divisors.card : ℤ)) := by
    rw [hsplit, ← hrough_eq]
    linarith
  rw [hrhs, sum_four_sub_divisors_cube_rough_eq hd hd_le hcube]
  have hand : AndricaAt n ↔ 0 < (I.filter Nat.Prime).card := by
    rw [Finset.card_pos, andricaAt_iff_exists_prime_lt_sq]
    constructor
    · rintro ⟨q, hq, hgt, hlt_sq⟩
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, ?_⟩, hq⟩⟩
      exact Nat.le_floor hlt_sq.le
    · rintro ⟨q, hq⟩
      dsimp only [I] at hq
      rw [Finset.mem_filter, counterexampleInterval, Finset.mem_Ioc] at hq
      have hle : (q : ℝ) ≤ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
        (Nat.le_floor_iff (by positivity)).mp hq.1.2
      have hne : (q : ℝ) ≠ (Real.sqrt (nthPrime n : ℝ) + 1) ^ 2 :=
        natCast_ne_sqrt_prime_add_one_sq (nthPrime_prime n) q
      exact ⟨q, hq.2, hq.1.1, hle.lt_of_ne hne⟩
  rw [hand]
  dsimp only [I]
  split_ifs <;> constructor <;> intro <;> omega

end Andrica
