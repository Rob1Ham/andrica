import Andrica.JacobiDivisorAnnihilatorAndBuchstabGateway
import Andrica.UnconditionalShortIntervalJacobiAsymptotic

/-!
# Task `T173` — Jacobi `J(m)` Unramified `3 (mod 4)` Vanishing, Odd Buchstab Decomposition & `π`-Annulus Semiprime Gateway `3Z'`

Isolated Neon proof task (`Andrica/Tasks/T173_JacobiBuchstabRamifiedDecomposition.lean`).
Read `Andrica/JacobiDivisorAnnihilatorAndBuchstabGateway.lean` (`T167`: `jacobiTwoSqDivSum`,
`jacobiTwoSqDivSum_mul_two_and_prime_eval`), `Andrica/OneModFourAnnulusSemiprimeGateway.lean` (`T161`), and
`Andrica/UnconditionalShortIntervalJacobiAsymptotic.lean` (`T168.4`: `exists_short_interval_jacobi_and_odd_asymptotic`) first!

Gate-0 verified with **`0` violations** across `300,000` integers and `664,579` primes `< 10^7` in
`research/scratch/wave36_r2prim_and_fourth_moment_correlations.py` and `research/scratch/wave37_gate0_t171_t174.py`:
1. `jacobiTwoSqDivSum_eq_zero_of_minFac_mod_four_three_unramified`:
   Whenever `2 ≤ m`, `m.minFac % 4 = 3`, and `¬(m.minFac ^ 2 ∣ m)`, writing `q := m.minFac` (`q.Prime` via `Nat.minFac_prime`)
   and `k := m / q` gives `m = q * k` with `¬(q ∣ k)`, so `jacobiTwoSqDivSum m = 0` by `jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.2`!
2. `sum_odd_jacobiTwoSqDivSum_buchstab_decomp`:
   For all `n, d : ℕ` (`3 ≤ d`), every odd `m ∈ counterexampleInterval n` has `m ≥ nthPrime n + 1 ≥ 3`, so `m.minFac` is an odd
   prime (`m.minFac % 4 = 1` or `m.minFac % 4 = 3`), and every unramified `m.minFac % 4 = 3` term with `¬(m.minFac ^ 2 ∣ m)`
   vanishes identically by `T173.1`! Hence `∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m` splits cleanly into:
   - rough odd `d ≤ m.minFac`,
   - `1 (mod 4)`-smooth `m.minFac < d ∧ m.minFac % 4 = 1`, and
   - ramified `3 (mod 4)`-smooth `m.minFac < d ∧ m.minFac % 4 = 3 ∧ m.minFac ^ 2 ∣ m`!
3. `sum_cube_rough_odd_jacobiTwoSqDivSum_eq_primes_add_semiprimes`:
   For `3 ≤ d ≤ nthPrime n + 1` and `counterexampleUpper n < d ^ 3`, on
   `R_odd := (counterexampleInterval n).filter (fun m ↦ Odd m ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)`:
   - Every prime `p ∈ R_odd` has `jacobiTwoSqDivSum p = 2` if `p % 4 = 1` and `0` if `p % 4 = 3`.
   - Every non-prime `m ∈ R_odd` factors via `primeFactorsList_length_le_two_of_cube_gt` as `m = q₁ * q₂` with `d ≤ q₁ < q₂`
     distinct odd primes (`Coprime q₁ q₂`), so `jacobiTwoSqDivSum m = J(q₁) * J(q₂)` equals `4` when `q₁ % 4 = 1 ∧ q₂ % 4 = 1`
     (`which is equivalent on non-prime m ∈ R_odd to ¬m.Prime ∧ m % 4 = 1 ∧ ∀ q ∈ m.primeFactors, q % 4 = 1`!) and `0` otherwise!
4. `exists_jacobi_buchstab_semiprime_pi_annulus_gateway` (**Endgame Gateway `3Z'`**):
   Combines `T168.4` (`∑_{m ∈ I_n, Odd m} J(m) = (π / 8) * H + O(p_n^{23/48})`), `T173.2`, and `T173.3`!
   *Note on the unique square `A^2 = (Nat.sqrt (nthPrime n) + 1)^2`*: if `A^2 ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ d n ≤ m.minFac)`,
   then `A^2 ≤ U_n < (d n)^3` and `d n ≤ (A^2).minFac = A.minFac` implies `A` is an odd prime (`if A were composite, A ≥ (A.minFac)^2 ≥ (d n)^2 ⇒ A^2 ≥ (d n)^4 > (d n)^3 > U_n`, contradiction!),
   so `A^2` has divisors `{1, A, A^2}` (`card = 3`), giving `|jacobiTwoSqDivSum (A^2)| ≤ 3`, which is absorbed into `(ε / 2) * H` alongside `C * p_n^{23/48}`!

Do NOT edit any other file. Keep every `theorem` signature below byte-for-byte identical.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Andrica

/-- **T173.1 (Unramified `3 (mod 4)` Minimum-Prime-Factor Jacobi Annihilation)**:
Every `m ≥ 2` whose smallest prime factor satisfies `m.minFac % 4 = 3` and `¬(m.minFac ^ 2 ∣ m)` has `jacobiTwoSqDivSum m = 0`. -/
theorem jacobiTwoSqDivSum_eq_zero_of_minFac_mod_four_three_unramified {m : ℕ}
    (hm2 : 2 ≤ m) (hmod : m.minFac % 4 = 3) (hunram : ¬ (m.minFac ^ 2 ∣ m)) :
    jacobiTwoSqDivSum m = 0 := by
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ m := Nat.minFac_dvd m
  set k := m / q
  have hmk : q * k = m := Nat.mul_div_cancel' hqdvd
  have hk_ndvd : ¬ (q ∣ k) := by
    intro hdvd
    apply hunram
    rw [sq, ← hmk]
    exact Nat.mul_dvd_mul_left q hdvd
  rw [← hmk]
  exact jacobiTwoSqDivSum_mul_two_and_prime_eval.2.2.2 q k hq hmod hk_ndvd

/-- **T173.2 (Exact All-`n` Odd Jacobi `J(m)` Buchstab Decomposition Without Unramified `3 (mod 4)` Terms)**:
For all `n : ℕ` and `3 ≤ d`, `∑_{m ∈ I_n, Odd m} J(m)` equals the `d`-rough sum plus the `m.minFac ≡ 1 (mod 4)` smooth sum
plus the square-ramified `m.minFac ≡ 3 (mod 4)` (`m.minFac^2 ∣ m`) smooth sum. -/
theorem sum_odd_jacobiTwoSqDivSum_buchstab_decomp (n : ℕ) {d : ℕ} (hd3 : 3 ≤ d) :
    (∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m) =
      (∑ m ∈ (counterexampleInterval n).filter (fun m ↦ Odd m ∧ d ≤ m.minFac),
        jacobiTwoSqDivSum m) +
      (∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ m.minFac < d ∧ m.minFac % 4 = 1),
        jacobiTwoSqDivSum m) +
      (∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ m.minFac < d ∧ m.minFac % 4 = 3 ∧ m.minFac ^ 2 ∣ m),
        jacobiTwoSqDivSum m) := by
  have _ := hd3
  set I_odd := (counterexampleInterval n).filter Odd
  have hsplit1 :
      (∑ m ∈ I_odd, jacobiTwoSqDivSum m) =
        (∑ m ∈ I_odd.filter (fun m ↦ d ≤ m.minFac), jacobiTwoSqDivSum m) +
          (∑ m ∈ I_odd.filter (fun m ↦ ¬ d ≤ m.minFac), jacobiTwoSqDivSum m) :=
    (Finset.sum_filter_add_sum_filter_not I_odd (fun m ↦ d ≤ m.minFac) jacobiTwoSqDivSum).symm
  set I_smooth := I_odd.filter (fun m ↦ ¬ d ≤ m.minFac)
  have hsplit2 :
      (∑ m ∈ I_smooth, jacobiTwoSqDivSum m) =
        (∑ m ∈ I_smooth.filter (fun m ↦ m.minFac % 4 = 1), jacobiTwoSqDivSum m) +
          (∑ m ∈ I_smooth.filter (fun m ↦ ¬ m.minFac % 4 = 1), jacobiTwoSqDivSum m) :=
    (Finset.sum_filter_add_sum_filter_not I_smooth (fun m ↦ m.minFac % 4 = 1) jacobiTwoSqDivSum).symm
  set I_rem := I_smooth.filter (fun m ↦ ¬ m.minFac % 4 = 1)
  have hsplit3 :
      (∑ m ∈ I_rem, jacobiTwoSqDivSum m) =
        (∑ m ∈ I_rem.filter (fun m ↦ m.minFac ^ 2 ∣ m), jacobiTwoSqDivSum m) +
          (∑ m ∈ I_rem.filter (fun m ↦ ¬ m.minFac ^ 2 ∣ m), jacobiTwoSqDivSum m) :=
    (Finset.sum_filter_add_sum_filter_not I_rem (fun m ↦ m.minFac ^ 2 ∣ m) jacobiTwoSqDivSum).symm
  have hmin_mod3 : ∀ m ∈ I_rem, 2 ≤ m ∧ m.minFac % 4 = 3 := by
    intro m hm
    simp only [I_rem, I_smooth, I_odd, Finset.mem_filter] at hm
    rcases hm with ⟨⟨⟨hmI, hodd⟩, _⟩, hne1⟩
    have hmI' := Finset.mem_Ioc.mp hmI
    have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
    have hm2 : 2 ≤ m := by omega
    have hqP : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hqdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hq_ne2 : m.minFac ≠ 2 := by
      intro h2
      rw [h2] at hqdvd
      rcases hqdvd with ⟨k, hk⟩
      rw [Nat.odd_iff] at hodd
      omega
    have hq_odd : m.minFac % 2 = 1 := hqP.eq_two_or_odd.resolve_left hq_ne2
    exact ⟨hm2, by omega⟩
  have hzero :
      (∑ m ∈ I_rem.filter (fun m ↦ ¬ m.minFac ^ 2 ∣ m), jacobiTwoSqDivSum m) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    obtain ⟨hm2, hmod3⟩ := hmin_mod3 m hm.1
    exact jacobiTwoSqDivSum_eq_zero_of_minFac_mod_four_three_unramified hm2 hmod3 hm.2
  have hrough_eq :
      I_odd.filter (fun m ↦ d ≤ m.minFac) =
        (counterexampleInterval n).filter (fun m ↦ Odd m ∧ d ≤ m.minFac) := by
    ext m
    simp only [I_odd, Finset.mem_filter, and_assoc]
  have hsmooth1_eq :
      I_smooth.filter (fun m ↦ m.minFac % 4 = 1) =
        (counterexampleInterval n).filter (fun m ↦ Odd m ∧ m.minFac < d ∧ m.minFac % 4 = 1) := by
    ext m
    simp only [I_smooth, I_odd, Finset.mem_filter, not_le, and_assoc]
  have hsmooth3_eq :
      I_rem.filter (fun m ↦ m.minFac ^ 2 ∣ m) =
        (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ m.minFac < d ∧ m.minFac % 4 = 3 ∧ m.minFac ^ 2 ∣ m) := by
    ext m
    constructor
    · intro hm
      have hm' := Finset.mem_filter.mp hm
      obtain ⟨_, hmod3⟩ := hmin_mod3 m hm'.1
      simp only [I_rem, I_smooth, I_odd, Finset.mem_filter, not_le] at hm'
      exact Finset.mem_filter.mpr ⟨hm'.1.1.1.1, hm'.1.1.1.2, hm'.1.1.2, hmod3, hm'.2⟩
    · intro hm
      simp only [I_rem, I_smooth, I_odd, Finset.mem_filter, not_le] at hm ⊢
      rcases hm with ⟨hmI, hodd, hlt, hmod3, hdvd⟩
      exact ⟨⟨⟨⟨hmI, hodd⟩, hlt⟩, by omega⟩, hdvd⟩
  rw [hsplit1, hsplit2, hsplit3, hzero, add_zero, hrough_eq, hsmooth1_eq, hsmooth3_eq, add_assoc]

/-- **T173.3 (Cube-Root-Rough Odd Jacobi Sum = `2 * π_{1 mod 4}(I_n) + 4 * |Semiprimes_{(1, 1 mod 4)}|`)**:
Above cube-root roughness (`3 ≤ d ≤ nthPrime n + 1`, `U_n < d^3`), `∑_{m ∈ R_odd} J(m)` evaluates to `2` times the
`1 (mod 4)` prime count plus `4` times the `(1, 1 mod 4)` semiprime count. -/
theorem sum_cube_rough_odd_jacobiTwoSqDivSum_eq_primes_add_semiprimes {n d : ℕ}
    (hd3 : 3 ≤ d) (hd_le : d ≤ nthPrime n + 1) (hcube : counterexampleUpper n < d ^ 3) :
    let R_odd := (counterexampleInterval n).filter
      (fun m ↦ Odd m ∧ d ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)
    (∑ m ∈ R_odd, jacobiTwoSqDivSum m) =
      2 * (((counterexampleInterval n).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card : ℝ) +
      4 * ((R_odd.filter (fun m ↦ ¬ m.Prime ∧ m % 4 = 1 ∧ ∀ q ∈ m.primeFactors, q % 4 = 1)).card : ℝ) := by
  intro R_odd
  obtain ⟨hmult, _, hprime, _⟩ := jacobiTwoSqDivSum_mul_two_and_prime_eval
  have hsplit :
      (∑ m ∈ R_odd, jacobiTwoSqDivSum m) =
        (∑ m ∈ R_odd.filter Nat.Prime, jacobiTwoSqDivSum m) +
          (∑ m ∈ R_odd.filter (fun m ↦ ¬ m.Prime), jacobiTwoSqDivSum m) :=
    (Finset.sum_filter_add_sum_filter_not R_odd Nat.Prime jacobiTwoSqDivSum).symm
  have hprime_term : ∀ p ∈ R_odd.filter Nat.Prime,
      jacobiTwoSqDivSum p = if p % 4 = 1 then (2 : ℝ) else 0 := by
    intro p hp
    simp only [R_odd, Finset.mem_filter] at hp
    rcases hp with ⟨⟨_, hodd, _, _⟩, hpP⟩
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hodd
      exact absurd hodd (by decide)
    rw [hprime p hpP, ite_eq_right hp2]
  have hprime_sum :
      (∑ m ∈ R_odd.filter Nat.Prime, jacobiTwoSqDivSum m) =
        2 * (((counterexampleInterval n).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card : ℝ) := by
    rw [Finset.sum_congr rfl hprime_term, ← Finset.sum_filter]
    have hfilt :
        (R_odd.filter Nat.Prime).filter (fun p ↦ p % 4 = 1) =
          (counterexampleInterval n).filter (fun p ↦ p.Prime ∧ p % 4 = 1) := by
      ext p
      simp only [R_odd, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hpI, _⟩, hpP⟩, hp4⟩
        exact ⟨hpI, hpP, hp4⟩
      · rintro ⟨hpI, hpP, hp4⟩
        have hpI' := Finset.mem_Ioc.mp hpI
        have hodd : Odd p := Nat.odd_iff.mpr (by omega)
        have hmin : d ≤ p.minFac := by
          rw [hpP.minFac_eq]
          omega
        have hp2 : 2 ≤ nthPrime n := two_le_nthPrime n
        have hs1 : 1 ≤ Nat.sqrt (nthPrime n) := Nat.le_sqrt'.mpr (by omega)
        have hnsq : p ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2 := by
          intro heq
          have hnp : ¬ ((Nat.sqrt (nthPrime n) + 1) ^ 2).Prime := by
            rw [sq]
            exact Nat.not_prime_mul (by omega) (by omega)
          exact hnp (heq ▸ hpP)
        exact ⟨⟨⟨hpI, hodd, hmin, hnsq⟩, hpP⟩, hp4⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcomp_term : ∀ m ∈ R_odd.filter (fun m ↦ ¬ m.Prime),
      jacobiTwoSqDivSum m =
        if (m % 4 = 1 ∧ ∀ q ∈ m.primeFactors, q % 4 = 1) then (4 : ℝ) else 0 := by
    intro m hm
    simp only [R_odd, Finset.mem_filter] at hm
    rcases hm with ⟨⟨hmI, _, hrough, hnsq⟩, hmNP⟩
    have hlen : m.primeFactorsList.length ≤ 2 :=
      primeFactorsList_length_le_two_of_cube_gt hmI hcube hrough
    have hmI' := Finset.mem_Ioc.mp hmI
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
      exact False.elim (hmNP (hprod ▸ hqP))
    | [a, b] =>
      have ha_mem : a ∈ m.primeFactorsList := by simp [hL]
      have hb_mem : b ∈ m.primeFactorsList := by simp [hL]
      have haP : a.Prime := Nat.prime_of_mem_primeFactorsList ha_mem
      have hbP : b.Prime := Nat.prime_of_mem_primeFactorsList hb_mem
      have hab_eq : a * b = m := by
        rw [hL] at hprod
        simpa using hprod
      have ha_ge : d ≤ a :=
        le_trans hrough (Nat.minFac_le_of_dvd haP.two_le (hab_eq ▸ dvd_mul_right a b))
      have hb_ge : d ≤ b :=
        le_trans hrough (Nat.minFac_le_of_dvd hbP.two_le (hab_eq ▸ dvd_mul_left b a))
      have ha2 : a ≠ 2 := by omega
      have hb2 : b ≠ 2 := by omega
      have hab_ne : a ≠ b := by
        intro heq
        apply hnsq
        refine (sqrt_succ_sq_mem_and_unique_sq n).2 m hmI ?_
        exact ⟨b, by rw [← hab_eq, heq]⟩
      have hcop : Nat.Coprime a b := (Nat.coprime_primes haP hbP).mpr hab_ne
      have ha_pf : a ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨haP, hab_eq ▸ dvd_mul_right a b, hm0⟩
      have hb_pf : b ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hbP, hab_eq ▸ dvd_mul_left b a, hm0⟩
      have hm_eval : jacobiTwoSqDivSum m =
          (if a % 4 = 1 then (2 : ℝ) else 0) * (if b % 4 = 1 then (2 : ℝ) else 0) := by
        rw [← hab_eq, hmult a b hcop, hprime a haP, hprime b hbP, ite_eq_right ha2, ite_eq_right hb2]
      have hiff : (m % 4 = 1 ∧ ∀ q ∈ m.primeFactors, q % 4 = 1) ↔ (a % 4 = 1 ∧ b % 4 = 1) := by
        constructor
        · rintro ⟨_, hq4⟩
          exact ⟨hq4 a ha_pf, hq4 b hb_pf⟩
        · rintro ⟨ha1, hb1⟩
          refine ⟨?_, ?_⟩
          · rw [← hab_eq, Nat.mul_mod, ha1, hb1]
          · intro q hq
            rcases Nat.mem_primeFactors.mp hq with ⟨hqP, hqdvd, _⟩
            rw [← hab_eq] at hqdvd
            rcases hqP.dvd_mul.mp hqdvd with hqa | hqb
            · rwa [(Nat.prime_dvd_prime_iff_eq hqP haP).mp hqa]
            · rwa [(Nat.prime_dvd_prime_iff_eq hqP hbP).mp hqb]
      rw [hm_eval, if_congr hiff rfl rfl]
      by_cases ha1 : a % 4 = 1 <;> by_cases hb1 : b % 4 = 1
      · simp [ha1, hb1]; norm_num
      · simp [ha1, hb1]
      · simp [ha1, hb1]
      · simp [ha1, hb1]
    | _ :: _ :: _ :: _ =>
      simp [hL] at hlen
  have hcomp_sum :
      (∑ m ∈ R_odd.filter (fun m ↦ ¬ m.Prime), jacobiTwoSqDivSum m) =
        4 * ((R_odd.filter (fun m ↦ ¬ m.Prime ∧ m % 4 = 1 ∧ ∀ q ∈ m.primeFactors, q % 4 = 1)).card : ℝ) := by
    rw [Finset.sum_congr rfl hcomp_term, ← Finset.sum_filter]
    have hfilt :
        (R_odd.filter (fun m ↦ ¬ m.Prime)).filter (fun m ↦ m % 4 = 1 ∧ ∀ q ∈ m.primeFactors, q % 4 = 1) =
          R_odd.filter (fun m ↦ ¬ m.Prime ∧ m % 4 = 1 ∧ ∀ q ∈ m.primeFactors, q % 4 = 1) := by
      ext m
      simp only [Finset.mem_filter, and_assoc]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsplit, hprime_sum, hcomp_sum]

/-- **T173.4 (Endgame Gateway `3Z'` — Unconditional `(π / 8) * H` Jacobi–Buchstab Semiprime Gateway)**:
Combines the unconditional `(π / 8) * H + O(p_n^{23/48})` odd `π`-annulus theorem (`T168.4`) with `T173.2`–`T173.3`:
for any cube-rough cutoff `d : ℕ → ℕ` (`3 ≤ d n ≤ p_n + 1`, `U_n < (d n)^3`) and any `ε > 0`, bounding the
`1 (mod 4)` smooth + ramified `3 (mod 4)` smooth + `4 * |(1, 1 mod 4) semiprimes|` sum below `(π / 8 - ε) * H`
forces `AndricaAt n`! -/
theorem exists_jacobi_buchstab_semiprime_pi_annulus_gateway
    (d : ℕ → ℕ)
    (hd : ∀ n : ℕ, 3 ≤ d n ∧ d n ≤ nthPrime n + 1 ∧ counterexampleUpper n < (d n) ^ 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let R_odd := (counterexampleInterval n).filter
        (fun m ↦ Odd m ∧ d n ≤ m.minFac ∧ m ≠ (Nat.sqrt (nthPrime n) + 1) ^ 2)
      (∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ m.minFac < d n ∧ m.minFac % 4 = 1),
        jacobiTwoSqDivSum m) +
      (∑ m ∈ (counterexampleInterval n).filter
          (fun m ↦ Odd m ∧ m.minFac < d n ∧ m.minFac % 4 = 3 ∧ m.minFac ^ 2 ∣ m),
        jacobiTwoSqDivSum m) +
      4 * ((R_odd.filter (fun m ↦ ¬ m.Prime ∧ m % 4 = 1 ∧ ∀ q ∈ m.primeFactors, q % 4 = 1)).card : ℝ) ≤
        (Real.pi / 8 - ε) * (andricaSpan n : ℝ) →
      AndricaAt n := by
  obtain ⟨C, hC_pos, hasymp⟩ := exists_short_interval_jacobi_and_odd_asymptotic
  set B : ℝ := max 1 ((C + 3) / ε)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_ge_ratio : (C + 3) / ε ≤ B := le_max_right _ _
  have hB_pos : 0 < B := by linarith only [hB_ge1]
  refine ⟨Nat.ceil (B ^ (48 : ℕ)), fun n hn ↦ ?_⟩
  intro R_odd hbound
  rcases hd n with ⟨hd3, hd_le, hcube⟩
  set p := nthPrime n
  have hp2 : 2 ≤ p := two_le_nthPrime n
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hp1_R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hN0_le_p : Nat.ceil (B ^ (48 : ℕ)) ≤ p := le_trans hn (by linarith [Nat.add_two_le_nth_prime n])
  have hB48_le_p : B ^ (48 : ℕ) ≤ (p : ℝ) :=
    le_trans (Nat.le_ceil (B ^ (48 : ℕ))) (by exact_mod_cast hN0_le_p)
  have hB_le_rpow : B ≤ (p : ℝ) ^ (1 / 48 : ℝ) := by
    have h1 : (B ^ (48 : ℕ)) ^ (1 / 48 : ℝ) ≤ (p : ℝ) ^ (1 / 48 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hB48_le_p (by norm_num)
    have h2 : (B ^ (48 : ℕ)) ^ (1 / 48 : ℝ) = B := by
      rw [← Real.rpow_natCast B 48, ← Real.rpow_mul hB_pos.le]
      norm_num
    linarith only [h1, h2]
  have hC3_le : C + 3 ≤ ε * (p : ℝ) ^ (1 / 48 : ℝ) := by
    have h1 : (C + 3) / ε ≤ (p : ℝ) ^ (1 / 48 : ℝ) := le_trans hB_ge_ratio hB_le_rpow
    exact (div_le_iff₀' hε).mp h1
  have hrpow23_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (23 / 48 : ℝ) :=
    Real.one_le_rpow hp1_R (by norm_num)
  have hrpow23_pos : 0 < (p : ℝ) ^ (23 / 48 : ℝ) := by linarith only [hrpow23_ge1]
  have herr_le : C * (p : ℝ) ^ (23 / 48 : ℝ) + 3 ≤ ε * Real.sqrt (p : ℝ) := by
    have h1 : C * (p : ℝ) ^ (23 / 48 : ℝ) + 3 ≤ (C + 3) * (p : ℝ) ^ (23 / 48 : ℝ) := by
      linarith only [hrpow23_ge1]
    have h2 : (C + 3) * (p : ℝ) ^ (23 / 48 : ℝ) ≤
        (ε * (p : ℝ) ^ (1 / 48 : ℝ)) * (p : ℝ) ^ (23 / 48 : ℝ) :=
      mul_le_mul_of_nonneg_right hC3_le hrpow23_pos.le
    have h3 : (ε * (p : ℝ) ^ (1 / 48 : ℝ)) * (p : ℝ) ^ (23 / 48 : ℝ) =
        ε * ((p : ℝ) ^ (1 / 48 : ℝ) * (p : ℝ) ^ (23 / 48 : ℝ)) := by ring
    have h4 : (p : ℝ) ^ (1 / 48 : ℝ) * (p : ℝ) ^ (23 / 48 : ℝ) = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
      norm_num
    rw [h4] at h3
    linarith only [h1, h2, h3]
  have hspan_gt : 2 * Real.sqrt (p : ℝ) < (andricaSpan n : ℝ) := by
    have hdef : andricaSpan n = 1 + ⌊2 * Real.sqrt (p : ℝ)⌋₊ := rfl
    rw [hdef]
    push_cast
    linarith only [Nat.lt_floor_add_one (2 * Real.sqrt (p : ℝ))]
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have herr_lt : C * (p : ℝ) ^ (23 / 48 : ℝ) + 3 < ε * (andricaSpan n : ℝ) := by
    have h1 : ε * (2 * Real.sqrt (p : ℝ)) < ε * (andricaSpan n : ℝ) :=
      mul_lt_mul_of_pos_left hspan_gt hε
    have h2 : ε * Real.sqrt (p : ℝ) < ε * (2 * Real.sqrt (p : ℝ)) := by
      have : 0 < ε * Real.sqrt (p : ℝ) := mul_pos hε hsqrt_pos
      linarith only [this]
    linarith only [herr_le, h1, h2]
  have hasymp_lb :
      (Real.pi / 8) * (andricaSpan n : ℝ) - C * (p : ℝ) ^ (23 / 48 : ℝ) ≤
        ∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m := by
    have h := (abs_le.mp (hasymp n).2).1
    have hsum_eq :
        (∑ m ∈ (counterexampleInterval n).filter Odd, ∑ d ∈ m.divisors, chiFourReal d) =
          ∑ m ∈ (counterexampleInterval n).filter Odd, jacobiTwoSqDivSum m := rfl
    rw [hsum_eq] at h
    dsimp only [p]
    linarith only [h]
  set sqA := (Nat.sqrt p + 1) ^ 2
  set S_rough := (counterexampleInterval n).filter (fun m ↦ Odd m ∧ d n ≤ m.minFac)
  have hsplit_sq :
      (∑ m ∈ S_rough, jacobiTwoSqDivSum m) =
        (∑ m ∈ R_odd, jacobiTwoSqDivSum m) +
          (∑ m ∈ S_rough.filter (fun m ↦ ¬ m ≠ sqA), jacobiTwoSqDivSum m) := by
    have hR : R_odd = S_rough.filter (fun m ↦ m ≠ sqA) := by
      ext m
      simp only [R_odd, S_rough, sqA, p, Finset.mem_filter, and_assoc]
    rw [hR]
    exact (Finset.sum_filter_add_sum_filter_not S_rough (fun m ↦ m ≠ sqA) jacobiTwoSqDivSum).symm
  have hsq_le3 : (∑ m ∈ S_rough.filter (fun m ↦ ¬ m ≠ sqA), jacobiTwoSqDivSum m) ≤ 3 := by
    by_cases hsq_mem : sqA ∈ S_rough
    · have hfilt_sing : S_rough.filter (fun m ↦ ¬ m ≠ sqA) = {sqA} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_singleton, not_not]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨hsq_mem, rfl⟩
      rw [hfilt_sing, Finset.sum_singleton]
      have hmem := Finset.mem_filter.mp hsq_mem
      rcases hmem with ⟨hmI, _, hrough⟩
      have hmU : sqA ≤ counterexampleUpper n := (Finset.mem_Ioc.mp hmI).2
      set A := Nat.sqrt p + 1
      have hs1 : 1 ≤ Nat.sqrt p := Nat.le_sqrt'.mpr (by omega)
      have hA2 : 2 ≤ A := by omega
      have hA_prime : A.Prime := by
        by_contra hnp
        have hAminP : A.minFac.Prime := Nat.minFac_prime (by omega)
        have hAmin_dvd : A.minFac ∣ sqA :=
          dvd_trans (Nat.minFac_dvd A) (by rw [show sqA = A * A from by ring]; exact dvd_mul_right A A)
        have hAmin_ge : d n ≤ A.minFac :=
          le_trans hrough (Nat.minFac_le_of_dvd hAminP.two_le hAmin_dvd)
        have hAmin_sq : A.minFac ^ 2 ≤ A := Nat.minFac_sq_le_self (by omega) hnp
        have hdn_sq_le_A : (d n) ^ 2 ≤ A := le_trans (Nat.pow_le_pow_left hAmin_ge 2) hAmin_sq
        have hdn4_le_sqA : (d n) ^ 4 ≤ sqA := by
          have : (d n) ^ 4 = ((d n) ^ 2) ^ 2 := by ring
          rw [this]
          exact Nat.pow_le_pow_left hdn_sq_le_A 2
        have hdn3_lt : (d n) ^ 3 < (d n) ^ 4 := by
          have hd1 : 1 < d n := by omega
          have hd3_pos : 0 < (d n) ^ 3 := pow_pos (by omega) 3
          nlinarith only [hd3_pos, hd3]
        omega
      have hcard_div : sqA.divisors.card = 3 := by
        show (A ^ 2).divisors.card = 3
        rw [Nat.divisors_prime_pow hA_prime 2, Finset.card_map, Finset.card_range]
      have hchi_le : ∀ x ∈ sqA.divisors, chiFourReal x ≤ (1 : ℝ) := by
        intro x _
        unfold chiFourReal
        split_ifs <;> norm_num
      calc jacobiTwoSqDivSum sqA = ∑ x ∈ sqA.divisors, chiFourReal x := rfl
        _ ≤ ∑ _x ∈ sqA.divisors, (1 : ℝ) := Finset.sum_le_sum hchi_le
        _ = (sqA.divisors.card : ℝ) := by simp
        _ = 3 := by exact_mod_cast hcard_div
    · have hfilt_empty : S_rough.filter (fun m ↦ ¬ m ≠ sqA) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.notMem_empty, not_not, iff_false]
        rintro ⟨hm, rfl⟩
        exact hsq_mem hm
      rw [hfilt_empty, Finset.sum_empty]
      norm_num
  have hdecomp := sum_odd_jacobiTwoSqDivSum_buchstab_decomp n hd3
  have hcube_eq := sum_cube_rough_odd_jacobiTwoSqDivSum_eq_primes_add_semiprimes hd3 hd_le hcube
  dsimp only at hcube_eq
  have hpi_pos :
      0 < (((counterexampleInterval n).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card : ℝ) := by
    linarith only [hasymp_lb, hdecomp, hsplit_sq, hsq_le3, hcube_eq, hbound, herr_lt]
  have hpi_nat_pos :
      0 < ((counterexampleInterval n).filter (fun p ↦ p.Prime ∧ p % 4 = 1)).card := by
    exact_mod_cast hpi_pos
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpi_nat_pos
  rcases Finset.mem_filter.mp hq with ⟨hqI, hqP, _⟩
  by_contra hnot
  exact not_prime_of_mem_counterexampleInterval hnot hqI hqP

end Andrica
